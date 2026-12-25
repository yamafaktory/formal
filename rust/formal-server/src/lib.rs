//! formal's HTTP surface.
//!
//! What this must answer is stated without reference to any implementation in
//! `tests/conformance/`, and `golden/responses.json` says what each request gets
//! back. That file is the contract; this is one way of satisfying it.

use std::sync::Arc;

use axum::{
    Json,
    Router,
    extract::{
        DefaultBodyLimit,
        Path,
        State,
    },
    http::StatusCode,
    response::{
        IntoResponse,
        Response,
    },
    routing::{
        get,
        post,
    },
};
use formal_core::{
    guide,
    hints::Table,
    lean_spec::{
        Bound,
        LeanSpec,
    },
    lean_text::blank_comments,
    property::PropertySpec,
    specs::{
        self,
        expanduser,
    },
};
use formal_lean::{
    env::Env,
    run::Runner,
};
use formal_service::{
    cache::ProofCache,
    checker::Checker,
    session::{
        CompareError,
        MeasureStop,
        Session,
        Sessions,
        StatedMeasure,
        Step,
        TraceError,
        check_traces,
        rejection,
    },
};
use serde::Serialize;
use utoipa::{
    OpenApi,
    ToSchema,
};

mod wire;

pub use wire::{
    BoundOut,
    CacheHitOut,
    CheckRequest,
    CheckResponse,
    CompareOut,
    CompareRequest,
    CompareResponse,
    DepartureOut,
    DifferenceOut,
    FailureOut,
    IdleOut,
    MeasureOut,
    NotInductiveOut,
    ProofOut,
    PropertySpecIn,
    ProvedOut,
    ReachedOut,
    RefutationOut,
    SessionRequest,
    SessionResponse,
    StepIn,
    TraceRequest,
    TraceResponse,
    UnsearchedOut,
};

const COMPARE_BODY_LIMIT: usize = 64 * 1024 * 1024;

/// Everything a request might need, built once at startup.
#[derive(Debug)]
pub struct AppState {
    /// The open sessions.
    pub sessions: Sessions,
    /// Where accepted proofs are kept.
    pub cache: ProofCache,
    /// How Lean is invoked.
    pub runner: Runner,
    /// The advice for a rejected proof.
    pub table: &'static Table,
}

impl AppState {
    /// State built from parts rather than from the environment.
    ///
    /// # Errors
    ///
    /// The shipped hint table failing to parse.
    pub fn new(
        sessions: Sessions,
        cache: ProofCache,
        runner: Runner,
    ) -> Result<Self, formal_core::hints::HintTableError> {
        Ok(Self {
            sessions,
            cache,
            runner,
            table: Table::shipped()?,
        })
    }

    /// The state this process would run with.
    ///
    /// # Errors
    ///
    /// The shipped hint table failing to parse, which is a build-time mistake
    /// rather than anything a caller did.
    pub fn from_env() -> Result<Self, formal_core::hints::HintTableError> {
        Self::resolve(&Env::process())
    }

    /// The same, from configuration that was collected rather than read.
    ///
    /// # Errors
    ///
    /// The shipped hint table failing to parse.
    pub fn resolve(env: &Env) -> Result<Self, formal_core::hints::HintTableError> {
        let runner = Runner::resolve(env);
        Ok(Self {
            sessions: Sessions::resolve(env),
            cache: ProofCache::resolve(env, runner.paths(), runner.lean_identity()),
            runner,
            table: Table::shipped()?,
        })
    }
}

/// A refusal, in the shape every one of formal's refusals has.
#[derive(Debug)]
pub struct ApiError {
    status: StatusCode,
    detail: String,
}

/// Why a request was refused. Every refusal formal makes has this shape.
#[derive(Debug, Serialize, ToSchema)]
pub struct Detail {
    /// What was wrong, in words meant for whoever has to fix it.
    pub detail: String,
}

impl ApiError {
    fn new(status: StatusCode, detail: impl Into<String>) -> Self {
        Self {
            status,
            detail: detail.into(),
        }
    }

    fn bad_request(detail: impl Into<String>) -> Self {
        Self::new(StatusCode::BAD_REQUEST, detail)
    }

    fn not_found(detail: impl Into<String>) -> Self {
        Self::new(StatusCode::NOT_FOUND, detail)
    }

    fn no_such_session(session_id: &str) -> Self {
        Self::not_found(format!("No such session: {session_id}"))
    }
}

impl IntoResponse for ApiError {
    fn into_response(self) -> Response {
        (
            self.status,
            Json(Detail {
                detail: self.detail,
            }),
        )
            .into_response()
    }
}

type ApiResult<T> = Result<Json<T>, ApiError>;

/// Listen on `host:port` and answer until interrupted.
///
/// SIGHUP is declined rather than fatal, so a server started in the background
/// outlives the shell that started it. Python got that from setsid; this gets it
/// without reaching for unsafe.
///
/// # Errors
///
/// Failing to bind the address, or failing while serving.
pub async fn serve(state: Arc<AppState>, host: &str, port: u16) -> std::io::Result<()> {
    let listener = tokio::net::TcpListener::bind((host, port)).await?;
    let warming = Arc::clone(&state);
    tokio::task::spawn_blocking(move || warming.runner.warm_up());
    axum::serve(listener, router(state))
        .with_graceful_shutdown(shutdown())
        .await
}

async fn shutdown() {
    let mut hangup = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::hangup()).ok();
    let mut terminate =
        tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()).ok();
    loop {
        tokio::select! {
            _ = tokio::signal::ctrl_c() => return,
            _ = async { terminate.as_mut().expect("a handler").recv().await }, if terminate.is_some() => return,
            _ = async { hangup.as_mut().expect("a handler").recv().await }, if hangup.is_some() => (),
        }
    }
}

/// Every route formal serves.
pub fn router(state: Arc<AppState>) -> Router {
    Router::new()
        .route("/openapi.json", get(openapi))
        .route("/health", get(health))
        .route("/guide", get(read_guide))
        .route("/guide/{topic}", get(read_guide_topic))
        .route("/session", post(open_session))
        .route(
            "/session/{session_id}",
            get(read_session).delete(close_session),
        )
        .route("/session/{session_id}/check", post(check_session))
        .route(
            "/session/{session_id}/compare",
            post(compare_session).layer(DefaultBodyLimit::max(COMPARE_BODY_LIMIT)),
        )
        .route(
            "/session/{session_id}/trace",
            post(trace_session).layer(DefaultBodyLimit::max(COMPARE_BODY_LIMIT)),
        )
        .route(
            "/session/{session_id}/proof/{*property_id}",
            get(read_proof),
        )
        .with_state(state)
}

/// The full schema of every endpoint and response.
///
/// The guide tells an agent to read this rather than guess at a shape, so it is
/// derived from the types that are actually served rather than maintained beside
/// them.
#[derive(Debug, OpenApi)]
#[openapi(
    info(title = "formal", version = env!("CARGO_PKG_VERSION")),
    paths(health, read_guide, read_guide_topic, open_session, read_session, check_session, compare_session, trace_session, read_proof, close_session),
    components(schemas(
        BoundOut, CacheHitOut, CheckRequest, CheckResponse, CompareOut, CompareRequest, CompareResponse, DepartureOut, Detail, DifferenceOut, FailureOut, IdleOut, NotInductiveOut, ReachedOut, RefutationOut, UnsearchedOut,
        ProofOut, PropertySpecIn, ProvedOut, SessionRequest, SessionResponse, Status, StepIn, TopicOut, TraceRequest, TraceResponse,
    )),
)]
pub struct ApiDoc;

async fn openapi() -> Json<serde_json::Value> {
    Json(serde_json::to_value(ApiDoc::openapi()).unwrap_or_default())
}

/// A one-word answer: `ok` from /health, `closed` from a delete.
#[derive(Debug, Serialize, ToSchema)]
pub struct Status {
    /// The word.
    pub status: &'static str,
}

#[utoipa::path(
    get, path = "/health",
    responses((status = 200, description = "The server is up", body = Status)),
)]
async fn health() -> Json<Status> {
    Json(Status { status: "ok" })
}

#[utoipa::path(
    get, path = "/guide",
    responses((status = 200, description = "The workflow, the spec schema, and what else can be asked for")),
)]
async fn read_guide() -> Json<serde_json::Value> {
    Json(guide::index())
}

/// The instructions for one phase of the workflow.
#[derive(Debug, Serialize, ToSchema)]
pub struct TopicOut {
    /// Which phase.
    pub topic: String,
    /// What to do in it.
    pub instructions: String,
}

#[utoipa::path(
    get, path = "/guide/{topic}",
    params(("topic" = String, Path, description = "extract, formalize, tactics or machines")),
    responses(
        (status = 200, description = "The instructions for that phase", body = TopicOut),
        (status = 404, description = "No such topic", body = Detail),
    ),
)]
async fn read_guide_topic(Path(topic): Path<String>) -> ApiResult<TopicOut> {
    let Some(instructions) = guide::topic(&topic) else {
        return Err(ApiError::not_found(format!(
            "No such topic: {topic}. Try: {}",
            guide::topic_names().join(", ")
        )));
    };
    Ok(Json(TopicOut {
        topic,
        instructions,
    }))
}

fn bound_out(bound: &Bound) -> BoundOut {
    BoundOut {
        id: bound.id.clone(),
        depth: bound.depth,
        states: bound.states,
        runs: bound.runs,
        steps: bound.steps,
    }
}

fn measure_out(measure: &StatedMeasure) -> MeasureOut {
    let breaks = match &measure.stop {
        MeasureStop::Breaks(breaks) => Some(breaks),
        MeasureStop::Unanswered | MeasureStop::Unproved => None,
    };
    MeasureOut {
        id: measure.id.clone(),
        why: measure.stop.to_string(),
        state: breaks.map(|breaks| breaks.state.clone()),
        action: breaks.and_then(|breaks| breaks.action.clone()),
        next: breaks.and_then(|breaks| breaks.next.clone()),
    }
}

fn describe(session: &Session, cache: &ProofCache) -> SessionResponse {
    let kept = session.kept(cache);
    SessionResponse {
        session_id: session.id.clone(),
        cached: session
            .cached_ids()
            .into_iter()
            .filter_map(|id| session.hits.get(id))
            .map(|hit| CacheHitOut {
                id: hit.id.clone(),
                description: hit.description.clone(),
                kind: hit.kind.clone(),
                assumptions: hit.assumptions.clone(),
            })
            .collect(),
        work: session
            .work_ids()
            .into_iter()
            .map(ToString::to_string)
            .collect(),
        complete: session.complete(),
        stale: session.stale.clone(),
        compare: session
            .evaluated
            .iter()
            .map(|evaluated| CompareOut {
                function: evaluated.function.clone(),
                code: evaluated.code.clone(),
                inputs: evaluated.inputs.clone(),
                kept: kept.contains(&evaluated.function.as_str()),
            })
            .collect(),
        vacuous: session.vacuous.clone(),
        unsearched: session
            .unsearched
            .iter()
            .map(|lost| UnsearchedOut {
                id: lost.id.clone(),
                why: format!("Lean {}", lost.why),
            })
            .collect(),
        bounded: session.bounded.iter().map(bound_out).collect(),
        not_inductive: session
            .not_inductive
            .iter()
            .map(|found| NotInductiveOut {
                id: found.id.clone(),
                state: found.state.clone(),
                action: found.action.clone(),
                next: found.next.clone(),
            })
            .collect(),
        measures: session.measures.iter().map(measure_out).collect(),
        inductive_together: session.inductive_together.clone(),
        idle: session
            .idle
            .iter()
            .map(|idle| IdleOut {
                action: idle.action.clone(),
                depth: idle.depth,
                states: idle.states,
            })
            .collect(),
        reached: session
            .reached
            .iter()
            .map(|reached| ReachedOut {
                id: reached.id.clone(),
                trace: reached.trace.clone(),
            })
            .collect(),
        unreached: session.unreached.iter().map(bound_out).collect(),
        refuted: session
            .refuted
            .iter()
            .map(|refutation| RefutationOut {
                id: refutation.id.clone(),
                counterexample: refutation.counterexample.clone(),
                issue: refutation.issue.clone(),
            })
            .collect(),
    }
}

#[utoipa::path(
    post, path = "/session",
    request_body = SessionRequest,
    responses(
        (status = 200, description = "The session, and what it already knows", body = SessionResponse),
        (status = 400, description = "No source or more than one given, a duplicate id, an unreadable spec file, a spec that runs code, or a spec Lean could not evaluate", body = Detail),
        (status = 500, description = "formal could not run Lean to evaluate the spec", body = Detail),
    ),
)]
async fn open_session(
    State(state): State<Arc<AppState>>,
    Json(req): Json<SessionRequest>,
) -> ApiResult<SessionResponse> {
    let sources = usize::from(!req.properties.is_empty())
        + usize::from(req.spec_file.is_some())
        + usize::from(req.spec.is_some());
    if sources != 1 {
        return Err(ApiError::bad_request(
            "Provide exactly one of 'properties', 'spec_file' or 'spec'",
        ));
    }

    if req.root.is_some() && req.spec_file.is_none() {
        return Err(ApiError::bad_request("'root' applies only to 'spec_file'"));
    }

    if let Some(path) = req.spec.clone() {
        let spec = LeanSpec::load(&path).map_err(|e| ApiError::bad_request(e.to_string()))?;
        return tokio::task::spawn_blocking(move || {
            let source = spec.source.clone();
            let session = state
                .sessions
                .open_spec(&state.runner, &state.cache, spec)
                .map_err(|e| match e {
                    CompareError::Unrun(_) => {
                        ApiError::new(StatusCode::INTERNAL_SERVER_ERROR, e.to_string())
                    }
                    CompareError::Rejected(error) => {
                        let text = std::fs::read_to_string(expanduser(&path))
                            .map_or_default(|text| blank_comments(&text));
                        let place = std::path::Path::new(&path);
                        ApiError::bad_request(rejection(&error, &source, &text, place))
                    }
                    _ => ApiError::bad_request(e.to_string()),
                })?;
            let session = session.lock().map_err(|_| poisoned())?;
            Ok(Json(describe(&session, &state.cache)))
        })
        .await
        .map_err(|e| ApiError::new(StatusCode::INTERNAL_SERVER_ERROR, e.to_string()))?;
    }

    let (specs, stale_ids) = if let Some(spec_file) = &req.spec_file {
        let loaded = specs::load(spec_file, req.root.as_ref().map(std::path::Path::new))
            .map_err(|e| ApiError::bad_request(e.to_string()))?;
        let reported = loaded
            .stale_ids()
            .into_iter()
            .map(ToString::to_string)
            .collect();
        (loaded.specs().into_iter().cloned().collect(), reported)
    } else {
        let ids: Vec<&str> = req
            .properties
            .iter()
            .map(|property| property.id.as_str())
            .collect();
        let mut duplicates: Vec<&str> = ids
            .iter()
            .filter(|id| ids.iter().filter(|other| other == id).count() > 1)
            .copied()
            .collect();
        duplicates.sort_unstable();
        duplicates.dedup();
        if !duplicates.is_empty() {
            return Err(ApiError::bad_request(format!(
                "Duplicate property ids: {}",
                duplicates.join(", ")
            )));
        }
        let specs: Vec<PropertySpec> = req
            .properties
            .iter()
            .map(PropertySpecIn::into_spec)
            .collect();
        (specs, Vec::new())
    };

    let session = state.sessions.open(&state.cache, specs, stale_ids);
    let session = session.lock().map_err(|_| poisoned())?;
    Ok(Json(describe(&session, &state.cache)))
}

#[utoipa::path(
    get, path = "/session/{session_id}",
    params(("session_id" = String, Path, description = "The id /session handed back")),
    responses(
        (status = 200, description = "Where the session stands", body = SessionResponse),
        (status = 404, description = "No such session, or it expired", body = Detail),
    ),
)]
async fn read_session(
    State(state): State<Arc<AppState>>,
    Path(session_id): Path<String>,
) -> ApiResult<SessionResponse> {
    let session = state
        .sessions
        .get(&session_id)
        .ok_or_else(|| ApiError::no_such_session(&session_id))?;
    let session = session.lock().map_err(|_| poisoned())?;
    Ok(Json(describe(&session, &state.cache)))
}

#[utoipa::path(
    post, path = "/session/{session_id}/check",
    params(("session_id" = String, Path, description = "The id /session handed back")),
    request_body = CheckRequest,
    responses(
        (status = 200, description = "What Lean made of each proof", body = CheckResponse),
        (status = 400, description = "Neither or both sources given, an unregistered id, or an unreadable proof file", body = Detail),
        (status = 404, description = "No such session, or it expired", body = Detail),
    ),
)]
async fn check_session(
    State(state): State<Arc<AppState>>,
    Path(session_id): Path<String>,
    Json(req): Json<CheckRequest>,
) -> ApiResult<CheckResponse> {
    let session = state
        .sessions
        .get(&session_id)
        .ok_or_else(|| ApiError::no_such_session(&session_id))?;

    if req.proofs.is_empty() == req.proof_files.is_empty() {
        return Err(ApiError::bad_request(
            "Provide either 'proofs' or 'proof_files', not both",
        ));
    }

    let proofs: Vec<(String, String)> = if req.proofs.is_empty() {
        let paths: Vec<(String, String)> = req.proof_files.into_iter().collect();
        specs::read_proofs(&paths).map_err(|e| ApiError::bad_request(e.to_string()))?
    } else {
        req.proofs.into_iter().collect()
    };

    // Lean is slow and blocking, and the session lock is held for the whole run, so
    // this belongs off the async runtime rather than on it.
    tokio::task::spawn_blocking(move || {
        let mut session = session.lock().map_err(|_| poisoned())?;
        let checker = Checker::new(&state.runner, state.table);
        let outcomes = session
            .check(&checker, &state.cache, &proofs)
            .map_err(|e| ApiError::bad_request(e.to_string()))?;
        Ok(Json(CheckResponse::of(&outcomes, &session)))
    })
    .await
    .map_err(|e| ApiError::new(StatusCode::INTERNAL_SERVER_ERROR, e.to_string()))?
}

#[utoipa::path(
    post, path = "/session/{session_id}/compare",
    params(("session_id" = String, Path, description = "The id /session handed back")),
    request_body = CompareRequest,
    responses(
        (status = 200, description = "The functions whose code answers what the spec answers, and the first difference of each other one", body = CompareResponse),
        (status = 400, description = "A function the session does not compare, or a different number of answers than inputs", body = Detail),
        (status = 404, description = "No such session, or it expired", body = Detail),
    ),
)]
async fn compare_session(
    State(state): State<Arc<AppState>>,
    Path(session_id): Path<String>,
    Json(req): Json<CompareRequest>,
) -> ApiResult<CompareResponse> {
    let session = state
        .sessions
        .get(&session_id)
        .ok_or_else(|| ApiError::no_such_session(&session_id))?;
    let session = session.lock().map_err(|_| poisoned())?;
    let answers: Vec<(String, Vec<serde_json::Value>)> = req.answers.into_iter().collect();
    let comparison = session
        .compare(&state.cache, &answers)
        .map_err(|e| ApiError::bad_request(e.to_string()))?;
    Ok(Json(comparison.into()))
}

#[utoipa::path(
    post, path = "/session/{session_id}/trace",
    params(("session_id" = String, Path, description = "The id /session handed back")),
    request_body = TraceRequest,
    responses(
        (status = 200, description = "The traces the spec allows, and the first step of each other one where the spec reaches another state", body = TraceResponse),
        (status = 400, description = "A session without a machine to trace, or an action Lean cannot read", body = Detail),
        (status = 404, description = "No such session, or it expired", body = Detail),
    ),
)]
async fn trace_session(
    State(state): State<Arc<AppState>>,
    Path(session_id): Path<String>,
    Json(req): Json<TraceRequest>,
) -> ApiResult<TraceResponse> {
    let session = state
        .sessions
        .get(&session_id)
        .ok_or_else(|| ApiError::no_such_session(&session_id))?;
    let traces: Vec<Vec<Step>> = req
        .traces
        .into_iter()
        .map(|trace| trace.into_iter().map(Step::from).collect())
        .collect();
    tokio::task::spawn_blocking(move || {
        let spec = session
            .lock()
            .map_err(|_| poisoned())?
            .lean_spec
            .clone()
            .ok_or_else(|| ApiError::bad_request(TraceError::NoMachine.to_string()))?;
        let check =
            check_traces(&state.runner, &state.cache, &spec, &traces).map_err(|e| match e {
                TraceError::Unrun(_) => {
                    ApiError::new(StatusCode::INTERNAL_SERVER_ERROR, e.to_string())
                }
                _ => ApiError::bad_request(e.to_string()),
            })?;
        Ok(Json(check.into()))
    })
    .await
    .map_err(|e| ApiError::new(StatusCode::INTERNAL_SERVER_ERROR, e.to_string()))?
}

#[utoipa::path(
    get, path = "/session/{session_id}/proof/{property_id}",
    params(
        ("session_id" = String, Path, description = "The id /session handed back"),
        ("property_id" = String, Path, description = "The property id, which may contain slashes"),
    ),
    responses(
        (status = 200, description = "The proof Lean accepted, which is the one that was cached", body = ProofOut),
        (status = 404, description = "No such session, an unregistered id, or nothing accepted yet", body = Detail),
    ),
)]
async fn read_proof(
    State(state): State<Arc<AppState>>,
    Path((session_id, property_id)): Path<(String, String)>,
) -> ApiResult<ProofOut> {
    let session = state
        .sessions
        .get(&session_id)
        .ok_or_else(|| ApiError::no_such_session(&session_id))?;
    let session = session.lock().map_err(|_| poisoned())?;

    if !session.specs.iter().any(|spec| spec.id == property_id) {
        return Err(ApiError::not_found(format!(
            "Not registered in this session: {property_id}"
        )));
    }
    let lean_code = session
        .verified
        .get(&property_id)
        .ok_or_else(|| ApiError::not_found(format!("Nothing accepted yet for {property_id}")))?;

    Ok(Json(ProofOut {
        origin: session.origin(&property_id).as_str().to_string(),
        id: property_id,
        lean_code: lean_code.clone(),
    }))
}

#[utoipa::path(
    delete, path = "/session/{session_id}",
    params(("session_id" = String, Path, description = "The id /session handed back")),
    responses(
        (status = 200, description = "It is closed", body = Status),
        (status = 404, description = "There was nothing to close", body = Detail),
    ),
)]
async fn close_session(
    State(state): State<Arc<AppState>>,
    Path(session_id): Path<String>,
) -> ApiResult<Status> {
    if state.sessions.close(&session_id) {
        Ok(Json(Status { status: "closed" }))
    } else {
        Err(ApiError::no_such_session(&session_id))
    }
}

fn poisoned() -> ApiError {
    ApiError::new(
        StatusCode::INTERNAL_SERVER_ERROR,
        "A previous request left this session in an unknown state",
    )
}
