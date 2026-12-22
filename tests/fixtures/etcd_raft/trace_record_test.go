//go:build with_tla

package raft_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"testing"

	"github.com/cockroachdb/datadriven"

	"go.etcd.io/raft/v3"
	"go.etcd.io/raft/v3/rafttest"
)

type recorder struct {
	t   *testing.T
	out *json.Encoder
}

func (r *recorder) TraceEvent(event *raft.TracingEvent) {
	if err := r.out.Encode(event); err != nil {
		r.t.Error(err)
	}
}

func TestRecordTraces(t *testing.T) {
	dir := os.Getenv("TRACE_DIR")
	if dir == "" {
		t.Skip("TRACE_DIR is not set")
	}
	datadriven.Walk(t, "testdata", func(t *testing.T, path string) {
		file, err := os.Create(filepath.Join(dir, filepath.Base(path)+".ndjson"))
		if err != nil {
			t.Fatal(err)
		}
		defer file.Close()
		log := &recorder{t: t, out: json.NewEncoder(file)}
		env := rafttest.NewInteractionEnv(&rafttest.InteractionOpts{
			OnConfig:                     func(cfg *raft.Config) { cfg.TraceLogger = log },
			SetRandomizedElectionTimeout: raft.SetRandomizedElectionTimeout,
		})
		datadriven.RunTest(t, path, func(t *testing.T, d *datadriven.TestData) string {
			return env.Handle(t, *d)
		})
	})
}
