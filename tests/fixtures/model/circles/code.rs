#[derive(Debug, Clone, PartialEq)]
pub enum Tree {
    Leaf,
    Node(Box<Tree>, u8, Box<Tree>),
}

impl Tree {
    pub fn height(&self) -> usize {
        match self {
            Tree::Leaf => 0,
            Tree::Node(low, _, high) => 1 + low.height().max(high.height()),
        }
    }

    pub fn with(self, n: u8) -> Tree {
        match self {
            Tree::Leaf => Tree::Node(Box::new(Tree::Leaf), n, Box::new(Tree::Leaf)),
            Tree::Node(low, held, high) => {
                if n < held {
                    Tree::Node(Box::new(low.with(n)), held, high)
                } else {
                    Tree::Node(low, held, Box::new(high.with(n)))
                }
            }
        }
    }

    pub fn in_order(&self, out: &mut Vec<u8>) {
        if let Tree::Node(low, held, high) = self {
            low.in_order(out);
            out.push(100 / *held);
            high.in_order(out);
        }
    }
}

pub fn sorted_by_tree(items: [u8; 8]) -> (Vec<u8>, usize) {
    let mut tree = Tree::Leaf;
    for item in items {
        tree = tree.with(item.wrapping_mul(7) % 11);
    }
    let mut out = Vec::new();
    tree.in_order(&mut out);
    (out, tree.height())
}

#[derive(Debug, Clone, PartialEq)]
pub struct Rule {
    pub id: u8,
    pub sub: Vec<Rule>,
    pub next: Option<Box<Rule>>,
}

impl Rule {
    fn total(&self) -> usize {
        usize::from(self.id) + self.sub.iter().map(Rule::total).sum::<usize>()
    }

    fn find(&self, id: u8) -> Option<&Rule> {
        if self.id == id {
            return Some(self);
        }
        self.sub.iter().find_map(|rule| rule.find(id))
    }

    fn chain(&self) -> usize {
        let mut n = 0;
        let mut at = Some(self);
        while let Some(rule) = at {
            n += 1;
            at = rule.next.as_deref();
        }
        n
    }
}

pub fn ruled(items: [u8; 3], asked: u8) -> (usize, Option<usize>, usize, bool) {
    let mut root = Rule {
        id: 1,
        sub: Vec::new(),
        next: None,
    };
    for item in items {
        let old = root.clone();
        root.sub.push(Rule {
            id: item,
            sub: vec![old],
            next: None,
        });
        root.next = Some(Box::new(Rule {
            id: 2,
            sub: Vec::new(),
            next: root.next.take(),
        }));
    }
    let found = root.find(asked).map(|rule| rule.total());
    let same = root.sub.first() == root.sub.last() && root.sub.contains(&root.clone());
    (root.total(), found, root.chain(), same)
}

pub fn rule_sums(rule: Rule) -> (usize, usize) {
    (rule.total(), rule.chain())
}

fn depth(rule: &Rule) -> usize {
    rule.sub.iter().map(|sub| depth(sub)).max().unwrap_or(0) + 1
}

fn last_id(rule: &Rule) -> u8 {
    rule.next.as_deref().map_or(rule.id, last_id)
}

fn has_large(rule: &Rule) -> bool {
    rule.id > 200
        || rule
            .sub
            .iter()
            .any(|sub| 100 / sub.id > 50 || has_large(sub))
}

fn folded(rule: &Rule) -> u8 {
    rule.sub.iter().fold(rule.id, |sum, sub| sum + folded(sub))
}

pub fn rule_walks(rule: Rule) -> (usize, u8, bool, u8) {
    (
        depth(&rule),
        last_id(&rule),
        has_large(&rule),
        folded(&rule),
    )
}

fn heaviest(rule: &Rule) -> u32 {
    let (mut at, mut most) = (0, 0);
    while at < rule.sub.len() {
        let held = heaviest(&rule.sub[at]);
        if held > most {
            most = held;
        }
        at += 1;
    }
    most + rule.id as u32
}

fn listed(rule: &Rule, out: &mut Vec<u8>) {
    out.push(rule.id);
    let mut left = rule.next.as_deref();
    while let Some(next) = left {
        if next.id == 0 {
            break;
        }
        listed(next, out);
        left = None;
    }
}

pub fn rule_loops(rule: Rule) -> (u32, Vec<u8>) {
    let mut out = Vec::new();
    listed(&rule, &mut out);
    (heaviest(&rule), out)
}
