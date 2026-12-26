// Point 32: Independent Safe Rust Cross-Verifier (zero `unsafe`!) for Reflection-Core Enumeration & Extension
// Compile: rustc -C opt-level=3 -C target-cpu=native -o folded_rust.exe folded_rust.rs
// Usage: folded_rust.exe <K> <axis:212|213> [target=44]

use std::env;
use std::time::Instant;

const N_FULL: usize = 212;
const MAX_M: usize = 112;
const MAX_K: usize = 26;

#[derive(Clone, Copy, Default)]
struct M128 {
    lo: u64,
    hi: u64,
}

impl M128 {
    #[inline] fn empty(self) -> bool { (self.lo | self.hi) == 0 }
    #[inline] fn pop(self) -> usize { (self.lo.count_ones() + self.hi.count_ones()) as usize }
    #[inline] fn set(&mut self, i: usize) {
        if i < 64 { self.lo |= 1u64 << i; } else { self.hi |= 1u64 << (i - 64); }
    }
    #[inline] fn clear(&mut self, i: usize) {
        if i < 64 { self.lo &= !(1u64 << i); } else { self.hi &= !(1u64 << (i - 64)); }
    }
    #[inline] fn first_bit(self) -> usize {
        if self.lo != 0 { self.lo.trailing_zeros() as usize }
        else { 64 + self.hi.trailing_zeros() as usize }
    }
    #[inline] fn or(self, o: M128) -> M128 { M128 { lo: self.lo | o.lo, hi: self.hi | o.hi } }
    #[inline] fn and(self, o: M128) -> M128 { M128 { lo: self.lo & o.lo, hi: self.hi & o.hi } }
    #[inline] fn andnot(self, o: M128) -> M128 { M128 { lo: self.lo & !o.lo, hi: self.hi & !o.hi } }
}

#[derive(Clone, Copy, Default)]
struct M256 {
    w: [u64; 4],
}

impl M256 {
    #[inline] fn pop(self) -> usize {
        (self.w[0].count_ones() + self.w[1].count_ones() + self.w[2].count_ones() + self.w[3].count_ones()) as usize
    }
    #[inline] fn set(&mut self, i: usize) { self.w[i >> 6] |= 1u64 << (i & 63); }
    #[inline] fn clear(&mut self, i: usize) { self.w[i >> 6] &= !(1u64 << (i & 63)); }
    #[inline] fn drop(&mut self, o: M256) {
        for k in 0..4 { self.w[k] &= !o.w[k]; }
    }
    #[inline] fn or_with(&mut self, o: M256) {
        for k in 0..4 { self.w[k] |= o.w[k]; }
    }
}

struct Tables {
    l_len: usize,
    m: usize,
    k: usize,
    target: usize,
    binary: Vec<M128>,
    triple: Vec<Vec<M128>>,
    ap_ban: Vec<Vec<M256>>,
}

impl Tables {
    fn new(l_len: usize, k: usize, target: usize) -> Self {
        let m = l_len / 2;
        let mut binary = vec![M128::default(); MAX_M];
        let mut triple = vec![vec![M128::default(); MAX_M]; MAX_M];
        let mut ap_ban = vec![vec![M256::default(); N_FULL]; N_FULL];

        let fold = |x: usize| x.min(l_len - 1 - x);
        for a in 0..l_len {
            let mut b = a + 1;
            while 2 * b - a < l_len {
                let c = 2 * b - a;
                let fa = fold(a);
                let fb = fold(b);
                let fc = fold(c);
                if fa != m && fb != m && fc != m {
                    let mut u = [fa, fb, fc];
                    u.sort_unstable();
                    let mut uniq = [0usize; 3];
                    let mut nu = 0usize;
                    for &val in &u {
                        if nu == 0 || val != uniq[nu - 1] {
                            uniq[nu] = val;
                            nu += 1;
                        }
                    }
                    if nu == 2 {
                        binary[uniq[0]].set(uniq[1]);
                        binary[uniq[1]].set(uniq[0]);
                    } else if nu == 3 {
                        let (i, j, kk) = (uniq[0], uniq[1], uniq[2]);
                        triple[i][j].set(kk); triple[i][kk].set(j);
                        triple[j][i].set(kk); triple[j][kk].set(i);
                        triple[kk][i].set(j); triple[kk][j].set(i);
                    } else {
                        panic!("three points in one orbit");
                    }
                }
                b += 1;
            }
        }

        for x in 0..N_FULL {
            for y in 0..N_FULL {
                if x == y { continue; }
                let xi = x as isize;
                let yi = y as isize;
                let z1 = 2 * xi - yi;
                if z1 >= 0 && (z1 as usize) < N_FULL { ap_ban[x][y].set(z1 as usize); }
                let z2 = 2 * yi - xi;
                if z2 >= 0 && (z2 as usize) < N_FULL { ap_ban[x][y].set(z2 as usize); }
                if (x + y) % 2 == 0 { ap_ban[x][y].set((x + y) / 2); }
            }
        }

        Self { l_len, m, k, target, binary, triple, ap_ban }
    }
}

struct Stats {
    nodes: u64,
    cores: u64,
    placements: u64,
    max_hist: [u64; 64],
    best_len: usize,
    best_witness: Vec<usize>,
}

fn is_free(a: &[usize]) -> bool {
    for i in 0..a.len() {
        for j in (i + 1)..a.len() {
            for k in (j + 1)..a.len() {
                if a[i] + a[k] == 2 * a[j] || a[i] + a[j] == 2 * a[k] || a[j] + a[k] == 2 * a[i] {
                    return false;
                }
            }
        }
    }
    true
}

fn extend_dfs(tab: &Tables, sites: &mut Vec<usize>, pool: M256, best: &mut Vec<usize>) {
    if sites.len() > best.len() {
        *best = sites.clone();
    }
    if best.len() >= tab.target { return; }
    if sites.len() + pool.pop() <= best.len() { return; }

    let mut rem = pool;
    for w in 0..4 {
        let mut bits = rem.w[w];
        while bits != 0 {
            if best.len() >= tab.target || sites.len() + rem.pop() <= best.len() { return; }
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let x = (w << 6) + b;
            rem.clear(x);
            let mut next = rem;
            for &s in sites.iter() {
                next.drop(tab.ap_ban[x][s]);
            }
            sites.push(x);
            extend_dfs(tab, sites, next, best);
            sites.pop();
        }
    }
}

fn process_core(tab: &Tables, chosen: &[usize], st: &mut Stats) {
    st.cores += 1;
    let mut centered = Vec::with_capacity(2 * tab.k);
    for &i in chosen {
        centered.push(i);
        centered.push(tab.l_len - 1 - i);
    }
    centered.sort_unstable();
    let max_shift = centered[0];

    let mut sites = Vec::with_capacity(tab.target);
    for t in 0..=max_shift {
        st.placements += 1;
        sites.clear();
        let mut forb = M256::default();
        for &c in &centered {
            let s = c - t;
            sites.push(s);
            forb.set(s);
        }
        for i in 0..sites.len() {
            for j in 0..i {
                forb.or_with(tab.ap_ban[sites[i]][sites[j]]);
            }
        }
        let mut pool = M256 {
            w: [!forb.w[0], !forb.w[1], !forb.w[2], (!forb.w[3]) & ((1u64 << (N_FULL - 192)) - 1)],
        };
        let mut best = sites.clone();
        if pool.pop() > 0 {
            extend_dfs(tab, &mut sites, pool, &mut best);
        }
        let bl = best.len();
        if bl < 64 { st.max_hist[bl] += 1; }
        if bl > st.best_len {
            assert!(is_free(&best), "invalid 3-AP-free witness");
            st.best_len = bl;
            st.best_witness = best;
        }
    }
}

fn dfs(
    tab: &Tables,
    l: usize,
    mut avail: M128,
    link: &mut [[M128; MAX_M]; MAX_K + 1],
    chosen: &mut [usize; MAX_K],
    st: &mut Stats,
) {
    st.nodes += 1;
    let need = tab.k - l;
    if need == 0 {
        process_core(tab, &chosen[..tab.k], st);
        return;
    }
    if avail.pop() < need { return; }

    let mut rem = avail;
    let mut g = 0usize;
    while !rem.empty() && g < need - 1 {
        let mut cliq = rem;
        while !cliq.empty() {
            let i = cliq.first_bit();
            rem.clear(i);
            cliq = cliq.and(link[l][i]);
        }
        g += 1;
    }
    if rem.empty() { return; }

    let mut branch = [0usize; MAX_M];
    let mut nb = 0usize;
    let mut lo = rem.lo;
    while lo != 0 { let v = lo.trailing_zeros() as usize; lo &= lo - 1; branch[nb] = v; nb += 1; }
    let mut hi = rem.hi;
    while hi != 0 { let v = 64 + hi.trailing_zeros() as usize; hi &= hi - 1; branch[nb] = v; nb += 1; }

    for p in (0..nb).rev() {
        let i = branch[p];
        avail.clear(i);
        chosen[l] = i;
        let next_avail = avail.andnot(link[l][i]);
        if next_avail.pop() < need - 1 { continue; }
        let mut lo2 = next_avail.lo;
        while lo2 != 0 {
            let t = lo2.trailing_zeros() as usize; lo2 &= lo2 - 1;
            link[l + 1][t] = link[l][t].or(tab.triple[i][t]);
        }
        let mut hi2 = next_avail.hi;
        while hi2 != 0 {
            let t = 64 + hi2.trailing_zeros() as usize; hi2 &= hi2 - 1;
            link[l + 1][t] = link[l][t].or(tab.triple[i][t]);
        }
        dfs(tab, l + 1, next_avail, link, chosen, st);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: folded_rust <K> <axis:212|213> [target=44]");
        std::process::exit(2);
    }
    let k: usize = args[1].parse().unwrap();
    let axis: usize = args[2].parse().unwrap();
    let target: usize = if args.len() >= 4 { args[3].parse().unwrap() } else { 44 };
    assert!(axis == 212 || axis == 213);

    let t0 = Instant::now();
    let tab = Tables::new(axis - 1, k, target);
    let mut avail = M128::default();
    for i in 0..tab.m { avail.set(i); }
    let mut link = [[M128::default(); MAX_M]; MAX_K + 1];
    for i in 0..tab.m { link[0][i] = tab.binary[i]; }
    let mut chosen = [0usize; MAX_K];
    let mut st = Stats {
        nodes: 0, cores: 0, placements: 0, max_hist: [0; 64], best_len: 0, best_witness: Vec::new(),
    };
    dfs(&tab, 0, avail, &mut link, &mut chosen, &mut st);
    let el = t0.elapsed().as_secs_f64();
    println!("folded_rust (SAFE RUST): K={} axis={} target={} DONE in {:.3} s", k, axis, target, el);
    println!("nodes={} cores={} placements={}", st.nodes, st.cores, st.placements);
    print!("maxSizeHistogram:");
    for i in 0..64 { if st.max_hist[i] > 0 { print!(" {}:{}", i, st.max_hist[i]); } }
    println!("\nreachesTarget={} best_len={}", st.best_len >= target, st.best_len);
}
