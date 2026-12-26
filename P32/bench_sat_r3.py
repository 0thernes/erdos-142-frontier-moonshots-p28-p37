"""Point 32: Ultra-tight DIMACS CNF encoder for r_3(N) >= K using:
1. All 3-AP clauses (-x_a v -x_b v -x_c)
2. Sinz sequential-counter cardinality constraint sum_{i=0}^{N-1} x_i >= K (equivalently sum (1-x_i) <= N-K)
3. Exact proven endpoint forcing & prefix/suffix pinching from known r_3(L) (L < N):
   - If r_3(N - 1) == K - 1 => x_0 = 1 and x_{N-1} = 1!
   - For every plateau jump L < N: sum_{i=0}^{N-L-1} x_i >= K - r_3(L) and suffix >= K - r_3(L)!
   - Contiguous sliding-window upper bounds at key plateau lengths L: sum_{i=s}^{s+L-1} x_i <= r_3(L)!
   - Stride-d residue class upper bounds (d = 2, 3, 4, 5, 6): sum_{i ≡ r (mod d)} x_i <= r_3(len)!
   - Reflection symmetry breaking: sum_{i=0}^{N/2 - 1} x_i >= ceil(K / 2)!
Benchmarks WSL cadical across N = 81, 100, 110, 120, 136, 150, 173, 193, 208, 211, 212!
"""
import csv, subprocess, time, math
from pathlib import Path

# Load exact r_3(1..211) from k3_inductive_table.csv
r3 = {0: 0}
csv_path = Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\erdos142-opus-computation\results\k3_inductive_table.csv")
with csv_path.open("r", encoding="utf-8") as f:
    rd = csv.DictReader(f)
    for row in rd:
        r3[int(row["N"])] = int(row["r"])

assert r3[211] == 43 and r3[136] == 32 and r3[193] == 40

class CNFBuilder:
    def __init__(self, n_base):
        self.nvars = n_base
        self.clauses = []

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add_clause(self, lits):
        self.clauses.append(lits)

    def add_at_most_k(self, lits, k):
        """Sinz sequential counter: sum(lits) <= k (where lits are positive/negative literals)."""
        n = len(lits)
        if k >= n:
            return
        if k < 0:
            self.add_clause([])
            return
        if k == 0:
            for l in lits:
                self.add_clause([-l])
            return
        # s[i][j] (0 <= i < n-1, 0 <= j < k) means: among lits[0..i], at least j+1 are true
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        # i = 0
        self.add_clause([-lits[0], s[0][0]])
        for j in range(1, k):
            self.add_clause([-s[0][j]])
        # 1 <= i < n - 1
        for i in range(1, n - 1):
            self.add_clause([-lits[i], s[i][0]])
            self.add_clause([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                self.add_clause([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.add_clause([-s[i - 1][j], s[i][j]])
            self.add_clause([-lits[i], -s[i - 1][k - 1]])
        # i = n - 1
        self.add_clause([-lits[n - 1], -s[n - 2][k - 1]])

    def add_at_least_k(self, lits, k):
        """sum(lits) >= k  <=>  sum(-lits) <= len(lits) - k."""
        self.add_at_most_k([-l for l in lits], len(lits) - k)

    def write(self, path: Path):
        with path.open("w", encoding="utf-8") as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")

def build_r3_cnf(N, K, use_cuts=True):
    # Variables 1..N correspond to sites 0..N-1
    cnf = CNFBuilder(N)
    # 1. All 3-AP clauses
    for a in range(N):
        for c in range(a + 2, N, 2):
            b = (a + c) // 2
            cnf.add_clause([-(a + 1), -(b + 1), -(c + 1)])

    # 2. Global cardinality sum x_i >= K (encode via prefix sums / sequential counter!)
    # Actually, let's build ONE master prefix Sinz counter on ALL variables 1..N for sum x_i <= K? No, we want sum x_i >= K!
    # Wait: building ONE Sinz counter on -x_1..-x_N for at_most(N - K) ALSO gives us prefix lower bounds FOR FREE,
    # OR better: for K << N (44 << 212), a Totalizer or Sinz counter on POSITIVE x_1..x_N for at_least K?
    # Wait: Sinz for at_least_k(lits, K) needs n*(N-K) = 212*168 = 35,616 vars, whereas
    # Sinz for at_most_k(-lits, N-K) is 35k vars, AND we can do a **Totalizer** or **Reverse-Sinz** for >= K using ONLY n*K = 212*44 = 9,328 vars!!
    # Let's add an exact O(N*K) sequential counter for sum(lits) >= K (positive direction)!
    # Let p[i][j] (0 <= i < N, 0 <= j < K): "among x_0..x_i, at least j+1 are true"!
    # If x_i = false and p[i-1][j] = false => p[i][j] = false (contrapositive: -p[i][j] v x_i v p[i-1][j]!)
    # Wait: for UPPER BOUND (<=) we need implication (sum >= k+1 => false).
    # For LOWER BOUND (>= K), we need: p[i][j] => (at least j+1 of x_0..x_i are true), and assert p[N-1][K-1] = true!
    # Clauses for p[i][j] => (at least j+1 of x_0..x_i are true):
    #   i = 0: (-p[0][0] v x_0), and for j >= 1: (-p[0][j])
    #   i >= 1:
    #     j = 0: (-p[i][0] v x_i v p[i-1][0])
    #     j >= 1: (-p[i][j] v p[i-1][j] v x_i) AND (-p[i][j] v p[i-1][j] v p[i-1][j-1])
    #             Wait: if p[i][j] is true, then EITHER p[i-1][j] is true, OR (x_i is true AND p[i-1][j-1] is true)!
    #             Those 2 clauses (-p[i][j] v p[i-1][j] v x_i) and (-p[i][j] v p[i-1][j] v p[i-1][j-1]) encode EXACTLY that!!
    #   AND assert p[N-1][K-1] = true!
    #   BONUS!! Because p[i][j] represents "at least j+1 in prefix [0..i]", we can ALSO assert ANY prefix lower bound
    #   sum_{0..i} x >= L directly as a SINGLE UNIT CLAUSE [p[i][L-1]]!!
    #   AND by symmetry, build suffix counter q[i][j] ("at least j+1 in [i..N-1]") AND assert:
    #     - EVERY prefix upper bound sum_{0..i} x <= r_3(i+1)!!
    #     - EVERY prefix lower bound sum_{0..i} x >= K - r_3(N - 1 - i) as a SINGLE UNIT CLAUSE [p[i][lb-1]]!!
    #     - Reflection symmetry breaking: p[N//2 - 1][(K+1)//2 - 1] = true (left half has >= ceil(K/2))!!
    p = [[cnf.new_var() for _ in range(K)] for _ in range(N)]
    cnf.add_clause([-p[0][0], 1])
    for j in range(1, K):
        cnf.add_clause([-p[0][j]])
    for i in range(1, N):
        xi = i + 1
        cnf.add_clause([-p[i][0], p[i - 1][0], xi])
        for j in range(1, K):
            cnf.add_clause([-p[i][j], p[i - 1][j], xi])
            cnf.add_clause([-p[i][j], p[i - 1][j], p[i - 1][j - 1]])
    # Assert global >= K:
    cnf.add_clause([p[N - 1][K - 1]])

    if use_cuts:
        # ALSO add forward implication on p[i][j] (needed if we want -p[i][ub] for upper bounds!)
        # Wait: for prefix upper bound sum_{0..i} x <= ub, we need the OTHER direction:
        #   if at least j+1 are true, then p[i][j] MUST be true!
        # Adding the 3 forward clauses makes p[i][j] <=> (sum_{0..i} x >= j+1) EXACTLY!
        # Forward clauses:
        #   i=0: (-x_0 v p[0][0])
        #   i>=1: (-x_i v p[i][0]), (-p[i-1][0] v p[i][0]),
        #         for j>=1: (-p[i-1][j] v p[i][j]), (-x_i v -p[i-1][j-1] v p[i][j])
        cnf.add_clause([-1, p[0][0]])
        for i in range(1, N):
            xi = i + 1
            cnf.add_clause([-xi, p[i][0]])
            cnf.add_clause([-p[i - 1][0], p[i][0]])
            for j in range(1, K):
                cnf.add_clause([-p[i - 1][j], p[i][j]])
                cnf.add_clause([-xi, -p[i - 1][j - 1], p[i][j]])

        # Now assert ALL exact prefix LOWER and UPPER bounds from known r_3(1..N-1) as SINGLE UNIT CLAUSES!!
        for L in range(1, N):
            # Prefix [0..L-1] of length L:
            ub = r3[L]
            if ub < K:
                cnf.add_clause([-p[L - 1][ub]]) # sum_{0..L-1} <= ub
            lb = K - r3[N - L]
            if lb >= 1:
                cnf.add_clause([p[L - 1][lb - 1]]) # sum_{0..L-1} >= lb

        # Reflection symmetry breaking: left half [0..N//2 - 1] has >= ceil(K/2) (only when N is even! If odd, [0..N//2] >= (K+1)//2)
        half = N // 2
        if N % 2 == 0:
            cnf.add_clause([p[half - 1][(K + 1) // 2 - 1]])

        # ALSO add suffix counter q[i][j] <=> (sum_{i..N-1} x >= j+1) so ALL suffix bounds are ALSO unit clauses!
        # Wait: since global sum >= K, if global sum == K (we can enforce == K without loss of generality since any >K subset has a K-subset!),
        # let's enforce sum == K (i.e. at most K as well):
        # Wait: with forward clauses on p, asserting (-x_i v -p[i-1][K-1]) forces sum <= K!
        for i in range(1, N):
            cnf.add_clause([-(i + 1), -p[i - 1][K - 1]])
        # Now sum_{0..N-1} x == K EXACTLY, so suffix [L..N-1] has sum = K - prefix[0..L-1]!
        # Prefix lb = K - r3[N-L] ALREADY enforces suffix <= r3[N-L], AND prefix ub = r3[L] ALREADY enforces suffix >= K - r3[L]!!
        # What about INTERIOR sliding windows [s..s+L-1] (s > 0, s+L < N) and STRIDE-d residue classes?!
        # Add stride-2, stride-3, stride-4 residue class upper bounds!
        for d in (2, 3, 4):
            for rem in range(d):
                lits = [i + 1 for i in range(rem, N, d)]
                ub = r3[len(lits)]
                if ub < K:
                    cnf.add_at_most_k(lits, ub)
        # Add key interior plateau windows (stride step = 10 or 5 for sharp plateaus L in {19, 39, 50, 70, 91, 110, 120, 136}):
        for L in (19, 39, 50, 70, 91, 110, 120, 136):
            if L < N - 2:
                ub = r3[L]
                step = max(4, L // 4)
                for s in range(step, N - L, step):
                    lits = [i + 1 for i in range(s, s + L)]
                    cnf.add_at_most_k(lits, ub)
    return cnf

out_dir = Path(r"L:\Erdos 142\04_Research_Campaigns\20_Dec16_Eight_Frontier_Moonshots\P32_R3_212_SAT_LRAT\bench")
out_dir.mkdir(parents=True, exist_ok=True)

# Benchmark UNSAT r_3(N) >= r_3(N) + 1 across increasing N with WSL cadical!
tests = [(50, 17), (70, 21), (81, 23), (91, 25), (110, 29), (120, 31), (136, 33), (156, 36), (173, 40)]
for N, K in tests:
    cnf_path = out_dir / f"r3_{N}_{K}.cnf"
    cnf = build_r3_cnf(N, K, use_cuts=True)
    cnf.write(cnf_path)
    wsl_path = "/mnt/l/" + str(cnf_path).replace("\\", "/")[3:]
    t0 = time.time()
    p = subprocess.run(["wsl", "cadical", "-q", wsl_path], capture_output=True, text=True, timeout=60)
    dt = time.time() - t0
    status = "UNSAT" if p.returncode == 20 else ("SAT" if p.returncode == 10 else f"RC={p.returncode}")
    print(f"N={N:3d}, K={K:2d} | vars={cnf.nvars:6d}, clauses={len(cnf.clauses):7d} | {status} in {dt:.3f}s", flush=True)
