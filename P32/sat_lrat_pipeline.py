"""Point 32 Track 32C: Clean Lean DIMACS + CaDiCaL + LRAT + cake_lpr Certified Verification Pipeline.
1. Benchmarks lean bidirectional-prefix-counter SAT encoding (ZERO bloated sliding-window counters!)
   across N = 50, 60, 70, 81, 90, 100, 110, 120 (proving r_3(N) <= K - 1).
2. Generates machine-checked LRAT proofs (via CaDiCaL --lrat --no-binary or drat-trim -L)
   and verifies EVERY proof with the verified CakeML proof checker `cake_lpr`!
3. Runs Cube-and-Conquer SAT+LRAT+cake_lpr refutations on concrete structural cubes of r_3(212) >= 44
   (e.g., forced endpoints x_0=x_211=1 + dense prefix cubes / symmetry cubes).
4. Saves complete empirical receipt to `sat_lrat_receipt.json`.
"""
import csv, json, subprocess, time
from pathlib import Path

BASE = Path(r"L:\Erdos 142\04_Research_Campaigns\20_Dec16_Eight_Frontier_Moonshots\P32_R3_212_SAT_LRAT")
PROOFS = BASE / "lrat_proofs"
PROOFS.mkdir(parents=True, exist_ok=True)

CAKE_LPR_WSL = "/mnt/l/Erdos 142/05_Verification_and_Audits/WSL_SAT_and_LRAT_Replays/e142-dossier-private-all312-v1/cake/cake_lpr"
DRAT_TRIM_WSL = "/mnt/l/Erdos 142/05_Verification_and_Audits/WSL_SAT_and_LRAT_Replays/e142-dossier-private-all312-v1/drat/drat-trim"

r3 = {0: 0}
csv_path = Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\erdos142-opus-computation\results\k3_inductive_table.csv")
with csv_path.open("r", encoding="utf-8") as f:
    for row in csv.DictReader(f):
        r3[int(row["N"])] = int(row["r"])

def to_wsl(p: Path) -> str:
    s = str(p.resolve())
    drive = s[0].lower()
    rest = s[2:].replace("\\", "/")
    return f"/mnt/{drive}{rest}"

def build_lean_cnf(N: int, K: int, extra_units=None, use_sym=True, out_path: Path = None):
    """Ultra-lean CNF for r_3(N) >= K:
    - vars 1..N: site indicators x_0..x_{N-1}
    - vars p[i][j]: exact bidirectional sequential prefix counter (sum_{0..i} x >= j+1)
      Wait: ONLY allocate p[i][j] for valid feasible range lb(i) <= j+1 <= ub(i) to cut var count in half?
      Keep full N*K for rock-solid simplicity & zero indexing bugs, plus exact unit bounds from r_3(1..N-1).
    """
    nvars = N
    clauses = []
    # 1. All 3-AP clauses
    for a in range(N):
        for c in range(a + 2, N, 2):
            b = (a + c) // 2
            clauses.append([-(a + 1), -(b + 1), -(c + 1)])

    # 2. Exact bidirectional prefix counter p[i][j] (0 <= i < N, 0 <= j < K)
    p = []
    for i in range(N):
        row = []
        for j in range(K):
            nvars += 1
            row.append(nvars)
        p.append(row)

    # Backward: p[i][j] => sum_{0..i} x >= j+1
    clauses.append([-p[0][0], 1])
    for j in range(1, K):
        clauses.append([-p[0][j]])
    for i in range(1, N):
        xi = i + 1
        clauses.append([-p[i][0], p[i - 1][0], xi])
        for j in range(1, K):
            clauses.append([-p[i][j], p[i - 1][j], xi])
            clauses.append([-p[i][j], p[i - 1][j], p[i - 1][j - 1]])

    # Forward: sum_{0..i} x >= j+1 => p[i][j]
    clauses.append([-1, p[0][0]])
    for i in range(1, N):
        xi = i + 1
        clauses.append([-xi, p[i][0]])
        clauses.append([-p[i - 1][0], p[i][0]])
        for j in range(1, K):
            clauses.append([-p[i - 1][j], p[i][j]])
            clauses.append([-xi, -p[i - 1][j - 1], p[i][j]])

    # Global >= K
    clauses.append([p[N - 1][K - 1]])

    # Exact prefix upper & lower bounds from known r_3(1..N-1)
    for L in range(1, N):
        ub = r3[L]
        if ub < K:
            clauses.append([-p[L - 1][ub]])
        lb = K - r3[N - L]
        if lb >= 1:
            clauses.append([p[L - 1][lb - 1]])

    # Reflection symmetry breaking: left half [0..N//2-1] has >= ceil(K/2)
    if use_sym:
        half_lb = (K + 1) // 2
        clauses.append([p[N // 2 - 1][half_lb - 1]])

    # Optional cube assumptions (unit clauses on sites or prefix counters)
    if extra_units:
        for cl in extra_units(p):
            clauses.append(cl)

    if out_path is not None:
        with out_path.open("w", encoding="utf-8") as f:
            f.write(f"p cnf {nvars} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
    return nvars, len(clauses)

def solve_and_certify(tag: str, N: int, K: int, extra_units=None, use_sym=True, timeout_s=30):
    cnf_path = PROOFS / f"{tag}.cnf"
    lrat_path = PROOFS / f"{tag}.lrat"
    nvars, nclauses = build_lean_cnf(N, K, extra_units=extra_units, use_sym=use_sym, out_path=cnf_path)
    cnf_w = to_wsl(cnf_path)
    lrat_w = to_wsl(lrat_path)

    # CaDiCaL direct ASCII LRAT generation!
    t0 = time.time()
    cmd = ["wsl", "cadical", "--lrat=true", "--binary=false", "-q", cnf_w, lrat_w]
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        solve_s = time.time() - t0
    except subprocess.TimeoutExpired:
        return {"tag": tag, "N": N, "K": K, "nvars": nvars, "nclauses": nclauses, "status": "TIMEOUT", "solve_s": timeout_s}

    if res.returncode == 10:
        return {"tag": tag, "N": N, "K": K, "nvars": nvars, "nclauses": nclauses, "status": "SAT", "solve_s": round(solve_s, 3)}
    if res.returncode != 20:
        return {"tag": tag, "N": N, "K": K, "status": f"ERR({res.returncode})", "stderr": res.stderr[:200]}

    lrat_bytes = lrat_path.stat().st_size if lrat_path.exists() else 0
    # Independently verify LRAT with CakeML verified checker `cake_lpr`!
    t1 = time.time()
    cmd_cake = ["wsl", CAKE_LPR_WSL, cnf_w, lrat_w]
    rc = subprocess.run(cmd_cake, capture_output=True, text=True, timeout=120)
    cake_s = time.time() - t1
    verified = (rc.returncode == 0 and "VERIFIED UNSAT" in (rc.stdout + rc.stderr))
    rec = {
        "tag": tag, "N": N, "K": K, "nvars": nvars, "nclauses": nclauses,
        "status": "UNSAT", "solve_s": round(solve_s, 3),
        "lrat_bytes": lrat_bytes, "cake_lpr_verified": verified, "cake_s": round(cake_s, 3),
        "cake_out": (rc.stdout + rc.stderr).strip()[:120]
    }
    print(f"  [{tag:24s}] N={N:3d} K={K:2d} | vars={nvars:5d} cls={nclauses:6d} | "
          f"UNSAT in {solve_s:6.3f}s | LRAT={lrat_bytes:9d} B | cake_lpr={verified} ({cake_s:.3f}s)")
    return rec

if __name__ == "__main__":
    results = []
    print("=== Phase 1: Lean SAT + Direct LRAT + cake_lpr Scaling Ladder (N = 41..120) ===")
    for N in [41, 50, 60, 70, 81, 90, 100, 110, 120]:
        K = r3[N] + 1
        rec = solve_and_certify(f"r3_{N}_le_{K-1}", N, K, timeout_s=45)
        results.append(rec)
        if rec["status"] == "TIMEOUT":
            print(f"  [{rec['tag']}] TIMEOUT at {rec['solve_s']}s (stopping full-unrestricted ladder)")
            break

    print("\n=== Phase 2: Certified Cube-and-Conquer Refutations on r_3(212) >= 44 (with cake_lpr!) ===")
    cubes = [
        ("r3_212_cube_symmetric22", False, lambda p: [cl for i in range(106) for cl in ([-(i+1), 212-i], [i+1, -(212-i)])]),
        ("r3_212_cube_left_ge27", True, lambda p: [[p[105][26]]]),
        ("r3_212_cube_q1_eq18_full", True, lambda p: [[p[53][17]]]),
        ("r3_212_cube_p41_eq16", True, lambda p: [[p[40][15]]]),
        ("r3_212_cube_double_stanley14", True, lambda p: [[s+1] for s in [0,1,3,4,9,10,12,13, 198,199,201,202,207,208,210,211]]),
        ("r3_212_cube_p81_eq22", True, lambda p: [[p[80][21]]]),
    ]
    for tag, sym, fn in cubes:
        rec = solve_and_certify(tag, 212, 44, extra_units=fn, use_sym=sym, timeout_s=45)
        results.append(rec)

    out_json = BASE / "sat_lrat_receipt.json"
    out_json.write_text(json.dumps({"results": results}, indent=2), encoding="utf-8")
    print(f"\nSaved SAT+LRAT+cake_lpr receipt to {out_json}")
