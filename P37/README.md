# MORQ71Mathlib — Quantitative Log-Density-1 Scale Regularity & Every-n Container Bridges for Morris–Ortega–Rué Question 7.1

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Contact:** `0_0@0thernes.art` · [github.com/0thernes](https://github.com/0thernes)
- **Toolchain:** Lean 4.35.0 + Mathlib `v4.35.0`

> **Epistemic Notice:** Erdős Problem #142 and the unconditional every-$n$ Morris–Ortega–Rué Question 7.1 ($\log_2 I_k(n) = (1+o(1)) r_k(n)$ for every $n$) remain open. This manuscript has not undergone external peer review.

## Overview

`MORQ71Mathlib` formalizes real-analytic log-density-1 dyadic scale regularity and sharp every-$n$ container counting reductions directly on Mathlib's verbatim `ThreeAPFree`, `addRothNumber`, `rothNumberNat`, and `Behrend.roth_lower_bound`:

| Module | Headline Results |
|---|---|
| `MORQ71Mathlib/Basic.lean` | `indep3Finset`, `I3`, `hereditary_I3_lower`, `rothNumberNat_le_logb_I3`, `two_extremizers_I3_lower`, `two_distinct_extremizers_I3_lower`, `rothNumberNat_subadditive`, `rothNumberNat_mul_le`, `container_cover_logb_I3_upper` |
| `MORQ71Mathlib/LogDensityOne.lean` | `badScale_real_product_bound`, **Theorem 1** (`rothNumberNat_badScale_sqrt_bound`), **Theorem 2** (`rothNumberNat_badScale_density_zero`), **Theorem 3** (`general_rankin_badScale_density_zero`), `rothNumberNat_badWindow_density_zero`, `exists_good_dyadic_window`, `rothNumberNat_tendsto_atTop` |
| `MORQ71Mathlib/EveryNReduction.lean` | **Theorem 4** (`mor_q71_of_same_scale_containers`), **Theorem 5** (`mor_q71_of_coarse_containers_and_regularity`), **Theorem 6** (`mor_q71_coarse_container_limit_on_good_scales`), **Bridge Corollary** (`mor_q71_exists_good_dyadic_subseq_of_coarse_containers`), **Theorem 7** (`uniform_doubling_worst_case_overhead`, `donahue_160_137_overhead`) |
| `MORQ71Mathlib/FiniteCensus.lean` | Pure-kernel (`decide`, zero `native_decide`) exact `(r_3(n), I_3(n), M_3(n))` census for `n = 1..8` (`exact_census_n1_to_8`: `I_3 = 2, 4, 7, 13, 23, 40, 65, 106`) |
| `MORQ71Mathlib/NonVacuity.lean` | Concrete finite container witnesses (`n = 1, 5`), rigid dip at `n = 5` (`23/16 < 3/2`), Rankin/doubling instantiations, and 3 formal adversarial negative controls |
| `VerifyAxioms.lean` | Exhaustive `#print axioms` audit over all 46 declarations strictly within `[propext, Classical.choice, Quot.sound]` (`AXIOMS.txt`) |

## Verification & Replication

```powershell
# 1. Build Lean 4.35.0 + Mathlib library (0 errors, 0 warnings)
lake build MORQ71Mathlib

# 2. Audit all 46 declarations strictly within [propext, Classical.choice, Quot.sound]
lake env lean VerifyAxioms.lean

# 3. Independent kernel replay via leanchecker
lake env leanchecker MORQ71Mathlib.Basic MORQ71Mathlib.LogDensityOne MORQ71Mathlib.EveryNReduction MORQ71Mathlib.FiniteCensus MORQ71Mathlib.NonVacuity MORQ71Mathlib

# 4. Run independent Python + C++20/OpenMP exact census (n = 1..50) and dyadic audit (N = 1..211)
python verify_mor_q71_mathlib.py

# 5. Compile publication-ready AMS-LaTeX white paper (0 warnings)
& "C:\Users\Alexa\.local\bin\tectonic.exe" paper/main.tex
```

## Key Artifacts

- `paper/main.tex` & `paper/main.pdf` — 9-page 0-warning AMS-LaTeX preprint
- `AXIOMS.txt` — Lean 4 `#print axioms` output for all 46 declarations
- `cpp/count_3ap_free.cpp` — OpenMP-parallelized C++20 bit-reversal exact counter (`n = 1..50` in 0.32s)
- `census_k3_n1_to_50.csv` — Exact `(r_3(n), I_3(n), M_3(n), log_2(I_3)/r_3, I_3/2^{r_3})` for `n = 1..50`
- `oracle_receipt.json` — Machine-readable verification receipt (`"status": "ALL_PASSED"`)
- `CHECKSUMS.sha256` — SHA-256 manifest of all primary artifacts
