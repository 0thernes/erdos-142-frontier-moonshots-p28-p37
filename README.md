# Six Erdős Problem #142 Frontier Moonshots (Points 28, 31, 32, 34, 35, 37)

- **Author:** Alexander Stephen Donahue (`Alexander S. Donahue`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA (`0_0@0thernes.art` · [0thernes.art](https://0thernes.art))
- **Companion Standalone Repos:**
  - Point 26 (`SA_3 >= 952/2475` all-$N$): [`0thernes/erdos-142-sa3-952-alln-lean4`](https://github.com/0thernes/erdos-142-sa3-952-alln-lean4)
  - Point 27 (`Erratum E35` all-$n \ge 4$): [`0thernes/erdos-142-e35-universal-bridge-lean4`](https://github.com/0thernes/erdos-142-e35-universal-bridge-lean4)
- **Licenses:** Apache-2.0 (code), CC-BY-4.0 (preprints & docs)

> **Honest Epistemic Boundary:** **Erdős Problem #142 remains OPEN worldwide.** Unrestricted $r_3(212) \in \{43, 44\}$, eliminating $\eta > 0$ at $s = 1/4$, proving $r_3(2N) \ge \frac{5}{4}r_3(N)$ for the true integer sequence, and resolving Morris--Ortega--Rué Q7.1 unconditionally remain open. None of these preprints has undergone external peer review; AI-assisted proof engineering and typesetting were used under human direction.

## Included Tracks (6/6 Verified · 45 Lean Files · 174 Audited Theorems · 0 Violations)

| Folder | Point | Framework | Audited Theorems | Summary |
|---|---|---|---:|---|
| `P28/` | Point 28 | Lean 4.35.0 + Mathlib | 10 | Direct instantiation of `LasserreMask.Expansion` |
| `P31/` | Point 31 | Lean 4.35.0 + Mathlib | 53 | Exact quarter-power wall ($s=1/4$) & ATG scaling barrier |
| `P32/` | Point 32 | Zero-Mathlib Lean 4.35.0 + `cake_lpr` | 10 | $r_3(212)$ structural reductions, 23.47B exhaustion & 10 verified LRAT proofs |
| `P34/` | Point 34 | Zero-Mathlib Lean 4.35.0 | 13 | Zero-gap minimax closure at $160/137$ for functional doubling bounds |
| `P35/` | Point 35 | Lean 4.35.0 + Mathlib | 42 | Full Mathlib Ellenberg--Gijswijt ($2.756^n$) + ATG Lemma 4.3 bridge |
| `P37/` | Point 37 | Lean 4.35.0 + Mathlib | 46 | Morris--Ortega--Rué Q7.1 log-density-1 scale regularity & container bridges |

See [`CAMPAIGN_MASTER_SUMMARY.md`](CAMPAIGN_MASTER_SUMMARY.md) for the full 8-track synthesis.

## Axiom Audit Excerpts (Strictly `[propext, Classical.choice, Quot.sound]`)

### `P28` (10 audited theorems — full list in `P28/AXIOMS.txt` or `P28/lean/AXIOMS.txt`)
```text
'LasserreMaskInstantiation.expectAll_prod_fProfile_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LasserreMaskInstantiation.panelTerm_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LasserreMaskInstantiation.parsevalEnergy_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LasserreMaskInstantiation.panel_genuine_energies' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `P31` (53 audited theorems — full list in `P31/AXIOMS.txt` or `P31/lean/AXIOMS.txt`)
```text
'QuarterWall.allSubquarter_of_superSubquarter' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuarterWall.superSubquarter_of_constantQuarter' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuarterWall.superSubquarter_of_logLogPower' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuarterWall.allSubquarter_of_logLogPower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `P32` (10 audited theorems — full list in `P32/AXIOMS.txt` or `P32/lean/AXIOMS.txt`)
```text
'Point32Reduction.normalize_pair_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Point32Reduction.ap_invariant_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Point32Reduction.orbit_partition_212' depends on axioms: [propext, Quot.sound]
'Point32Reduction.unpaired_ge_12_of_pairs_le_16' depends on axioms: [propext, Quot.sound]
```

### `P34` (13 audited theorems — full list in `P34/AXIOMS.txt` or `P34/lean/AXIOMS.txt`)
```text
'ZeroGapDoubling160.F160_137_ratio' depends on axioms: [propext, Quot.sound]
'ZeroGapDoubling160.F160_137_mono' depends on axioms: [propext, Quot.sound]
'ZeroGapDoubling160.F160_137_sub' depends on axioms: [propext, Quot.sound]
'ZeroGapDoubling160.F160_137_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `P35` (42 audited theorems — full list in `P35/AXIOMS.txt` or `P35/lean/AXIOMS.txt`)
```text
'EllenbergGijswijt.hasSliceRankLe_iff_exists_hasSliceDecomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'EllenbergGijswijt.sliceRank_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'EllenbergGijswijt.sliceRank_perturb_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'EllenbergGijswijt.sliceRank_restrict_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `P37` (46 audited theorems — full list in `P37/AXIOMS.txt` or `P37/lean/AXIOMS.txt`)
```text
'MORQ71.hereditary_I3_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MORQ71.rothNumberNat_le_logb_I3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MORQ71.one_le_logb_I3_div_rothNumberNat' depends on axioms: [propext, Classical.choice, Quot.sound]
'MORQ71.two_extremizers_I3_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Verification

```bash
# Build the two standalone zero-Mathlib tracks directly:
(cd P32/lean && lake build)
(cd P34 && lake build)
# Run checksum & hygiene audit:
sha256sum -c CHECKSUMS.sha256
```
