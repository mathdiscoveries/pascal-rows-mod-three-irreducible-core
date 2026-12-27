# Rows of Pascal's triangle mod 3 factor over Q by their ternary digits

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/pascal-rows-mod-three-irreducible-core
- **License:** Apache-2.0

## Statement

Replace each entry of row `n` of Pascal's triangle by its remainder mod 3 and use these as coefficients:

`B_n(x) = sum_{k=0}^{n} (C(n,k) mod 3) x^k`  in  `Q[x]`.

Write `n` in base 3, let `O` be the set of places of its digits 1 and `D` the set of places of its digits 2, and put `y_i = x^(3^i)`. Then

`B_n = (prod_{i in O} (1 + x^(3^i))) * G_D`,  where  `G_D = (3 prod_{i in D} (1 + y_i + y_i^2) - prod_{i in D} (1 - y_i + y_i^2)) / 2`.

`G_D` is `1` when `D` is empty, `(1 + x^(3^i))^2` when `D = {i}`, and an irreducible monic polynomial over `Q` of degree `2 * sum_{i in D} 3^i` when `D` has two or more elements. Since `1 + x^(3^i)` is the product of the cyclotomic polynomials `Phi_2, Phi_6, ..., Phi_(2*3^i)`, this is the complete factorization of `B_n` over `Q`. In particular `B_n` is irreducible exactly when `n = 1`, or `n` has no ternary digit 1 and at least two ternary digits 2 (`n = 8, 20, 24, 26, 56, 60, 62, 72, ...`). When `D` has two or more elements, `G_D` has exactly two real roots, both simple and negative, with product 1.

Comparison targets (5 main theorems and 8 supporting statements, 13 of 13 proved, `Challenge.lean` / `Solution.lean` / `comparator.json`):

| Theorem | Content |
| --- | --- |
| `B_eq_prod_mul_G` | `B n = (prod_{i in O} (1 + X^(3^i))) * G D` for every `n` |
| `G_empty` | `G {} = 1` |
| `G_singleton` | `G {i} = (1 + X^(3^i))^2` |
| `G_monic` | `G D` is monic |
| `G_natDegree` | `G D` has degree `2 * sum_{i in D} 3^i` |
| `G_irreducible` | `G D` is irreducible over `Q` when `D` has at least two elements |
| `one_add_X_pow_eq_prod_cyclotomic` | `1 + X^(3^i) = prod_{j <= i} Phi_(2*3^j)` |
| `cyclotomic_irreducible` | each `Phi_(2*3^j)` is irreducible over `Q` |
| `cyclotomic_factor_injective` | the factors `Phi_(2*3^j)` are pairwise distinct |
| `B_eq_prod_cyclotomic_mul_G` | the complete factorization of `B n` into cyclotomic factors and the core |
| `B_natDegree` | `B n` has degree exactly `n` |
| `B_irreducible_iff` | `B n` is irreducible iff `n = 1`, or `O` is empty and `D` has at least two elements |
| `G_real_roots` | for `|D| >= 2`, the real roots of `G D` are exactly `{r, s}` with `r < s < 0` and `r * s = 1` |

## Method

`PascalRowsModThreeIrreducibleCore/Factor.lean` uses Lucas's theorem to get a base-3 recursion for `B_n` and its doubled companion row, and induction on `n` gives the factorization, the degree and monicity of `G_D`, `deg B_n = n`, and the cyclotomic splitting of `1 + x^(3^i)`. `PascalRowsModThreeIrreducibleCore/Irreducible.lean` takes the integral monic lift of `G_D`: it is `(1 + x)^N` mod 3, and its value at `-1` is `(3 - 3^|D|) / 2`, not divisible by 9 once `|D| >= 2`, so after the shift `x -> x - 1` it is Eisenstein at 3, and Gauss's lemma gives irreducibility over `Q`. `PascalRowsModThreeIrreducibleCore/RealRoots.lean` shows `G_D > 0` on `x >= 0`, finds exactly one root in `(-1, 0)` by monotonicity and the intermediate value theorem, maps roots below `-1` to roots in `(-1, 0)` by the palindromic identity, and gets simplicity from irreducibility.

## Build and Check

`lake build` builds the default targets (`PascalRowsModThreeIrreducibleCore`, `Challenge`, and `Solution`). To run the test and axiom audit files as well:

```bash
lake build
lake build PascalRowsModThreeIrreducibleCore.Sanity PascalRowsModThreeIrreducibleCore.Verify
lake env lean PascalRowsModThreeIrreducibleCore/Verify.lean
```

Independent Palomar Comparator verification against `comparator.json` (`Challenge` vs `Solution`) runs in the Palomar submission pipeline once submitted; locally, if the upstream `comparator` binary is installed on `PATH`, run `lake env comparator comparator.json` after the commands above.

## Not Formalized

- The listed values `n = 8, 20, 24, 26, 56, 60, 62, 72, ...` illustrate the irreducibility criterion; they are not stated in Lean as separate theorems.
- The literature attributions below are citations, not stated in Lean.

## Prior Work and Antecedents

- **P. Mathonet, M. Rigo, M. Stipulanti and N. Zénaïdi**, *On digital sequences associated with Pascal's triangle* (`arXiv:2201.06636`, v1, Section 3, Proposition 7 and Remark 9, pp. 6-7; Aequationes Math. 97 (2023) 391-423, `doi:10.1007/s00010-022-00932-z`, Zbl 1511.05005). The rows whose base-3 expansion has at most one digit 2 (`G_empty`, `G_singleton`, and `B_eq_prod_mul_G` for `|D| <= 1`) are due to them.
- **V. Shevelev**, *On Stephan's conjectures concerning Pascal triangle modulo 2 and their polynomial generalization* (`arXiv:1011.6083v4`, 2012; v1, 2010). Section 6, Theorem 2 gives the mod-2 polynomial analogue; it has no irreducible core and makes no irreducibility claim.
- **J. McKee and C. Smyth**, *Salem numbers and Pisot numbers via interlacing* (`arXiv:1008.0731v2`, 2010). Section 6.1 Lemma 6.1 and Section 6.2 Theorem 6.3 on Salem's polynomials `P_k(z) = (z^k A(z) - A*(z))/(z - 1)` provide background context for the consecutive-block unit-circle root remark (not part of the 13 Lean theorems).
- The cyclotomic splitting of `1 + x^(3^i)` is classical.

What this package adds beyond Mathonet et al. and Shevelev is the case of two or more digits 2: the single core factor `G_D` for every `n`, its irreducibility and degree, the irreducibility criterion for `B_n`, and the two negative real roots of `G_D`. These were not found in the searches logged. The companion archive record is at https://mathdiscoveries.org/results/pascal-rows-mod-three-irreducible-core.
- Hieu D. Nguyen, "A Digital Binomial Theorem" ([arXiv:1412.3181](https://arxiv.org/abs/1412.3181)).
- J.-P Allouche, F von Haeseler, H.-O Peitgen, G Skordev, "Linear cellular automata, finite automata and Pascal's triangle" ([doi:10.1016/0166-218x(94)00132-w](https://doi.org/10.1016/0166-218x(94)00132-w)).
- Roland Bacher, Robin Chapman, "Symmetric Pascal matrices modulo p" ([doi:10.1016/j.ejc.2003.06.001](https://doi.org/10.1016/j.ejc.2003.06.001)).
- KARL DILCHER, KENNETH B. STOLARSKY, "A POLYNOMIAL ANALOGUE TO THE STERN SEQUENCE" ([doi:10.1142/s179304210700081x](https://doi.org/10.1142/s179304210700081x)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
