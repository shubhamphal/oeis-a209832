# oeis-a209832

Lean 4 formalization proving Peter Bala's Stieltjes continued fraction conjecture (March 14, 2012) and the Vaclav Kotesovec (October 9, 2023) and Hwang--Jin asymptotic formula for [OEIS A209832](https://oeis.org/A209832), the exponential-generating-function sequence `a(m) = m! [x^m] F(exp(x))` (`1, 2, 12, 200, 6576, 353312, ...`) of `F(q) = ∑_{n ≥ 0} (-1)^n q^{n+1} ∏_{k=1}^n (1 - q^{2k-1})`.

## Main results

All definitions and proofs are in [`OeisA209832.lean`](OeisA209832.lean) (`namespace OeisA209832`, 22 definitions and 23 theorems, depending only on `propext`, `Classical.choice`, and `Quot.sound`), with an accompanying paper in [`paper/oeis_a209832.pdf`](paper/oeis_a209832.pdf):

- **Universal Habiro-ring base doubling** (`habiro_base_doubling_finite`, `habiro_base_doubling_odd_root_of_unity`, `habiro_base_doubling_formal_int`, `a209832_truncation_stable`, `habiro_base_doubling_egf`): finite base-doubling identity over any commutative ring `R` and unit `q ∈ Rˣ` with explicit odd-cyclotomic remainder, equating `F(q)` and `G(q⁻²)` (`G(p) = ∑_{n ≥ 0} p^n ∏_{k=1}^n (1 - p^{2k-1})`) at all odd roots of unity, in `ℤ[[X]]` at `q = 1 + X`, and on exponential generating functions in `ℚ[[x]]`.
- **Modulus-6 Rogers false theta and Glaisher `H'`-numbers** (`rogers_false_theta_identity`, `eulerThirdNumber_recurrence`, `a209832_eq_eulerThird_sum`, `eulerThirdNumber_glaisher`): modulus-6 false-theta identity for `G(p)` (`|p| < 1`) and closed form `a(m) = (2/3)^m ∑_{j=0}^m C(m, j) R_j` with `R_j = (2j)! [w^{2j}] (2 cos w - 1)⁻¹ = 2 H'_j` (`j ≥ 1`, `H'_j > 0`).
- **Dual Hahn polynomials, Bala's `S`-fraction, and Hankel determinants** (`momentFunctional_dualHahnBasis`, `dualHahnPoly_three_term_recurrence`, `dualHahnPoly_orthogonality`, `bala_s_fraction`, `nestedSFrac_eq_convergent`, `reciprocal_bala_s_fraction`, `hankel_det_a209832`, `shifted_hankel_det_a209832`): explicit limiting continuous dual Hahn orthogonal polynomials proving Bala's `S`-fraction with `c_{2n-1} = 2n(3n - 2)`, `c_{2n} = 2n(3n - 1)` for all `N ≥ 1` (and literal nested inversion), the swapped reciprocal `S`-fraction for `exp(2x) F(exp(x))`, and closed Hankel determinants `det[a(i + j)]` and `det[a(i + j + 1)]`.
- **Stieltjes measure, asymptotic, and arithmetic** (`a209832_stieltjes_integral`, `a209832_kotesovec_asymptotic`, `a209832_int_pos_and_two_pow_dvd`, `a209832_shifted_gauss_congruence`, `shiftedDworkSeries_int_coeff`, `a209832_initial_values`): positive Stieltjes integral on `(0, ∞)`, asymptotic `a(m) ~ 2^{3m+2} 3^{m+1/2} m^{2m+1/2} / (e^{2m} π^{2m+1/2})`, integrality and `2^m ∣ a(m)`, all-prime shifted Gauss congruences, shifted Dwork integrality, and certified initial values.

## Build and verify

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Specification checking uses [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), and [`comparator.json`](comparator.json).

## License

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
