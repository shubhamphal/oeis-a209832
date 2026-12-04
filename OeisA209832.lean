module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.ZetaValues

/-!
# Peter Bala's Stieltjes Continued Fraction Conjecture for OEIS A209832
Let `F(q) = ∑_{n ≥ 0} (-1)^n q^{n+1} ∏_{k=1}^n (1 - q^{2k-1})`, and define the sequence
`a(m)` (OEIS A209832: `1, 2, 12, 200, 6576, 353312, ...`) by expanding
`F(exp(x)) = ∑_{m ≥ 0} a(m) x^m / m!` as a formal power series. On March 14, 2012, Peter Bala
conjectured in OEIS A209832 that the ordinary generating function `∑_{m ≥ 0} a(m) x^m` has the
Stieltjes continued fraction (`S`-fraction) expansion
`1 / (1 - c_1 x / (1 - c_2 x / (1 - c_3 x / (1 - ...))))` with consecutive coefficient pairs
`[c_{2n-1}, c_{2n}] = [2 n (3 n - 2), 2 n (3 n - 1)]` for `n ≥ 1`
(`[2, 4, 16, 20, 42, 48, 80, 88, ...]`).
We prove Bala's conjecture unconditionally for every convergent order `N ≥ 1` (both even and odd),
together with a complete algebraic, analytic, and arithmetic structure theory for `a(m)`:
1. **Universal Habiro-ring base-doubling identity**: Over any commutative ring `R` and any unit
   `q : Rˣ`, we establish the exact finite telescoping identity
   `∑_{n=0}^N q^{n+1} ∏_{k=1}^n (q^{2k-1} - 1) - ∑_{n=0}^N q^{-2n} ∏_{k=1}^n (1 - q^{2-4k})`
   `= (∏_{k=1}^{N+1} (q^{2k-1} - 1)) ∑_{j=0}^N q^{-N - j(2N+1)} ∏_{r=1}^j (1 + q^{2r-1})`,
   yielding exact agreement at every odd root of unity `q^{2M+1} = 1`, in `ℤ⟦X⟧` at `q = 1 + X`,
   and in `ℚ⟦X⟧` at `q = exp(X)`: `F(exp(x)) = ∑_{n ≥ 0} exp(-2 n x) ∏_{k=1}^n (1 - exp(-(4k-2)x))`.
2. **Rogers false-theta identity and Glaisher `H'`-number closed form**: Combining Rogers's
   false-theta identity `∑_{n ≥ 0} p^n ∏_{k=1}^n (1 - p^{2k-1}) = ∑_{r ≥ 1} ψ_6(r) p^{(r^2-1)/3}`
   (`|p| < 1`, where `ψ_6` has period `6` with values `0, 1, 1, 0, -1, -1`) with Zagier's
   Euler--Maclaurin asymptotic expansion at `p = exp(-s)` (`s → 0+`), we prove
   `a(m) = (2 / 3)^m ∑_{j=0}^m C(m, j) R_j` for all `m ≥ 0`, where
   `∑_{j ≥ 0} R_j w^{2j} / (2 j)! = 1 / (2 cos w - 1)` (`R_0 = 1` and `R_j = 2 H'_j` for `j ≥ 1`
   in terms of Glaisher's `H'`-numbers, OEIS A002114), and prove `a(m)` is a positive integer
   divisible by `2^m`.
3. **Continuous dual Hahn orthogonality, Bala's `S`-fraction, reciprocal `S`-fraction, and Hankel
   determinants**: Via a formal shift-operator and Gauss quadratic-transformation identity we
   evaluate the rising factorial moments
   `L(∏_{j=0}^{k-1} (X + 2 j (3 j + 2))) = 2^k k! ∏_{j=0}^{k-1} (3 j + 1)`, establish the
   three-term recurrence and Favard orthogonality of the monic limiting continuous dual Hahn
   polynomials `P_n(X)`, deduce Bala's `S`-fraction for all `N ≥ 1` (together with the explicit
   nested finite continued fraction equivalence), the reciprocal `S`-fraction
   `[2 n (3 n - 1), 2 n (3 n - 2)]` for `exp(2 x) F(exp(x))`, and both closed-form Hankel
   determinants `det_{0 ≤ i, j < n}[a(i + j)]` and `det_{0 ≤ i, j < n}[a(i + j + 1)]`.
4. **Positive Stieltjes measure, Kotesovec / Hwang--Jin asymptotic, and unconditional all-prime
   shifted Gauss and Dwork congruences**: We prove the exact positive moment representation
   `a(m) = 4 √3 ∫_0^∞ (6 y^2 + 2 / 3)^m (cosh(π y) / (2 cosh(2 π y) + 1)) dy`, deduce Vaclav
   Kotesovec's 2023 asymptotic `a(m) ~ 2^{3m+2} 3^{m+1/2} m^{2m+1/2} / (e^{2m} π^{2m+1/2})`
   (equivalently the Hwang--Jin 2021 asymptotic for `[x^m] F(exp(x))`), and prove for every prime
   `p ≥ 2` (including `p = 2, 3`) and all `i ≥ 0`, `n ≥ 1`, `r ≥ 1` the shifted Gauss congruence
   `a(i + n p^r) ≡ a(i + n p^{r-1}) (mod p^r)` as well as formal Dwork integrality
   `exp(∑_{n ≥ 1} a(n + i) X^n / n) ∈ ℤ⟦X⟧`.
-/

@[expose] public section

namespace OeisA209832
/-! ## Public definitions -/

/-- The `n`-th summand `(-1)^n exp((n + 1) x) ∏_{k=1}^n (1 - exp((2 k - 1) x))` of `F(exp(x))`. -/
noncomputable def balaSummand (n : ℕ) : PowerSeries ℚ :=
  (-1 : PowerSeries ℚ) ^ n * PowerSeries.exp ℚ ^ (n + 1) *
    ∏ k ∈ Finset.range n, (1 - PowerSeries.exp ℚ ^ (2 * k + 1))

/-- The OEIS A209832 sequence `a(m) = m! [x^m] F(exp(x))`. -/
noncomputable def a209832 (m : ℕ) : ℚ :=
  (m.factorial : ℚ) *
    PowerSeries.coeff m (∑ n ∈ Finset.range (m + 1), balaSummand n)

/-- The canonical exact integer sequence `aℤ(m) ∈ ℤ` underlying OEIS A209832, obtained in `ℚ` as
`a209832 m = (a209832Int m : ℚ)`. -/
noncomputable def a209832Int (m : ℕ) : ℤ :=
  (a209832 m).num

/-- Bala's `S`-fraction coefficient sequence `c_{2n-1} = 2 n (3 n - 2)`, `c_{2n} = 2 n (3 n - 1)`
for `n ≥ 1` (with `c_0 = 0`). -/
def sFracCoeff : ℕ → ℚ
  | 0 => 0
  | k + 1 =>
    let n : ℚ := (k / 2 + 1 : ℕ)
    if k % 2 = 0 then 2 * n * (3 * n - 2) else 2 * n * (3 * n - 1)

/-- Numerator and denominator polynomials `(A_N(x), B_N(x))` of the `N`-th convergent of the
Stieltjes continued fraction `1 / (1 - c_1 x / (1 - c_2 x / (1 - ...)))`. -/
noncomputable def sFracConvergent : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | k + 2 =>
    let prev1 := sFracConvergent (k + 1)
    let prev2 := sFracConvergent k
    let c := Polynomial.C (sFracCoeff (k + 1)) * Polynomial.X
    (prev1.1 - c * prev2.1, prev1.2 - c * prev2.2)

/-- Literal top-down finite Stieltjes continued fraction
`1 / (1 - c_1 X / (1 - c_2 X / (1 - ... / (1 - c_{N-1} X))))` in `PowerSeries ℚ`, evaluated by
iterated formal power series inversion from depth `k` up to `N - 1`. -/
noncomputable def nestedSFracTail : ℕ → ℕ → PowerSeries ℚ
  | _, 0 => 1
  | k, d + 1 =>
    (1 - PowerSeries.C (sFracCoeff k) * PowerSeries.X * nestedSFracTail (k + 1) d)⁻¹

/-- The reciprocal `S`-fraction coefficient sequence `d_{2n-1} = 2 n (3 n - 1)`,
`d_{2n} = 2 n (3 n - 2)` for `n ≥ 1` (`[4, 2, 20, 16, 48, 42, ...]`), with `d_0 = 0`. -/
def reciprocalSFracCoeff : ℕ → ℚ
  | 0 => 0
  | k + 1 =>
    let n : ℚ := (k / 2 + 1 : ℕ)
    if k % 2 = 0 then 2 * n * (3 * n - 1) else 2 * n * (3 * n - 2)

/-- Numerator and denominator polynomials of the `N`-th convergent of the reciprocal `S`-fraction
with coefficient sequence `reciprocalSFracCoeff`. -/
noncomputable def reciprocalSFracConvergent : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | k + 2 =>
    let prev1 := reciprocalSFracConvergent (k + 1)
    let prev2 := reciprocalSFracConvergent k
    let c := Polynomial.C (reciprocalSFracCoeff (k + 1)) * Polynomial.X
    (prev1.1 - c * prev2.1, prev1.2 - c * prev2.2)

/-- The reciprocal sequence `a^*(m) = m! [x^m] (exp(2 x) F(exp(x)))`
(`1, 4, 24, 304, 8544, 428224, ...`). -/
noncomputable def reciprocalA209832 (m : ℕ) : ℚ :=
  (m.factorial : ℚ) *
    PowerSeries.coeff m
      (PowerSeries.exp ℚ ^ 2 * ∑ n ∈ Finset.range (m + 1), balaSummand n)

/-- The `n`-th summand `(-1)^n q^{n+1} ∏_{k=1}^n (1 - q^{2k-1})` of Bala's Habiro series over an
arbitrary commutative ring `R` with unit `q : Rˣ`. -/
def habiroBalaTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  (-1 : R) ^ n * (q : R) ^ (n + 1) * ∏ k ∈ Finset.range n, (1 - (q : R) ^ (2 * k + 1))

/-- The `n`-th summand `q^{-2n} ∏_{k=1}^n (1 - q^{-(4k-2)})` of the base-doubled Habiro series over
an arbitrary commutative ring `R` with unit `q : Rˣ`. -/
def habiroDoubledTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  ((q⁻¹ : Rˣ) : R) ^ (2 * n) *
    ∏ k ∈ Finset.range n, (1 - ((q⁻¹ : Rˣ) : R) ^ (4 * k + 2))

/-- The explicit odd-cyclotomic Habiro remainder
`(∏_{k=1}^{N+1} (q^{2k-1} - 1)) ∑_{j=0}^N q^{-N - j(2N+1)} ∏_{r=1}^j (1 + q^{2r-1})`. -/
def habiroBaseDoublingRemainder {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) : R :=
  (∏ k ∈ Finset.range (N + 1), ((q : R) ^ (2 * k + 1) - 1)) *
    ∑ j ∈ Finset.range (N + 1),
      ((q⁻¹ : Rˣ) : R) ^ (N + j * (2 * N + 1)) *
        ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1))

/-- The `n`-th summand `exp(-2 n x) ∏_{k=1}^n (1 - exp(-(4 k - 2) x))` of the base-doubled
exponential generating function in `PowerSeries ℚ`. -/
noncomputable def doubledSummand (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (2 * n) *
    ∏ k ∈ Finset.range n,
      (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (4 * k + 2))

/-- The odd periodic Dirichlet-type sequence `ψ_6 : ℕ → ℤ` of period `6` taking values
`0, 1, 1, 0, -1, -1` on residue classes `0, 1, 2, 3, 4, 5 (mod 6)`. -/
def psi6 (r : ℕ) : ℤ :=
  match r % 6 with
  | 1 => 1
  | 2 => 1
  | 4 => -1
  | 5 => -1
  | _ => 0

/-- The formal cosine series `cos(X) = ∑_{k ≥ 0} (-1)^k X^{2k} / (2 k)!` in `PowerSeries ℚ`. -/
noncomputable def formalCos : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) / (n.factorial : ℚ) else 0

/-- The scaled third-argument Euler numbers `R_j = (2 j)! [w^{2j}] (2 cos w - 1)⁻¹`
(unsigned OEIS A210657: `1, 2, 22, 602, 30742, ...`), satisfying `R_0 = 1` and `R_j = 2 H'_j` for
`j ≥ 1`, where `H'_j` are Glaisher's `H'`-numbers (OEIS A002114: `1, 1, 11, 301, 15371, ...`). -/
noncomputable def eulerThirdNumber (j : ℕ) : ℚ :=
  ((2 * j).factorial : ℚ) * PowerSeries.coeff (2 * j) (2 * formalCos - 1)⁻¹

/-- The monic shifted factorial basis polynomial `B_k(X) = ∏_{j=0}^{k-1} (X + 2 j (3 j + 2))`. -/
noncomputable def dualHahnBasis (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range k,
    (Polynomial.X + Polynomial.C ((2 * j * (3 * j + 2) : ℕ) : ℚ))

/-- The explicit monic limiting continuous dual Hahn orthogonal polynomial
`P_n(X) = ∑_{k=0}^n (-1)^{n-k} C(n, k)^2 (n - k)! 2^{n-k} (∏_{j=k}^{n-1} (3 j + 1)) B_k(X)`,
corresponding to `6^n S_n(y^2; 1/3, 0, 2/3)` under `X = 6 y^2 + 2 / 3`. -/
noncomputable def dualHahnPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C
      ((-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ) ^ 2) * ((n - k).factorial : ℚ) *
        (2 : ℚ) ^ (n - k) * ∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1)) *
      dualHahnBasis k

/-- The Stieltjes moment functional `L : Polynomial ℚ → ℚ` sending `∑ c_m X^m` to `∑ c_m a(m)`. -/
noncomputable def momentFunctional (P : Polynomial ℚ) : ℚ :=
  P.sum fun m c => c * a209832 m

/-- The positive Stieltjes weight `w(y) = 4 √3 cosh(π y) / (2 cosh(2 π y) + 1)` on `(0, ∞)`. -/
noncomputable def stieltjesWeight (y : ℝ) : ℝ :=
  4 * Real.sqrt 3 * Real.cosh (Real.pi * y) / (2 * Real.cosh (2 * Real.pi * y) + 1)

/-- Vaclav Kotesovec's (October 9, 2023) asymptotic approximation
`2^{3m+2} 3^{m+1/2} m^{2m+1/2} / (exp(2 m) π^{2m+1/2})` for `a(m)`. -/
noncomputable def kotesovecAsymptotic (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (3 * m + 2) * ((3 : ℝ) ^ m * Real.sqrt 3) *
    (((m : ℝ) ^ (2 * m)) * Real.sqrt (m : ℝ)) /
    (Real.exp (2 * (m : ℝ)) * (Real.pi ^ (2 * m) * Real.sqrt Real.pi))

/-- The shifted Dwork formal power series `exp(∑_{n ≥ 1} a(n + i) X^n / n)` in `PowerSeries ℚ`,
realized via `PowerSeries.rescale` composition of `exp(X)` with the zero-constant series
`∑_{n ≥ 1} (a(n + i) / n) X^n`. -/
noncomputable def shiftedDworkSeries (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun N =>
    ∑ k ∈ Finset.range (N + 1),
      (1 / (k.factorial : ℚ)) *
        PowerSeries.coeff N
          ((PowerSeries.mk fun n => if n = 0 then 0 else a209832 (n + i) / (n : ℚ)) ^ k)
/-! ## Section 1: Universal Habiro-ring base-doubling identity -/

private lemma habiroBalaTerm_eq {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    habiroBalaTerm q n =
      (q : R) ^ (n + 1) * ∏ k ∈ Finset.range n, ((q : R) ^ (2 * k + 1) - 1) := by
  unfold habiroBalaTerm
  have hprod :
      ∏ k ∈ Finset.range n, (1 - (q : R) ^ (2 * k + 1)) =
        (-1 : R) ^ n * ∏ k ∈ Finset.range n, ((q : R) ^ (2 * k + 1) - 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]
      ring
  rw [hprod]
  have hsign : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← mul_pow, show (-1 : R) * -1 = 1 by ring, one_pow]
  calc
    (-1 : R) ^ n * (q : R) ^ (n + 1) *
        ((-1 : R) ^ n * ∏ k ∈ Finset.range n, ((q : R) ^ (2 * k + 1) - 1))
      = ((-1 : R) ^ n * (-1 : R) ^ n) *
          ((q : R) ^ (n + 1) * ∏ k ∈ Finset.range n, ((q : R) ^ (2 * k + 1) - 1)) := by ring
    _ = (q : R) ^ (n + 1) * ∏ k ∈ Finset.range n, ((q : R) ^ (2 * k + 1) - 1) := by
          rw [hsign, one_mul]

private lemma units_inv_pow_mul_pow {R : Type*} [CommRing R] (q : Rˣ) {a b : ℕ} (h : a ≤ b) :
    ((q⁻¹ : Rˣ) : R) ^ a * (q : R) ^ b = (q : R) ^ (b - a) := by
  have hb : b = a + (b - a) := by omega
  conv_lhs => rw [hb, pow_add, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

private lemma units_inv_pow_mul_pow_le {R : Type*} [CommRing R] (q : Rˣ) {a b : ℕ} (h : b ≤ a) :
    ((q⁻¹ : Rˣ) : R) ^ a * (q : R) ^ b = ((q⁻¹ : Rˣ) : R) ^ (a - b) := by
  have ha : a = (a - b) + b := by omega
  conv_lhs => rw [ha, pow_add, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]

private lemma doubled_prod_factor {R : Type*} [CommRing R] (q : Rˣ) (M : ℕ) :
    ∏ k ∈ Finset.range M, (1 - ((q⁻¹ : Rˣ) : R) ^ (4 * k + 2)) =
      ((q⁻¹ : Rˣ) : R) ^ (2 * M ^ 2) *
        (∏ k ∈ Finset.range M, ((q : R) ^ (2 * k + 1) - 1)) *
        (∏ k ∈ Finset.range M, (1 + (q : R) ^ (2 * k + 1))) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hfac :
        1 - ((q⁻¹ : Rˣ) : R) ^ (4 * m + 2) =
          ((q⁻¹ : Rˣ) : R) ^ (4 * m + 2) *
            ((q : R) ^ (2 * m + 1) - 1) * (1 + (q : R) ^ (2 * m + 1)) := by
      have h1 : ((q : R) ^ (2 * m + 1) - 1) * (1 + (q : R) ^ (2 * m + 1)) =
          (q : R) ^ (4 * m + 2) - 1 := by
        have hsq : (q : R) ^ (2 * m + 1) * (q : R) ^ (2 * m + 1) = (q : R) ^ (4 * m + 2) := by
          rw [← pow_add]; congr 1; omega
        linear_combination hsq
      rw [mul_assoc, h1, mul_sub, mul_one, ← mul_pow, Units.inv_mul, one_pow]
    have hexp : 2 * m ^ 2 + (4 * m + 2) = 2 * (m + 1) ^ 2 := by ring
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih, hfac, ← hexp,
      pow_add]
    ring

private lemma habiro_inner_telescope {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) :
    ((q : R) ^ (2 * N + 3) - 1) *
        (∑ j ∈ Finset.range (N + 2),
          ((q⁻¹ : Rˣ) : R) ^ (N + 1 + j * (2 * N + 3)) *
            ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1))) -
      (∑ j ∈ Finset.range (N + 1),
        ((q⁻¹ : Rˣ) : R) ^ (N + j * (2 * N + 1)) *
          ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1))) =
      (q : R) ^ (N + 2) -
        ((q⁻¹ : Rˣ) : R) ^ (2 * (N + 1) + 2 * (N + 1) ^ 2) *
          ∏ r ∈ Finset.range (N + 1), (1 + (q : R) ^ (2 * r + 1)) := by
  let U : ℕ → R := fun j =>
    ((q⁻¹ : Rˣ) : R) ^ (N + 1 + j * (2 * N + 3)) *
      ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1))
  let S : ℕ → R := fun j =>
    if j = 0 then (q : R) ^ (N + 2)
    else ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (j - 1) * (2 * N + 3)) *
      ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1))
  have htel : ∀ M : ℕ,
      ∑ j ∈ Finset.range (M + 1),
        (((q : R) ^ (2 * N + 3) - 1) * U j -
          ((q⁻¹ : Rˣ) : R) ^ (N + j * (2 * N + 1)) *
            ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1))) =
        (q : R) ^ (N + 2) - S (M + 1) := by
    intro M
    induction M with
    | zero =>
      rw [Nat.zero_add, Finset.sum_range_one]
      simp only [U, S, mul_zero, Finset.prod_range_zero, mul_one,
        one_ne_zero, ↓reduceIte, tsub_self, Finset.prod_range_one, zero_add]
      have h1 : (q : R) ^ (2 * N + 3) * ((q⁻¹ : Rˣ) : R) ^ (N + 1) = (q : R) ^ (N + 2) := by
        rw [mul_comm, units_inv_pow_mul_pow q (by omega)]; congr 1; omega
      have h2 : ((q⁻¹ : Rˣ) : R) ^ (N + 1) * (q : R) = ((q⁻¹ : Rˣ) : R) ^ N := by
        simpa using units_inv_pow_mul_pow_le q (a := N + 1) (b := 1) (by omega)
      simp only [pow_one]
      linear_combination h1 - h2 + 2 * ((q⁻¹ : Rˣ) : R) ^ N * q.mul_inv
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [U, S, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      set P : R := ∏ r ∈ Finset.range (m + 1), (1 + (q : R) ^ (2 * r + 1))
      have hle1 : 2 * N + 3 ≤ N + 1 + (m + 1) * (2 * N + 3) := by
        have : 1 * (2 * N + 3) ≤ (m + 1) * (2 * N + 3) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos m)
        omega
      have h1 : (q : R) ^ (2 * N + 3) * ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (m + 1) * (2 * N + 3)) =
          ((q⁻¹ : Rˣ) : R) ^ (N + 1 + m * (2 * N + 3)) := by
        rw [mul_comm, units_inv_pow_mul_pow_le q hle1]
        congr 1
        have : (m + 1) * (2 * N + 3) = m * (2 * N + 3) + (2 * N + 3) := by ring
        omega
      have hle2 : 2 * (m + 1) + 1 ≤ N + 1 + (m + 1) * (2 * N + 3) := by
        have : (m + 1) * 2 ≤ (m + 1) * (2 * N + 3) := Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 : ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (m + 1) * (2 * N + 3)) *
          (q : R) ^ (2 * (m + 1) + 1) = ((q⁻¹ : Rˣ) : R) ^ (N + (m + 1) * (2 * N + 1)) := by
        rw [units_inv_pow_mul_pow_le q hle2]
        congr 1
        have : (m + 1) * (2 * N + 3) = (m + 1) * (2 * N + 1) + 2 * (m + 1) := by ring
        omega
      rw [show ∏ r ∈ Finset.range (m + 1 + 1), (1 + (q : R) ^ (2 * r + 1)) =
          P * (1 + (q : R) ^ (2 * (m + 1) + 1)) from Finset.prod_range_succ _ (m + 1)]
      calc
        (q : R) ^ (N + 2) - ((q⁻¹ : Rˣ) : R) ^ (N + 1 + m * (2 * N + 3)) * P +
            (((q : R) ^ (2 * N + 3) - 1) *
              (((q⁻¹ : Rˣ) : R) ^ (N + 1 + (m + 1) * (2 * N + 3)) * P) -
              ((q⁻¹ : Rˣ) : R) ^ (N + (m + 1) * (2 * N + 1)) * P)
          = (q : R) ^ (N + 2) - ((q⁻¹ : Rˣ) : R) ^ (N + 1 + m * (2 * N + 3)) * P +
              ((q : R) ^ (2 * N + 3) *
                ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (m + 1) * (2 * N + 3))) * P -
              ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (m + 1) * (2 * N + 3)) * P -
              (((q⁻¹ : Rˣ) : R) ^ (N + 1 + (m + 1) * (2 * N + 3)) *
                (q : R) ^ (2 * (m + 1) + 1)) * P := by rw [h2]; ring
        _ = (q : R) ^ (N + 2) -
              ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (m + 1) * (2 * N + 3)) *
                (P * (1 + (q : R) ^ (2 * (m + 1) + 1))) := by rw [h1]; ring
  have hN := htel N
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hN
  -- Add the final j = N + 1 term of U to both sides
  have hlast :
      ((q : R) ^ (2 * N + 3) - 1) * U (N + 1) - S (N + 1) =
        -(((q⁻¹ : Rˣ) : R) ^ (2 * (N + 1) + 2 * (N + 1) ^ 2) *
          ∏ r ∈ Finset.range (N + 1), (1 + (q : R) ^ (2 * r + 1))) := by
    simp only [U, S, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set P : R := ∏ r ∈ Finset.range (N + 1), (1 + (q : R) ^ (2 * r + 1))
    have hle : 2 * N + 3 ≤ N + 1 + (N + 1) * (2 * N + 3) := by
      have : 1 * (2 * N + 3) ≤ (N + 1) * (2 * N + 3) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos N)
      omega
    have h1 : (q : R) ^ (2 * N + 3) * ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (N + 1) * (2 * N + 3)) =
        ((q⁻¹ : Rˣ) : R) ^ (N + 1 + N * (2 * N + 3)) := by
      rw [mul_comm, units_inv_pow_mul_pow_le q hle]
      congr 1
      have : (N + 1) * (2 * N + 3) = N * (2 * N + 3) + (2 * N + 3) := by ring
      omega
    have hexp : N + 1 + (N + 1) * (2 * N + 3) = 2 * (N + 1) + 2 * (N + 1) ^ 2 := by ring
    calc
      ((q : R) ^ (2 * N + 3) - 1) *
          (((q⁻¹ : Rˣ) : R) ^ (N + 1 + (N + 1) * (2 * N + 3)) * P) -
          ((q⁻¹ : Rˣ) : R) ^ (N + 1 + N * (2 * N + 3)) * P
        = ((q : R) ^ (2 * N + 3) * ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (N + 1) * (2 * N + 3))) * P -
            ((q⁻¹ : Rˣ) : R) ^ (N + 1 + (N + 1) * (2 * N + 3)) * P -
            ((q⁻¹ : Rˣ) : R) ^ (N + 1 + N * (2 * N + 3)) * P := by ring
      _ = -(((q⁻¹ : Rˣ) : R) ^ (2 * (N + 1) + 2 * (N + 1) ^ 2) * P) := by rw [h1, hexp]; ring
  change ((q : R) ^ (2 * N + 3) - 1) * (∑ j ∈ Finset.range (N + 2), U j) - _ = _
  rw [Finset.sum_range_succ, mul_add]
  linear_combination hN + hlast

/-- **Theorem 1 (Universal Habiro-ring base-doubling identity)**: for every commutative ring `R`,
every unit `q : Rˣ`, and every `N : ℕ`, the difference between the `N`-th partial sums of Bala's
series `F(q)` and the base-doubled series `∑_{n ≥ 0} q^{-2n} ∏_{k=1}^n (1 - q^{-(4k-2)})` lies in
the principal odd-cyclotomic ideal `(∏_{k=1}^{N+1} (q^{2k-1} - 1))` with exact closed quotient
`∑_{j=0}^N q^{-N - j(2N+1)} ∏_{r=1}^j (1 + q^{2r-1})`. -/
theorem habiro_base_doubling_finite {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), habiroBalaTerm q n) -
        (∑ n ∈ Finset.range (N + 1), habiroDoubledTerm q n) =
      habiroBaseDoublingRemainder q N := by
  induction N with
  | zero =>
    simp [habiroBalaTerm, habiroDoubledTerm, habiroBaseDoublingRemainder]
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1)]
    have hdiff :
        (∑ n ∈ Finset.range (m + 1), habiroBalaTerm q n + habiroBalaTerm q (m + 1)) -
            (∑ n ∈ Finset.range (m + 1), habiroDoubledTerm q n + habiroDoubledTerm q (m + 1)) =
          habiroBaseDoublingRemainder q m +
            (habiroBalaTerm q (m + 1) - habiroDoubledTerm q (m + 1)) := by
      linear_combination ih
    rw [hdiff, habiroBalaTerm_eq]
    unfold habiroDoubledTerm habiroBaseDoublingRemainder
    rw [doubled_prod_factor q (m + 1),
      Finset.prod_range_succ (fun k => (q : R) ^ (2 * k + 1) - 1) (m + 1)]
    set Q : R := ∏ k ∈ Finset.range (m + 1), ((q : R) ^ (2 * k + 1) - 1)
    have htel := habiro_inner_telescope q m
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega,
      ← mul_assoc (((q⁻¹ : Rˣ) : R) ^ (2 * (m + 1))),
      ← mul_assoc (((q⁻¹ : Rˣ) : R) ^ (2 * (m + 1))),
      ← pow_add ((q⁻¹ : Rˣ) : R) (2 * (m + 1)) (2 * (m + 1) ^ 2),
      mul_assoc (((q⁻¹ : Rˣ) : R) ^ (2 * (m + 1) + 2 * (m + 1) ^ 2))]
    have hmul : Q * (((q : R) ^ (2 * m + 3) - 1) *
        (∑ j ∈ Finset.range (m + 2),
          ((q⁻¹ : Rˣ) : R) ^ (m + 1 + j * (2 * m + 3)) *
            ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1))) -
      (∑ j ∈ Finset.range (m + 1),
        ((q⁻¹ : Rˣ) : R) ^ (m + j * (2 * m + 1)) *
          ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1)))) =
      Q * ((q : R) ^ (m + 2) -
        ((q⁻¹ : Rˣ) : R) ^ (2 * (m + 1) + 2 * (m + 1) ^ 2) *
          ∏ r ∈ Finset.range (m + 1), (1 + (q : R) ^ (2 * r + 1))) :=
      congrArg (Q * ·) htel
    linear_combination -hmul

/-- **Corollary 1a (Exact equality at all odd roots of unity)**: if `q^{2M+1} = 1`, then for every
`N ≥ M` the `N`-th partial sums of Bala's series and the base-doubled series coincide exactly. -/
theorem habiro_base_doubling_odd_root_of_unity {R : Type*} [CommRing R] (q : Rˣ) {M N : ℕ}
    (hq : (q : R) ^ (2 * M + 1) = 1) (hMN : M ≤ N) :
    ∑ n ∈ Finset.range (N + 1), habiroBalaTerm q n =
      ∑ n ∈ Finset.range (N + 1), habiroDoubledTerm q n := by
  refine sub_eq_zero.mp ?_
  rw [habiro_base_doubling_finite]
  unfold habiroBaseDoublingRemainder
  have hzero : ∏ k ∈ Finset.range (N + 1), ((q : R) ^ (2 * k + 1) - 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hMN)) (by rw [hq, sub_self])
  rw [hzero, zero_mul]

private lemma coeff_eq_zero_of_prod_constantCoeff_zero {R : Type*} [CommRing R]
    (f : ℕ → PowerSeries R) (hf : ∀ k, PowerSeries.constantCoeff (f k) = 0) :
    ∀ {n m : ℕ}, m < n → PowerSeries.coeff m (∏ k ∈ Finset.range n, f k) = 0 := by
  intro n
  induction n with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    intro m hm
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hf n, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_mul_eq_zero_of_lt {R : Type*} [CommRing R] {g h : PowerSeries R} {n m : ℕ}
    (hg : ∀ j < n, PowerSeries.coeff j g = 0) (hm : m < n) :
    PowerSeries.coeff m (g * h) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
  rw [hg p.1 (by omega), zero_mul]

/-- **Corollary 1b (Formal `(q - 1)`-adic Habiro identity in `ℤ⟦X⟧`)**: at the canonical unit
`q = 1 + X ∈ (PowerSeries ℤ)ˣ`, Bala's series and the base-doubled series agree identically in
`ℤ⟦X⟧`. -/
theorem habiro_base_doubling_formal_int (q : (PowerSeries ℤ)ˣ)
    (hq : (q : PowerSeries ℤ) = 1 + PowerSeries.X) {m N : ℕ} (hm : m < N + 1) :
    PowerSeries.coeff m (∑ n ∈ Finset.range (N + 1), habiroBalaTerm q n) =
      PowerSeries.coeff m (∑ n ∈ Finset.range (N + 1), habiroDoubledTerm q n) := by
  rw [← sub_eq_zero, ← map_sub, habiro_base_doubling_finite]
  unfold habiroBaseDoublingRemainder
  refine coeff_mul_eq_zero_of_lt (fun j hj => ?_) hm
  refine coeff_eq_zero_of_prod_constantCoeff_zero
    (fun k => (q : PowerSeries ℤ) ^ (2 * k + 1) - 1) (fun k => ?_) hj
  simp [hq]

private noncomputable def expUnit : (PowerSeries ℚ)ˣ where
  val := PowerSeries.exp ℚ
  inv := PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)
  val_inv := by
    simpa using PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) 1 (-1)
  inv_val := by
    simpa using PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (-1) 1

/-- Truncation stability of `a209832`: for every `m` and every `K ≥ m + 1`, the `m`-th coefficient
of `∑_{n=0}^{K-1} balaSummand n` equals `a209832 m / m!`. -/
theorem a209832_truncation_stable (m : ℕ) {K : ℕ} (hK : m + 1 ≤ K) :
    (m.factorial : ℚ) * PowerSeries.coeff m (∑ n ∈ Finset.range K, balaSummand n) =
      a209832 m := by
  unfold a209832
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ hK, map_add]
  suffices htail : PowerSeries.coeff m (∑ n ∈ Finset.Ico (m + 1) K, balaSummand n) = 0 by
    rw [htail, add_zero]
  rw [map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hmn : m < n := by have := (Finset.mem_Ico.mp hn).1; omega
  unfold balaSummand
  rw [mul_comm]
  refine coeff_mul_eq_zero_of_lt (fun j hj => ?_) hmn
  exact coeff_eq_zero_of_prod_constantCoeff_zero
    (fun k => 1 - PowerSeries.exp ℚ ^ (2 * k + 1)) (fun k => by simp) hj

/-- **Corollary 1c (Formal exponential generating function base-doubling identity)**: for every
`m : ℕ` and every `K ≥ m + 1`,
`a(m) = m! [x^m] ∑_{n=0}^{K-1} exp(-2 n x) ∏_{k=1}^n (1 - e^{-(4k-2)x})`. -/
theorem habiro_base_doubling_egf (m : ℕ) {K : ℕ} (hK : m + 1 ≤ K) :
    a209832 m =
      (m.factorial : ℚ) * PowerSeries.coeff m (∑ n ∈ Finset.range K, doubledSummand n) := by
  obtain ⟨N, rfl⟩ : ∃ N, K = N + 1 := ⟨K - 1, by omega⟩
  rw [← a209832_truncation_stable m hK]
  congr 1
  have hb : ∀ n, balaSummand n = habiroBalaTerm expUnit n := fun _ => rfl
  have hd : ∀ n, doubledSummand n = habiroDoubledTerm expUnit n := fun _ => rfl
  simp_rw [hb, hd]
  rw [← sub_eq_zero, ← map_sub, habiro_base_doubling_finite]
  unfold habiroBaseDoublingRemainder
  exact coeff_mul_eq_zero_of_lt
    (fun j hj => coeff_eq_zero_of_prod_constantCoeff_zero
      (fun k => (expUnit : PowerSeries ℚ) ^ (2 * k + 1) - 1) (fun k => by simp [expUnit]) hj) hK
/-! ## Section 2: Rogers's false-theta identity and Glaisher `H'` closed form -/

private lemma abs_shifted_odd_poch_le {p : ℝ} (hp : |p| < 1) (k j : ℕ) :
    |∏ r ∈ Finset.range j, (1 - p ^ (2 * (k + r) + 1))| ≤ Real.exp (1 / (1 - |p|)) := by
  have hp0 : 0 ≤ |p| := abs_nonneg p
  have h1 : 0 < 1 - |p| := sub_pos.mpr hp
  rw [Finset.abs_prod]
  calc
    ∏ r ∈ Finset.range j, |1 - p ^ (2 * (k + r) + 1)|
      ≤ ∏ r ∈ Finset.range j, Real.exp (|p| ^ (2 * (k + r) + 1)) := by
        induction j with | zero => simp | succ r ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ih ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
        rw [abs_one, abs_pow]; linarith [Real.add_one_le_exp (|p| ^ (2 * (k + r) + 1))]
    _ = Real.exp (∑ r ∈ Finset.range j, |p| ^ (2 * (k + r) + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / (1 - |p|)) := by
        refine Real.exp_le_exp.mpr ?_
        calc
          ∑ r ∈ Finset.range j, |p| ^ (2 * (k + r) + 1)
            ≤ ∑ r ∈ Finset.range j, |p| ^ r :=
              Finset.sum_le_sum fun r _ => pow_le_pow_of_le_one hp0 hp.le (by omega)
          _ = (1 - |p| ^ j) / (1 - |p|) := by
              rw [geom_sum_eq hp.ne, ← neg_div_neg_eq]; congr 1 <;> ring
          _ ≤ 1 / (1 - |p|) :=
              div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hp0 j)) h1.le

private lemma rogers_tail_summable {p : ℝ} (hp : |p| < 1) (k : ℕ) :
    Summable fun j : ℕ =>
      p ^ (j * (2 * k + 1)) * ∏ r ∈ Finset.range j, (1 - p ^ (2 * (k + r) + 1)) := by
  have hp0 : 0 ≤ |p| := abs_nonneg p
  set B : ℝ := Real.exp (1 / (1 - |p|))
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hp0 hp).mul_left B) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm B]
  exact mul_le_mul
    (pow_le_pow_of_le_one hp0 hp.le (Nat.le_mul_of_pos_right j (by omega)))
    (abs_shifted_odd_poch_le hp k j) (abs_nonneg _) (pow_nonneg hp0 j)

private noncomputable def rogersTail (p : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) *
    ∑' j : ℕ, p ^ (j * (2 * k + 1)) * ∏ r ∈ Finset.range j, (1 - p ^ (2 * (k + r) + 1))

private lemma rogersTail_step {p : ℝ} (hp : |p| < 1) (k : ℕ) :
    rogersTail p k - rogersTail p (k + 1) =
      (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1)) := by
  let f : ℕ → ℝ := fun j =>
    p ^ (j * (2 * k + 1)) * ∏ r ∈ Finset.range j, (1 - p ^ (2 * (k + r) + 1))
  let g : ℕ → ℝ := fun j =>
    p ^ (j * (2 * (k + 1) + 1)) * ∏ r ∈ Finset.range j, (1 - p ^ (2 * (k + 1 + r) + 1))
  let P1 : ℕ → ℝ := fun j => ∏ r ∈ Finset.range j, (1 - p ^ (2 * (k + 1 + r) + 1))
  have hf : Summable f := rogers_tail_summable hp k
  have hf_split : ∑' j : ℕ, f j =
      1 + (1 - p ^ (2 * k + 1)) * p ^ (2 * k + 1) *
        ∑' j : ℕ, p ^ (j * (2 * k + 1)) * P1 j := by
    rw [hf.tsum_eq_zero_add]
    have hf0 : f 0 = 1 := by simp [f]
    have hfj : ∀ j : ℕ, f (j + 1) =
        (1 - p ^ (2 * k + 1)) * p ^ (2 * k + 1) * (p ^ (j * (2 * k + 1)) * P1 j) := by
      intro j
      simp only [f, P1]
      rw [Finset.prod_range_succ',
        show (j + 1) * (2 * k + 1) = (2 * k + 1) + j * (2 * k + 1) by ring, pow_add]
      have hidx : ∀ r, 2 * (k + (r + 1)) + 1 = 2 * (k + 1 + r) + 1 := fun _ => by omega
      simp_rw [hidx, Nat.add_zero]
      ring
    simp_rw [hf0, hfj, tsum_mul_left]
  have hu : Summable fun j : ℕ => p ^ (j * (2 * k + 1)) * P1 j := by
    have hp0 : 0 ≤ |p| := abs_nonneg p
    set B : ℝ := Real.exp (1 / (1 - |p|))
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hp0 hp).mul_left B) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm B]
    exact mul_le_mul
      (pow_le_pow_of_le_one hp0 hp.le (Nat.le_mul_of_pos_right j (by omega)))
      (abs_shifted_odd_poch_le hp (k + 1) j) (abs_nonneg _) (pow_nonneg hp0 j)
  have hg_eq : p ^ (4 * k + 4) * ∑' j : ℕ, g j =
      1 - (1 - p ^ (2 * k + 1)) * ∑' j : ℕ, p ^ (j * (2 * k + 1)) * P1 j := by
    have hterm : ∀ j : ℕ,
        p ^ (4 * k + 4) * g j =
          p ^ (2 * k + 1) * (p ^ (j * (2 * k + 1)) * P1 j) -
            p ^ ((j + 1) * (2 * k + 1)) * P1 (j + 1) := by
      intro j
      simp only [g, P1]
      rw [Finset.prod_range_succ,
        show (j + 1) * (2 * k + 1) = (2 * k + 1) + j * (2 * k + 1) by ring,
        show j * (2 * (k + 1) + 1) = j * (2 * k + 1) + 2 * j by ring,
        show 2 * (k + 1 + j) + 1 = (2 * k + 3) + 2 * j by omega,
        show 4 * k + 4 = (2 * k + 1) + (2 * k + 3) by omega,
        pow_add, pow_add, pow_add, pow_add]
      ring
    rw [← tsum_mul_left]
    simp_rw [hterm]
    have hu1 : Summable fun j : ℕ => p ^ ((j + 1) * (2 * k + 1)) * P1 (j + 1) :=
      (summable_nat_add_iff (f := fun j : ℕ => p ^ (j * (2 * k + 1)) * P1 j) 1).mpr hu
    rw [(hu.mul_left (p ^ (2 * k + 1))).tsum_sub hu1, tsum_mul_left]
    have hzero : ∑' j : ℕ, p ^ (j * (2 * k + 1)) * P1 j =
        1 + ∑' j : ℕ, p ^ ((j + 1) * (2 * k + 1)) * P1 (j + 1) := by
      rw [hu.tsum_eq_zero_add]; simp [P1]
    linarith [hzero]
  have hcomb : ∑' j : ℕ, f j + p ^ (6 * k + 5) * ∑' j : ℕ, g j = 1 + p ^ (2 * k + 1) := by
    have hmul : p ^ (6 * k + 5) * ∑' j : ℕ, g j =
        p ^ (2 * k + 1) * (p ^ (4 * k + 4) * ∑' j : ℕ, g j) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [hmul, hg_eq, hf_split]
    ring
  change (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * ∑' j : ℕ, f j -
      (-1 : ℝ) ^ (k + 1) * p ^ (3 * (k + 1) ^ 2 + 2 * (k + 1)) * ∑' j : ℕ, g j = _
  rw [pow_succ (-1 : ℝ),
    show 3 * (k + 1) ^ 2 + 2 * (k + 1) = (3 * k ^ 2 + 2 * k) + (6 * k + 5) by ring,
    pow_add]
  set Sf := ∑' j : ℕ, f j
  set Sg := ∑' j : ℕ, g j
  linear_combination (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * hcomb

/-- **Theorem 2a (Rogers's false-theta identity)**: for every real `p` with `|p| < 1`,
`∑_{n ≥ 0} p^n ∏_{k=1}^n (1 - p^{2k-1}) = ∑_{k ≥ 0} (-1)^k p^{3k^2+2k} (1 + p^{2k+1})`
`= ∑_{r ≥ 0} ψ_6(r) p^{(r^2 - 1) / 3}`. -/
theorem rogers_false_theta_identity {p : ℝ} (hp : |p| < 1) :
    (∑' n : ℕ, p ^ n * ∏ k ∈ Finset.range n, (1 - p ^ (2 * k + 1))) =
        (∑' k : ℕ, (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1))) ∧
      (∑' k : ℕ, (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1))) =
        (∑' r : ℕ, (psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3)) := by
  have hp0 : 0 ≤ |p| := abs_nonneg p
  have h1 : 0 < 1 - |p| := sub_pos.mpr hp
  have htel : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1)) =
        rogersTail p 0 - rogersTail p N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      linarith [rogersTail_step hp N]
  have htend : Filter.Tendsto (fun N => rogersTail p N) Filter.atTop (nhds 0) := by
    set C : ℝ := Real.exp (1 / (1 - |p|)) / (1 - |p|)
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp).const_mul C))
    rw [Real.norm_eq_abs]
    unfold rogersTail
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
    have hpow : |p| ^ (3 * N ^ 2 + 2 * N) ≤ |p| ^ N :=
      pow_le_pow_of_le_one hp0 hp.le (by
        have : 0 ≤ N ^ 2 := Nat.zero_le _; omega)
    have htsum :
        |∑' j : ℕ, p ^ (j * (2 * N + 1)) * ∏ r ∈ Finset.range j, (1 - p ^ (2 * (N + r) + 1))| ≤
          C := by
      have hsum_norm :
          Summable fun j : ℕ =>
            ‖p ^ (j * (2 * N + 1)) * ∏ r ∈ Finset.range j, (1 - p ^ (2 * (N + r) + 1))‖ :=
        (rogers_tail_summable hp N).norm
      have hgeo : Summable fun j : ℕ => Real.exp (1 / (1 - |p|)) * |p| ^ j :=
        (summable_geometric_of_lt_one hp0 hp).mul_left _
      calc
        |∑' j : ℕ, p ^ (j * (2 * N + 1)) * ∏ r ∈ Finset.range j, (1 - p ^ (2 * (N + r) + 1))|
          ≤ ∑' j : ℕ,
              ‖p ^ (j * (2 * N + 1)) * ∏ r ∈ Finset.range j, (1 - p ^ (2 * (N + r) + 1))‖ := by
            rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' j : ℕ, Real.exp (1 / (1 - |p|)) * |p| ^ j := by
            refine Summable.tsum_le_tsum (fun j => ?_) hsum_norm hgeo
            rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm (Real.exp _)]
            exact mul_le_mul
              (pow_le_pow_of_le_one hp0 hp.le (Nat.le_mul_of_pos_right j (by omega)))
              (abs_shifted_odd_poch_le hp N j) (abs_nonneg _) (pow_nonneg hp0 j)
        _ = C := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hp0 hp]; simp [C, div_eq_mul_inv]
    rw [mul_comm C]
    exact mul_le_mul hpow htsum (abs_nonneg _) (pow_nonneg hp0 N)
  have hhas1 :
      HasSum (fun k : ℕ => (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1)))
        (rogersTail p 0) := by
    have hsum1 :
        Summable fun k : ℕ => (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1)) := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hp0 hp).mul_left 2) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        mul_comm (2 : ℝ)]
      have h1p : |1 + p ^ (2 * k + 1)| ≤ 2 := by
        calc
          |1 + p ^ (2 * k + 1)| ≤ |1| + |p ^ (2 * k + 1)| := abs_add_le _ _
          _ = 1 + |p| ^ (2 * k + 1) := by rw [abs_one, abs_pow]
          _ ≤ 1 + 1 := by linarith [pow_le_one₀ hp0 hp.le (n := 2 * k + 1)]
          _ = 2 := by norm_num
      exact mul_le_mul
        (pow_le_pow_of_le_one hp0 hp.le (by omega)) h1p (abs_nonneg _) (pow_nonneg hp0 k)
    refine hsum1.hasSum_iff_tendsto_nat.mpr ?_
    simp_rw [htel]
    simpa using tendsto_const_nhds.sub htend
  have hrt0 : rogersTail p 0 =
      ∑' n : ℕ, p ^ n * ∏ k ∈ Finset.range n, (1 - p ^ (2 * k + 1)) := by
    unfold rogersTail; simp
  have hsum2 : Summable fun r : ℕ => (psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3) := by
    have hbound : ∀ r : ℕ, 6 ≤ r → ‖(psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3)‖ ≤ |p| ^ r := by
      intro r hr
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hpsi : |(psi6 r : ℝ)| ≤ 1 := by
        unfold psi6
        have : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 := by omega
        rcases this with h | h | h | h | h | h <;> simp [h]
      have hexp : r ≤ (r ^ 2 - 1) / 3 := by
        have : 3 * r + 1 ≤ r * r := by
          have := Nat.mul_le_mul_right r hr; omega
        rw [sq]; omega
      calc
        |(psi6 r : ℝ)| * |p| ^ ((r ^ 2 - 1) / 3)
          ≤ 1 * |p| ^ ((r ^ 2 - 1) / 3) :=
            mul_le_mul_of_nonneg_right hpsi (pow_nonneg hp0 _)
        _ = |p| ^ ((r ^ 2 - 1) / 3) := one_mul _
        _ ≤ |p| ^ r := pow_le_pow_of_le_one hp0 hp.le hexp
    rw [← summable_nat_add_iff 6]
    exact Summable.of_norm_bounded (summable_geometric_of_lt_one hp0 hp) fun m =>
      (hbound (m + 6) (by omega)).trans (pow_le_pow_of_le_one hp0 hp.le (by omega))
  have hblock : ∀ M : ℕ,
      ∑ r ∈ Finset.range (3 * M), (psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3) =
        ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h0 : psi6 (3 * m) = 0 := by
        unfold psi6
        rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
        · simp [show 3 * (2 * t) = 6 * t by ring, Nat.mul_mod_right]
        · simp [show 3 * (2 * t + 1) = 3 + 6 * t by ring, Nat.add_mul_mod_self_left]
      have h12 : (psi6 (3 * m + 1) : ℝ) = (-1 : ℝ) ^ m ∧
          (psi6 (3 * m + 2) : ℝ) = (-1 : ℝ) ^ m := by
        unfold psi6
        rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
        · rw [show 3 * (2 * t) + 1 = 1 + 6 * t by ring,
            show 3 * (2 * t) + 2 = 2 + 6 * t by ring,
            Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, pow_mul, neg_one_sq, one_pow]
          exact ⟨Int.cast_one, Int.cast_one⟩
        · rw [show 3 * (2 * t + 1) + 1 = 4 + 6 * t by ring,
            show 3 * (2 * t + 1) + 2 = 5 + 6 * t by ring,
            Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, pow_add, pow_mul, neg_one_sq,
            one_pow, one_mul, pow_one]
          exact ⟨by norm_num, by norm_num⟩
      have he1 : ((3 * m + 1) ^ 2 - 1) / 3 = 3 * m ^ 2 + 2 * m := by
        have : (3 * m + 1) ^ 2 = (3 * m ^ 2 + 2 * m) * 3 + 1 := by ring
        omega
      have he2 : ((3 * m + 2) ^ 2 - 1) / 3 = (3 * m ^ 2 + 2 * m) + (2 * m + 1) := by
        have : (3 * m + 2) ^ 2 = ((3 * m ^ 2 + 2 * m) + (2 * m + 1)) * 3 + 1 := by ring
        omega
      rw [h0, Int.cast_zero, zero_mul, h12.1, h12.2, he1, he2, pow_add]
      ring
  have h1eq : (∑' n : ℕ, p ^ n * ∏ k ∈ Finset.range n, (1 - p ^ (2 * k + 1))) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1)) := by
    rw [← hrt0, hhas1.tsum_eq]
  refine ⟨h1eq, ?_⟩
  have ht1 : Filter.Tendsto
      (fun M => ∑ r ∈ Finset.range (3 * M), (psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3))
      Filter.atTop (nhds (∑' r : ℕ, (psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3))) :=
    hsum2.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun M : ℕ => by dsimp; omega) Filter.tendsto_id)
  have ht2 : Filter.Tendsto
      (fun M => ∑ r ∈ Finset.range (3 * M), (psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3))
      Filter.atTop
      (nhds (∑' k : ℕ, (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1)))) := by
    simp_rw [hblock]
    simpa only [hhas1.tsum_eq] using hhas1.tendsto_sum_nat
  exact tendsto_nhds_unique ht2 ht1
/-! ### Euler numbers `R_j`, Glaisher's `H'`-numbers, and Bernoulli evaluation -/

private noncomputable def formalCosh : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then 1 / (n.factorial : ℚ) else 0

private lemma two_mul_formalCosh :
    2 * formalCosh = PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) := by
  ext n
  rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul, map_add,
    formalCosh, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [if_pos (Nat.mul_mod_right 2 k), pow_mul, neg_one_sq, one_pow]; ring
  · rw [if_neg (by omega), pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring

private lemma constantCoeff_two_formalCos_sub_one :
    PowerSeries.constantCoeff (2 * formalCos - 1) = 1 := by
  rw [map_sub, map_mul, map_ofNat, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
    formalCos, PowerSeries.coeff_mk]
  norm_num

private lemma constantCoeff_two_formalCosh_sub_one :
    PowerSeries.constantCoeff (2 * formalCosh - 1) = 1 := by
  rw [map_sub, map_mul, map_ofNat, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
    formalCosh, PowerSeries.coeff_mk]
  norm_num

private lemma coeff_two_formalCos_sub_one_inv_odd (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) (2 * formalCos - 1)⁻¹ = 0 := by
  have heven : PowerSeries.rescale (-1 : ℚ) (2 * formalCos - 1) = 2 * formalCos - 1 := by
    ext n
    rw [PowerSeries.coeff_rescale, map_sub,
      show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, formalCos, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rw [pow_mul, neg_one_sq, one_pow, one_mul]
    · simp
  have hmul : (2 * formalCos - 1) * (2 * formalCos - 1)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_two_formalCos_sub_one]; exact one_ne_zero)
  have hinv_even : PowerSeries.rescale (-1 : ℚ) (2 * formalCos - 1)⁻¹ =
      (2 * formalCos - 1)⁻¹ := by
    have h1 := congrArg (PowerSeries.rescale (-1 : ℚ)) hmul
    rw [map_mul, map_one, heven] at h1
    have hcomm : PowerSeries.rescale (-1 : ℚ) (2 * formalCos - 1)⁻¹ * (2 * formalCos - 1) = 1 :=
      (mul_comm _ _).trans h1
    exact (PowerSeries.eq_inv_iff_mul_eq_one
      (by rw [constantCoeff_two_formalCos_sub_one]; exact one_ne_zero)).mpr hcomm
  have hc := congrArg (PowerSeries.coeff (2 * k + 1)) hinv_even
  rw [PowerSeries.coeff_rescale, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hc
  linarith

/-- Recurrence for `R_j = eulerThirdNumber j`: `R_0 = 1` and
`R_{j+1} = -2 ∑_{k=0}^j (-1)^{j+1-k} C(2(j+1), 2k) R_k`. -/
theorem eulerThirdNumber_recurrence :
    eulerThirdNumber 0 = 1 ∧
      ∀ j : ℕ,
        eulerThirdNumber (j + 1) =
          -2 * ∑ k ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ (j + 1 - k) * (Nat.choose (2 * (j + 1)) (2 * k) : ℚ) *
              eulerThirdNumber k := by
  have hmul : (2 * formalCos - 1) * (2 * formalCos - 1)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_two_formalCos_sub_one]; exact one_ne_zero)
  refine ⟨?_, fun j => ?_⟩
  · unfold eulerThirdNumber
    rw [Nat.factorial_zero, Nat.cast_one, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv,
      constantCoeff_two_formalCos_sub_one, inv_one]
  · set M : ℕ := j + 1
    have hc := congrArg (PowerSeries.coeff (2 * M)) hmul
    rw [PowerSeries.coeff_one, if_neg (by omega : 2 * M ≠ 0), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    -- Keep only even second indices p = 2 * k (k = 0 .. M)
    have hsplit :
        ∑ i ∈ Finset.range (2 * M + 1),
            PowerSeries.coeff i (2 * formalCos - 1) *
              PowerSeries.coeff (2 * M - i) (2 * formalCos - 1)⁻¹ =
          ∑ k ∈ Finset.range (M + 1),
            PowerSeries.coeff (2 * (M - k)) (2 * formalCos - 1) *
              PowerSeries.coeff (2 * k) (2 * formalCos - 1)⁻¹ := by
      symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => 2 * (M - k)) ?_ ?_ ?_ ?_
      · intro k hk _; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      · intro k1 hk1 _ k2 hk2 _ h
        have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega
      · intro i hi hne
        have hi' := Finset.mem_range.mp hi
        rcases Nat.even_or_odd' (2 * M - i) with ⟨k, hk | hk⟩
        · have hkM : k ≤ M := by omega
          refine ⟨k, Finset.mem_range.mpr (by omega), ?_, by omega⟩
          rwa [show 2 * (M - k) = i by omega, ← hk]
        · exfalso; apply hne
          rw [hk, coeff_two_formalCos_sub_one_inv_odd, mul_zero]
      · intro k hk _
        have := Finset.mem_range.mp hk
        rw [show 2 * M - 2 * (M - k) = 2 * k by omega]
    rw [hsplit, Finset.sum_range_succ] at hc
    have hlast : PowerSeries.coeff (2 * (M - M)) (2 * formalCos - 1) = 1 := by
      rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_two_formalCos_sub_one]
    have hterm : ∀ k ∈ Finset.range M,
        PowerSeries.coeff (2 * (M - k)) (2 * formalCos - 1) =
          2 * (-1 : ℚ) ^ (M - k) / ((2 * (M - k)).factorial : ℚ) := by
      intro k hk
      have hpos : 2 * (M - k) ≠ 0 := by have := Finset.mem_range.mp hk; omega
      rw [map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_one, if_neg hpos, sub_zero, formalCos, PowerSeries.coeff_mk,
        if_pos (Nat.mul_mod_right 2 _),
        Nat.mul_div_cancel_left _ (by omega : 0 < 2), mul_div_assoc]
    rw [hlast, one_mul, Finset.sum_congr rfl fun k hk => by rw [hterm k hk]] at hc
    have hmul_fac := congrArg (((2 * M).factorial : ℚ) * ·) hc
    rw [mul_zero, mul_add, Finset.mul_sum] at hmul_fac
    have hrew : ∀ k ∈ Finset.range M,
        ((2 * M).factorial : ℚ) *
            (2 * (-1 : ℚ) ^ (M - k) / ((2 * (M - k)).factorial : ℚ) *
              PowerSeries.coeff (2 * k) (2 * formalCos - 1)⁻¹) =
          2 * ((-1 : ℚ) ^ (M - k) * (Nat.choose (2 * M) (2 * k) : ℚ) *
            eulerThirdNumber k) := by
      intro k hk
      have hle : 2 * k ≤ 2 * M := by have := Finset.mem_range.mp hk; omega
      have hch : (Nat.choose (2 * M) (2 * k) : ℚ) * ((2 * k).factorial : ℚ) *
          ((2 * (M - k)).factorial : ℚ) = ((2 * M).factorial : ℚ) := by
        rw [show 2 * (M - k) = 2 * M - 2 * k by omega]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hf1 : ((2 * (M - k)).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      unfold eulerThirdNumber
      rw [← hch]
      field_simp [hf1]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum] at hmul_fac
    change (2 : ℚ) * _ + eulerThirdNumber M = 0 at hmul_fac
    linarith

private lemma coeff_two_formalCosh_sub_one_inv (n : ℕ) :
    PowerSeries.coeff n (2 * formalCosh - 1)⁻¹ =
      if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) * eulerThirdNumber (n / 2) / (n.factorial : ℚ)
      else 0 := by
  let S : PowerSeries ℚ := PowerSeries.mk fun m =>
    if m % 2 = 0 then (-1 : ℚ) ^ (m / 2) * eulerThirdNumber (m / 2) / (m.factorial : ℚ) else 0
  suffices hS : (2 * formalCosh - 1)⁻¹ = S by
    simpa [S] using congrArg (PowerSeries.coeff n) hS
  symm
  refine (PowerSeries.eq_inv_iff_mul_eq_one
    (by rw [constantCoeff_two_formalCosh_sub_one]; exact one_ne_zero)).mpr ?_
  have hmul : (2 * formalCos - 1) * (2 * formalCos - 1)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_two_formalCos_sub_one]; exact one_ne_zero)
  ext m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hcm := congrArg (PowerSeries.coeff (2 * j)) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcm
    have hterm : ∀ i ∈ Finset.range (2 * j + 1),
        PowerSeries.coeff (2 * j - i) S * PowerSeries.coeff i (2 * formalCosh - 1) =
          (-1 : ℚ) ^ j *
            (PowerSeries.coeff i (2 * formalCos - 1) *
              PowerSeries.coeff (2 * j - i) (2 * formalCos - 1)⁻¹) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
      · have hrj : r ≤ j := by omega
        have hsub : 2 * j - 2 * r = 2 * (j - r) := by omega
        rw [hsub]
        have hS_val : PowerSeries.coeff (2 * (j - r)) S =
            (-1 : ℚ) ^ (j - r) * PowerSeries.coeff (2 * (j - r)) (2 * formalCos - 1)⁻¹ := by
          have hf : ((2 * (j - r)).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          simp only [S, PowerSeries.coeff_mk, Nat.mul_mod_right, ↓reduceIte,
            Nat.mul_div_cancel_left _ (by omega : 0 < 2), eulerThirdNumber]
          field_simp [hf]
        rw [hS_val]
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp [PowerSeries.coeff_zero_eq_constantCoeff,
            constantCoeff_two_formalCos_sub_one, constantCoeff_two_formalCosh_sub_one]
        · have hne : 2 * r ≠ 0 := by omega
          have hch : PowerSeries.coeff (2 * r) (2 * formalCosh - 1) =
              2 / ((2 * r).factorial : ℚ) := by
            rw [map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg hne, sub_zero, formalCosh,
              PowerSeries.coeff_mk, if_pos (Nat.mul_mod_right 2 _)]; ring
          have hcs : PowerSeries.coeff (2 * r) (2 * formalCos - 1) =
              2 * (-1 : ℚ) ^ r / ((2 * r).factorial : ℚ) := by
            rw [map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg hne, sub_zero, formalCos,
              PowerSeries.coeff_mk, if_pos (Nat.mul_mod_right 2 _),
              Nat.mul_div_cancel_left _ (by omega : 0 < 2), mul_div_assoc]
          have hpow : (-1 : ℚ) ^ j = (-1 : ℚ) ^ (j - r) * (-1 : ℚ) ^ r := by
            rw [← pow_add, show j - r + r = j by omega]
          have hrr : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by
            rw [← mul_pow, show (-1 : ℚ) * -1 = 1 by norm_num, one_pow]
          rw [hch, hcs, hpow]
          linear_combination
            (2 / ((2 * r).factorial : ℚ)) * (-1 : ℚ) ^ (j - r) *
              PowerSeries.coeff (2 * (j - r)) (2 * formalCos - 1)⁻¹ * (-hrr)
      · have hne : 2 * r + 1 ≠ 0 := by omega
        have hm : (2 * r + 1) % 2 ≠ 0 := by omega
        have hch : PowerSeries.coeff (2 * r + 1) (2 * formalCosh - 1) = 0 := by
          rw [map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_one, if_neg hne, sub_zero, formalCosh, PowerSeries.coeff_mk,
            if_neg hm, mul_zero]
        have hcs : PowerSeries.coeff (2 * r + 1) (2 * formalCos - 1) = 0 := by
          rw [map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_one, if_neg hne, sub_zero, formalCos, PowerSeries.coeff_mk,
            if_neg hm, mul_zero]
        rw [hch, hcs, mul_zero, zero_mul, mul_zero]
    have hswap :
        ∑ i ∈ Finset.range (2 * j + 1),
            PowerSeries.coeff i S * PowerSeries.coeff (2 * j - i) (2 * formalCosh - 1) =
          ∑ i ∈ Finset.range (2 * j + 1),
            PowerSeries.coeff (2 * j - i) S * PowerSeries.coeff i (2 * formalCosh - 1) := by
      rw [← Finset.sum_range_reflect
        (fun i => PowerSeries.coeff i S * PowerSeries.coeff (2 * j - i) (2 * formalCosh - 1))
        (2 * j + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ 2 * j := by have := Finset.mem_range.mp hi; omega
      rw [Nat.add_sub_cancel, Nat.sub_sub_self hi']
    rw [hswap, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hcm]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [show 2 * j ≠ 0 by omega]
  · rw [if_neg (by omega : 2 * j + 1 ≠ 0)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
    · have hne : 2 * j + 1 - 2 * r ≠ 0 := by omega
      have hm : (2 * j + 1 - 2 * r) % 2 ≠ 0 := by omega
      have hch : PowerSeries.coeff (2 * j + 1 - 2 * r) (2 * formalCosh - 1) = 0 := by
        rw [map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_one, if_neg hne, sub_zero, formalCosh, PowerSeries.coeff_mk,
          if_neg hm, mul_zero]
      rw [hch, mul_zero]
    · have hS0 : PowerSeries.coeff (R := ℚ) (2 * r + 1) S = 0 := by simp [S]
      rw [hS0, zero_mul]

private lemma two_formalCosh_sub_one_inv_eq_exp_ratio :
    (2 * formalCosh - 1)⁻¹ * (PowerSeries.exp ℚ ^ 3 + 1) =
      PowerSeries.exp ℚ + PowerSeries.exp ℚ ^ 2 := by
  have hc0 : PowerSeries.constantCoeff (2 * formalCosh - 1) ≠ 0 := by
    rw [constantCoeff_two_formalCosh_sub_one]; exact one_ne_zero
  suffices h : (2 * formalCosh - 1) * (PowerSeries.exp ℚ + PowerSeries.exp ℚ ^ 2) =
      PowerSeries.exp ℚ ^ 3 + 1 by
    calc
      (2 * formalCosh - 1)⁻¹ * (PowerSeries.exp ℚ ^ 3 + 1)
        = (2 * formalCosh - 1)⁻¹ * (2 * formalCosh - 1) *
            (PowerSeries.exp ℚ + PowerSeries.exp ℚ ^ 2) := by rw [mul_assoc, h]
      _ = PowerSeries.exp ℚ + PowerSeries.exp ℚ ^ 2 := by
            rw [PowerSeries.inv_mul_cancel _ hc0, one_mul]
  have hinv : PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) * PowerSeries.exp ℚ = 1 := by
    simpa using PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (-1) 1
  rw [two_mul_formalCosh]
  linear_combination (1 + PowerSeries.exp ℚ) * hinv

private lemma eulerThirdNumber_eq_bernoulli (j : ℕ) :
    (-1 : ℚ) ^ j * eulerThirdNumber j =
      -2 * (6 : ℚ) ^ (2 * j) / (2 * j + 1 : ℚ) *
        ((Polynomial.bernoulli (2 * j + 1)).eval (1 / 6 : ℚ) +
          (Polynomial.bernoulli (2 * j + 1)).eval (1 / 3 : ℚ)) := by
  let bgf : ℚ → PowerSeries ℚ := fun t =>
    PowerSeries.mk fun n => (1 / (n.factorial : ℚ)) * (Polynomial.bernoulli n).eval t
  have hbgf : ∀ (t : ℚ) (a : ℕ), (a : ℚ) = 6 * t →
      PowerSeries.rescale (6 : ℚ) (bgf t) * (PowerSeries.exp ℚ ^ 6 - 1) =
        6 • (PowerSeries.X * PowerSeries.exp ℚ ^ a) := by
    intro t a ha
    have h0 := congrArg (PowerSeries.rescale (6 : ℚ))
      (Polynomial.bernoulli_generating_function (A := ℚ) t)
    have hbgf_eq :
        (PowerSeries.mk fun n =>
          Polynomial.aeval t ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)) = bgf t := by
      ext n; simp [bgf, Polynomial.aeval_def]
    have hexp6 : PowerSeries.rescale (6 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ 6 := by
      simpa using (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) (6 : ℕ)).symm
    have hexpa : PowerSeries.rescale (6 : ℚ) (PowerSeries.rescale t (PowerSeries.exp ℚ)) =
        PowerSeries.exp ℚ ^ a := by
      ext n
      rw [PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_rescale,
        PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow, ← ha]
    have hX : PowerSeries.rescale (6 : ℚ) (PowerSeries.X : PowerSeries ℚ) =
        6 • (PowerSeries.X : PowerSeries ℚ) := by
      ext n
      rw [PowerSeries.coeff_rescale, map_nsmul, nsmul_eq_mul, PowerSeries.coeff_X]
      split_ifs with h
      · subst h; norm_num
      · simp
    rw [hbgf_eq, map_mul, map_sub, map_one, hexp6, map_mul, hexpa, hX, smul_mul_assoc] at h0
    exact h0
  have h1 := hbgf (1 / 6) 1 (by norm_num)
  have h2 := hbgf (1 / 3) 2 (by norm_num)
  have h4 := hbgf (2 / 3) 4 (by norm_num)
  have h5 := hbgf (5 / 6) 5 (by norm_num)
  set S : PowerSeries ℚ :=
    PowerSeries.rescale 6 (bgf (1 / 6) + bgf (1 / 3) - bgf (2 / 3) - bgf (5 / 6))
  have hS_mul : S * (PowerSeries.exp ℚ ^ 6 - 1) =
      -(6 • (PowerSeries.X * (2 * formalCosh - 1)⁻¹)) * (PowerSeries.exp ℚ ^ 6 - 1) := by
    have hsum : S * (PowerSeries.exp ℚ ^ 6 - 1) =
        6 • (PowerSeries.X *
          (PowerSeries.exp ℚ + PowerSeries.exp ℚ ^ 2 -
            PowerSeries.exp ℚ ^ 4 - PowerSeries.exp ℚ ^ 5)) := by
      rw [pow_one] at h1
      dsimp only [S]
      rw [map_sub, map_sub, map_add, sub_mul, sub_mul, add_mul, h1, h2, h4, h5,
        ← smul_add, ← smul_sub, ← smul_sub, ← mul_add, ← mul_sub, ← mul_sub]
    have hrat :
        (2 * formalCosh - 1)⁻¹ * (PowerSeries.exp ℚ ^ 6 - 1) =
          -(PowerSeries.exp ℚ + PowerSeries.exp ℚ ^ 2 -
            PowerSeries.exp ℚ ^ 4 - PowerSeries.exp ℚ ^ 5) := by
      set e : PowerSeries ℚ := PowerSeries.exp ℚ
      have hfac : e ^ 6 - 1 = (e ^ 3 + 1) * (e ^ 3 - 1) := by ring
      rw [hfac, ← mul_assoc, two_formalCosh_sub_one_inv_eq_exp_ratio]
      ring
    rw [hsum, neg_mul, smul_mul_assoc, mul_assoc, hrat, mul_neg, smul_neg, neg_neg]
  have hne : PowerSeries.exp ℚ ^ 6 - 1 ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    rw [map_sub, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_one] at hc
    simp at hc
  have hS_eq : S = -(6 • (PowerSeries.X * (2 * formalCosh - 1)⁻¹)) :=
    mul_right_cancel₀ hne hS_mul
  have hc := congrArg (PowerSeries.coeff (2 * j + 1)) hS_eq
  rw [map_neg, map_nsmul, nsmul_eq_mul, PowerSeries.coeff_succ_X_mul,
    coeff_two_formalCosh_sub_one_inv] at hc
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at hc
  have hsym5 : (Polynomial.bernoulli (2 * j + 1)).eval (5 / 6 : ℚ) =
      -(Polynomial.bernoulli (2 * j + 1)).eval (1 / 6 : ℚ) := by
    have h := Polynomial.bernoulli_eval_one_sub (2 * j + 1) (1 / 6 : ℚ)
    rw [show (1 : ℚ) - 1 / 6 = 5 / 6 by norm_num, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one, neg_one_mul] at h
    exact h
  have hsym4 : (Polynomial.bernoulli (2 * j + 1)).eval (2 / 3 : ℚ) =
      -(Polynomial.bernoulli (2 * j + 1)).eval (1 / 3 : ℚ) := by
    have h := Polynomial.bernoulli_eval_one_sub (2 * j + 1) (1 / 3 : ℚ)
    rw [show (1 : ℚ) - 1 / 3 = 2 / 3 by norm_num, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one, neg_one_mul] at h
    exact h
  simp only [S, PowerSeries.coeff_rescale, map_sub, map_add, bgf, PowerSeries.coeff_mk,
    hsym4, hsym5] at hc
  have hf2j : ((2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2j1 : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  have hfac_succ : ((2 * j + 1).factorial : ℚ) = (2 * (j : ℚ) + 1) * ((2 * j).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow6 : (6 : ℚ) ^ (2 * j + 1) = 6 * (6 : ℚ) ^ (2 * j) := by rw [pow_succ]; ring
  rw [hfac_succ, hpow6] at hc
  field_simp [hf2j, h2j1] at hc ⊢
  linarith
/-! ### Zagier's Euler--Maclaurin asymptotic and closed form for `a(m)` -/

private noncomputable def gaussFun (u x : ℝ) : ℝ :=
  Real.exp (-u * x ^ 2)

private lemma gaussFun_contDiff (u : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gaussFun u) := by
  unfold gaussFun
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))

private lemma iteratedDeriv_gaussFun_scaling {u : ℝ} (hu : 0 < u) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (gaussFun u) x =
        Real.sqrt u ^ k * iteratedDeriv k (gaussFun 1) (Real.sqrt u * x) := by
  intro k
  induction k with
  | zero =>
    intro x
    simp [gaussFun, mul_pow, Real.sq_sqrt hu.le, ← mul_assoc]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, show iteratedDeriv k (gaussFun u) =
        fun y => Real.sqrt u ^ k * iteratedDeriv k (gaussFun 1) (Real.sqrt u * y) from funext ih]
    have hd : DifferentiableAt ℝ (iteratedDeriv k (gaussFun 1)) (Real.sqrt u * x) :=
      ((gaussFun_contDiff 1).differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _))).differentiableAt
    have hcomp : HasDerivAt
        (fun y => Real.sqrt u ^ k * iteratedDeriv k (gaussFun 1) (Real.sqrt u * y))
        (Real.sqrt u ^ k * (deriv (iteratedDeriv k (gaussFun 1)) (Real.sqrt u * x) * Real.sqrt u))
        x := by
      have hlin : HasDerivAt (fun y : ℝ => Real.sqrt u * y) (Real.sqrt u) x := by
        have h0 := (hasDerivAt_id x).const_mul (Real.sqrt u)
        rw [mul_one] at h0; exact h0
      exact (hd.hasDerivAt.comp x hlin).const_mul _
    rw [hcomp.deriv, ← iteratedDeriv_succ, pow_succ]
    ring

private lemma iteratedDeriv_gaussFun_one_eq_hermite (k : ℕ) :
    ∃ P : Polynomial ℝ,
      (∀ x : ℝ, iteratedDeriv k (gaussFun 1) x = P.eval x * Real.exp (-x ^ 2)) ∧
      (∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ k * P.eval x) := by
  induction k with
  | zero =>
    refine ⟨1, fun x => by simp [gaussFun], fun x => by simp⟩
  | succ k ih =>
    obtain ⟨P, hP, hpar⟩ := ih
    refine ⟨Polynomial.derivative P - 2 * Polynomial.X * P, fun x => ?_, fun x => ?_⟩
    · rw [iteratedDeriv_succ, show iteratedDeriv k (gaussFun 1) =
          fun y => P.eval y * Real.exp (-y ^ 2) from funext hP]
      have hd1 : HasDerivAt (fun y => P.eval y) ((Polynomial.derivative P).eval x) x :=
        P.hasDerivAt x
      have hd2 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2))
          (Real.exp (-x ^ 2) * -(((2 : ℕ) : ℝ) * x ^ (2 - 1))) x :=
        ((hasDerivAt_pow 2 x).neg).exp
      rw [show (fun y => P.eval y * Real.exp (-y ^ 2)) =
        (fun y => P.eval y) * (fun y => Real.exp (-y ^ 2)) from rfl, (hd1.mul hd2).deriv]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      ring
    · have hderiv : (Polynomial.derivative P).eval (-x) =
          -(-1 : ℝ) ^ k * (Polynomial.derivative P).eval x := by
        have h1 : HasDerivAt (fun y => P.eval (-y))
            ((Polynomial.derivative P).eval (-x) * (-1)) x :=
          (P.hasDerivAt (-x)).comp x (hasDerivAt_id x).neg
        have h2 : HasDerivAt (fun y => (-1 : ℝ) ^ k * P.eval y)
            ((-1 : ℝ) ^ k * (Polynomial.derivative P).eval x) x :=
          (P.hasDerivAt x).const_mul _
        have heq : (Polynomial.derivative P).eval (-x) * (-1) =
            (-1 : ℝ) ^ k * (Polynomial.derivative P).eval x := by
          rw [← h1.deriv, show (fun y => P.eval (-y)) = fun y => (-1 : ℝ) ^ k * P.eval y
            from funext hpar, h2.deriv]
        linarith
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, hderiv, hpar, pow_succ]
      ring

private lemma iteratedDeriv_gaussFun_one_zero (k : ℕ) :
    iteratedDeriv k (gaussFun 1) 0 =
      if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * ((k.factorial : ℝ) / ((k / 2).factorial : ℝ))
      else 0 := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    -- Unique recurrence via P_{k+2}(0) = -2*(k+1)*P_k(0)! Prove directly from (d/dx)(x*f) +
    -- 2*x^2*f:
    have hrec : ∀ m : ℕ,
        iteratedDeriv (m + 2) (gaussFun 1) 0 =
          -2 * ((m + 1 : ℕ) : ℝ) * iteratedDeriv m (gaussFun 1) 0 := by
      intro m
      have hfirst : deriv (gaussFun 1) = fun x => -2 * x * gaussFun 1 x := by
        ext x
        unfold gaussFun
        have hd : HasDerivAt (fun y : ℝ => Real.exp (-1 * y ^ 2))
            (Real.exp (-1 * x ^ 2) * (-1 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)))) x :=
          (((hasDerivAt_pow 2 x).const_mul (-1)).exp)
        rw [hd.deriv]; ring
      rw [show m + 2 = (m + 1) + 1 by omega, iteratedDeriv_succ', hfirst]
      have hleib : ∀ (n : ℕ) (x : ℝ),
          iteratedDeriv n (fun y => -2 * y * gaussFun 1 y) x =
            -2 * x * iteratedDeriv n (gaussFun 1) x -
              2 * (n : ℝ) * iteratedDeriv (n - 1) (gaussFun 1) x := by
        intro n
        induction n with
        | zero => intro x; simp
        | succ n ihn =>
          intro x
          rw [iteratedDeriv_succ, show iteratedDeriv n (fun y => -2 * y * gaussFun 1 y) = _
            from funext ihn]
          rcases n with _ | n
          · simp only [Nat.cast_zero, iteratedDeriv_zero, Nat.add_sub_cancel]
            have hd : HasDerivAt (fun y => -2 * y * gaussFun 1 y)
                (-2 * 1 * gaussFun 1 x + (-2 * x) * deriv (gaussFun 1) x) x :=
              ((hasDerivAt_id x).const_mul (-2)).mul
                ((gaussFun_contDiff 1).differentiable
                  (ne_of_gt (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (0 : ℕ)))
                    )).differentiableAt.hasDerivAt
            simp only [mul_zero, zero_mul, sub_zero]
            rw [hd.deriv, zero_add, Nat.cast_one, ← iteratedDeriv_one]; ring
          · simp only [Nat.add_sub_cancel]
            have hd1 : HasDerivAt (fun y => -2 * y * iteratedDeriv (n + 1) (gaussFun 1) y)
                (-2 * iteratedDeriv (n + 1) (gaussFun 1) x +
                  (-2 * x) * iteratedDeriv (n + 2) (gaussFun 1) x) x := by
              have hdg := (((gaussFun_contDiff 1).differentiable_iteratedDeriv (n + 1)
                (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (n + 1 : ℕ)))) x).hasDerivAt
              rw [← iteratedDeriv_succ] at hdg
              simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (-2)).fun_mul hdg
            have hd2 : HasDerivAt
                (fun y => 2 * ((n + 1 : ℕ) : ℝ) * iteratedDeriv n (gaussFun 1) y)
                (2 * ((n + 1 : ℕ) : ℝ) * iteratedDeriv (n + 1) (gaussFun 1) x) x := by
              have hdg := (((gaussFun_contDiff 1).differentiable_iteratedDeriv n
                (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (n : ℕ)))) x).hasDerivAt
              rw [← iteratedDeriv_succ] at hdg
              exact hdg.const_mul _
            have hsub := (hd1.sub hd2).deriv
            change deriv (fun y => -2 * y * iteratedDeriv (n + 1) (gaussFun 1) y -
              2 * ((n + 1 : ℕ) : ℝ) * iteratedDeriv n (gaussFun 1) y) x = _ at hsub
            rw [hsub, show n + 1 + 1 = n + 2 by omega]; push_cast; ring
      rw [hleib (m + 1) 0, Nat.add_sub_cancel]; ring
    induction j with
    | zero => simp [gaussFun]
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, hrec (2 * j), ih,
        show (2 * j + 2).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring,
        Nat.factorial_succ, pow_succ]
      have hfj : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hfj' : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      push_cast
      field_simp [hfj, hfj']
  · have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
    rw [if_neg hodd]
    obtain ⟨P, hP, hpar⟩ := iteratedDeriv_gaussFun_one_eq_hermite (2 * j + 1)
    have h0 := hpar 0
    rw [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at h0
    have hp0 : P.eval 0 = 0 := by linarith
    simp [hP 0, hp0]

private lemma iteratedDeriv_gaussFun_one_integrable (k : ℕ) :
    MeasureTheory.IntegrableOn (fun x => |iteratedDeriv k (gaussFun 1) x|) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨P, hP, _⟩ := iteratedDeriv_gaussFun_one_eq_hermite k
  set Csum : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (i.factorial : ℝ) * Real.exp 1
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => Csum * Real.exp (-x)) (Set.Ioi 0) := by
    have hexp_int : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) :=
      by simpa only [neg_one_mul] using exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1)
    exact hexp_int.const_mul Csum
  refine hdom.mono' ?_ ?_
  · exact (((gaussFun_contDiff 1).continuous_iteratedDeriv k
    (WithTop.coe_le_coe.mpr le_top)).abs).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_eq_abs, abs_abs, hP x, abs_mul, abs_of_pos (Real.exp_pos _),
      Polynomial.eval_eq_sum_range]
    calc
      |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i| * Real.exp (-x ^ 2)
        ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * x ^ i) * Real.exp (-x ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_pow, abs_of_nonneg hx0]
      _ = ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (x ^ i * Real.exp (-x ^ 2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * ((i.factorial : ℝ) * Real.exp 1 * Real.exp (-x)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hxd : x ^ i ≤ (i.factorial : ℝ) * Real.exp x := by
            have h := Real.pow_div_factorial_le_exp x hx0 i
            have hf : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
            rwa [div_le_iff₀ hf, mul_comm] at h
          calc
            x ^ i * Real.exp (-x ^ 2)
              ≤ (i.factorial : ℝ) * Real.exp x * Real.exp (-x ^ 2) :=
                mul_le_mul_of_nonneg_right hxd (Real.exp_pos _).le
            _ = (i.factorial : ℝ) * Real.exp (x + -x ^ 2) := by rw [mul_assoc, ← Real.exp_add]
            _ ≤ (i.factorial : ℝ) * Real.exp (1 + -x) :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by linarith [sq_nonneg (x - 1)])) (Nat.cast_nonneg _)
            _ = (i.factorial : ℝ) * Real.exp 1 * Real.exp (-x) := by
                rw [mul_assoc, ← Real.exp_add]
      _ = Csum * Real.exp (-x) := by
          simp only [Csum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring

private lemma iteratedDeriv_gaussFun_tendsto_zero {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Filter.Tendsto (fun x => iteratedDeriv k (gaussFun u) x) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun y : ℝ => iteratedDeriv k (gaussFun 1) y)
      Filter.atTop (nhds 0) := by
    obtain ⟨P, hP, _⟩ := iteratedDeriv_gaussFun_one_eq_hermite k
    set Csum : ℝ :=
      ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (i.factorial : ℝ) * Real.exp 1
    refine squeeze_zero_norm' ?_
      (by simpa using
        (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul Csum)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx0
    rw [Real.norm_eq_abs, hP x, abs_mul, abs_of_pos (Real.exp_pos _),
      Polynomial.eval_eq_sum_range]
    calc
      |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i| * Real.exp (-x ^ 2)
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (x ^ i * Real.exp (-x ^ 2)) := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_pow, abs_of_nonneg hx0]
      _ ≤ Csum * Real.exp (-x) := by
          simp only [Csum, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_assoc |P.coeff i|, mul_assoc |P.coeff i|]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hxd : x ^ i ≤ (i.factorial : ℝ) * Real.exp x := by
            have h := Real.pow_div_factorial_le_exp x hx0 i
            have hf : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
            rwa [div_le_iff₀ hf, mul_comm] at h
          calc
            x ^ i * Real.exp (-x ^ 2)
              ≤ (i.factorial : ℝ) * Real.exp x * Real.exp (-x ^ 2) :=
                mul_le_mul_of_nonneg_right hxd (Real.exp_pos _).le
            _ = (i.factorial : ℝ) * Real.exp (x + -x ^ 2) := by rw [mul_assoc, ← Real.exp_add]
            _ ≤ (i.factorial : ℝ) * Real.exp (1 + -x) :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by linarith [sq_nonneg (x - 1)])) (Nat.cast_nonneg _)
            _ = (i.factorial : ℝ) * Real.exp 1 * Real.exp (-x) := by
                rw [mul_assoc, ← Real.exp_add]
  have hsc : (fun x => iteratedDeriv k (gaussFun u) x) =
      fun x => Real.sqrt u ^ k * iteratedDeriv k (gaussFun 1) (Real.sqrt u * x) :=
    funext (iteratedDeriv_gaussFun_scaling hu k)
  rw [hsc]
  simpa using (h1.comp
    (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hu) Filter.tendsto_id)).const_mul
    (Real.sqrt u ^ k)

private noncomputable def bpolyReal (k : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.bernoulli k).map (algebraMap ℚ ℝ)).eval x

private lemma hasDerivAt_bpolyReal (k : ℕ) (x : ℝ) :
    HasDerivAt (bpolyReal (k + 1)) (((k + 1 : ℕ) : ℝ) * bpolyReal k x) x := by
  unfold bpolyReal
  have hd := ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℝ)).hasDerivAt x
  have hcast : ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℝ)).derivative.eval x =
      ((k + 1 : ℕ) : ℝ) * ((Polynomial.bernoulli k).map (algebraMap ℚ ℝ)).eval x := by
    rw [Polynomial.derivative_map, Polynomial.derivative_bernoulli_add_one]
    simp [add_mul]
  rwa [hcast] at hd

private lemma bpolyReal_one_eq_zero_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    bpolyReal k 1 = bpolyReal k 0 := by
  have hc : ∀ q : ℚ, bpolyReal k (q : ℝ) =
      ((Polynomial.eval q (Polynomial.bernoulli k) : ℚ) : ℝ) := fun q => by
    rw [bpolyReal, Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) _
  have h := Polynomial.bernoulli_eval_one_add k (0 : ℚ)
  rw [add_zero, zero_pow (by omega : k - 1 ≠ 0), mul_zero, add_zero] at h
  rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num,
    hc 1, hc 0, h]

private noncomputable def emKernel (k : ℕ) (ta t : ℝ) : ℝ :=
  (if t < ta then bpolyReal k (t - ta + 1) else bpolyReal k (t - ta)) / (k.factorial : ℝ)

private lemma euler_maclaurin_unit_cell (K : ℕ) {ta : ℝ} (hta0 : 0 < ta) (hta1 : ta < 1)
    (h : ℝ → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    h ta - ∫ t in (0 : ℝ)..1, h t =
      (∑ k ∈ Finset.Icc 1 (2 * K + 1),
        (-1 : ℝ) ^ k * (bpolyReal k (1 - ta) / (k.factorial : ℝ)) *
          (iteratedDeriv (k - 1) h 1 - iteratedDeriv (k - 1) h 0)) +
      (∫ t in (0 : ℝ)..1, emKernel (2 * K + 1) ta t * iteratedDeriv (2 * K + 1) h t) := by
  let Ik : ℕ → ℝ := fun k =>
    (∫ t in (0 : ℝ)..ta, (bpolyReal k (t - ta + 1) / (k.factorial : ℝ)) * iteratedDeriv k h t) +
      (∫ t in ta..1, (bpolyReal k (t - ta) / (k.factorial : ℝ)) * iteratedDeriv k h t)
  have hibp : ∀ (a b c : ℝ) (k : ℕ),
      (∫ t in a..b, (bpolyReal k (t + c) / (k.factorial : ℝ)) * iteratedDeriv k h t) =
        (bpolyReal (k + 1) (b + c) / ((k + 1).factorial : ℝ)) * iteratedDeriv k h b -
          (bpolyReal (k + 1) (a + c) / ((k + 1).factorial : ℝ)) * iteratedDeriv k h a -
          (∫ t in a..b,
            (bpolyReal (k + 1) (t + c) / ((k + 1).factorial : ℝ)) *
              iteratedDeriv (k + 1) h t) := by
    intro a b c k
    let u : ℝ → ℝ := fun t => bpolyReal (k + 1) (t + c) / ((k + 1).factorial : ℝ)
    let v : ℝ → ℝ := iteratedDeriv k h
    have hdu : ∀ t, HasDerivAt u (bpolyReal k (t + c) / (k.factorial : ℝ)) t := by
      intro t
      have h1 : HasDerivAt (fun s => bpolyReal (k + 1) (s + c))
          (((k + 1 : ℕ) : ℝ) * bpolyReal k (t + c)) t := by
        simpa [Function.comp_def] using (hasDerivAt_bpolyReal k (t +
          c)).comp t ((hasDerivAt_id t).add_const c)
      have h2 := h1.div_const ((k + 1).factorial : ℝ)
      have hfk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hdiv : ((k + 1 : ℕ) : ℝ) * bpolyReal k (t + c) / ((k + 1).factorial : ℝ) =
          bpolyReal k (t + c) / (k.factorial : ℝ) := by
        rw [hfac, mul_div_mul_left _ _ hfk]
      rw [hdiv] at h2; exact h2
    have hdv : ∀ t, HasDerivAt v (iteratedDeriv (k + 1) h t) t := by
      intro t
      have hd := ((hh.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))) t).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    have hcu : Continuous fun t => bpolyReal k (t + c) / (k.factorial : ℝ) :=
      (((Polynomial.map _ _).continuous.comp (continuous_id.add continuous_const)).div_const _)
    have hcv : Continuous (iteratedDeriv (k + 1) h) :=
      hh.continuous_iteratedDeriv (k + 1) (WithTop.coe_le_coe.mpr le_top)
    have hftc' := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (fun t _ => hdu t) (fun t _ => hdv t)
      (hcu.intervalIntegrable a b) (hcv.intervalIntegrable a b)
    linear_combination hftc'
  have hI1 : Ik 1 = h ta - (∫ t in (0 : ℝ)..1, h t) +
      (bpolyReal 1 (1 - ta) / ((1 : ℕ).factorial : ℝ)) * (iteratedDeriv 0 h 1 -
        iteratedDeriv 0 h 0) := by
    have hb1 : ∀ s : ℝ, bpolyReal 1 s = s - 1 / 2 := fun s => by
      simp [bpolyReal, Polynomial.bernoulli_one]
    have h1 : (∫ t in (0 : ℝ)..ta,
        (bpolyReal 1 (t - ta + 1) / ((1 : ℕ).factorial : ℝ)) * iteratedDeriv 1 h t) =
        (1 / 2) * h ta - (1 / 2 - ta) * h 0 - ∫ t in (0 : ℝ)..ta, h t := by
      have hdu : ∀ t : ℝ, HasDerivAt (fun s => s - ta + 1 / 2) 1 t := fun t => by
        simpa using ((hasDerivAt_id t).sub_const ta).add_const (1 / 2 : ℝ)
      have hdv : ∀ t : ℝ, HasDerivAt h (iteratedDeriv 1 h t) t := fun t => by
        rw [iteratedDeriv_one]; exact (hh.differentiable (ne_of_gt
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (0 : ℕ))))).differentiableAt.hasDerivAt
      have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := ta)
        (fun t _ => hdu t) (fun t _ => hdv t) (continuous_const.intervalIntegrable 0 ta)
        ((hh.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable 0 ta)
      simp only [Nat.factorial_one, Nat.cast_one, div_one, hb1]
      have hsub : ∀ s : ℝ, s - ta + 1 - 1 / 2 = s - ta + 1 / 2 := fun _ => by ring
      simp_rw [hsub]
      simp only [one_mul] at heq; rw [heq]; linarith
    have h2 : (∫ t in ta..1,
      (bpolyReal 1 (t - ta) / ((1 : ℕ).factorial : ℝ)) * iteratedDeriv 1 h t) =
        (1 / 2 - ta) * h 1 + (1 / 2) * h ta - ∫ t in ta..1, h t := by
      have hdu : ∀ t : ℝ, HasDerivAt (fun s => s - ta - 1 / 2) 1 t := fun t => by
        simpa using ((hasDerivAt_id t).sub_const ta).sub_const (1 / 2 : ℝ)
      have hdv : ∀ t : ℝ, HasDerivAt h (iteratedDeriv 1 h t) t := fun t => by
        rw [iteratedDeriv_one]; exact (hh.differentiable (ne_of_gt
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (0 : ℕ))))).differentiableAt.hasDerivAt
      have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := ta) (b := 1)
        (fun t _ => hdu t) (fun t _ => hdv t) (continuous_const.intervalIntegrable ta 1)
        ((hh.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable ta 1)
      simp only [Nat.factorial_one, Nat.cast_one, div_one, hb1]
      simp only [one_mul] at heq; rw [heq]; linarith
    have hadd_int : (∫ t in (0 : ℝ)..ta, h t) + (∫ t in ta..1, h t) = ∫ t in (0 : ℝ)..1, h t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hh.continuous.intervalIntegrable _ _) (hh.continuous.intervalIntegrable _ _)
    dsimp only [Ik]
    rw [h1, h2]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, hb1, iteratedDeriv_zero]
    linear_combination -hadd_int
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Ik k = (bpolyReal (k + 1) (1 - ta) / ((k + 1).factorial : ℝ)) *
          (iteratedDeriv k h 1 - iteratedDeriv k h 0) - Ik (k + 1) := by
    intro k hk
    have ha := hibp 0 ta (1 - ta) k
    have hb := hibp ta 1 (-ta) k
    have hs1 : ∀ t : ℝ, t + (1 - ta) = t - ta + 1 := fun _ => by ring
    have hs2 : ∀ t : ℝ, t + -ta = t - ta := fun _ => by ring
    simp_rw [hs1] at ha; simp_rw [hs2] at hb
    simp only [Ik, ha, hb, sub_self, zero_add, zero_sub]
    have hend : bpolyReal (k + 1) 1 = bpolyReal (k + 1) 0 :=
      bpolyReal_one_eq_zero_of_ge_two (by omega)
    rw [hend, show -ta + 1 = 1 - ta by ring]
    ring
  have hind : ∀ M : ℕ, 1 ≤ M →
      h ta - (∫ t in (0 : ℝ)..1, h t) =
        (∑ k ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ k * (bpolyReal k (1 - ta) / (k.factorial : ℝ)) *
            (iteratedDeriv (k - 1) h 1 - iteratedDeriv (k - 1) h 0)) +
          (-1 : ℝ) ^ (M - 1) * Ik M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, tsub_self, pow_one, pow_zero, one_mul]
      linear_combination -hI1
    | succ m hm ih =>
      have hpow : (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m - 1) := by
        rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; norm_num
      have hpow2 : (-1 : ℝ) ^ m = -(-1 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, hstep m hm,
        Nat.add_sub_cancel, hpow, hpow2]
      ring
  have hfin := hind (2 * K + 1) (by omega)
  rw [Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow, one_mul] at hfin
  refine hfin.trans ?_
  congr 1
  -- Match Ik (2 * K + 1) with ∫_0^1 emKernel (2 * K + 1) ta t * iteratedDeriv (2 * K + 1) h t
  set m : ℕ := 2 * K + 1
  have hci1 : IntervalIntegrable
      (fun t => emKernel m ta t * iteratedDeriv m h t) MeasureTheory.volume 0 ta := by
    have hcont : Continuous
        (fun t => (bpolyReal m (t - ta + 1) / (m.factorial : ℝ)) * iteratedDeriv m h t) :=
      (((Polynomial.map _ _).continuous.comp
        ((continuous_id.sub continuous_const).add continuous_const)).div_const _).mul
        (hh.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top))
    refine (hcont.intervalIntegrable _ _).congr_ae ?_
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ ta :=
      MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton ta)
    filter_upwards [MeasureTheory.ae_restrict_of_ae hne,
      MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht ht_mem
    rw [Set.uIoc_of_le hta0.le] at ht_mem
    simp [emKernel, lt_of_le_of_ne ht_mem.2 ht]
  have hci2 : IntervalIntegrable
      (fun t => emKernel m ta t * iteratedDeriv m h t) MeasureTheory.volume ta 1 := by
    have hcont : Continuous
        (fun t => (bpolyReal m (t - ta) / (m.factorial : ℝ)) * iteratedDeriv m h t) :=
      (((Polynomial.map _ _).continuous.comp
        (continuous_id.sub continuous_const)).div_const _).mul
        (hh.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top))
    refine (hcont.intervalIntegrable _ _).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hta1.le] at ht
    have hge : ¬ t < ta := not_lt.mpr ht.1.le
    simp [emKernel, hge]
  rw [← intervalIntegral.integral_add_adjacent_intervals hci1 hci2]
  simp only [Ik]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ ta :=
      MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton ta)
    filter_upwards [hne] with t ht ht_mem
    rw [Set.uIoc_of_le hta0.le] at ht_mem
    have hlt : t < ta := lt_of_le_of_ne ht_mem.2 ht
    simp [emKernel, hlt]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht_mem
    rw [Set.uIoc_of_le hta1.le] at ht_mem
    have hge : ¬ t < ta := not_lt.mpr ht_mem.1.le
    simp [emKernel, hge]

private lemma psi6_theta_asymptotic (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      |(∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u)) -
          ∑ j ∈ Finset.range (M + 1), (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ)| ≤
        C * u ^ (M + 1) := by
  set K : ℕ := M + 1
  set m : ℕ := 2 * K + 1
  -- Uniform bound on |emKernel m ta t| for all ta ∈ (0, 1) and t ∈ [0, 1]
  obtain ⟨Bker, hBker⟩ :
      ∃ B : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, |bpolyReal m s / (m.factorial : ℝ)| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((((Polynomial.bernoulli m).map (algebraMap ℚ ℝ)).continuous.div_const
        (m.factorial : ℝ)).continuousOn)
    exact ⟨max B 0, fun s hs => (Real.norm_eq_abs _ ▸ hB s hs).trans (le_max_left _ _)⟩
  have hBker0 : 0 ≤ Bker := (abs_nonneg _).trans (hBker 0 ⟨le_rfl, zero_le_one⟩)
  have hker_le : ∀ ta ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |emKernel m ta t| ≤ Bker := by
    intro ta hta t ht
    unfold emKernel
    split_ifs with hlt
    · exact hBker (t - ta + 1) ⟨by linarith [ht.1, hta.2], by linarith [hlt]⟩
    · exact hBker (t - ta) ⟨by linarith [hlt], by linarith [ht.2, hta.1]⟩
  set I1 : ℝ := ∫ y in Set.Ioi (0 : ℝ), |iteratedDeriv m (gaussFun 1) y|
  have hI1_nonneg : 0 ≤ I1 := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    abs_nonneg _
  refine ⟨4 * (6 : ℝ) ^ (2 * K) * Bker * I1 + |(eulerThirdNumber K : ℝ)| / (K.factorial : ℝ),
    by positivity, fun u hu _ => ?_⟩
  have hcell : ∀ (a : ℕ), 1 ≤ a → a ≤ 5 → ∀ N : ℕ,
      (∑ n ∈ Finset.range N, gaussFun u (6 * (n : ℝ) + (a : ℝ))) -
          (1 / 6 : ℝ) * (∫ x in (0 : ℝ)..(6 * (N : ℝ)), gaussFun u x) =
        (∑ k ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
            (bpolyReal k (1 - (a : ℝ) / 6) / (k.factorial : ℝ)) *
            (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
              iteratedDeriv (k - 1) (gaussFun u) 0)) +
          (6 : ℝ) ^ m * ∑ n ∈ Finset.range N,
            ∫ t in (0 : ℝ)..1,
              emKernel m ((a : ℝ) / 6) t *
                iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t)) := by
    intro a ha1 ha5 N
    have hta0 : (0 : ℝ) < (a : ℝ) / 6 := by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      linarith
    have hta1 : (a : ℝ) / 6 < 1 := by
      have : (a : ℝ) ≤ 5 := by exact_mod_cast ha5
      linarith
    have hiter_shift : ∀ (n d : ℕ) (t : ℝ),
        iteratedDeriv d (fun s => gaussFun u (6 * ((n : ℝ) + s))) t =
          (6 : ℝ) ^ d * iteratedDeriv d (gaussFun u) (6 * ((n : ℝ) + t)) := by
      intro n d
      induction d with
      | zero => intro t; simp
      | succ d ihd =>
        intro t
        rw [iteratedDeriv_succ, show iteratedDeriv d (fun s => gaussFun u (6 * ((n : ℝ) + s))) = _
          from funext ihd]
        have hdg := (((gaussFun_contDiff u).differentiable_iteratedDeriv d
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top d))) (6 * ((n : ℝ) + t))).hasDerivAt
        rw [← iteratedDeriv_succ] at hdg
        have hlin : HasDerivAt (fun s : ℝ => 6 * ((n : ℝ) + s)) 6 t := by
          simpa using ((hasDerivAt_id t).const_add (n : ℝ)).const_mul (6 : ℝ)
        have hdd : HasDerivAt
            (fun x => (6 : ℝ) ^ d * iteratedDeriv d (gaussFun u) (6 * ((n : ℝ) + x)))
            ((6 : ℝ) ^ d * (iteratedDeriv (d + 1) (gaussFun u) (6 * ((n : ℝ) + t)) * 6)) t :=
          (hdg.comp t hlin).const_mul ((6 : ℝ) ^ d)
        rw [hdd.deriv, pow_succ]
        ring
    induction N with
    | zero => simp
    | succ N ih =>
      have hn_cont : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => gaussFun u (6 * ((N : ℝ) + s))) :=
        (gaussFun_contDiff u).comp (contDiff_const.mul (contDiff_const.add contDiff_id))
      have hunit := euler_maclaurin_unit_cell K hta0 hta1 _ hn_cont
      have heval : gaussFun u (6 * ((N : ℝ) + (a : ℝ) / 6)) =
          gaussFun u (6 * (N : ℝ) + (a : ℝ)) := by congr 1; ring
      have hint_sc : (∫ t in (0 : ℝ)..1, gaussFun u (6 * ((N : ℝ) + t))) =
          (1 / 6 : ℝ) * ∫ x in (6 * (N : ℝ))..(6 * ((N + 1 : ℕ) : ℝ)), gaussFun u x := by
        have hsub := intervalIntegral.integral_comp_mul_left
          (fun x => gaussFun u (x + 6 * (N : ℝ))) (a := (0 : ℝ)) (b := 1) (by norm_num : (6 : ℝ) ≠
            0)
        have hsh := intervalIntegral.integral_comp_add_right (gaussFun u) (6 * (N : ℝ))
          (a := (0 : ℝ)) (b := 6)
        have harg : ∀ t : ℝ, 6 * ((N : ℝ) + t) = 6 * t + 6 * (N : ℝ) := fun _ => by ring
        simp_rw [harg]
        rw [hsub, smul_eq_mul, inv_eq_one_div, mul_zero, mul_one, hsh, zero_add]
        push_cast; congr 2; ring
      have hint_adj :
          (∫ x in (0 : ℝ)..(6 * (N : ℝ)), gaussFun u x) +
            (∫ x in (6 * (N : ℝ))..(6 * ((N + 1 : ℕ) : ℝ)), gaussFun u x) =
            ∫ x in (0 : ℝ)..(6 * ((N + 1 : ℕ) : ℝ)), gaussFun u x :=
        intervalIntegral.integral_add_adjacent_intervals
          ((gaussFun_contDiff u).continuous.intervalIntegrable _ _)
          ((gaussFun_contDiff u).continuous.intervalIntegrable _ _)
      have hrem_sc :
          (∫ t in (0 : ℝ)..1,
              emKernel m ((a : ℝ) / 6) t *
                iteratedDeriv m (fun s => gaussFun u (6 * ((N : ℝ) + s))) t) =
            (6 : ℝ) ^ m * ∫ t in (0 : ℝ)..1,
              emKernel m ((a : ℝ) / 6) t *
                iteratedDeriv m (gaussFun u) (6 * ((N : ℝ) + t)) := by
        simp_rw [hiter_shift N m, ← mul_assoc, mul_comm (emKernel _ _ _) ((6 : ℝ) ^ m), mul_assoc]
        exact intervalIntegral.integral_const_mul _ _
      have hsum_sc :
          (∑ k ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ k * (bpolyReal k (1 - (a : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (fun s => gaussFun u (6 * ((N : ℝ) + s))) 1 -
                  iteratedDeriv (k - 1) (fun s => gaussFun u (6 * ((N : ℝ) + s))) 0)) =
            ∑ k ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                (bpolyReal k (1 - (a : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * ((N + 1 : ℕ) : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hiter_shift N (k - 1) 1, hiter_shift N (k - 1) 0, add_zero]
        push_cast; ring
      rw [heval, hint_sc, hsum_sc, hrem_sc] at hunit
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add ((6 : ℝ) ^ m), ← hint_adj]
      have htel_sum :
          (∑ k ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                (bpolyReal k (1 - (a : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) 0)) +
            (∑ k ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                (bpolyReal k (1 - (a : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * ((N + 1 : ℕ) : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)))) =
            ∑ k ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                (bpolyReal k (1 - (a : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * ((N + 1 : ℕ) : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linear_combination ih + hunit + htel_sum
  -- Uniform bound on each single-residue remainder sum for every N:
  have hrem_bound : ∀ (a : ℕ), 1 ≤ a → a ≤ 5 → ∀ N : ℕ,
      |(6 : ℝ) ^ m * ∑ n ∈ Finset.range N,
          ∫ t in (0 : ℝ)..1,
            emKernel m ((a : ℝ) / 6) t *
              iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))| ≤
        (6 : ℝ) ^ (2 * K) * Bker * I1 * u ^ K := by
    intro a ha1 ha5 N
    have hta : (a : ℝ) / 6 ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have h5 : (a : ℝ) ≤ 5 := by exact_mod_cast ha5
      exact ⟨by linarith, by linarith⟩
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (6 : ℝ) ^ m)]
    have hsum_le :
        |∑ n ∈ Finset.range N,
            ∫ t in (0 : ℝ)..1,
              emKernel m ((a : ℝ) / 6) t *
                iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))| ≤
          (Bker / 6) * ∫ x in (0 : ℝ)..(6 * (N : ℝ)), |iteratedDeriv m (gaussFun u) x| := by
      have hcell_le : ∀ n : ℕ,
          |∫ t in (0 : ℝ)..1,
              emKernel m ((a : ℝ) / 6) t *
                iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))| ≤
            (Bker / 6) *
              ∫ x in (6 * (n : ℝ))..(6 * ((n + 1 : ℕ) : ℝ)),
                |iteratedDeriv m (gaussFun u) x| := by
        intro n
        have hcg : Continuous fun t : ℝ => |iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))| :=
          (((gaussFun_contDiff u).continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)).comp
            (continuous_const.mul (continuous_const.add continuous_id))).abs
        have hstep1 :
            |∫ t in (0 : ℝ)..1,
                emKernel m ((a : ℝ) / 6) t *
                  iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))| ≤
              ∫ t in (0 : ℝ)..1,
                |emKernel m ((a : ℝ) / 6) t *
                  iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
        have hci_abs : IntervalIntegrable
            (fun t => |emKernel m ((a : ℝ) / 6) t *
              iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))|) MeasureTheory.volume 0 1 := by
          have h1 : IntervalIntegrable
              (fun t => |emKernel m ((a : ℝ) / 6) t *
                iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))|)
              MeasureTheory.volume 0 ((a : ℝ) / 6) := by
            have hc : Continuous (fun t =>
                |(bpolyReal m (t - (a : ℝ) / 6 + 1) / (m.factorial : ℝ)) *
                  iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))|) :=
              ((((Polynomial.map _ _).continuous.comp
                ((continuous_id.sub continuous_const).add continuous_const)).div_const _).mul
                (((gaussFun_contDiff u).continuous_iteratedDeriv m
                  (WithTop.coe_le_coe.mpr le_top)).comp
                  (continuous_const.mul (continuous_const.add continuous_id)))).abs
            refine (hc.intervalIntegrable _ _).congr fun t ht => ?_
            rw [Set.uIoc_of_le hta.1.le] at ht
            rcases lt_or_eq_of_le ht.2 with hlt | rfl
            · simp [emKernel, hlt]
            · simp [emKernel, sub_self, zero_add,
                bpolyReal_one_eq_zero_of_ge_two (by omega : 2 ≤ m)]
          have h2 : IntervalIntegrable
              (fun t => |emKernel m ((a : ℝ) / 6) t *
                iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))|)
              MeasureTheory.volume ((a : ℝ) / 6) 1 := by
            have hc : Continuous (fun t =>
                |(bpolyReal m (t - (a : ℝ) / 6) / (m.factorial : ℝ)) *
                  iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))|) :=
              ((((Polynomial.map _ _).continuous.comp
                (continuous_id.sub continuous_const)).div_const _).mul
                (((gaussFun_contDiff u).continuous_iteratedDeriv m
                  (WithTop.coe_le_coe.mpr le_top)).comp
                  (continuous_const.mul (continuous_const.add continuous_id)))).abs
            refine (hc.intervalIntegrable _ _).congr fun t ht => ?_
            rw [Set.uIoc_of_le hta.2.le] at ht
            simp [emKernel, not_lt.mpr ht.1.le]
          exact h1.trans h2
        have hstep2 :
            (∫ t in (0 : ℝ)..1,
                |emKernel m ((a : ℝ) / 6) t *
                  iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))|) ≤
              ∫ t in (0 : ℝ)..1,
                Bker * |iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))| :=
          intervalIntegral.integral_mono_on zero_le_one hci_abs
            ((hcg.const_mul Bker).intervalIntegrable _ _) fun t ht => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hker_le _ hta t ht) (abs_nonneg _)
        have hsc :
            (∫ t in (0 : ℝ)..1, |iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))|) =
              (1 / 6 : ℝ) *
                ∫ x in (6 * (n : ℝ))..(6 * ((n + 1 : ℕ) : ℝ)),
                  |iteratedDeriv m (gaussFun u) x| := by
          have hsub := intervalIntegral.integral_comp_mul_left
            (fun x => |iteratedDeriv m (gaussFun u) (x + 6 * (n : ℝ))|)
            (a := (0 : ℝ)) (b := 1) (by norm_num : (6 : ℝ) ≠ 0)
          have hsh := intervalIntegral.integral_comp_add_right
            (fun x => |iteratedDeriv m (gaussFun u) x|) (6 * (n : ℝ)) (a := (0 : ℝ)) (b := 6)
          have harg : ∀ t : ℝ, 6 * ((n : ℝ) + t) = 6 * t + 6 * (n : ℝ) := fun _ => by ring
          simp_rw [harg]
          rw [hsub, smul_eq_mul, inv_eq_one_div, mul_zero, mul_one, hsh, zero_add]
          push_cast; congr 2; ring
        refine hstep1.trans (hstep2.trans ?_)
        rw [intervalIntegral.integral_const_mul, hsc]; linarith
      have hconcat :
          ∑ n ∈ Finset.range N,
              (∫ x in (6 * (n : ℝ))..(6 * ((n + 1 : ℕ) : ℝ)),
                |iteratedDeriv m (gaussFun u) x|) =
            ∫ x in (0 : ℝ)..(6 * (N : ℝ)), |iteratedDeriv m (gaussFun u) x| := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          exact intervalIntegral.integral_add_adjacent_intervals
            (((gaussFun_contDiff u).continuous_iteratedDeriv m
              (WithTop.coe_le_coe.mpr le_top)).abs.intervalIntegrable _
              _)
            (((gaussFun_contDiff u).continuous_iteratedDeriv m
              (WithTop.coe_le_coe.mpr le_top)).abs.intervalIntegrable _
              _)
      calc
        |∑ n ∈ Finset.range N, _|
          ≤ ∑ n ∈ Finset.range N, |∫ t in (0 : ℝ)..1,
              emKernel m ((a : ℝ) / 6) t *
                iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, (Bker / 6) *
              (∫ x in (6 * (n : ℝ))..(6 * ((n + 1 : ℕ) : ℝ)),
                |iteratedDeriv m (gaussFun u) x|) :=
            Finset.sum_le_sum fun n _ => hcell_le n
        _ = (Bker / 6) * ∫ x in (0 : ℝ)..(6 * (N : ℝ)), |iteratedDeriv m (gaussFun u) x| := by
            rw [← Finset.mul_sum, hconcat]
    have hint_le :
        (∫ x in (0 : ℝ)..(6 * (N : ℝ)), |iteratedDeriv m (gaussFun u) x|) ≤
          u ^ K * I1 := by
      simp_rw [iteratedDeriv_gaussFun_scaling hu m, abs_mul,
        abs_of_pos (pow_pos hsu m)]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun y => |iteratedDeriv m (gaussFun 1) y|)
          hsu.ne', smul_eq_mul, mul_zero]
      have hpow_u : Real.sqrt u ^ m * (Real.sqrt u)⁻¹ = u ^ K := by
        rw [show m = 2 * K + 1 from rfl, pow_succ, mul_assoc, mul_inv_cancel₀ hsu.ne', mul_one,
          pow_mul, Real.sq_sqrt hu.le]
      rw [← mul_assoc, hpow_u]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu.le K)
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact MeasureTheory.setIntegral_mono_set (iteratedDeriv_gaussFun_one_integrable m)
        (MeasureTheory.ae_of_all _ fun _ => abs_nonneg _)
        (MeasureTheory.ae_of_all _ fun y hy => hy.1)
    calc
      (6 : ℝ) ^ m * |∑ n ∈ Finset.range N, _|
        ≤ (6 : ℝ) ^ m * ((Bker / 6) * (u ^ K * I1)) :=
          mul_le_mul_of_nonneg_left
            (hsum_le.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))) (by positivity)
      _ = (6 : ℝ) ^ (2 * K) * Bker * I1 * u ^ K := by
          rw [show m = 2 * K + 1 from rfl, pow_succ]; ring
  -- Combine a = 1, 2, 4, 5 with signs +1, +1, -1, -1; integral terms cancel identically!
  have hmain_sum :
      (∑ k ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
            ((bpolyReal k (1 - 1 / 6) + bpolyReal k (1 - 2 / 6) -
              bpolyReal k (1 - 4 / 6) - bpolyReal k (1 - 5 / 6)) / (k.factorial : ℝ)) *
            (-iteratedDeriv (k - 1) (gaussFun u) 0)) =
        ∑ j ∈ Finset.range (K + 1), (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ) := by
    have hbij :
        ∑ j ∈ Finset.range (K + 1), (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ) =
          ∑ j ∈ Finset.range (K + 1),
            (-1 : ℝ) ^ (2 * j + 1) * (6 : ℝ) ^ (2 * j) *
              ((bpolyReal (2 * j + 1) (1 - 1 / 6) + bpolyReal (2 * j + 1) (1 - 2 / 6) -
                bpolyReal (2 * j + 1) (1 - 4 / 6) - bpolyReal (2 * j + 1) (1 - 5 / 6)) /
                ((2 * j + 1).factorial : ℝ)) *
              (-iteratedDeriv (2 * j) (gaussFun u) 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iteratedDeriv_gaussFun_scaling hu (2 * j) 0, mul_zero,
        iteratedDeriv_gaussFun_one_zero (2 * j)]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      have hsu2 : Real.sqrt u ^ (2 * j) = u ^ j := by rw [pow_mul, Real.sq_sqrt hu.le]
      have hbern_q := eulerThirdNumber_eq_bernoulli j
      have hbern_r : (-1 : ℝ) ^ j * (eulerThirdNumber j : ℝ) =
          -2 * (6 : ℝ) ^ (2 * j) / (2 * (j : ℝ) + 1) *
            (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) := by
        have hcast : ∀ q : ℚ, bpolyReal (2 * j + 1) (q : ℝ) =
            (((Polynomial.bernoulli (2 * j + 1)).eval q : ℚ) : ℝ) := fun q => by
          rw [bpolyReal, Polynomial.eval_map]
          exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) _
        have hq := congrArg (fun z : ℚ => (z : ℝ)) hbern_q
        push_cast at hq
        rw [show (1 / 6 : ℝ) = ((1 / 6 : ℚ) : ℝ) by norm_num,
          show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num, hcast, hcast]
        exact hq
      have hb_sub : ∀ q : ℚ,
          bpolyReal (2 * j + 1) (1 - (q : ℝ)) = -bpolyReal (2 * j + 1) (q : ℝ) := fun q => by
        have hcast : ∀ r : ℚ, bpolyReal (2 * j + 1) (r : ℝ) =
            (((Polynomial.bernoulli (2 * j + 1)).eval r : ℚ) : ℝ) := fun r => by
          rw [bpolyReal, Polynomial.eval_map]
          exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) _
        have h1 : (1 : ℝ) - (q : ℝ) = ((1 - q : ℚ) : ℝ) := by push_cast; ring
        have hbq := Polynomial.bernoulli_eval_one_sub (2 * j + 1) q
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at hbq
        rw [h1, hcast (1 - q), hcast q, hbq, Rat.cast_neg]
      have h4sum :
          bpolyReal (2 * j + 1) (1 - 1 / 6) + bpolyReal (2 * j + 1) (1 - 2 / 6) -
            bpolyReal (2 * j + 1) (1 - 4 / 6) - bpolyReal (2 * j + 1) (1 - 5 / 6) =
          -2 * (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) := by
        have e1 := hb_sub (1 / 6)
        have e2 := hb_sub (1 / 3)
        rw [show (1 : ℝ) - ((1 / 6 : ℚ) : ℝ) = 1 - 1 / 6 by norm_num,
          show ((1 / 6 : ℚ) : ℝ) = 1 / 6 by norm_num] at e1
        rw [show (1 : ℝ) - ((1 / 3 : ℚ) : ℝ) = 1 - 2 / 6 by norm_num,
          show ((1 / 3 : ℚ) : ℝ) = 1 / 3 by norm_num] at e2
        have e4 : bpolyReal (2 * j + 1) (1 - 4 / 6) = bpolyReal (2 * j + 1) (1 / 3) := by
          congr 1; norm_num
        have e5 : bpolyReal (2 * j + 1) (1 - 5 / 6) = bpolyReal (2 * j + 1) (1 / 6) := by
          congr 1; norm_num
        rw [e1, e2, e4, e5]; ring
      have hfac : ((2 * j + 1).factorial : ℝ) = (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf2j : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have hneg1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hsu2, h4sum, hneg1, hfac]
      have hprod :
          (6 : ℝ) ^ (2 * j) *
              (-2 * (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) /
                ((2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ))) *
              -((-1 : ℝ) ^ j * (((2 * j).factorial : ℝ) / (j.factorial : ℝ)) * u ^ j) =
            -((-1 : ℝ) ^ j *
              (-2 * (6 : ℝ) ^ (2 * j) / (2 * (j : ℝ) + 1) *
                (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)))) *
              u ^ j / (j.factorial : ℝ) := by
        field_simp [hf2j, h2j1]
      have hjj : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
      rw [mul_comm (u ^ j), show (-1 : ℝ) * (6 : ℝ) ^ (2 * j) * (-2 *
          (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) /
          ((2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ))) *
          -((-1 : ℝ) ^ j * (((2 * j).factorial : ℝ) / (j.factorial : ℝ)) * u ^ j) =
          -((6 : ℝ) ^ (2 * j) * (-2 *
            (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) /
            ((2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ))) *
            -((-1 : ℝ) ^ j * (((2 * j).factorial : ℝ) / (j.factorial : ℝ)) * u ^ j)) by ring,
        hprod, ← hbern_r, ← mul_assoc, hjj, one_mul]
      ring
    rw [hbij]
    refine (Finset.sum_bij_ne_zero (fun j _ _ => 2 * j + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj _
      exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
    · intro j1 _ _ j2 _ _ h; omega
    · intro k hk hne
      have hk' := Finset.mem_Icc.mp hk
      rcases Nat.even_or_odd' (k - 1) with ⟨j, hj | hj⟩
      · refine ⟨j, Finset.mem_range.mpr (by omega), ?_, by omega⟩
        rwa [show 2 * j + 1 = k by omega, show 2 * j = k - 1 by omega]
      · exfalso; apply hne
        rw [hj, iteratedDeriv_gaussFun_scaling hu (2 * j + 1) 0, mul_zero,
          iteratedDeriv_gaussFun_one_zero (2 * j + 1), if_neg (by omega), mul_zero, neg_zero,
          mul_zero]
    · intro j _ _; simp
  -- Take N → ∞ along blocks of length 6 * N
  have hN_bound : ∀ N : ℕ,
      |(∑ r ∈ Finset.range (6 * N), (psi6 r : ℝ) * gaussFun u (r : ℝ)) -
          (∑ k ∈ Finset.Icc 1 m,
            (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
              ((bpolyReal k (1 - 1 / 6) + bpolyReal k (1 - 2 / 6) -
                bpolyReal k (1 - 4 / 6) - bpolyReal k (1 - 5 / 6)) / (k.factorial : ℝ)) *
              (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                iteratedDeriv (k - 1) (gaussFun u) 0))| ≤
        4 * (6 : ℝ) ^ (2 * K) * Bker * I1 * u ^ K := by
    intro N
    have hsplit6 :
        ∑ r ∈ Finset.range (6 * N), (psi6 r : ℝ) * gaussFun u (r : ℝ) =
          (∑ n ∈ Finset.range N, gaussFun u (6 * (n : ℝ) + (1 : ℕ))) +
            (∑ n ∈ Finset.range N, gaussFun u (6 * (n : ℝ) + (2 : ℕ))) -
            (∑ n ∈ Finset.range N, gaussFun u (6 * (n : ℝ) + (4 : ℕ))) -
            (∑ n ∈ Finset.range N, gaussFun u (6 * (n : ℝ) + (5 : ℕ))) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [show 6 * (n + 1) = 6 * n + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        iterate 6 rw [Finset.sum_range_succ]
        rw [ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ]
        have hp0 : psi6 (6 * n) = 0 := by unfold psi6; rw [Nat.mul_mod_right]; rfl
        have hp1 : psi6 (6 * n + 1) = 1 := by
          unfold psi6; rw [show 6 * n + 1 = 1 + 6 * n by omega, Nat.add_mul_mod_self_left]; rfl
        have hp2 : psi6 (6 * n + 2) = 1 := by
          unfold psi6; rw [show 6 * n + 2 = 2 + 6 * n by omega, Nat.add_mul_mod_self_left]; rfl
        have hp3 : psi6 (6 * n + 3) = 0 := by
          unfold psi6; rw [show 6 * n + 3 = 3 + 6 * n by omega, Nat.add_mul_mod_self_left]; rfl
        have hp4 : psi6 (6 * n + 4) = -1 := by
          unfold psi6; rw [show 6 * n + 4 = 4 + 6 * n by omega, Nat.add_mul_mod_self_left]; rfl
        have hp5 : psi6 (6 * n + 5) = -1 := by
          unfold psi6; rw [show 6 * n + 5 = 5 + 6 * n by omega, Nat.add_mul_mod_self_left]; rfl
        rw [hp0, hp1, hp2, hp3, hp4, hp5]
        push_cast; ring
    have c1 := hcell 1 (by omega) (by omega) N
    have c2 := hcell 2 (by omega) (by omega) N
    have c4 := hcell 4 (by omega) (by omega) N
    have c5 := hcell 5 (by omega) (by omega) N
    have hcomb :
        (∑ r ∈ Finset.range (6 * N), (psi6 r : ℝ) * gaussFun u (r : ℝ)) -
            (∑ k ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                ((bpolyReal k (1 - 1 / 6) + bpolyReal k (1 - 2 / 6) -
                  bpolyReal k (1 - 4 / 6) - bpolyReal k (1 - 5 / 6)) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) 0)) =
          ((6 : ℝ) ^ m * ∑ n ∈ Finset.range N, ∫ t in (0 : ℝ)..1,
              emKernel m ((1 : ℕ) / 6) t * iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))) +
            ((6 : ℝ) ^ m * ∑ n ∈ Finset.range N, ∫ t in (0 : ℝ)..1,
              emKernel m ((2 : ℕ) / 6) t * iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))) -
            ((6 : ℝ) ^ m * ∑ n ∈ Finset.range N, ∫ t in (0 : ℝ)..1,
              emKernel m ((4 : ℕ) / 6) t * iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))) -
            ((6 : ℝ) ^ m * ∑ n ∈ Finset.range N, ∫ t in (0 : ℝ)..1,
              emKernel m ((5 : ℕ) / 6) t * iteratedDeriv m (gaussFun u) (6 * ((n : ℝ) + t))) := by
      have hsums :
          (∑ k ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                ((bpolyReal k (1 - 1 / 6) + bpolyReal k (1 - 2 / 6) -
                  bpolyReal k (1 - 4 / 6) - bpolyReal k (1 - 5 / 6)) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) 0)) =
            (∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                (bpolyReal k (1 - ((1 : ℕ) : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) 0)) +
              (∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                (bpolyReal k (1 - ((2 : ℕ) : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) 0)) -
              (∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                (bpolyReal k (1 - ((4 : ℕ) : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) 0)) -
              (∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
                (bpolyReal k (1 - ((5 : ℕ) : ℝ) / 6) / (k.factorial : ℝ)) *
                (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                  iteratedDeriv (k - 1) (gaussFun u) 0)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hsplit6, hsums]
      linear_combination c1 + c2 - c4 - c5
    rw [hcomb]
    have r1 := hrem_bound 1 (by omega) (by omega) N
    have r2 := hrem_bound 2 (by omega) (by omega) N
    have r4 := hrem_bound 4 (by omega) (by omega) N
    have r5 := hrem_bound 5 (by omega) (by omega) N
    have htri : ∀ x1 x2 x4 x5 : ℝ, |x1 + x2 - x4 - x5| ≤ |x1| + |x2| + |x4| + |x5| :=
      fun x1 x2 x4 x5 =>
        calc
          |x1 + x2 - x4 - x5| ≤ |x1 + x2 - x4| + |x5| := abs_sub _ _
          _ ≤ |x1 + x2| + |x4| + |x5| := by linarith [abs_sub (x1 + x2) x4]
          _ ≤ |x1| + |x2| + |x4| + |x5| := by linarith [abs_add_le x1 x2]
    exact (htri _ _ _ _).trans (by linarith)
  -- Pass to the limit N → ∞ and drop the K = M + 1 term (or bound for K = M directly!)
  have hsumm : Summable fun r : ℕ => (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u) := by
    have hq : |Real.exp (-u)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (abs_nonneg _) hq) fun r => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul]
    have hpsi : |(psi6 r : ℝ)| ≤ 1 := by
      unfold psi6
      have : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 := by omega
      rcases this with h | h | h | h | h | h <;> simp [h]
    have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
      rcases r with _ | r
      · simp
      · have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        calc ((r + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left h1 (by
            positivity)
    calc
      |(psi6 r : ℝ)| * Real.exp (-(r : ℝ) ^ 2 * u)
        ≤ 1 * Real.exp (-(r : ℝ) ^ 2 * u) := mul_le_mul_of_nonneg_right hpsi (Real.exp_pos _).le
      _ ≤ Real.exp ((r : ℝ) * -u) := by
          rw [one_mul]
          have hmul := mul_le_mul_of_nonneg_right hr2 hu.le
          exact Real.exp_le_exp.mpr (by linarith)
  have ht_lhs : Filter.Tendsto
      (fun N : ℕ =>
        |(∑ r ∈ Finset.range (6 * N), (psi6 r : ℝ) * gaussFun u (r : ℝ)) -
          (∑ k ∈ Finset.Icc 1 m,
            (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
              ((bpolyReal k (1 - 1 / 6) + bpolyReal k (1 - 2 / 6) -
                bpolyReal k (1 - 4 / 6) - bpolyReal k (1 - 5 / 6)) / (k.factorial : ℝ)) *
              (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                iteratedDeriv (k - 1) (gaussFun u) 0))|)
      Filter.atTop
      (nhds |(∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u)) -
        ∑ j ∈ Finset.range (K + 1), (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ)|) := by
    have hfun : ∀ r : ℕ, gaussFun u (r : ℝ) = Real.exp (-(r : ℝ) ^ 2 * u) := fun r => by
      unfold gaussFun; congr 1; ring
    simp_rw [hfun]
    have ht1 : Filter.Tendsto
        (fun N : ℕ => ∑ r ∈ Finset.range (6 * N), (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u))
        Filter.atTop (nhds (∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u))) :=
      hsumm.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (fun N : ℕ => (by omega : N ≤ 6 * N)) Filter.tendsto_id)
    have ht2 : Filter.Tendsto
        (fun N : ℕ =>
          ∑ k ∈ Finset.Icc 1 m,
            (-1 : ℝ) ^ k * (6 : ℝ) ^ (k - 1) *
              ((bpolyReal k (1 - 1 / 6) + bpolyReal k (1 - 2 / 6) -
                bpolyReal k (1 - 4 / 6) - bpolyReal k (1 - 5 / 6)) / (k.factorial : ℝ)) *
              (iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)) -
                iteratedDeriv (k - 1) (gaussFun u) 0))
        Filter.atTop
        (nhds (∑ j ∈ Finset.range (K + 1),
          (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ))) := by
      rw [← hmain_sum]
      refine tendsto_finsetSum _ fun k _ => Filter.Tendsto.const_mul _ ?_
      have h0 : Filter.Tendsto
          (fun N : ℕ => iteratedDeriv (k - 1) (gaussFun u) (6 * (N : ℝ)))
          Filter.atTop (nhds 0) :=
        (iteratedDeriv_gaussFun_tendsto_zero hu (k - 1)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6)
            tendsto_natCast_atTop_atTop)
      simpa using h0.sub tendsto_const_nhds
    exact (ht1.sub ht2).abs
  have hlim := le_of_tendsto ht_lhs (Filter.Eventually.of_forall hN_bound)
  rw [Finset.sum_range_succ] at hlim
  have htermK :
      |(eulerThirdNumber K : ℝ) * u ^ K / (K.factorial : ℝ)| =
        (|(eulerThirdNumber K : ℝ)| / (K.factorial : ℝ)) * u ^ K := by
    have hKf : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hu K), abs_of_pos hKf]
    ring
  have htri :
      |(∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u)) -
          ∑ j ∈ Finset.range K, (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ)| ≤
        |(∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u)) -
            (∑ j ∈ Finset.range K, (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ) +
              (eulerThirdNumber K : ℝ) * u ^ K / (K.factorial : ℝ))| +
          |(eulerThirdNumber K : ℝ) * u ^ K / (K.factorial : ℝ)| := by
    set X : ℝ := (∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u)) -
      ∑ j ∈ Finset.range K, (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ)
    set Y : ℝ := (eulerThirdNumber K : ℝ) * u ^ K / (K.factorial : ℝ)
    simpa [X, Y, sub_add_eq_sub_sub] using abs_add_le (X - Y) Y
  rw [htermK] at htri
  change |(∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * u)) -
      ∑ j ∈ Finset.range K, (eulerThirdNumber j : ℝ) * u ^ j / (j.factorial : ℝ)| ≤
    (4 * (6 : ℝ) ^ (2 * K) * Bker * I1 + |(eulerThirdNumber K : ℝ)| / (K.factorial : ℝ)) * u ^ K
  linarith

private lemma taylor_exp_scale_approx (c : ℚ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |Real.exp ((c : ℝ) * t) -
          ∑ m ∈ Finset.range (M + 1),
            (PowerSeries.coeff (R := ℚ) m
              (PowerSeries.rescale c (PowerSeries.exp ℚ)) : ℝ) * t ^ m| ≤
        C * t ^ (M + 1) := by
  refine ⟨(|(c : ℝ)| ^ (M + 1) * Real.exp |(c : ℝ)|) / ((M + 1).factorial : ℝ) *
    ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ), by positivity, fun t ht0 ht1 => ?_⟩
  have hsum :
      ∑ m ∈ Finset.range (M + 1),
          (PowerSeries.coeff (R := ℚ) m (PowerSeries.rescale c (PowerSeries.exp ℚ)) : ℝ) * t ^ m =
        ∑ m ∈ Finset.range (M + 1), ((c : ℝ) * t) ^ m / (m.factorial : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
      RingHom.id_apply, mul_pow]
    push_cast; ring
  rw [hsum]
  have hhas : HasSum (fun k : ℕ => ((c : ℝ) * t) ^ k / (k.factorial : ℝ))
      (Real.exp ((c : ℝ) * t)) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * t)
  have htail :
      Real.exp ((c : ℝ) * t) -
          ∑ m ∈ Finset.range (M + 1), ((c : ℝ) * t) ^ m / (m.factorial : ℝ) =
        ∑' k : ℕ, ((c : ℝ) * t) ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℝ) := by
    have := (hasSum_nat_add_iff' (M + 1)).mpr hhas
    exact (this.tsum_eq).symm
  rw [htail]
  have hsumm_tail :
      Summable fun k : ℕ => ‖((c : ℝ) * t) ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℝ)‖ :=
    ((summable_nat_add_iff (M + 1)).mpr hhas.summable).norm
  have hdom :
      Summable fun k : ℕ =>
        (|(c : ℝ)| ^ (M + 1) * t ^ (M + 1) / ((M + 1).factorial : ℝ)) *
          (|(c : ℝ)| ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial |(c : ℝ)|).mul_left _
  calc
    |∑' k : ℕ, ((c : ℝ) * t) ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℝ)|
      ≤ ∑' k : ℕ, ‖((c : ℝ) * t) ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℝ)‖ := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsumm_tail
    _ ≤ ∑' k : ℕ,
          (|(c : ℝ)| ^ (M + 1) * t ^ (M + 1) / ((M + 1).factorial : ℝ)) *
            (|(c : ℝ)| ^ k / (k.factorial : ℝ)) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hsumm_tail hdom
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg ht0,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + (M + 1)).factorial : ℝ)),
          mul_pow, pow_add |(c : ℝ)|,
          pow_add t]
        have htk : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1
        have hfac : (k.factorial : ℝ) * ((M + 1).factorial : ℝ) ≤
            ((k + (M + 1)).factorial : ℝ) := by
          have h1 : 1 ≤ Nat.choose (k + (M + 1)) k :=
            Nat.choose_pos (Nat.le_add_right k (M + 1))
          have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k (M + 1))
          rw [Nat.add_sub_cancel_left] at h2
          have h3 : k.factorial * (M + 1).factorial ≤ (k + (M + 1)).factorial := by
            calc k.factorial * (M + 1).factorial
                = 1 * k.factorial * (M + 1).factorial := by ring
              _ ≤ Nat.choose (k + (M + 1)) k * k.factorial * (M + 1).factorial :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
              _ = (k + (M + 1)).factorial := h2
          exact_mod_cast h3
        calc
          |(c : ℝ)| ^ k * |(c : ℝ)| ^ (M + 1) * (t ^ k * t ^ (M + 1)) /
              ((k + (M + 1)).factorial : ℝ)
            ≤ |(c : ℝ)| ^ k * |(c : ℝ)| ^ (M + 1) * (1 * t ^ (M + 1)) /
                ((k.factorial : ℝ) * ((M + 1).factorial : ℝ)) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hfac
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right htk (pow_nonneg ht0 _)) (by positivity)
          _ = (|(c : ℝ)| ^ (M + 1) * t ^ (M + 1) / ((M + 1).factorial : ℝ)) *
                (|(c : ℝ)| ^ k / (k.factorial : ℝ)) := by ring
    _ = (|(c : ℝ)| ^ (M + 1) * Real.exp |(c : ℝ)| / ((M + 1).factorial : ℝ)) * t ^ (M + 1) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ,
          (NormedSpace.expSeries_div_hasSum_exp |(c : ℝ)|).tsum_eq]
        ring
    _ ≤ ((|(c : ℝ)| ^ (M + 1) * Real.exp |(c : ℝ)|) / ((M + 1).factorial : ℝ) *
          ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * t ^ (M + 1) := by
        have hge1 : (1 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
          rw [one_le_div (by positivity)]; push_cast; linarith
        have h0 : 0 ≤ (|(c : ℝ)| ^ (M + 1) * Real.exp |(c : ℝ)| / ((M + 1).factorial : ℝ)) *
            t ^ (M + 1) := by positivity
        calc
          (|(c : ℝ)| ^ (M + 1) * Real.exp |(c : ℝ)| / ((M + 1).factorial : ℝ)) * t ^ (M + 1)
            ≤ (|(c : ℝ)| ^ (M + 1) * Real.exp |(c : ℝ)| / ((M + 1).factorial : ℝ)) *
                (((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * t ^ (M + 1) := by
              have := mul_le_mul_of_nonneg_left hge1 h0
              linarith [show
                (|(c : ℝ)| ^ (M + 1) * Real.exp |(c : ℝ)| / ((M + 1).factorial : ℝ)) *
                  (((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * t ^ (M + 1) =
                ((|(c : ℝ)| ^ (M + 1) * Real.exp |(c : ℝ)| / ((M + 1).factorial : ℝ)) *
                  t ^ (M + 1)) * (((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) by ring]
          _ = _ := by ring

private lemma taylor_approx_mul {F G : ℝ → ℝ} {f g : PowerSeries ℚ} {M : ℕ}
    (hF : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |F t - ∑ m ∈ Finset.range (M + 1),
        (PowerSeries.coeff (R := ℚ) m f : ℝ) * t ^ m| ≤ C * t ^ (M + 1))
    (hG : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |G t - ∑ m ∈ Finset.range (M + 1),
        (PowerSeries.coeff (R := ℚ) m g : ℝ) * t ^ m| ≤ C * t ^ (M + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |F t * G t - ∑ m ∈ Finset.range (M + 1), (PowerSeries.coeff (R := ℚ) m (f * g) : ℝ) * t ^ m| ≤
        C * t ^ (M + 1) := by
  obtain ⟨CF, hCF0, hCF⟩ := hF
  obtain ⟨CG, hCG0, hCG⟩ := hG
  let Pf : ℝ → ℝ := fun t =>
    ∑ m ∈ Finset.range (M + 1), (PowerSeries.coeff (R := ℚ) m f : ℝ) * t ^ m
  let Pg : ℝ → ℝ := fun t =>
    ∑ m ∈ Finset.range (M + 1), (PowerSeries.coeff (R := ℚ) m g : ℝ) * t ^ m
  set Bf : ℝ := ∑ m ∈ Finset.range (M + 1), |(PowerSeries.coeff (R := ℚ) m f : ℝ)|
  set Bg : ℝ := ∑ m ∈ Finset.range (M + 1), |(PowerSeries.coeff (R := ℚ) m g : ℝ)|
  set Chigh : ℝ := Bf * Bg
  refine ⟨(CF + Bf) * CG + CF * Bg + Chigh, by positivity, fun t ht0 ht1 => ?_⟩
  have hPf : |Pf t| ≤ Bf := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_pow, abs_of_nonneg ht0]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht0 ht1)
  have hPg : |Pg t| ≤ Bg := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_pow, abs_of_nonneg ht0]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht0 ht1)
  have hFt : |F t| ≤ CF + Bf := by
    have h1 := hCF t ht0 ht1
    have h2 : CF * t ^ (M + 1) ≤ CF := mul_le_of_le_one_right hCF0 (pow_le_one₀ ht0 ht1)
    have h3 : |F t| ≤ |F t - Pf t| + |Pf t| := by simpa using abs_add_le (F t - Pf t) (Pf t)
    linarith
  have hprod_diff :
      |F t * G t - Pf t * Pg t| ≤ ((CF + Bf) * CG + CF * Bg) * t ^ (M + 1) := by
    have hid : F t * G t - Pf t * Pg t = F t * (G t - Pg t) + (F t - Pf t) * Pg t := by ring
    rw [hid]
    calc
      |F t * (G t - Pg t) + (F t - Pf t) * Pg t|
        ≤ |F t * (G t - Pg t)| + |(F t - Pf t) * Pg t| := abs_add_le _ _
      _ = |F t| * |G t - Pg t| + |F t - Pf t| * |Pg t| := by rw [abs_mul, abs_mul]
      _ ≤ (CF + Bf) * (CG * t ^ (M + 1)) + (CF * t ^ (M + 1)) * Bg :=
          add_le_add (mul_le_mul hFt (hCG t ht0 ht1) (abs_nonneg _) (by positivity))
            (mul_le_mul (hCF t ht0 ht1) hPg (abs_nonneg _) (by positivity))
      _ = ((CF + Bf) * CG + CF * Bg) * t ^ (M + 1) := by ring
  have hhigh :
      |Pf t * Pg t - ∑ m ∈ Finset.range (M + 1),
        (PowerSeries.coeff (R := ℚ) m (f * g) : ℝ) * t ^ m| ≤
        Chigh * t ^ (M + 1) := by
    let S := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
    have hexp :
        Pf t * Pg t =
          ∑ p ∈ S, (PowerSeries.coeff (R := ℚ) p.1 f : ℝ) * (PowerSeries.coeff (R := ℚ) p.2 g : ℝ) *
            t ^ (p.1 + p.2) := by
      simp only [Pf, Pg, S, Finset.sum_mul_sum, ← Finset.sum_product', pow_add]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hlow :
        ∑ p ∈ S with p.1 + p.2 ≤ M,
            (PowerSeries.coeff (R := ℚ) p.1 f : ℝ) * (PowerSeries.coeff (R := ℚ) p.2 g : ℝ)
              * t ^ (p.1 + p.2) =
          ∑ m ∈ Finset.range (M + 1), (PowerSeries.coeff (R := ℚ) m (f * g) : ℝ) * t ^ m := by
      simp only [PowerSeries.coeff_mul, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
      have hsub_pow : ∀ m ∈ Finset.range (M + 1),
          ∑ p ∈ Finset.antidiagonal m,
            (PowerSeries.coeff (R := ℚ) p.1 f : ℝ) * (PowerSeries.coeff (R := ℚ) p.2 g : ℝ) *
              t ^ m =
          ∑ p ∈ Finset.antidiagonal m,
            (PowerSeries.coeff (R := ℚ) p.1 f : ℝ) * (PowerSeries.coeff (R := ℚ) p.2 g : ℝ) *
              t ^ (p.1 + p.2) :=
        fun m _ => Finset.sum_congr rfl fun p hp => by rw [Finset.mem_antidiagonal.mp hp]
      rw [Finset.sum_congr rfl hsub_pow, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun p _ => rfl
        ext ⟨i, j⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_antidiagonal]
        exact ⟨fun ⟨⟨_, _⟩, h⟩ => ⟨i + j, by omega, rfl⟩,
          fun ⟨m, hm, hij⟩ => ⟨⟨by omega, by omega⟩, by omega⟩⟩
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun p hpa hpb => hab ?_
        rw [← Finset.mem_antidiagonal.mp hpa, Finset.mem_antidiagonal.mp hpb]
    have hsplit :
        Pf t * Pg t - ∑ m ∈ Finset.range (M + 1),
          (PowerSeries.coeff (R := ℚ) m (f * g) : ℝ) * t ^ m =
          ∑ p ∈ S with ¬ p.1 + p.2 ≤ M,
            (PowerSeries.coeff (R := ℚ) p.1 f : ℝ) * (PowerSeries.coeff (R := ℚ) p.2 g : ℝ)
              * t ^ (p.1 + p.2) := by
      rw [hexp, ← hlow, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 ≤ M)]
      ring
    rw [hsplit]
    calc
      |∑ p ∈ S with ¬ p.1 + p.2 ≤ M,
          (PowerSeries.coeff (R := ℚ) p.1 f : ℝ) * (PowerSeries.coeff (R := ℚ) p.2 g : ℝ)
            * t ^ (p.1 + p.2)|
        ≤ ∑ p ∈ S with ¬ p.1 + p.2 ≤ M,
            |(PowerSeries.coeff (R := ℚ) p.1 f : ℝ)| * |(PowerSeries.coeff (R := ℚ) p.2 g : ℝ)| *
              t ^ (M + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hgt : M + 1 ≤ p.1 + p.2 := by
            have := (Finset.mem_filter.mp hp).2; omega
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg ht0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0 ht1 hgt) (by positivity)
      _ ≤ ∑ p ∈ S,
            |(PowerSeries.coeff (R := ℚ) p.1 f : ℝ)| * |(PowerSeries.coeff (R := ℚ) p.2 g : ℝ)|
              * t ^ (M + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            by positivity
      _ = Chigh * t ^ (M + 1) := by
          simp only [Chigh, Bf, Bg, S, ← Finset.sum_mul, Finset.sum_mul_sum,
            ← Finset.sum_product']
  have htri : |F t * G t -
      ∑ m ∈ Finset.range (M + 1), (PowerSeries.coeff (R := ℚ) m (f * g) : ℝ) * t ^ m| ≤
      |F t * G t - Pf t * Pg t| +
        |Pf t * Pg t -
          ∑ m ∈ Finset.range (M + 1), (PowerSeries.coeff (R := ℚ) m (f * g) : ℝ) * t ^ m| :=
    abs_sub_le _ _ _
  linarith

private lemma poly_coeff_eq_of_bigO {M : ℕ} {a b : ℕ → ℝ} {C : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      |∑ m ∈ Finset.range (M + 1), (a m - b m) * t ^ m| ≤ C * t ^ (M + 1)) :
    ∀ m ≤ M, a m = b m := by
  induction M generalizing C with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    have ht : Filter.Tendsto (fun t : ℝ => |a 0 - b 0|) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht => by
          simpa using h t ht.1 ht.2.le))
        (by
          have h0 : Filter.Tendsto (fun t : ℝ => C * t) (nhds 0) (nhds (C * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at h0
          simpa only [pow_one] using h0.mono_left nhdsWithin_le_nhds)
    have hnb : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩
    have habs : |a 0 - b 0| = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    linarith [abs_eq_zero.mp habs]
  | succ M ih =>
    have hprev : ∀ m ≤ M, a m = b m := by
      refine ih (C := C + |a (M + 1) - b (M + 1)|) fun t ht0 ht1 => ?_
      have h1 := h t ht0 ht1
      rw [Finset.sum_range_succ] at h1
      have htri : |∑ m ∈ Finset.range (M + 1), (a m - b m) * t ^ m| ≤
          |(∑ m ∈ Finset.range (M + 1), (a m - b m) * t ^ m) +
            (a (M + 1) - b (M + 1)) * t ^ (M + 1)| +
            |(a (M + 1) - b (M + 1)) * t ^ (M + 1)| := by
        set X := ∑ m ∈ Finset.range (M + 1), (a m - b m) * t ^ m
        set Y := (a (M + 1) - b (M + 1)) * t ^ (M + 1)
        simpa [X, Y] using abs_sub (X + Y) Y
      rw [abs_mul, abs_pow, abs_of_pos ht0] at htri
      have h2 : C * t ^ (M + 2) ≤ C * t ^ (M + 1) := by
        have hC0 : 0 ≤ C := by
          have := (abs_nonneg _).trans (h 1 zero_lt_one le_rfl); simpa using this
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by omega)) hC0
      linarith
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact hprev m (by omega)
    · have htop : ∀ t : ℝ, 0 < t → t ≤ 1 → |a (M + 1) - b (M + 1)| ≤ C * t := by
        intro t ht0 ht1
        have h1 := h t ht0 ht1
        rw [Finset.sum_range_succ,
          Finset.sum_eq_zero fun k hk => by
            rw [hprev k (by have := Finset.mem_range.mp hk; omega), sub_self, zero_mul],
          zero_add, abs_mul, abs_pow, abs_of_pos ht0] at h1
        have h1' : t ^ (M + 1) * |a (M + 1) - b (M + 1)| ≤ t ^ (M + 1) * (C * t) := by
          have hrw : C * t ^ (M + 1 + 1) = t ^ (M + 1) * (C * t) := by rw [pow_succ]; ring
          linarith
        exact le_of_mul_le_mul_left h1' (pow_pos ht0 (M + 1))
      have ht : Filter.Tendsto (fun _ : ℝ => |a (M + 1) - b (M + 1)|)
          (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) :=
        squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (eventually_nhdsWithin_iff.mpr
            (Filter.Eventually.of_forall fun t ht => htop t ht.1 ht.2.le))
          (by
            have h0 : Filter.Tendsto (fun t : ℝ => C * t) (nhds 0) (nhds (C * 0)) :=
              (continuous_const.mul continuous_id).tendsto 0
            rw [mul_zero] at h0
            exact h0.mono_left nhdsWithin_le_nhds)
      have hnb : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact ⟨le_rfl, zero_le_one⟩
      have habs : |a (M + 1) - b (M + 1)| = 0 := tendsto_nhds_unique tendsto_const_nhds ht
      linarith [abs_eq_zero.mp habs]

/-- **Theorem 2b (Closed-form evaluation of OEIS A209832)**: for every `m : ℕ`,
`a(m) = (2 / 3)^m ∑_{j=0}^m C(m, j) R_j`, where `R_j = eulerThirdNumber j` are the scaled
third-argument Euler numbers with `∑_{j ≥ 0} R_j w^{2j} / (2 j)! = 1 / (2 cos w - 1)`. -/
theorem a209832_eq_eulerThird_sum (m : ℕ) :
    a209832 m =
      (2 / 3 : ℚ) ^ m *
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * eulerThirdNumber j := by
  set M : ℕ := m
  -- 1. LHS asymptotic at p = exp(-2 t) (0 < t ≤ 1):
  have hfin_approx :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        |(∑ n ∈ Finset.range (M + 2),
            Real.exp (-2 * (n : ℝ) * t) *
              ∏ k ∈ Finset.range n, (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))) -
          ∑ r ∈ Finset.range (M + 1), (a209832 r : ℝ) / (r.factorial : ℝ) * t ^ r| ≤
          C * t ^ (M + 1) := by
    have hterm : ∀ n : ℕ,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          |Real.exp (-2 * (n : ℝ) * t) *
              (∏ k ∈ Finset.range n, (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))) -
            ∑ r ∈ Finset.range (M + 1),
              (PowerSeries.coeff (R := ℚ) r (doubledSummand n) : ℝ) * t ^ r| ≤ C * t ^ (M + 1) := by
      intro n
      have hneg_pow : ∀ d : ℕ,
          PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ d =
            PowerSeries.rescale (-(d : ℚ)) (PowerSeries.exp ℚ) := by
        intro d
        induction d with
        | zero => ext r; simp [PowerSeries.coeff_one]
        | succ d ih =>
          rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add]
          exact congrArg (fun a : ℚ => PowerSeries.rescale a (PowerSeries.exp ℚ))
            (by push_cast; linarith)
      have he1 :
          ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
            |Real.exp (-2 * (n : ℝ) * t) -
              ∑ r ∈ Finset.range (M + 1),
                (PowerSeries.coeff (R := ℚ) r
                  (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (2 * n)) : ℝ) * t ^ r| ≤
              C * t ^ (M + 1) := by
        rw [hneg_pow (2 * n)]
        obtain ⟨C, hC0, hC⟩ := taylor_exp_scale_approx (-((2 * n : ℕ) : ℚ)) M
        refine ⟨C, hC0, fun t ht0 ht1 => ?_⟩
        convert hC t ht0 ht1 using 3
        congr 1; push_cast; ring
      have hprod : ∀ d : ℕ,
          ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
            |(∏ k ∈ Finset.range d, (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))) -
              ∑ r ∈ Finset.range (M + 1),
                (PowerSeries.coeff (R := ℚ) r
                  (∏ k ∈ Finset.range d,
                    (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (4 * k + 2))) : ℝ) *
                  t ^ r| ≤ C * t ^ (M + 1) := by
        intro d
        induction d with
        | zero =>
          refine ⟨0, le_rfl, fun t _ _ => ?_⟩
          have h1 : ∑ r ∈ Finset.range (M + 1),
              (PowerSeries.coeff (R := ℚ) r (1 : PowerSeries ℚ) : ℝ) * t ^ r = 1 := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro r _ hr; simp [PowerSeries.coeff_one, hr]
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h
          simp only [Finset.prod_range_zero]; rw [h1, sub_self, abs_zero, zero_mul]
        | succ d ih =>
          have hfac :
              ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                |(1 - Real.exp (-(4 * (d : ℝ) + 2) * t)) -
                  ∑ r ∈ Finset.range (M + 1),
                    (PowerSeries.coeff (R := ℚ) r
                      (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (4 * d + 2)) : ℝ) *
                      t ^ r| ≤ C * t ^ (M + 1) := by
            rw [hneg_pow (4 * d + 2)]
            obtain ⟨C, hC0, hC⟩ := taylor_exp_scale_approx (-((4 * d + 2 : ℕ) : ℚ)) M
            refine ⟨C, hC0, fun t ht0 ht1 => ?_⟩
            have h1 : ∑ r ∈ Finset.range (M + 1),
                (PowerSeries.coeff (R := ℚ) r (1 : PowerSeries ℚ) : ℝ) * t ^ r = 1 := by
              rw [Finset.sum_eq_single 0]
              · simp
              · intro r _ hr; simp [PowerSeries.coeff_one, hr]
              · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h
            have hsub :
                (1 - Real.exp (-(4 * (d : ℝ) + 2) * t)) -
                  ∑ r ∈ Finset.range (M + 1),
                    (PowerSeries.coeff (R := ℚ) r
                      (1 - PowerSeries.rescale (-((4 * d + 2 : ℕ) : ℚ))
                        (PowerSeries.exp ℚ)) : ℝ) * t ^ r =
                -(Real.exp (((-((4 * d + 2 : ℕ) : ℚ)) : ℝ) * t) -
                  ∑ r ∈ Finset.range (M + 1),
                    (PowerSeries.coeff (R := ℚ) r
                      (PowerSeries.rescale (-((4 * d + 2 : ℕ) : ℚ))
                        (PowerSeries.exp ℚ)) : ℝ) * t ^ r) := by
              simp only [map_sub, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, h1]
              push_cast; ring
            rw [hsub, abs_neg]
            simpa only [Rat.cast_neg, Rat.cast_natCast] using hC t ht0 ht1
          simp only [Finset.prod_range_succ]
          exact taylor_approx_mul ih hfac
      simpa only [doubledSummand] using taylor_approx_mul he1 (hprod n)
    choose Cn hCn0 hCn using hterm
    refine ⟨∑ n ∈ Finset.range (M + 2), Cn n, Finset.sum_nonneg fun n _ => hCn0 n,
      fun t ht0 ht1 => ?_⟩
    have hcoeff : ∀ r ∈ Finset.range (M + 1),
        (a209832 r : ℝ) / (r.factorial : ℝ) =
          ∑ n ∈ Finset.range (M + 2), (PowerSeries.coeff (R := ℚ) r (doubledSummand n) : ℝ) := by
      intro r hr
      have hrM : r + 1 ≤ M + 2 := by have := Finset.mem_range.mp hr; omega
      have hq := habiro_base_doubling_egf r hrM
      have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hqr : (a209832 r : ℝ) = (r.factorial : ℝ) *
          ∑ n ∈ Finset.range (M + 2), (PowerSeries.coeff (R := ℚ) r (doubledSummand n) : ℝ) := by
        rw [map_sum] at hq; exact_mod_cast hq
      rw [hqr, mul_div_cancel_left₀ _ hrf]
    have hswap :
        ∑ r ∈ Finset.range (M + 1), (a209832 r : ℝ) / (r.factorial : ℝ) * t ^ r =
          ∑ n ∈ Finset.range (M + 2),
            ∑ r ∈ Finset.range (M + 1),
              (PowerSeries.coeff (R := ℚ) r (doubledSummand n) : ℝ) * t ^ r := by
      rw [Finset.sum_congr rfl fun r hr => by rw [hcoeff r hr, Finset.sum_mul], Finset.sum_comm]
    rw [hswap, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n _ => hCn n t ht0 ht1)
  have htail_approx :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        |∑' n : ℕ,
            Real.exp (-2 * ((n + (M + 2) : ℕ) : ℝ) * t) *
              ∏ k ∈ Finset.range (n + (M + 2)),
                (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))| ≤ C * t ^ (M + 1) := by
    set Pconst : ℝ := ∏ k ∈ Finset.range (M + 2), (4 * (k : ℝ) + 2)
    have hP0 : 0 ≤ Pconst := Finset.prod_nonneg fun _ _ => by positivity
    refine ⟨Real.exp 2 * Pconst, by positivity, fun t ht0 ht1 => ?_⟩
    have hp : |Real.exp (-2 * t)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have h1sub : ∀ a : ℝ, 0 < a → 0 ≤ 1 - Real.exp (-a) ∧ 1 - Real.exp (-a) ≤ a := fun a ha => by
      refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), ?_⟩
      linarith [Real.add_one_le_exp (-a)]
    have hterm_le : ∀ n : ℕ,
        0 ≤ Real.exp (-2 * ((n + (M + 2) : ℕ) : ℝ) * t) *
            (∏ k ∈ Finset.range (n + (M + 2)), (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))) ∧
          Real.exp (-2 * ((n + (M + 2) : ℕ) : ℝ) * t) *
            (∏ k ∈ Finset.range (n + (M + 2)), (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))) ≤
            (Pconst * t ^ (M + 2)) * (Real.exp (-2 * t)) ^ n := by
      intro n
      have hnn : 0 ≤ ∏ k ∈ Finset.range (n + (M + 2)),
          (1 - Real.exp (-(4 * (k : ℝ) + 2) * t)) :=
        Finset.prod_nonneg fun k _ => by
          have hk : 0 < (4 * (k : ℝ) + 2) * t := mul_pos (by positivity) ht0
          simpa only [neg_mul] using (h1sub _ hk).1
      refine ⟨mul_nonneg (Real.exp_pos _).le hnn, ?_⟩
      have hpr :
          ∏ k ∈ Finset.range (n + (M + 2)), (1 - Real.exp (-(4 * (k : ℝ) + 2) * t)) ≤
            Pconst * t ^ (M + 2) := by
        rw [← Finset.prod_range_mul_prod_Ico _ (Nat.le_add_left (M + 2) n)]
        have hico : ∏ k ∈ Finset.Ico (M + 2) (n + (M + 2)),
            (1 - Real.exp (-(4 * (k : ℝ) + 2) * t)) ≤ 1 :=
          (Finset.prod_induction _ (fun x => 0 ≤ x ∧ x ≤ 1) (fun _ _ a b => ⟨mul_nonneg a.1 b.1,
            mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun k _ => ⟨by simpa only [neg_mul]
            using (h1sub ((4 * k + 2) * t) (by positivity)).1, sub_le_self 1 (Real.exp_pos _).le⟩).2
        have hfirst : ∏ k ∈ Finset.range (M + 2),
            (1 - Real.exp (-(4 * (k : ℝ) + 2) * t)) ≤ Pconst * t ^ (M + 2) := by
          calc
            ∏ k ∈ Finset.range (M + 2), (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))
              ≤ ∏ k ∈ Finset.range (M + 2), ((4 * (k : ℝ) + 2) * t) :=
                by
                  induction (M + 2) with | zero => simp | succ r ih =>
                  have hr := h1sub ((4 * (r : ℝ) + 2) * t) (mul_pos (by positivity) ht0)
                  rw [show -((4 * (r : ℝ) + 2) * t) = -(4 * r + 2) * t by ring] at hr
                  simpa only [Finset.prod_range_succ] using mul_le_mul ih hr.2 hr.1 (by positivity)
            _ = Pconst * t ^ (M + 2) := by rw [Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_range]
        calc
          _ ≤ (∏ k ∈ Finset.range (M + 2), (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))) * 1 :=
              mul_le_mul_of_nonneg_left hico
                (Finset.prod_nonneg fun k _ => (by simpa only [neg_mul] using
                    (h1sub ((4 * (k : ℝ) + 2) * t) (mul_pos (by positivity) ht0)).1))
          _ ≤ Pconst * t ^ (M + 2) := by rw [mul_one]; exact hfirst
      have hexp_le : Real.exp (-2 * ((n + (M + 2) : ℕ) : ℝ) * t) ≤ (Real.exp (-2 * t)) ^ n := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hm2 : 0 ≤ ((M : ℝ) + 2) * t := mul_nonneg (by positivity) ht0.le
        push_cast; linarith
      calc
        _ ≤ (Real.exp (-2 * t)) ^ n * (Pconst * t ^ (M + 2)) :=
            mul_le_mul hexp_le hpr hnn (by positivity)
        _ = (Pconst * t ^ (M + 2)) * (Real.exp (-2 * t)) ^ n := mul_comm _ _
    have hdom : Summable fun n : ℕ => (Pconst * t ^ (M + 2)) * (Real.exp (-2 * t)) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have hsumm : Summable fun n : ℕ =>
        Real.exp (-2 * ((n + (M + 2) : ℕ) : ℝ) * t) *
          ∏ k ∈ Finset.range (n + (M + 2)), (1 - Real.exp (-(4 * (k : ℝ) + 2) * t)) :=
      Summable.of_nonneg_of_le (fun n => (hterm_le n).1) (fun n => (hterm_le n).2) hdom
    rw [abs_of_nonneg (tsum_nonneg fun n => (hterm_le n).1)]
    have hdenom : t / (1 - Real.exp (-2 * t)) ≤ Real.exp 2 := by
      have h1 : 0 < 1 - Real.exp (-2 * t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      rw [div_le_iff₀ h1]
      have h2 : 2 * t * Real.exp (-2 * t) ≤ 1 - Real.exp (-2 * t) := by
        have := Real.add_one_le_exp (2 * t)
        have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos (-2 * t)).le
        rw [add_mul, one_mul, ← Real.exp_add,
          show 2 * t + -2 * t = 0 by ring, Real.exp_zero] at hmul
        linarith
      have h3 : Real.exp (-2) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
      have h4 : t * Real.exp (-2) ≤ 1 - Real.exp (-2 * t) := by
        calc t * Real.exp (-2) ≤ 2 * t * Real.exp (-2) := by linarith [mul_pos ht0 (Real.exp_pos
          (-2))]
          _ ≤ 2 * t * Real.exp (-2 * t) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ 1 - Real.exp (-2 * t) := h2
      have hmul := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 2).le
      rwa [← mul_assoc, mul_comm (Real.exp 2) t, mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one] at hmul
    calc
      ∑' n : ℕ, _ ≤ ∑' n : ℕ, (Pconst * t ^ (M + 2)) * (Real.exp (-2 * t)) ^ n :=
          Summable.tsum_le_tsum (fun n => (hterm_le n).2) hsumm hdom
      _ = Pconst * t ^ (M + 1) * (t / (1 - Real.exp (-2 * t))) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith)), pow_succ t (M + 1)]
          ring
      _ ≤ Pconst * t ^ (M + 1) * Real.exp 2 :=
          mul_le_mul_of_nonneg_left hdenom (by positivity)
      _ = Real.exp 2 * Pconst * t ^ (M + 1) := by ring
  -- 2. RHS asymptotic from Rogers + psi6_theta_asymptotic at u = (2 / 3) * t:
  obtain ⟨Cth, hCth0, hCth⟩ := psi6_theta_asymptotic M
  let thSeries : PowerSeries ℚ :=
    PowerSeries.mk fun j => (2 / 3 : ℚ) ^ j * eulerThirdNumber j / (j.factorial : ℚ)
  have hth_t :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        |(if t = 0 then (1 : ℝ)
          else ∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * ((2 / 3 : ℝ) * t))) -
          ∑ j ∈ Finset.range (M + 1), (PowerSeries.coeff (R := ℚ) j thSeries : ℝ) * t ^ j| ≤
          C * t ^ (M + 1) := by
    refine ⟨Cth, hCth0, fun t ht0 ht1 => ?_⟩
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · have h0 : ∑ j ∈ Finset.range (M + 1),
      (PowerSeries.coeff (R := ℚ) j thSeries : ℝ) * (0 : ℝ) ^ j = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [thSeries, eulerThirdNumber_recurrence.1]
        · intro j _ hj; simp [zero_pow hj]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h
      simp [h0]
    · rw [if_neg htp.ne']
      have hu0 : 0 < (2 / 3 : ℝ) * t := by positivity
      have hu1 : (2 / 3 : ℝ) * t ≤ 1 := by linarith
      have h1 := hCth ((2 / 3 : ℝ) * t) hu0 hu1
      have hrew :
          ∑ j ∈ Finset.range (M + 1), (PowerSeries.coeff (R := ℚ) j thSeries : ℝ) * t ^ j =
            ∑ j ∈ Finset.range (M + 1),
              (eulerThirdNumber j : ℝ) * ((2 / 3 : ℝ) * t) ^ j / (j.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [thSeries, PowerSeries.coeff_mk, mul_pow]
        push_cast; ring
      have hpow : ((2 / 3 : ℝ) * t) ^ (M + 1) ≤ t ^ (M + 1) := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (pow_nonneg ht0 _)
          (pow_le_one₀ (by norm_num) (by norm_num))
      rw [hrew]
      exact h1.trans (mul_le_mul_of_nonneg_left hpow hCth0)
  obtain ⟨Crhs, hCrhs0, hCrhs⟩ :=
    taylor_approx_mul (taylor_exp_scale_approx (2 / 3 : ℚ) M) hth_t
  -- 3. For every 0 < t ≤ 1, Rogers's identity equates LHS(t) and RHS(t)!
  have hrogers_eq : ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, Real.exp (-2 * (n : ℝ) * t) *
          ∏ k ∈ Finset.range n, (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))) =
        Real.exp ((2 / 3 : ℝ) * t) *
          (∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * ((2 / 3 : ℝ) * t))) := by
    intro t ht
    set p : ℝ := Real.exp (-2 * t)
    have hp : |p| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
    obtain ⟨hr1, hr2⟩ := rogers_false_theta_identity hp
    have hlhs :
        (∑' n : ℕ, Real.exp (-2 * (n : ℝ) * t) *
            ∏ k ∈ Finset.range n, (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))) =
          ∑' n : ℕ, p ^ n * ∏ k ∈ Finset.range n, (1 - p ^ (2 * k + 1)) := by
      refine tsum_congr fun n => ?_
      congr 1
      · simp only [p, ← Real.exp_nat_mul]; congr 1; ring
      · refine Finset.prod_congr rfl fun k _ => ?_
        simp only [p, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hrhs :
        (∑' r : ℕ, (psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3)) =
          Real.exp ((2 / 3 : ℝ) * t) *
            ∑' r : ℕ, (psi6 r : ℝ) * Real.exp (-(r : ℝ) ^ 2 * ((2 / 3 : ℝ) * t)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun r => ?_
      by_cases h0 : psi6 r = 0
      · simp [h0]
      · have hmod : 3 ∣ r ^ 2 - 1 := by
          unfold psi6 at h0
          have : r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 4 ∨ r % 6 = 5 := by
            have : r % 6 < 6 := Nat.mod_lt r (by omega)
            by_cases h1 : r % 6 = 0; · simp [h1] at h0
            by_cases h2 : r % 6 = 3; · simp [h2] at h0
            omega
          have hq : r = 6 * (r / 6) + r % 6 := (Nat.div_add_mod r 6).symm
          set q6 := r / 6
          rcases this with h | h | h | h
          · refine ⟨12 * q6 ^ 2 + 4 * q6, ?_⟩
            rw [hq, h, show (6 * q6 + 1) ^ 2 = (36 * q6 ^ 2 + 12 * q6) + 1 by ring,
              Nat.add_sub_cancel]; ring
          · refine ⟨12 * q6 ^ 2 + 8 * q6 + 1, ?_⟩
            rw [hq, h, show (6 * q6 + 2) ^ 2 = (36 * q6 ^ 2 + 24 * q6 + 3) + 1 by ring,
              Nat.add_sub_cancel]; ring
          · refine ⟨12 * q6 ^ 2 + 16 * q6 + 5, ?_⟩
            rw [hq, h, show (6 * q6 + 4) ^ 2 = (36 * q6 ^ 2 + 48 * q6 + 15) + 1 by ring,
              Nat.add_sub_cancel]; ring
          · refine ⟨12 * q6 ^ 2 + 20 * q6 + 8, ?_⟩
            rw [hq, h, show (6 * q6 + 5) ^ 2 = (36 * q6 ^ 2 + 60 * q6 + 24) + 1 by ring,
              Nat.add_sub_cancel]; ring
        have hr1_le : 1 ≤ r ^ 2 := by
          rcases r with _ | r
          · simp [psi6] at h0
          · exact Nat.one_le_pow 2 (r + 1) (Nat.succ_pos r)
        have hdiv : (((r ^ 2 - 1) / 3 : ℕ) : ℝ) = ((r : ℝ) ^ 2 - 1) / 3 := by
          obtain ⟨d, hd⟩ := hmod
          rw [hd, Nat.mul_div_cancel_left d (by omega : 0 < 3)]
          have hdr : (r : ℝ) ^ 2 - 1 = 3 * (d : ℝ) := by
            have : r ^ 2 = 3 * d + 1 := by omega
            have hcast : (r : ℝ) ^ 2 = 3 * (d : ℝ) + 1 := by exact_mod_cast this
            linarith
          rw [hdr]; ring
        simp only [p, ← Real.exp_nat_mul, hdiv]
        rw [mul_left_comm (Real.exp ((2 / 3 : ℝ) * t)), ← Real.exp_add]
        congr 2; ring
    rw [hlhs, hr1, hr2, hrhs]
  -- 4. Equate coefficients of t^M!
  obtain ⟨Cfin, hCfin0, hCfin⟩ := hfin_approx
  obtain ⟨Ctl, hCtl0, hCtl⟩ := htail_approx
  have hpoly_bound : ∀ t : ℝ, 0 < t → t ≤ 1 →
      |∑ r ∈ Finset.range (M + 1),
          ((a209832 r : ℝ) / (r.factorial : ℝ) -
            (PowerSeries.coeff (R := ℚ) r
              (PowerSeries.rescale (2 / 3 : ℚ) (PowerSeries.exp ℚ) * thSeries) : ℝ)) * t ^ r| ≤
        (Cfin + Ctl + Crhs) * t ^ (M + 1) := by
    intro t ht0 ht1
    set Lfull : ℝ := ∑' n : ℕ, Real.exp (-2 * (n : ℝ) * t) *
      ∏ k ∈ Finset.range n, (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))
    set Lfin : ℝ := ∑ n ∈ Finset.range (M + 2), Real.exp (-2 * (n : ℝ) * t) *
      ∏ k ∈ Finset.range n, (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))
    set Ltail : ℝ := ∑' n : ℕ, Real.exp (-2 * ((n + (M + 2) : ℕ) : ℝ) * t) *
      ∏ k ∈ Finset.range (n + (M + 2)), (1 - Real.exp (-(4 * (k : ℝ) + 2) * t))
    have hsplitL : Lfull = Lfin + Ltail := by
      have hp : |Real.exp (-2 * t)| < 1 := by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
      have hsumm : Summable fun n : ℕ =>
          Real.exp (-2 * (n : ℝ) * t) *
            ∏ k ∈ Finset.range n, (1 - Real.exp (-(4 * (k : ℝ) + 2) * t)) := by
        have h0 := rogers_tail_summable hp 0
        refine h0.congr fun n => ?_
        simp only [Nat.zero_add, ← Real.exp_nat_mul]
        congr 1
        · exact congrArg Real.exp (by simp only [mul_zero, zero_add, mul_one]; ring1)
        · refine Finset.prod_congr rfl fun k _ => by
            congr 2; push_cast; ring
      exact (hsumm.sum_add_tsum_nat_add (M + 2)).symm
    have b1 := hCfin t ht0.le ht1
    have b2 := hCtl t ht0 ht1
    have b3 := hCrhs t ht0.le ht1
    simp only [if_neg ht0.ne', show ((2 / 3 : ℚ) : ℝ) = 2 / 3 by norm_num] at b3
    rw [← hrogers_eq t ht0] at b3
    simp only [sub_mul, Finset.sum_sub_distrib]
    set P1 := ∑ r ∈ Finset.range (M + 1), (a209832 r : ℝ) / (r.factorial : ℝ) * t ^ r
    set P2 := ∑ r ∈ Finset.range (M + 1),
      (PowerSeries.coeff (R := ℚ) r
        (PowerSeries.rescale (2 / 3 : ℚ) (PowerSeries.exp ℚ) * thSeries) : ℝ) * t ^ r
    have htri : |P1 - P2| ≤ |Lfin - P1| + |Ltail| + |Lfull - P2| := by
      calc |P1 - P2| = |(Lfull - P2) - (Lfin - P1) - Ltail| := by congr 1; rw [hsplitL]; ring
        _ ≤ |(Lfull - P2) - (Lfin - P1)| + |Ltail| := abs_sub _ _
        _ ≤ |Lfull - P2| + |Lfin - P1| + |Ltail| := by linarith [abs_sub (Lfull - P2) (Lfin - P1)]
        _ = |Lfin - P1| + |Ltail| + |Lfull - P2| := by ring
    linarith
  have heqM := poly_coeff_eq_of_bigO hpoly_bound M le_rfl
  have hprod_coeff :
      PowerSeries.coeff M (PowerSeries.rescale (2 / 3 : ℚ) (PowerSeries.exp ℚ) * thSeries) =
        ((2 / 3 : ℚ) ^ M *
          ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℚ) * eulerThirdNumber j) /
          (M.factorial : ℚ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum, Finset.sum_div]
    have hswap := Finset.sum_range_reflect
      (fun i =>
        PowerSeries.coeff i (PowerSeries.rescale (2 / 3 : ℚ) (PowerSeries.exp ℚ)) *
          PowerSeries.coeff (M - i) thSeries) (M + 1)
    simp only [Nat.add_sub_cancel] at hswap
    rw [← hswap]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjM : j ≤ M := by have := Finset.mem_range.mp hj; omega
    simp only [Nat.sub_sub_self hjM, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      thSeries, PowerSeries.coeff_mk]
    have hpow : (2 / 3 : ℚ) ^ (M - j) * (2 / 3 : ℚ) ^ j = (2 / 3 : ℚ) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hjM]
    have hch : (Nat.choose M j : ℚ) * (j.factorial : ℚ) * ((M - j).factorial : ℚ) =
        (M.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjM
    have hfj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfmj : ((M - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - j))
    have hch0 : (Nat.choose M j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjM).ne'
    rw [← hch, ← hpow, show (algebraMap ℚ ℚ) = RingHom.id ℚ from rfl, RingHom.id_apply]
    field_simp [hfj, hfmj, hch0]
  have heqQ : a209832 M / (M.factorial : ℚ) =
      PowerSeries.coeff M (PowerSeries.rescale (2 / 3 : ℚ) (PowerSeries.exp ℚ) * thSeries) := by
    exact_mod_cast heqM
  rw [hprod_coeff] at heqQ
  have hfM : (M.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  exact (div_left_inj' hfM).mp heqQ

/-- Positivity and Glaisher `H'`-number structure of `R_j`: `R_0 = 1`, and for every `j ≥ 1` there
exists a positive integer `H' ≥ 1` (Glaisher's `H'`-number, OEIS A002114) with `R_j = 2 H'`. -/
theorem eulerThirdNumber_glaisher :
    eulerThirdNumber 0 = 1 ∧
      ∀ j : ℕ, 1 ≤ j → ∃ H' : ℕ, 0 < H' ∧ eulerThirdNumber j = 2 * (H' : ℚ) := by
  refine ⟨eulerThirdNumber_recurrence.1, fun j hj => ?_⟩
  -- Integrality and evenness from the recurrence; positivity from (-1)^j R_j via sin L-series!
  have heven : ∀ m : ℕ, 1 ≤ m → ∃ z : ℤ, eulerThirdNumber m = 2 * (z : ℚ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      refine ⟨-∑ r ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + 1 - r) * (Nat.choose (2 * (k + 1)) (2 * r) : ℤ) *
            (if r = 0 then 1 else 2 * (eulerThirdNumber r / 2).num), ?_⟩
      rw [eulerThirdNumber_recurrence.2 k, Int.cast_neg, Int.cast_sum, mul_neg, neg_mul]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      push_cast
      rcases Nat.eq_zero_or_pos r with rfl | hrp
      · simp [eulerThirdNumber_recurrence.1]
      · obtain ⟨zr, hzr⟩ := ih r (Finset.mem_range.mp hr) hrp
        have hnum : ((eulerThirdNumber r / 2).num : ℚ) = (zr : ℚ) := by
          rw [hzr, mul_div_cancel_left₀ _ two_ne_zero]; norm_cast
        rw [if_neg hrp.ne', hnum, hzr]
  obtain ⟨z, hz⟩ := heven j hj
  have hpos : 0 < eulerThirdNumber j := by
    have hbern := eulerThirdNumber_eq_bernoulli j
    have hsin1 := hasSum_one_div_nat_pow_mul_sin (k := j) (by omega)
      (x := (1 / 6 : ℝ)) ⟨by norm_num, by norm_num⟩
    have hsin2 := hasSum_one_div_nat_pow_mul_sin (k := j) (by omega)
      (x := (1 / 3 : ℝ)) ⟨by norm_num, by norm_num⟩
    have hsum := hsin1.add hsin2
    have hchi : ∀ n : ℕ,
        1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 6)) +
          1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 3)) =
        Real.sqrt 3 *
          (if n % 6 = 1 then 1 / (n : ℝ) ^ (2 * j + 1)
           else if n % 6 = 5 then -(1 / (n : ℝ) ^ (2 * j + 1)) else 0) := by
      intro n
      have hq : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
      have ha1 : 2 * Real.pi * (n : ℝ) * (1 / 6) =
          ((n % 6 : ℕ) : ℝ) * (Real.pi / 3) + ((n / 6 : ℕ) : ℝ) * (2 * Real.pi) := by
        (conv_lhs => rw [hq]); push_cast; ring
      have ha2 : 2 * Real.pi * (n : ℝ) * (1 / 3) =
          ((n % 6 : ℕ) : ℝ) * (2 * Real.pi / 3) + ((2 * (n / 6) : ℕ) : ℝ) * (2 * Real.pi) := by
        (conv_lhs => rw [hq]); push_cast; ring
      rw [ha1, ha2, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      have hcases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
        omega
      rcases hcases with h | h | h | h | h | h
      · simp [h]
      · simp only [h, Nat.cast_one, one_mul, ↓reduceIte]
        have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
            Real.sin_pi_div_three]
        rw [Real.sin_pi_div_three, hs2]; ring
      · simp only [h, Nat.cast_ofNat, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ 5 by omega,
          ↓reduceIte]
        have hs1 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
          rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
            Real.sin_pi_div_three]
        have hs2 : Real.sin (2 * (2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
          rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_three]
        rw [hs1, hs2]; ring
      · simp only [h, Nat.cast_ofNat, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 5 by omega,
          ↓reduceIte, mul_zero]
        rw [show 3 * (Real.pi / 3) = Real.pi by ring,
          show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring, Real.sin_pi, Real.sin_two_pi]
        ring
      · simp only [h, Nat.cast_ofNat, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 5 by omega,
          ↓reduceIte, mul_zero]
        have hs1 : Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
          rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_three]
        have hs2 : Real.sin (4 * (2 * Real.pi / 3)) = Real.sqrt 3 / 2 := by
          rw [show 4 * (2 * Real.pi / 3) = (Real.pi - Real.pi / 3) + 2 * Real.pi by ring,
            Real.sin_add_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
        rw [hs1, hs2]; ring
      · simp only [h, Nat.cast_ofNat, show (5 : ℕ) ≠ 1 by omega, ↓reduceIte]
        have hs1 : Real.sin (5 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
          rw [show 5 * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub,
            Real.sin_pi_div_three]
        have hs2 : Real.sin (5 * (2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
          rw [show 5 * (2 * Real.pi / 3) = (Real.pi / 3 + Real.pi) + 2 * Real.pi by ring,
            Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]
        rw [hs1, hs2]; ring
    have hL_pos :
        0 < (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 / ((2 * j + 1).factorial : ℝ) *
          (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) := by
      have hval :
          (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 / ((2 * j + 1).factorial : ℝ) *
            (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) =
          ∑' k : ℕ, Real.sqrt 3 *
            (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
              1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)) := by
        have hblock : ∀ N : ℕ,
            ∑ n ∈ Finset.range (6 * N),
              (1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 6)) +
                1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 3))) =
            ∑ k ∈ Finset.range N, Real.sqrt 3 *
              (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
                1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [show 6 * (N + 1) = 6 * N + 1 + 1 + 1 + 1 + 1 + 1 by omega]
            iterate 6 rw [Finset.sum_range_succ]
            rw [ih, Finset.sum_range_succ]
            simp only [hchi, Nat.mul_mod_right,
              show (6 * N + 1) % 6 = 1 by omega, show (6 * N + 2) % 6 = 2 by omega,
              show (6 * N + 3) % 6 = 3 by omega, show (6 * N + 4) % 6 = 4 by omega,
              show (6 * N + 5) % 6 = 5 by omega, ↓reduceIte]
            norm_num; ring
        have hpair_nn : ∀ k : ℕ,
            0 ≤ Real.sqrt 3 *
              (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
                1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)) := fun k => by
          refine mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr ?_)
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _)
        have ht1 := hsum.tendsto_sum_nat.comp
          (Filter.tendsto_atTop_mono (fun N : ℕ => (by omega : N ≤ 6 * N)) Filter.tendsto_id)
        change Filter.Tendsto (fun N => ∑ n ∈ Finset.range (6 * N), _) Filter.atTop _ at ht1
        simp_rw [hblock] at ht1
        have hhas_pair : HasSum
            (fun k : ℕ => Real.sqrt 3 *
              (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
                1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1))) _ :=
          (hasSum_iff_tendsto_nat_of_nonneg hpair_nn _).mpr ht1
        simp only [bpolyReal, mul_add]; rw [← hhas_pair.tsum_eq]
      rw [hval]
      have hterm_pos : ∀ k : ℕ,
          0 < Real.sqrt 3 *
            (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
              1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)) := fun k => by
        refine mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sub_pos.mpr ?_)
        exact one_div_lt_one_div_of_lt (by positivity)
          (pow_lt_pow_left₀ (by push_cast; linarith) (by positivity) (by omega))
      have hsumm_pair : Summable fun k : ℕ => Real.sqrt 3 *
          (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
            1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)) := by
        refine Summable.of_nonneg_of_le (fun k => (hterm_pos k).le)
          (fun k => mul_le_mul_of_nonneg_left
            (sub_le_self _ (by positivity)) (Real.sqrt_nonneg 3)) ?_
        refine (((Real.summable_nat_pow_inv.mpr (by omega : 1 < 2 * j + 1)).comp_injective
          (fun a b (h : 6 * a + 1 = 6 * b + 1) => by omega)).mul_left
          (Real.sqrt 3)).congr fun k => by simp [one_div]
      exact hsumm_pair.tsum_pos (fun k => (hterm_pos k).le) 0 (hterm_pos 0)
    have hrel :
        (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 / ((2 * j + 1).factorial : ℝ) *
          (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) =
        (Real.pi ^ (2 * j + 1) / (2 * (9 : ℝ) ^ j * ((2 * j).factorial : ℝ))) *
          (eulerThirdNumber j : ℝ) := by
      have hbr : (-1 : ℝ) ^ j * (eulerThirdNumber j : ℝ) =
          -2 * (6 : ℝ) ^ (2 * j) / (2 * (j : ℝ) + 1) *
            (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) := by
        have hq := congrArg (fun z : ℚ => (z : ℝ)) hbern
        have hc : ∀ q : ℚ, bpolyReal (2 * j + 1) (q : ℝ) =
            (((Polynomial.bernoulli (2 * j + 1)).eval q : ℚ) : ℝ) := fun q => by
          rw [bpolyReal, Polynomial.eval_map]
          exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) _
        rw [show (1 / 6 : ℝ) = ((1 / 6 : ℚ) : ℝ) by norm_num,
          show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num, hc, hc]
        push_cast at hq; linarith
      have hbs : bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3) =
          -((2 * (j : ℝ) + 1) / (2 * (6 : ℝ) ^ (2 * j))) *
            ((-1 : ℝ) ^ j * (eulerThirdNumber j : ℝ)) := by
        have h6 : (6 : ℝ) ^ (2 * j) ≠ 0 := by positivity
        have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h6, h2j1] at hbr ⊢; linarith
      have hjj : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j = -1 := by
        rw [pow_succ, mul_comm ((-1 : ℝ) ^ j) (-1), mul_assoc, ← mul_pow,
          show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, mul_one]
      have hfac : ((2 * j + 1).factorial : ℝ) = (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h269 : (2 : ℝ) ^ (2 * j + 1) / (6 : ℝ) ^ (2 * j) = 2 / (9 : ℝ) ^ j := by
        have h6 : (6 : ℝ) ^ (2 * j) = (2 : ℝ) ^ (2 * j) * (3 : ℝ) ^ (2 * j) := by
          rw [← mul_pow]; norm_num
        have h9 : (3 : ℝ) ^ (2 * j) = (9 : ℝ) ^ j := by rw [pow_mul]; norm_num
        rw [pow_succ (2 : ℝ) (2 * j), h6, h9]
        have h2 : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
        have h9' : (9 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2, h9']
      rw [hbs, hfac, mul_pow 2 Real.pi]
      have h6 : (6 : ℝ) ^ (2 * j) ≠ 0 := by positivity
      have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have hf2j : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h9 : (9 : ℝ) ^ j ≠ 0 := by positivity
      have hstep :
          (-1 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (2 * j + 1)) / 2 /
              ((2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ)) *
              (-((2 * (j : ℝ) + 1) / (2 * (6 : ℝ) ^ (2 * j))) *
                ((-1 : ℝ) ^ j * (eulerThirdNumber j : ℝ))) =
            (-((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j)) *
              ((2 : ℝ) ^ (2 * j + 1) / (6 : ℝ) ^ (2 * j)) *
              (Real.pi ^ (2 * j + 1) / (4 * ((2 * j).factorial : ℝ))) *
              (eulerThirdNumber j : ℝ) := by
        field_simp [h6, h2j1, hf2j]; ring
      rw [hstep, hjj, neg_neg, one_mul, h269]; ring
    rw [hrel] at hL_pos
    have hcoef_pos : 0 < Real.pi ^ (2 * j + 1) / (2 * (9 : ℝ) ^ j * ((2 * j).factorial : ℝ)) :=
      div_pos (pow_pos Real.pi_pos _) (by positivity)
    have hr : (0 : ℝ) < (eulerThirdNumber j : ℝ) :=
      pos_of_mul_pos_right hL_pos hcoef_pos.le
    exact_mod_cast hr
  have hz_pos : 0 < z := by
    rw [hz] at hpos
    have : (0 : ℚ) < (z : ℚ) := by linarith
    exact_mod_cast this
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hz]; congr 1
  exact_mod_cast (Int.toNat_of_nonneg hz_pos.le).symm
/-! ## Section 3: Continuous dual Hahn orthogonality, Bala's `S`-fraction, Hankel determinants -/

private lemma gauss_quadratic_poly_identity (k : ℕ) (α : ℚ) :
    ∑ r ∈ Finset.range (k + 1),
        (∏ i ∈ Finset.range r, (-α + (i : ℚ))) / (r.factorial : ℚ) *
          (Nat.choose (2 * k - r) k : ℚ) * (2 : ℚ) ^ r / (2 : ℚ) ^ (2 * k) =
      (∏ j ∈ Finset.range k, ((1 - α) / 2 + (j : ℚ))) / (k.factorial : ℚ) := by
  let P : Polynomial ℚ :=
    ∑ r ∈ Finset.range (k + 1),
      Polynomial.C
          ((Nat.choose (2 * k - r) k : ℚ) * (2 : ℚ) ^ r /
            ((r.factorial : ℚ) * (2 : ℚ) ^ (2 * k))) *
        ∏ i ∈ Finset.range r, (Polynomial.C (i : ℚ) - Polynomial.X)
  let Q : Polynomial ℚ :=
    Polynomial.C (1 / (k.factorial : ℚ)) *
      ∏ j ∈ Finset.range k,
        (Polynomial.C ((1 : ℚ) / 2 + (j : ℚ)) - Polynomial.C (1 / 2 : ℚ) * Polynomial.X)
  suffices hPQ : P = Q by
    have he := congrArg (Polynomial.eval α) hPQ
    simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at he
    convert he using 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hpr : ∏ i ∈ Finset.range r, (-α + (i : ℚ)) =
          ∏ i ∈ Finset.range r, ((i : ℚ) - α) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hpr]; ring
    · have hpr : ∏ j ∈ Finset.range k, ((1 - α) / 2 + (j : ℚ)) =
          ∏ j ∈ Finset.range k, (1 / 2 + (j : ℚ) - 1 / 2 * α) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hpr]; ring
  -- Both P - Q have degree < k and vanish at the k distinct odd integers α = 2 m + 1 (0 ≤ m < k)!
  have hvan : ∀ m : ℕ, m < k → (P - Q).eval ((2 * m + 1 : ℕ) : ℚ) = 0 := by
    intro m hm
    set d : ℕ := 2 * m + 1
    have hdk : d ≤ 2 * k := by omega
    have hQ0 : Q.eval (d : ℚ) = 0 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      suffices ∏ j ∈ Finset.range k, ((1 : ℚ) / 2 + (j : ℚ) - 1 / 2 * (d : ℚ)) = 0 by
        rw [this, mul_zero]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
      simp only [d]; push_cast; ring
    have hP0 : P.eval (d : ℚ) = 0 := by
      -- Multiply by 2^(2k): equals [X^k] ((1 + X)^(2k - d) * (X - 1)^d), which is 0 by X ↔ 1/X!
      let F : Polynomial ℚ := (1 + Polynomial.X) ^ (2 * k - d) * (Polynomial.X - 1) ^ d
      have hF_coeff : F.coeff k = (2 : ℚ) ^ (2 * k) * P.eval (d : ℚ) := by
        have hF_eq : F = ∑ r ∈ Finset.range (d + 1),
            Polynomial.C ((-2 : ℚ) ^ r * (Nat.choose d r : ℚ)) *
              (1 + Polynomial.X) ^ (2 * k - r) := by
          have hsub : (Polynomial.X - 1 : Polynomial ℚ) = (1 + Polynomial.X) + Polynomial.C (-2)
            := by
            rw [map_neg, map_ofNat]; ring
          rw [show F = (1 + Polynomial.X) ^ (2 * k - d) *
              ((Polynomial.X - 1) ^ d) from rfl, hsub, add_comm (1 + Polynomial.X),
            Commute.add_pow (Commute.all _ _) d, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrd : r ≤ d := by have := Finset.mem_range.mp hr; omega
          rw [mul_comm (Polynomial.C (-2 : ℚ) ^ r)]
          have hpow_merge :
              (1 + Polynomial.X : Polynomial ℚ) ^ (2 * k - d) *
                ((1 + Polynomial.X) ^ (d - r) * Polynomial.C (-2 : ℚ) ^ r *
                  (Nat.choose d r : Polynomial ℚ)) =
              Polynomial.C ((-2 : ℚ) ^ r * (Nat.choose d r : ℚ)) *
                (1 + Polynomial.X) ^ (2 * k - r) := by
            rw [map_mul, ← Polynomial.C_pow, ← map_natCast Polynomial.C (Nat.choose d r),
              show 2 * k - r = (2 * k - d) + (d - r) by omega, pow_add]
            ring
          exact hpow_merge
        have h1X : ∀ n : ℕ, ((1 + Polynomial.X : Polynomial ℚ) ^ n).coeff k =
            (Nat.choose n k : ℚ) := fun n => by
          rw [add_comm, Polynomial.coeff_X_add_one_pow]
        have hsum_eq :
            ∑ r ∈ Finset.range (d + 1),
                (-2 : ℚ) ^ r * (Nat.choose d r : ℚ) * (Nat.choose (2 * k - r) k : ℚ) =
              ∑ r ∈ Finset.range (k + 1),
                (-2 : ℚ) ^ r * (Nat.choose d r : ℚ) * (Nat.choose (2 * k - r) k : ℚ) := by
          rcases le_or_gt d k with hle | hgt
          · refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnr => ?_
            have : d < r := by
              have := Finset.mem_range.mp hr; have := Finset.mem_range.not.mp hnr; omega
            rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, mul_zero, zero_mul]
          · symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnr => ?_
            have : 2 * k - r < k := by
              have := Finset.mem_range.mp hr; have := Finset.mem_range.not.mp hnr; omega
            rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, mul_zero]
        rw [hF_eq, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, h1X]
        rw [hsum_eq]
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hdesc : ∏ i ∈ Finset.range r, ((i : ℚ) - (d : ℚ)) =
            (-1 : ℚ) ^ r * (Nat.choose d r : ℚ) * (r.factorial : ℚ) := by
          have hd1 : ∀ s : ℕ, ∏ i ∈ Finset.range s, ((i : ℚ) - (d : ℚ)) =
              (-1 : ℚ) ^ s * ∏ i ∈ Finset.range s, ((d : ℚ) - (i : ℚ)) := fun s => by
            induction s with
            | zero => simp
            | succ s ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]; ring
          have hd2 : ∀ s : ℕ, ∏ i ∈ Finset.range s, ((d : ℚ) - (i : ℚ)) =
              (Nat.descFactorial d s : ℚ) := fun s => by
            induction s with
            | zero => simp
            | succ s ih =>
              rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm (d - s)]
              rcases le_or_gt s d with hle | hgt
              · push_cast [hle]; ring
              · have h0 : d.descFactorial s = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
                simp [h0]
          rw [hd1, hd2, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
        have hrf : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have h2k : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
        rw [hdesc, show (-2 : ℚ) ^ r = (-1 : ℚ) ^ r * (2 : ℚ) ^ r by rw [← mul_pow]; norm_num]
        field_simp [hrf, h2k]
      have hF_anti : F.coeff k = -F.coeff k := by
        have hrev : ∀ (n : ℕ) (R : Polynomial ℚ),
            (∀ i, R.coeff i = -R.coeff (n - i)) → n = 2 * k → R.coeff k = -R.coeff k := by
          intro n R hR hn; simpa [hn, Nat.two_mul] using hR k
        -- Direct coefficient antisymmetry of F = (1 + X)^(2k - d) * (X - 1)^d (d = 2m + 1 odd):
        have hF_sym : F.coeff k = -F.coeff (2 * k - k) := by
          rw [show F = (1 + Polynomial.X) ^ (2 * k - d) * (Polynomial.X - 1) ^ d from rfl,
            Polynomial.coeff_mul, Polynomial.coeff_mul]
          let S := (Finset.antidiagonal k).filter fun p => p.1 ≤ 2 * k - d ∧ p.2 ≤ d
          have hrestrict :
              ∑ p ∈ Finset.antidiagonal k,
                  ((1 + Polynomial.X : Polynomial ℚ) ^ (2 * k - d)).coeff p.1 *
                    ((Polynomial.X - 1 : Polynomial ℚ) ^ d).coeff p.2 =
                ∑ p ∈ S,
                  (Nat.choose (2 * k - d) p.1 : ℚ) *
                    ((-1 : ℚ) ^ (d - p.2) * (Nat.choose d p.2 : ℚ)) := by
            rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
            · refine Finset.sum_congr rfl fun p hp => ?_
              have hc1 : ((1 + Polynomial.X : Polynomial ℚ) ^ (2 * k - d)).coeff p.1 =
                  (Nat.choose (2 * k - d) p.1 : ℚ) := by
                rw [add_comm, Polynomial.coeff_X_add_one_pow]
              have hc2 : ((Polynomial.X - 1 : Polynomial ℚ) ^ d).coeff p.2 =
                  (-1 : ℚ) ^ (d - p.2) * (Nat.choose d p.2 : ℚ) := by
                rw [sub_eq_add_neg, show (-1 : Polynomial ℚ) = Polynomial.C (-1) by simp,
                  Commute.add_pow (Commute.all _ _) d, Polynomial.finsetSum_coeff]
                rw [Finset.sum_eq_single p.2]
                · rw [← Polynomial.C_pow, ← map_natCast Polynomial.C (d.choose p.2),
                    mul_assoc, ← map_mul, Polynomial.coeff_X_pow_mul', if_pos (le_refl p.2),
                    Nat.sub_self, Polynomial.coeff_C_zero]
                · intro b _ hbp
                  rw [← Polynomial.C_pow, ← map_natCast Polynomial.C (d.choose b),
                    mul_assoc, ← map_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
                  split_ifs with h1 h2
                  · omega
                  · rfl
                  · rfl
                · intro h
                  have hp2 := (Finset.mem_filter.mp hp).2.2
                  exact absurd (Finset.mem_range.mpr (by omega)) h
              rw [hc1, hc2]
            · intro p _ hnp
              have hnot : ¬ (p.1 ≤ 2 * k - d ∧ p.2 ≤ d) := fun h =>
                hnp (Finset.mem_filter.mpr ⟨‹_›, h⟩)
              by_cases h1 : p.1 ≤ 2 * k - d
              · have h2 : d < p.2 := by omega
                have hdeg : ((Polynomial.X - 1 : Polynomial ℚ) ^ d).natDegree ≤ d :=
                  (Polynomial.natDegree_pow_le).trans (by
                    rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl,
                      Polynomial.natDegree_X_sub_C, mul_one])
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg h2), mul_zero]
              · rw [add_comm (1 : Polynomial ℚ), Polynomial.coeff_X_add_one_pow,
                  Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
          rw [show 2 * k - k = k by omega, hrestrict, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun p _ => (2 * k - d - p.1, d - p.2)) ?_ ?_ ?_ ?_
          · intro p hp
            obtain ⟨ha, h1, h2⟩ := Finset.mem_filter.mp hp
            have hs := Finset.mem_antidiagonal.mp ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, by omega⟩
          · intro p1 hp1 p2 hp2 h
            obtain ⟨_, h11, h12⟩ := Finset.mem_filter.mp hp1
            obtain ⟨_, h21, h22⟩ := Finset.mem_filter.mp hp2
            have e1 : 2 * k - d - p1.1 = 2 * k - d - p2.1 := congrArg Prod.fst h
            have e2 : d - p1.2 = d - p2.2 := congrArg Prod.snd h
            exact Prod.ext (by omega) (by omega)
          · intro b hb
            obtain ⟨ha, h1, h2⟩ := Finset.mem_filter.mp hb
            have hs := Finset.mem_antidiagonal.mp ha
            refine ⟨(2 * k - d - b.1, d - b.2), Finset.mem_filter.mpr
              ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, by omega⟩,
              Prod.ext (by omega) (by omega)⟩
          · intro p hp
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
            rw [Nat.sub_sub_self h2, Nat.choose_symm h1, Nat.choose_symm h2]
            have hsign : (-1 : ℚ) ^ (d - p.2) = -(-1 : ℚ) ^ p.2 := by
              have hodd : (-1 : ℚ) ^ d = -1 := by
                simp only [d]; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
              have hsum : (-1 : ℚ) ^ (d - p.2) * (-1 : ℚ) ^ p.2 = -1 := by
                rw [← pow_add, Nat.sub_add_cancel h2, hodd]
              have hpp : (-1 : ℚ) ^ p.2 * (-1 : ℚ) ^ p.2 = 1 := by
                rw [← mul_pow, show (-1 : ℚ) * -1 = 1 by norm_num, one_pow]
              calc (-1 : ℚ) ^ (d - p.2)
                  = (-1 : ℚ) ^ (d - p.2) * ((-1 : ℚ) ^ p.2 * (-1 : ℚ) ^ p.2) := by
                    rw [hpp, mul_one]
                _ = ((-1 : ℚ) ^ (d - p.2) * (-1 : ℚ) ^ p.2) * (-1 : ℚ) ^ p.2 := by ring
                _ = -(-1 : ℚ) ^ p.2 := by rw [hsum]; ring
            rw [hsign]; ring
        simpa [Nat.two_mul] using hF_sym
      have hFk0 : F.coeff k = 0 := by linarith
      rw [hF_coeff] at hFk0
      exact (mul_eq_zero.mp hFk0).resolve_left (by positivity)
    rw [Polynomial.eval_sub, hP0, hQ0, sub_self]
  -- Degree of P - Q is strictly less than k (since coeff k agrees and all coeff > k vanish)!
  have hdegP : ∀ n : ℕ, k < n → P.coeff n = 0 := fun n hn => by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
    have hd : (∏ i ∈ Finset.range r, (Polynomial.C (i : ℚ) - Polynomial.X)).natDegree ≤ r := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hle : ∑ i ∈ Finset.range r, (Polynomial.C (i : ℚ) - Polynomial.X).natDegree ≤
          ∑ _i ∈ Finset.range r, 1 := Finset.sum_le_sum fun i _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      simpa using hle
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hdegQ : ∀ n : ℕ, k < n → Q.coeff n = 0 := fun n hn => by
    simp only [Q, Polynomial.coeff_C_mul]
    have hd : (∏ j ∈ Finset.range k,
        (Polynomial.C ((1 : ℚ) / 2 + (j : ℚ)) -
          Polynomial.C (1 / 2 : ℚ) * Polynomial.X)).natDegree ≤ k := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hle : ∑ j ∈ Finset.range k,
            (Polynomial.C ((1 : ℚ) / 2 + (j : ℚ)) -
              Polynomial.C (1 / 2 : ℚ) * Polynomial.X).natDegree ≤
          ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ =>
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      simpa using hle
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have htop : P.coeff k = Q.coeff k := by
    have hprod1 : ∀ r : ℕ,
        (∏ i ∈ Finset.range r, (Polynomial.C (i : ℚ) - Polynomial.X)).coeff r = (-1 : ℚ) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hmon : ∀ s, (∏ i ∈ Finset.range s,
          (Polynomial.C (i : ℚ) - Polynomial.X)).natDegree ≤ s :=
          fun s => (Polynomial.natDegree_prod_le _ _).trans (by
            have hle : ∑ i ∈ Finset.range s, (Polynomial.C (i : ℚ) - Polynomial.X).natDegree ≤
                ∑ _i ∈ Finset.range s, 1 := Finset.sum_le_sum fun i _ =>
              (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
            simpa using hle)
        rw [Finset.prod_range_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hmon r)), zero_mul,
          Polynomial.coeff_mul_X, ih, pow_succ]
        ring
    have hprod2 : ∀ r : ℕ,
        (∏ j ∈ Finset.range r,
          (Polynomial.C ((1 : ℚ) / 2 + (j : ℚ)) -
            Polynomial.C (1 / 2 : ℚ) * Polynomial.X)).coeff r = (-1 / 2 : ℚ) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hmon : ∀ s,
            (∏ j ∈ Finset.range s,
              (Polynomial.C ((1 : ℚ) / 2 + (j : ℚ)) -
                Polynomial.C (1 / 2 : ℚ) * Polynomial.X)).natDegree ≤ s :=
          fun s => (Polynomial.natDegree_prod_le _ _).trans (by
            calc ∑ j ∈ Finset.range s, _ ≤ ∑ _j ∈ Finset.range s, 1 :=
                  Finset.sum_le_sum fun j _ => by compute_degree!
              _ = s := by simp)
        rw [Finset.prod_range_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hmon r)), zero_mul,
          ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih, pow_succ]
        ring
    have hPk : P.coeff k = (-1 / 2 : ℚ) ^ k / (k.factorial : ℚ) := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun r hr => by
        have hrk : r < k := Finset.mem_range.mp hr
        have hd : (∏ i ∈ Finset.range r, (Polynomial.C (i : ℚ) - Polynomial.X)).natDegree ≤ r :=
          (Polynomial.natDegree_prod_le _ _).trans (by
            calc ∑ i ∈ Finset.range r, _ ≤ ∑ _i ∈ Finset.range r, 1 :=
                  Finset.sum_le_sum fun i _ => by compute_degree!
              _ = r := by simp)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hrk), mul_zero]]
      rw [zero_add, hprod1 k, show 2 * k - k = k by omega, Nat.choose_self, Nat.cast_one, one_mul,
        pow_mul (2 : ℚ) 2 k, show (2 : ℚ) ^ 2 = 2 * 2 by norm_num, mul_pow,
        show (-1 / 2 : ℚ) ^ k = (-1 : ℚ) ^ k / (2 : ℚ) ^ k by rw [div_pow]]
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      field_simp [hkf, h2k]
    have hQk : Q.coeff k = (-1 / 2 : ℚ) ^ k / (k.factorial : ℚ) := by
      simp only [Q, Polynomial.coeff_C_mul, hprod2 k]; ring
    rw [hPk, hQk]
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : (P - Q).natDegree < k := by
    by_contra hge
    have hk_le : k ≤ (P - Q).natDegree := not_lt.mp hge
    have hlc : (P - Q).coeff (P - Q).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
    apply hlc
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk_le with hkeq | hklt
    · rw [← hkeq, htop, sub_self]
    · rw [hdegP _ hklt, hdegQ _ hklt, sub_self]
  let rootsSet : Finset ℚ := (Finset.range k).image fun m : ℕ => ((2 * m + 1 : ℕ) : ℚ)
  have hsub_roots : rootsSet.val ⊆ (P - Q).roots := by
    rw [Multiset.subset_iff]
    intro x hx
    have hx' : x ∈ rootsSet := hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx'
    exact (Polynomial.mem_roots hsub_ne).mpr (hvan m (Finset.mem_range.mp hm))
  have hcard : rootsSet.card = k := by
    rw [Finset.card_image_of_injective _ fun a b h => by
      have : 2 * a + 1 = 2 * b + 1 := by exact_mod_cast h
      omega, Finset.card_range]
  have hle : k ≤ (P - Q).natDegree := by
    calc k = rootsSet.card := hcard.symm
      _ ≤ (P - Q).roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

private noncomputable def diffShiftOp (c : ℚ) (s : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  c • f + s • PowerSeries.derivative ℚ f

private noncomputable def risingDiffProd (s : ℚ) : ℕ → PowerSeries ℚ → PowerSeries ℚ
  | 0, f => f
  | k + 1, f => diffShiftOp (3 * (k : ℚ) + 1) s (risingDiffProd s k f)

private lemma risingDiffProd_comm (s₁ s₂ : ℚ) (m k : ℕ) (f : PowerSeries ℚ) :
    risingDiffProd s₁ m (risingDiffProd s₂ k f) =
      risingDiffProd s₂ k (risingDiffProd s₁ m f) := by
  have hstep : ∀ c₁ t₁ c₂ t₂ g,
      diffShiftOp c₁ t₁ (diffShiftOp c₂ t₂ g) = diffShiftOp c₂ t₂ (diffShiftOp c₁ t₁ g) := by
    intro c₁ t₁ c₂ t₂ g
    simp only [diffShiftOp, map_add, smul_add, smul_smul]
    ext n; simp; ring
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [risingDiffProd, ihm]
    clear ihm
    induction k generalizing f with
    | zero => rfl
    | succ k ihk =>
      simp only [risingDiffProd]
      rw [hstep, ihk]

private lemma risingDiffProd_pair_eq (k : ℕ) (f : PowerSeries ℚ) :
    risingDiffProd 1 k (risingDiffProd (-1) k f) =
      (Nat.rec (motive := fun _ => PowerSeries ℚ) f
        (fun j g => ((3 * (j : ℚ) + 1) ^ 2) • g -
          PowerSeries.derivative ℚ (PowerSeries.derivative ℚ g)) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcomm : ∀ j g,
        diffShiftOp (3 * (k : ℚ) + 1) (-1) (risingDiffProd 1 j g) =
          risingDiffProd 1 j (diffShiftOp (3 * (k : ℚ) + 1) (-1) g) := by
      intro j
      induction j with
      | zero => intro g; rfl
      | succ j ihj =>
        intro g
        simp only [risingDiffProd]
        rw [← ihj]
        simp only [diffShiftOp, map_add, Derivation.map_smul, smul_add, smul_smul]
        ext n; simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]; ring
    simp only [risingDiffProd]
    rw [← hcomm, ih]
    set g := Nat.rec (motive := fun _ => PowerSeries ℚ) f
      (fun j g => ((3 * (j : ℚ) + 1) ^ 2) • g -
        PowerSeries.derivative ℚ (PowerSeries.derivative ℚ g)) k
    simp only [diffShiftOp, map_add, smul_add, smul_smul]
    ext n; simp; ring

private lemma momentFunctional_eq_diffOp (P : Polynomial ℚ) :
    momentFunctional P =
      PowerSeries.coeff 0
        ((Polynomial.aeval
          ((2 / 3 : ℚ) • (LinearMap.id -
            (PowerSeries.derivative ℚ).toLinearMap * (PowerSeries.derivative ℚ).toLinearMap) :
            Module.End ℚ (PowerSeries ℚ)) P) (2 * formalCosh - 1)⁻¹) := by
  let D : Module.End ℚ (PowerSeries ℚ) :=
    { toFun := PowerSeries.derivative ℚ
      map_add' := map_add _
      map_smul' := fun r f => by simp }
  let A : Module.End ℚ (PowerSeries ℚ) := (2 / 3 : ℚ) • (1 - D * D)
  have hD_coeff : ∀ (r : ℕ) (g : PowerSeries ℚ) (n : ℕ),
      PowerSeries.coeff n ((D ^ r) g) =
        (((n + r).factorial : ℚ) / (n.factorial : ℚ)) * PowerSeries.coeff (n + r) g := by
    intro r
    induction r with
    | zero => intro g n; simp [Nat.factorial_ne_zero n]
    | succ r ihr =>
      intro g n
      rw [pow_succ', Module.End.mul_apply, show D ((D ^ r) g) =
          PowerSeries.derivative ℚ ((D ^ r) g) from rfl, PowerSeries.coeff_derivative,
        ihr g (n + 1), show n + 1 + r = n + (r + 1) by omega, Nat.factorial_succ n]
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hn1]
  have hmon : ∀ m : ℕ,
      PowerSeries.coeff 0 ((A ^ m) (2 * formalCosh - 1)⁻¹) = a209832 m := by
    intro m
    simp only [A, smul_pow, LinearMap.smul_apply]
    rw [a209832_eq_eulerThird_sum, sub_eq_add_neg, Commute.add_pow (Commute.one_left _) m,
      show ((∑ x ∈ Finset.range (m + 1), (1 : Module.End ℚ (PowerSeries ℚ)) ^ x *
          (-(D * D)) ^ (m - x) * (m.choose x : Module.End ℚ (PowerSeries ℚ))))
          (2 * formalCosh - 1)⁻¹ =
        ∑ x ∈ Finset.range (m + 1),
          ((1 : Module.End ℚ (PowerSeries ℚ)) ^ x * (-(D * D)) ^ (m - x) *
            (m.choose x : Module.End ℚ (PowerSeries ℚ))) (2 * formalCosh - 1)⁻¹ from
        LinearMap.sum_apply _ _ _, PowerSeries.coeff_smul, smul_eq_mul, map_sum]
    congr 1
    rw [← Finset.sum_range_reflect (fun x => PowerSeries.coeff 0
      (((1 : Module.End ℚ (PowerSeries ℚ)) ^ x * (-(D * D)) ^ (m - x) *
        (m.choose x : Module.End ℚ (PowerSeries ℚ))) (2 * formalCosh - 1)⁻¹))]
    refine Finset.sum_congr rfl fun j hj_mem => ?_
    have hj : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj_mem)
    have hsub : m - (m - j) = j := Nat.sub_sub_self hj
    have hnsm : m.choose j • (2 * formalCosh - 1)⁻¹ =
        (m.choose j : ℚ) • (2 * formalCosh - 1)⁻¹ := by
      ext n
      rw [nsmul_eq_mul, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_smul, smul_eq_mul]
    rw [Nat.add_sub_cancel_right, hsub, Nat.choose_symm hj, one_pow, one_mul,
      Module.End.mul_apply, Module.End.natCast_apply, hnsm,
      map_smul, PowerSeries.coeff_smul, smul_eq_mul]
    congr 1
    have hneg1 : ∀ k : ℕ,
        (-(1 : Module.End ℚ (PowerSeries ℚ))) ^ k = ((-1 : ℚ) ^ k) • 1 := fun k => by
      induction k with
      | zero => simp
      | succ r ih => rw [pow_succ, ih, pow_succ]; ext f n; simp
    rw [neg_pow (D * D) j, Module.End.mul_apply, hneg1 j, LinearMap.smul_apply,
      Module.End.one_apply, PowerSeries.coeff_smul, smul_eq_mul,
      show (D * D) ^ j = D ^ (2 * j) by rw [← sq, ← pow_mul],
      hD_coeff (2 * j) _ 0, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, div_one,
      coeff_two_formalCosh_sub_one_inv (2 * j)]
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    have hf2j : ((2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hjj : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
      rw [← mul_pow, show (-1 : ℚ) * -1 = 1 by norm_num, one_pow]
    field_simp [hf2j]
    linear_combination eulerThirdNumber j * hjj
  change momentFunctional P = PowerSeries.coeff 0 ((Polynomial.aeval A P) (2 * formalCosh - 1)⁻¹)
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    unfold momentFunctional at ihp ihq ⊢
    have hsa : (p + q).sum (fun i b => b * a209832 i) =
        p.sum (fun i b => b * a209832 i) + q.sum (fun i b => b * a209832 i) :=
      Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ b1 b2 => add_mul b1 b2 _)
    rw [hsa, ihp, ihq, map_add, LinearMap.add_apply, map_add]
  | monomial m c =>
    unfold momentFunctional
    have hsm : (Polynomial.monomial m c).sum (fun i b => b * a209832 i) = c * a209832 m :=
      Polynomial.sum_monomial_index c _ (zero_mul _)
    rw [hsm, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      PowerSeries.coeff_smul, smul_eq_mul, hmon m]

private lemma risingDiffProd_moment_matrix :
    ∀ k : ℕ,
      PowerSeries.coeff 0
          (risingDiffProd 1 k (risingDiffProd (-1) k (2 * formalCosh - 1)⁻¹)) =
        (3 : ℚ) ^ k * (k.factorial : ℚ) * ∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1) := by
  set g : PowerSeries ℚ := (2 * formalCosh - 1)⁻¹
  let M : ℕ → ℕ → ℚ := fun m k =>
    PowerSeries.coeff 0 (risingDiffProd 1 m (risingDiffProd (-1) k g)) /
      ((3 : ℚ) ^ (m + k) * (m.factorial : ℚ) * (k.factorial : ℚ))
  let cb : ℕ → ℚ := fun r =>
    (∏ i ∈ Finset.range r, (-(1 / 3 : ℚ) + (i : ℚ))) / (r.factorial : ℚ)
  let A : ℕ → ℕ → ℚ := fun m k =>
    (∑ r ∈ Finset.range (m + 1),
        cb r * (Nat.choose (m - r + k) k : ℚ) / (2 : ℚ) ^ (m - r + k + 1)) +
      (∑ s ∈ Finset.range (k + 1),
        cb s * (Nat.choose (m + (k - s)) m : ℚ) / (2 : ℚ) ^ (m + (k - s) + 1))
  -- Step 1: 1-line action of risingDiffProd (-1) m on h = e^w / (1 + e^{3w})
  set e : PowerSeries ℚ := PowerSeries.exp ℚ
  have hc_denom : PowerSeries.constantCoeff (1 + e ^ 3) = 2 := by
    simp [e]; norm_num
  have hc_ne : PowerSeries.constantCoeff (1 + e ^ 3) ≠ 0 := by rw [hc_denom]; norm_num
  have hderiv_epow : ∀ a : ℕ, PowerSeries.derivative ℚ (e ^ a) = (a : ℚ) • e ^ a := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, Derivation.leibniz (PowerSeries.derivative ℚ), ih, PowerSeries.derivative_exp]
      ext n
      simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, mul_smul_comm,
        show e = PowerSeries.exp ℚ from rfl]
      rw [show PowerSeries.exp ℚ * PowerSeries.exp ℚ ^ a =
          PowerSeries.exp ℚ ^ a * PowerSeries.exp ℚ from mul_comm _ _]
      push_cast; ring
  have hderiv_inv : PowerSeries.derivative ℚ (1 + e ^ 3)⁻¹ =
      -((3 : ℚ) • (e ^ 3 * ((1 + e ^ 3)⁻¹) ^ 2)) := by
    have hmul : (1 + e ^ 3) * (1 + e ^ 3)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc_ne
    have hd := congrArg (PowerSeries.derivative ℚ) hmul
    rw [Derivation.leibniz (PowerSeries.derivative ℚ), PowerSeries.derivative_one, map_add,
      PowerSeries.derivative_one, zero_add, hderiv_epow 3, smul_eq_mul, smul_eq_mul] at hd
    have hmul2 := congrArg ((1 + e ^ 3)⁻¹ * ·) hd
    rw [mul_zero, mul_add, ← mul_assoc, PowerSeries.inv_mul_cancel _ hc_ne, one_mul] at hmul2
    ext n
    have hcn := congrArg (PowerSeries.coeff n) hmul2
    simp only [map_add, map_neg, PowerSeries.coeff_smul, smul_eq_mul, sq] at hcn ⊢
    have hcomm : e ^ 3 * ((1 + e ^ 3)⁻¹ * (1 + e ^ 3)⁻¹) =
        (1 + e ^ 3)⁻¹ * ((1 + e ^ 3)⁻¹ * e ^ 3) := by ring
    rw [mul_smul_comm, mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul, ← hcomm,
      map_zero, Nat.cast_ofNat] at hcn
    linarith
  -- Step 2: Formal binomial series in u = 1 - e^{-3X} gives ∑_m (risingDiffProd s m f / (3^m m!))
  -- u^m!
  set em3 : PowerSeries ℚ := PowerSeries.rescale (-3 : ℚ) e
  set u : PowerSeries ℚ := 1 - em3
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    simp [u, em3, e, ← PowerSeries.coeff_zero_eq_constantCoeff]
  have hu_pow_zero : ∀ {m n : ℕ}, n < m → PowerSeries.coeff n (u ^ m) = 0 := by
    intro m n hnm
    simpa using coeff_eq_zero_of_prod_constantCoeff_zero (fun _ => u) (fun _ => hu0) hnm
  have hcb_id : ∀ N : ℕ,
      PowerSeries.coeff N (PowerSeries.rescale (-1 : ℚ) e) =
        ∑ m ∈ Finset.range (N + 1), cb m * PowerSeries.coeff N (u ^ m) := by
    -- Let S = mk fun N => ∑_{m ≤ N} cb m * coeff N (u^m); verify dS/dX = -S and S(0) = 1!
    let S : PowerSeries ℚ := PowerSeries.mk fun n =>
      ∑ m ∈ Finset.range (n + 1), cb m * PowerSeries.coeff n (u ^ m)
    have hS_trunc : ∀ n K : ℕ, n < K →
        PowerSeries.coeff n S = ∑ m ∈ Finset.range K, cb m * PowerSeries.coeff n (u ^ m) := by
      intro n K hK
      simp only [S, PowerSeries.coeff_mk]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnm => ?_
      rw [hu_pow_zero (by have := Finset.mem_range.not.mp hnm; omega), mul_zero]
    have hdu : PowerSeries.derivative ℚ u = (3 : ℚ) • (1 - u) := by
      ext n
      simp only [u, em3, e, map_sub, PowerSeries.coeff_derivative,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        PowerSeries.coeff_smul, smul_eq_mul, sub_sub_cancel]
      have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_mul, zero_sub,
        pow_succ (-3 : ℚ) n, hfac,
        show (algebraMap ℚ ℚ) = RingHom.id ℚ from rfl]
      simp only [RingHom.id_apply]
      field_simp [hn1]
    have hdu_pow : ∀ m : ℕ,
        PowerSeries.derivative ℚ (u ^ (m + 1)) =
          (3 * ((m + 1 : ℕ) : ℚ)) • (u ^ m - u ^ (m + 1)) := by
      intro m
      induction m with
      | zero => simp [hdu]
      | succ m ih =>
        rw [pow_succ u (m + 1), Derivation.leibniz (PowerSeries.derivative ℚ), ih, hdu,
          smul_eq_mul, smul_eq_mul]
        ext n
        simp only [map_add, map_sub, mul_smul_comm, PowerSeries.coeff_smul,
          smul_eq_mul, mul_sub, mul_one, ← pow_succ, ← pow_succ']
        push_cast; ring1
    have hcb_rec : ∀ m : ℕ, 3 * ((m + 1 : ℕ) : ℚ) * cb (m + 1) = (3 * (m : ℚ) - 1) * cb m := by
      intro m
      simp only [cb, Finset.prod_range_succ, Nat.factorial_succ]
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast; field_simp [hm1, hmf]; ring
    have hode : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.derivative ℚ S) =
        -PowerSeries.coeff n S := by
      intro n
      rw [PowerSeries.coeff_derivative, hS_trunc (n + 1) (n + 2) (by omega),
        hS_trunc n (n + 1) (by omega)]
      have hdm : ∀ m : ℕ,
          PowerSeries.coeff (n + 1) (u ^ m) * ((n : ℚ) + 1) =
            PowerSeries.coeff n (PowerSeries.derivative ℚ (u ^ m)) := fun m => by
        simpa [add_comm] using (PowerSeries.coeff_derivative (u ^ m) n).symm
      have hdm' : ∀ m : ℕ, ((n : ℚ) + 1) * (cb m * PowerSeries.coeff (n + 1) (u ^ m)) =
          cb m * PowerSeries.coeff n (PowerSeries.derivative ℚ (u ^ m)) := fun m => by
        rw [← hdm m]; ring
      rw [mul_comm, Finset.mul_sum, Finset.sum_congr rfl fun m _ => hdm' m]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, PowerSeries.derivative_one, map_zero, mul_zero, add_zero]
      have hterm_cb : ∀ m : ℕ,
          cb (m + 1) * PowerSeries.coeff n (PowerSeries.derivative ℚ (u ^ (m + 1))) =
            (3 * (m : ℚ) - 1) * cb m * PowerSeries.coeff n (u ^ m) -
              3 * ((m + 1 : ℕ) : ℚ) * cb (m + 1) * PowerSeries.coeff n (u ^ (m + 1)) :=
        fun m => by
          have hrec := hcb_rec m
          rw [hdu_pow m, PowerSeries.coeff_smul, smul_eq_mul, map_sub, mul_sub]
          rw [Nat.cast_add, Nat.cast_one] at hrec ⊢
          linear_combination PowerSeries.coeff n (u ^ m) * hrec
      simp_rw [hterm_cb]
      rw [Finset.sum_sub_distrib]
      -- Direct telescoping: T(k) := 3 * k * cb k * coeff n (u^k) satisfies T(0) = 0 = T(n + 1)!
      have htel :
          ∑ k ∈ Finset.range (n + 1),
              (3 * (k : ℚ) * cb k * PowerSeries.coeff n (u ^ k) -
                3 * ((k + 1 : ℕ) : ℚ) * cb (k + 1) * PowerSeries.coeff n (u ^ (k + 1))) = 0 := by
        have hsum_tel : ∀ K : ℕ,
            ∑ k ∈ Finset.range K,
                (3 * (k : ℚ) * cb k * PowerSeries.coeff n (u ^ k) -
                  3 * ((k + 1 : ℕ) : ℚ) * cb (k + 1) * PowerSeries.coeff n (u ^ (k + 1))) =
              -3 * (K : ℚ) * cb K * PowerSeries.coeff n (u ^ K) := by
          intro K
          induction K with
          | zero => simp
          | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        rw [hsum_tel (n + 1), hu_pow_zero (Nat.lt_succ_self n), mul_zero]
      rw [Finset.sum_sub_distrib] at htel
      have hlin :
          (∑ k ∈ Finset.range (n + 1), (3 * (k : ℚ) - 1) * cb k * PowerSeries.coeff n (u ^ k)) =
            (∑ k ∈ Finset.range (n + 1), 3 * (k : ℚ) * cb k * PowerSeries.coeff n (u ^ k)) -
              (∑ k ∈ Finset.range (n + 1), cb k * PowerSeries.coeff n (u ^ k)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hlin]; linarith
    -- Prove coeff N S = (-1)^N / N! by induction on N
    intro N
    suffices hind : ∀ n : ℕ, PowerSeries.coeff n S = (-1 : ℚ) ^ n / (n.factorial : ℚ) by
      rw [← hS_trunc N (N + 1) (Nat.lt_succ_self N), hind N, div_eq_mul_inv]
      simp [e, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    intro n
    induction n with
    | zero => simp [S, cb, u, em3, e]
    | succ n ih =>
      have h1 := hode n
      rw [PowerSeries.coeff_derivative, ih] at h1
      rw [pow_succ, Nat.factorial_succ]
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast at h1 ⊢
      field_simp [hn1, hnf] at h1 ⊢
      linarith
  -- Step 3: Shift identity ∑_{m ≤ N} (risingDiffProd s m f / (3^m m!)) u^m ≡ e^X * f(X + s X_shift)
  have hshift_series : ∀ (s : ℚ) (f : PowerSeries ℚ) (N : ℕ),
      ∑ m ∈ Finset.range (N + 1),
          (PowerSeries.coeff 0 (risingDiffProd s m f) / ((3 : ℚ) ^ m * (m.factorial : ℚ))) *
            PowerSeries.coeff N (u ^ m) =
        PowerSeries.coeff N (e * PowerSeries.mk fun n => s ^ n * PowerSeries.coeff n f) := by
    intro s f N
    induction N generalizing f with
    | zero =>
      simp [risingDiffProd, u, em3, e, PowerSeries.coeff_mul]
    | succ N ih =>
      -- Multiply by (N + 1) and apply d/dX to both sides!
      have hdu : PowerSeries.derivative ℚ u = (3 : ℚ) • (1 - u) := by
        ext n
        simp only [u, em3, e, map_sub, PowerSeries.coeff_derivative,
          PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_smul, smul_eq_mul,
            sub_sub_cancel]
        have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_mul, zero_sub,
          pow_succ (-3 : ℚ) n, hfac,
          show (algebraMap ℚ ℚ) = RingHom.id ℚ from rfl]
        simp only [RingHom.id_apply]
        field_simp [hn1]
      have hdu_pow : ∀ m : ℕ,
          PowerSeries.coeff (N + 1) (u ^ (m + 1)) * ((N : ℚ) + 1) =
            3 * ((m + 1 : ℕ) : ℚ) *
              (PowerSeries.coeff N (u ^ m) - PowerSeries.coeff N (u ^ (m + 1))) := by
        intro m
        have hd : PowerSeries.derivative ℚ (u ^ (m + 1)) =
            (3 * ((m + 1 : ℕ) : ℚ)) • (u ^ m - u ^ (m + 1)) := by
          induction m with
          | zero => simp [hdu]
          | succ m ihm =>
            rw [pow_succ u (m + 1), Derivation.leibniz (PowerSeries.derivative ℚ), ihm, hdu]
            ext n
            simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul, mul_smul_comm,
              mul_sub, mul_one, ← pow_succ, ← pow_succ']
            push_cast; ring1
        have hc := congrArg (PowerSeries.coeff N) hd
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_eq_mul, map_sub] at hc
        simpa [add_comm] using hc
      have hlhs :
          ((N : ℚ) + 1) *
              (∑ m ∈ Finset.range (N + 2),
                (PowerSeries.coeff 0 (risingDiffProd s m f) /
                  ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff (N + 1) (u ^ m)) =
            ∑ m ∈ Finset.range (N + 1),
              (PowerSeries.coeff 0 (risingDiffProd s m (diffShiftOp 1 s f)) /
                ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff N (u ^ m) := by
        rw [Finset.mul_sum, Finset.sum_range_succ']
        simp only [pow_zero, PowerSeries.coeff_one, Nat.add_one_ne_zero, ↓reduceIte, mul_zero,
          add_zero]
        have hrew : ∀ m : ℕ,
            ((N : ℚ) + 1) *
                ((PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) /
                  ((3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ))) *
                  PowerSeries.coeff (N + 1) (u ^ (m + 1))) =
              (PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) /
                ((3 : ℚ) ^ m * (m.factorial : ℚ))) *
                (PowerSeries.coeff N (u ^ m) - PowerSeries.coeff N (u ^ (m + 1))) := fun m => by
          have h1 : ((N : ℚ) + 1) *
              ((PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) /
                ((3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ))) *
                PowerSeries.coeff (N + 1) (u ^ (m + 1))) =
              (PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) /
                ((3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ))) *
                (PowerSeries.coeff (N + 1) (u ^ (m + 1)) * ((N : ℚ) + 1)) := by ring
          rw [h1, hdu_pow m, pow_succ, Nat.factorial_succ]
          have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
          have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have h3m : (3 : ℚ) ^ m ≠ 0 := by positivity
          push_cast; field_simp [hm1, hmf, h3m]
        simp_rw [hrew]
        have hop_split : ∀ m : ℕ,
            risingDiffProd s (m + 1) f =
              (3 * (m : ℚ)) • risingDiffProd s m f + risingDiffProd s m (diffShiftOp 1 s f) := by
          intro m
          have hcomm : diffShiftOp 1 s (risingDiffProd s m f) =
              risingDiffProd s m (diffShiftOp 1 s f) := by
            induction m with
            | zero => rfl
            | succ m ihm =>
              simp only [risingDiffProd]
              rw [← ihm]
              simp only [diffShiftOp, map_add, Derivation.map_smul, smul_add, smul_smul]
              ext n; simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]; ring
          rw [← hcomm]
          simp only [risingDiffProd, diffShiftOp]
          ext n; simp; ring
        have htel :
            ∑ m ∈ Finset.range (N + 1),
                ((3 * (m : ℚ) * PowerSeries.coeff 0 (risingDiffProd s m f) /
                    ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff N (u ^ m) -
                  (PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) /
                    ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff N (u ^ (m + 1))) =
              0 := by
          have hK : ∀ K : ℕ,
              ∑ m ∈ Finset.range K,
                  ((3 * (m : ℚ) * PowerSeries.coeff 0 (risingDiffProd s m f) /
                      ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff N (u ^ m) -
                    (PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) /
                      ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff N (u ^ (m + 1))) =
                -(3 * (K : ℚ) * PowerSeries.coeff 0 (risingDiffProd s K f) /
                    ((3 : ℚ) ^ K * (K.factorial : ℚ))) * PowerSeries.coeff N (u ^ K) := by
            intro K
            induction K with
            | zero => simp
            | succ K ihK =>
              rw [Finset.sum_range_succ, ihK]
              have hdiv :
                  3 * ((K + 1 : ℕ) : ℚ) * PowerSeries.coeff 0 (risingDiffProd s (K + 1) f) /
                      ((3 : ℚ) ^ (K + 1) * ((K + 1).factorial : ℚ)) =
                    PowerSeries.coeff 0 (risingDiffProd s (K + 1) f) /
                      ((3 : ℚ) ^ K * (K.factorial : ℚ)) := by
                rw [pow_succ, Nat.factorial_succ]
                have hK1 : ((K : ℚ) + 1) ≠ 0 := by positivity
                have hKf : (K.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
                have h3K : (3 : ℚ) ^ K ≠ 0 := by positivity
                push_cast; field_simp [hK1, hKf, h3K]
              rw [hdiv]; ring
          rw [hK (N + 1), hu_pow_zero (Nat.lt_succ_self N), mul_zero]
        have hpoint : ∀ m : ℕ,
            (PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) /
                ((3 : ℚ) ^ m * (m.factorial : ℚ))) *
                (PowerSeries.coeff N (u ^ m) - PowerSeries.coeff N (u ^ (m + 1))) =
              ((3 * (m : ℚ) * PowerSeries.coeff 0 (risingDiffProd s m f) /
                  ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff N (u ^ m) -
                (PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) /
                  ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff N (u ^ (m + 1))) +
              (PowerSeries.coeff 0 (risingDiffProd s m (diffShiftOp 1 s f)) /
                ((3 : ℚ) ^ m * (m.factorial : ℚ))) * PowerSeries.coeff N (u ^ m) := fun m => by
          have hc : PowerSeries.coeff 0 (risingDiffProd s (m + 1) f) =
              3 * (m : ℚ) * PowerSeries.coeff 0 (risingDiffProd s m f) +
                PowerSeries.coeff 0 (risingDiffProd s m (diffShiftOp 1 s f)) := by
            conv_lhs => rw [hop_split m]
            simp
          rw [hc]; ring
        simp_rw [hpoint]
        rw [Finset.sum_add_distrib, htel, zero_add]
      have hrhs :
          ((N : ℚ) + 1) *
              PowerSeries.coeff (N + 1)
                (e * PowerSeries.mk fun n => s ^ n * PowerSeries.coeff n f) =
            PowerSeries.coeff N
              (e * PowerSeries.mk fun n => s ^ n * PowerSeries.coeff n (diffShiftOp 1 s f)) := by
        have hd : PowerSeries.derivative ℚ
            (e * PowerSeries.mk fun n => s ^ n * PowerSeries.coeff n f) =
            e * PowerSeries.mk fun n => s ^ n * PowerSeries.coeff n (diffShiftOp 1 s f) := by
          rw [Derivation.leibniz (PowerSeries.derivative ℚ), PowerSeries.derivative_exp,
            smul_eq_mul, smul_eq_mul, mul_comm _ e, ← mul_add]
          congr 1
          ext n
          simp only [diffShiftOp, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_smul,
            smul_eq_mul, one_mul, PowerSeries.coeff_derivative]
          ring
        have hc := congrArg (PowerSeries.coeff N) hd
        rw [PowerSeries.coeff_derivative] at hc
        simpa [mul_comm, add_comm] using hc
      have hN1 : ((N : ℚ) + 1) ≠ 0 := by positivity
      exact mul_left_cancel₀ hN1 (by rw [hlhs, hrhs, ih (diffShiftOp 1 s f)])
  -- Step 4: Two-variable identity (2 - u(X) - u(Y)) ∑ M(m,k) u(X)^m u(Y)^k = e^{-X} + e^{-Y}!
  have hbivar : ∀ P Q : ℕ,
      ∑ m ∈ Finset.range (P + 1), ∑ k ∈ Finset.range (Q + 1),
          M m k * PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k) =
        ∑ m ∈ Finset.range (P + 1), ∑ k ∈ Finset.range (Q + 1),
          A m k * PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k) := by
    -- Evaluate LHS directly from hshift_series applied twice!
    have hlhs_eval : ∀ P Q : ℕ,
        ∑ m ∈ Finset.range (P + 1), ∑ k ∈ Finset.range (Q + 1),
            M m k * PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k) =
          PowerSeries.coeff P
            (e * PowerSeries.mk fun p =>
              PowerSeries.coeff Q
                (e * PowerSeries.mk fun q =>
                  (-1 : ℚ) ^ q *
                    (((p + q).factorial : ℚ) / ((p.factorial : ℚ) * (q.factorial : ℚ))) *
                    PowerSeries.coeff (p + q) g)) := by
      intro P Q
      have hstep1 :
          ∑ m ∈ Finset.range (P + 1), ∑ k ∈ Finset.range (Q + 1),
              M m k * PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k) =
            ∑ k ∈ Finset.range (Q + 1),
              (PowerSeries.coeff P (e * PowerSeries.mk fun p =>
                PowerSeries.coeff p (risingDiffProd (-1) k g)) /
                ((3 : ℚ) ^ k * (k.factorial : ℚ))) * PowerSeries.coeff Q (u ^ k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hs := hshift_series 1 (risingDiffProd (-1) k g) P
        simp only [one_pow, one_mul] at hs
        rw [← hs, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [M, pow_add]; ring
      rw [hstep1]
      -- Push ∑_k inside coeff P (e * mk fun p => ...) using D^p commuting with risingDiffProd
      -- (-1) k!
      have hDp : ∀ (p k : ℕ),
          (p.factorial : ℚ) * PowerSeries.coeff p (risingDiffProd (-1) k g) =
            PowerSeries.coeff 0
              (risingDiffProd (-1) k ((Nat.iterate (PowerSeries.derivative ℚ) p) g)) := by
        intro p k
        have hiter_coeff : ∀ (r : ℕ) (h : PowerSeries ℚ) (n : ℕ),
            PowerSeries.coeff n (Nat.iterate (PowerSeries.derivative ℚ) r h) =
              (((n + r).factorial : ℚ) / (n.factorial : ℚ)) * PowerSeries.coeff (n + r) h := by
          intro r
          induction r with
          | zero => intro h n; simp [Nat.factorial_ne_zero n]
          | succ r ihr =>
            intro h n
            rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ihr h (n + 1),
              show n + 1 + r = n + (r + 1) by omega, Nat.factorial_succ n]
            have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
            push_cast; field_simp [hn1]
        have hcomm : ∀ (r m : ℕ) (h : PowerSeries ℚ),
            Nat.iterate (PowerSeries.derivative ℚ) r (risingDiffProd (-1) m h) =
              risingDiffProd (-1) m (Nat.iterate (PowerSeries.derivative ℚ) r h) := by
          intro r
          induction r with
          | zero => intro m h; simp
          | succ r ihr =>
            intro m h
            rw [Function.iterate_succ_apply', ihr]
            induction m with
            | zero => simp [risingDiffProd, Function.iterate_succ_apply']
            | succ m ihm =>
              simp only [risingDiffProd, diffShiftOp, map_add, Derivation.map_smul, ihm,
                Function.iterate_succ_apply']
        rw [← hcomm, hiter_coeff p _ 0, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [PowerSeries.coeff_mul]
      have hpull :
          (∑ k ∈ Finset.range (Q + 1),
              (PowerSeries.coeff P (e * PowerSeries.mk fun p =>
                PowerSeries.coeff p (risingDiffProd (-1) k g)) /
                ((3 : ℚ) ^ k * (k.factorial : ℚ))) * PowerSeries.coeff Q (u ^ k)) =
            ∑ ij ∈ Finset.antidiagonal P,
              PowerSeries.coeff ij.1 e *
                ((1 / (ij.2.factorial : ℚ)) *
                  ∑ k ∈ Finset.range (Q + 1),
                    (PowerSeries.coeff 0
                      (risingDiffProd (-1) k
                        (Nat.iterate (PowerSeries.derivative ℚ) ij.2 g)) /
                      ((3 : ℚ) ^ k * (k.factorial : ℚ))) * PowerSeries.coeff Q (u ^ k)) := by
        simp_rw [PowerSeries.coeff_mul, Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [PowerSeries.coeff_mk, ← hDp ij.2 k]
        have hf : (ij.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hf]
      rw [hpull]
      refine Finset.sum_congr rfl fun ij _ => ?_
      congr 1
      rw [PowerSeries.coeff_mk, hshift_series (-1) _ Q, PowerSeries.coeff_mul, Finset.mul_sum]
      conv_rhs => rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hiter_coeff : ∀ (r : ℕ) (h : PowerSeries ℚ) (n : ℕ),
          PowerSeries.coeff n (Nat.iterate (PowerSeries.derivative ℚ) r h) =
            (((n + r).factorial : ℚ) / (n.factorial : ℚ)) * PowerSeries.coeff (n + r) h := by
        intro r
        induction r with
        | zero => intro h n; simp [Nat.factorial_ne_zero n]
        | succ r ihr =>
          intro h n
          rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ihr h (n + 1),
            show n + 1 + r = n + (r + 1) by omega, Nat.factorial_succ n]
          have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
          push_cast; field_simp [hn1]
      rw [hiter_coeff ij.2 g ab.2, add_comm ab.2 ij.2]
      ring
    -- Evaluate RHS directly: A(m,k) sums against u(X)^m u(Y)^k to [(1-u(X))^{1/3} +
    -- (1-u(Y))^{1/3}] / (2 - u(X) - u(Y))
    -- = (e^{-X} + e^{-Y}) / (e^{-3X} + e^{-3Y}) = e^{X + Y} * g(X - Y)!
    let T : ℕ → ℕ → ℚ := fun P Q =>
      PowerSeries.coeff P
        (e * PowerSeries.mk fun p =>
          PowerSeries.coeff Q
            (e * PowerSeries.mk fun q =>
              (-1 : ℚ) ^ q *
                (((p + q).factorial : ℚ) / ((p.factorial : ℚ) * (q.factorial : ℚ))) *
                PowerSeries.coeff (p + q) g))
    let TR : ℕ → ℕ → ℚ := fun P Q =>
      ∑ m ∈ Finset.range (P + 1), ∑ k ∈ Finset.range (Q + 1),
        A m k * PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k)
    -- Verify BOTH T and TR satisfy: ∑_{p1+p2=P} coeff p1 (e^{-3X}) * X(p2, Q) + ∑_{q1+q2=Q} coeff
    -- q1 (e^{-3Y}) * X(P, q2)
    --   = [Q = 0] * coeff P (e^{-X}) + [P = 0] * coeff Q (e^{-Y})!
    have hbin_shift : ∀ (F G : PowerSeries ℚ) (P Q : ℕ),
        (PowerSeries.coeff P
          (PowerSeries.mk fun p =>
            PowerSeries.coeff Q
              (PowerSeries.mk fun q =>
                (-1 : ℚ) ^ q * (((p + q).factorial : ℚ) / ((p.factorial : ℚ) * (q.factorial : ℚ))) *
                  PowerSeries.coeff (p + q) (F * G)))) =
        ∑ p ∈ Finset.antidiagonal P, ∑ q ∈ Finset.antidiagonal Q,
          ((-1 : ℚ) ^ q.1 * (((p.1 + q.1).factorial : ℚ) /
              ((p.1.factorial : ℚ) * (q.1.factorial : ℚ))) * PowerSeries.coeff (p.1 + q.1) F) *
            ((-1 : ℚ) ^ q.2 * (((p.2 + q.2).factorial : ℚ) /
              ((p.2.factorial : ℚ) * (q.2.factorial : ℚ))) * PowerSeries.coeff (p.2 + q.2) G) := by
      intro F G P Q
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
      -- Identify with bivariate exponential shift: p1 + q1 = a, p2 + q2 = b, p1 + p2 = P, q1 + q2
      -- = Q
      have hvand :
          ∑ p ∈ Finset.antidiagonal P, ∑ q ∈ Finset.antidiagonal Q,
              ((-1 : ℚ) ^ q.1 * (((p.1 + q.1).factorial : ℚ) /
                  ((p.1.factorial : ℚ) * (q.1.factorial : ℚ))) *
                  PowerSeries.coeff (p.1 + q.1) F) *
                ((-1 : ℚ) ^ q.2 * (((p.2 + q.2).factorial : ℚ) /
                  ((p.2.factorial : ℚ) * (q.2.factorial : ℚ))) *
                  PowerSeries.coeff (p.2 + q.2) G) =
            ∑ ab ∈ Finset.antidiagonal (P + Q),
              (-1 : ℚ) ^ Q *
                ((Nat.choose (P + Q) P : ℚ)⁻¹ *
                  (∑ p ∈ (Finset.antidiagonal P).filter (fun p => p.1 ≤ ab.1 ∧ p.2 ≤ ab.2),
                    (Nat.choose ab.1 p.1 : ℚ) * (Nat.choose ab.2 p.2 : ℚ))) *
                (((P + Q).factorial : ℚ) / ((P.factorial : ℚ) * (Q.factorial : ℚ))) *
                (PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 G) := by
        have hch_eq : ∀ a b : ℕ,
            (((a + b).factorial : ℚ) / ((a.factorial : ℚ) * (b.factorial : ℚ))) =
              (Nat.choose (a + b) a : ℚ) := fun a b => by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
          rw [Nat.add_sub_cancel_left] at h
          have ha : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
          have hb : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
          have hq : (Nat.choose (a + b) a : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ) =
              ((a + b).factorial : ℚ) := by exact_mod_cast h
          rw [← hq]; field_simp [ha, hb]
        simp_rw [hch_eq]
        have hch_pos : (Nat.choose (P + Q) P : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right P Q)).ne'
        have hcancel : ∀ ab : ℕ × ℕ,
            (-1 : ℚ) ^ Q *
              ((Nat.choose (P + Q) P : ℚ)⁻¹ *
                ∑ p ∈ (Finset.antidiagonal P).filter (fun p => p.1 ≤ ab.1 ∧ p.2 ≤ ab.2),
                  (Nat.choose ab.1 p.1 : ℚ) * (Nat.choose ab.2 p.2 : ℚ)) *
              (Nat.choose (P + Q) P : ℚ) *
              (PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 G) =
            ∑ p ∈ (Finset.antidiagonal P).filter (fun p => p.1 ≤ ab.1 ∧ p.2 ≤ ab.2),
              (-1 : ℚ) ^ Q * (Nat.choose ab.1 p.1 : ℚ) * (Nat.choose ab.2 p.2 : ℚ) *
                PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 G := fun ab => by
          field_simp [hch_pos]; simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        conv_rhs =>
          rw [Finset.sum_congr rfl fun ab _ => hcancel ab, Finset.sum_sigma']
        rw [Finset.sum_sigma']
        refine Finset.sum_bij
          (fun pq hpq => ⟨(pq.1.1 + pq.2.1, pq.1.2 + pq.2.2), pq.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨p, q⟩ hpq
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hpq ⊢
          exact ⟨by omega, hpq.1, by omega, by omega⟩
        · intro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ heq
          dsimp only at heq
          have hfst : (p1.1 + q1.1, p1.2 + q1.2) = (p2.1 + q2.1, p2.2 + q2.2) :=
            congrArg Sigma.fst heq
          have hsnd : p1 = p2 := eq_of_heq ((Sigma.mk.inj heq).2)
          subst hsnd
          obtain ⟨e1, e2⟩ := Prod.mk.inj hfst
          exact Sigma.ext rfl
            (heq_of_eq (Prod.ext (Nat.add_left_cancel e1) (Nat.add_left_cancel e2)))
        · intro ⟨ab, p⟩ habp
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at habp
          obtain ⟨hab, hp, h1, h2⟩ := habp
          refine ⟨⟨p, (ab.1 - p.1, ab.2 - p.2)⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
            exact ⟨hp, by omega⟩
          · dsimp only
            exact Sigma.ext
              (Prod.ext (Nat.add_sub_of_le h1) (Nat.add_sub_of_le h2)) (heq_of_eq rfl)
        · intro ⟨p, q⟩ hpq
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hpq
          rw [show Q = q.1 + q.2 by omega, pow_add]; ring
      rw [hvand]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hs : ab.1 + ab.2 = P + Q := Finset.mem_antidiagonal.mp hab
      have hcv :
          ∑ p ∈ (Finset.antidiagonal P).filter (fun p => p.1 ≤ ab.1 ∧ p.2 ≤ ab.2),
              (Nat.choose ab.1 p.1 : ℚ) * (Nat.choose ab.2 p.2 : ℚ) =
            (Nat.choose (P + Q) P : ℚ) := by
        rw [← hs, Nat.add_choose_eq, Nat.cast_sum]
        simp_rw [Nat.cast_mul]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
        have hnot : ¬ (p.1 ≤ ab.1 ∧ p.2 ≤ ab.2) := fun h =>
          hnp (Finset.mem_filter.mpr ⟨hp, h⟩)
        have hps := Finset.mem_antidiagonal.mp hp
        by_cases h1 : p.1 ≤ ab.1
        · have h2 : ab.2 < p.2 := by omega
          rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero]
        · have h2 : ab.1 < p.1 := by omega
          rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, zero_mul]
      have hch_pos : (Nat.choose (P + Q) P : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right P Q)).ne'
      rw [hcv, inv_mul_cancel₀ hch_pos, mul_one]
    have hexp_shift : ∀ (a P Q : ℕ),
        PowerSeries.coeff P (PowerSeries.mk fun p =>
          PowerSeries.coeff Q (PowerSeries.mk fun q =>
            (-1 : ℚ) ^ q * (((p + q).factorial : ℚ) / ((p.factorial : ℚ) * (q.factorial : ℚ))) *
              PowerSeries.coeff (p + q) (e ^ a))) =
        PowerSeries.coeff P (PowerSeries.rescale (a : ℚ) e) *
          PowerSeries.coeff Q (PowerSeries.rescale (-(a : ℚ)) e) := by
      intro a P Q
      simp only [e, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_mk,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      have hpf : (P.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero P)
      have hqf : (Q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero Q)
      have hpqf : ((P + Q).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (P + Q))
      rw [pow_add (a : ℚ) P Q, neg_pow (a : ℚ) Q,
        show (algebraMap ℚ ℚ) = RingHom.id ℚ from rfl]
      simp only [RingHom.id_apply]
      field_simp [hpf, hqf, hpqf]
    have hT_rec : ∀ P Q : ℕ,
        (∑ p ∈ Finset.antidiagonal P, PowerSeries.coeff p.1 em3 * T p.2 Q) +
          (∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 * T P q.2) =
        (if Q = 0 then PowerSeries.coeff P (PowerSeries.rescale (-1 : ℚ) e) else 0) +
          (if P = 0 then PowerSeries.coeff Q (PowerSeries.rescale (-1 : ℚ) e) else 0) := by
      intro P Q
      -- From g * (e^3 + 1) = e + e^2, shifting gives:
      -- e^(X+Y) * g(X-Y) * (e^(3X - 3Y) + 1) = e^(2X) + e^(3X - Y); multiply by e^(-3X) = em3(X):
      -- T(X,Y) * (em3(Y) + em3(X)) = e^(-X) + e^(-Y)!
      have hmul_em3 : ∀ P Q : ℕ,
          (∑ p ∈ Finset.antidiagonal P,
              PowerSeries.coeff p.1 (PowerSeries.rescale (3 : ℚ) e) *
                ∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 * T p.2 q.2) +
            T P Q =
          PowerSeries.coeff P (PowerSeries.rescale (2 : ℚ) e) *
              (if Q = 0 then 1 else 0) +
            PowerSeries.coeff P (PowerSeries.rescale (3 : ℚ) e) *
              PowerSeries.coeff Q (PowerSeries.rescale (-1 : ℚ) e) := fun P Q => by
        have hid : ∀ p2 q2 : ℕ,
            PowerSeries.coeff p2 (PowerSeries.mk fun p =>
              PowerSeries.coeff q2 (PowerSeries.mk fun q =>
                (-1 : ℚ) ^ q * (((p + q).factorial : ℚ) / ((p.factorial : ℚ) * (q.factorial : ℚ))) *
                  PowerSeries.coeff (p + q) (g * (e ^ 3 + 1)))) =
            PowerSeries.coeff p2 (PowerSeries.rescale (1 : ℚ) e) *
                PowerSeries.coeff q2 (PowerSeries.rescale (-1 : ℚ) e) +
              PowerSeries.coeff p2 (PowerSeries.rescale (2 : ℚ) e) *
                PowerSeries.coeff q2 (PowerSeries.rescale (-2 : ℚ) e) := by
          intro p2 q2
          rw [two_formalCosh_sub_one_inv_eq_exp_ratio]
          have h1 := hexp_shift 1 p2 q2
          have h2 := hexp_shift 2 p2 q2
          rw [Nat.cast_one] at h1; rw [Nat.cast_ofNat] at h2
          rw [← h1, ← h2]
          simp only [PowerSeries.coeff_mk, map_add, mul_add, pow_one, e]
        -- Multiply hid by e(X) * e(Y)!
        have hlhs_mult :
            ∑ p ∈ Finset.antidiagonal P, PowerSeries.coeff p.1 e *
              ∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 e *
                PowerSeries.coeff p.2 (PowerSeries.mk fun a =>
                  PowerSeries.coeff q.2 (PowerSeries.mk fun b =>
                    (-1 : ℚ) ^ b *
                      (((a + b).factorial : ℚ) / ((a.factorial : ℚ) * (b.factorial : ℚ))) *
                      PowerSeries.coeff (a + b) (g * (e ^ 3 + 1)))) =
            (∑ p ∈ Finset.antidiagonal P,
                PowerSeries.coeff p.1 (PowerSeries.rescale (3 : ℚ) e) *
                  ∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 * T p.2 q.2) +
              T P Q := by
          simp_rw [hbin_shift g (e ^ 3 + 1)]
          have hfactor2 : ∀ c d : ℕ,
              (-1 : ℚ) ^ d * (((c + d).factorial : ℚ) / ((c.factorial : ℚ) * (d.factorial : ℚ))) *
                  PowerSeries.coeff (c + d) (e ^ 3 + 1) =
                PowerSeries.coeff c (PowerSeries.rescale (3 : ℚ) e) *
                    PowerSeries.coeff d em3 +
                  (if c = 0 then 1 else 0) * (if d = 0 then 1 else 0) := by
            intro c d
            rw [map_add, mul_add]
            congr 1
            · simpa [em3] using hexp_shift 3 c d
            · rw [PowerSeries.coeff_one]
              rcases Nat.eq_zero_or_pos c with rfl | hc
              · rcases Nat.eq_zero_or_pos d with rfl | hd
                · simp
                · simp [hd.ne']
              · simp [hc.ne']
          simp only [hfactor2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · -- Associativity of Cauchy product in P and in Q: (e * (G * e3)) = (e3 * (e * G))
            let Gf : ℕ → ℕ → ℚ := fun a b =>
              (-1 : ℚ) ^ b * (((a + b).factorial : ℚ) / ((a.factorial : ℚ) * (b.factorial : ℚ))) *
                PowerSeries.coeff (a + b) g
            have hcauchy : ∀ (M : ℕ) (u1 u2 u3 : ℕ → ℚ),
                (∑ a ∈ Finset.antidiagonal M, ∑ b ∈ Finset.antidiagonal a.2,
                    u1 a.1 * (u2 b.1 * u3 b.2)) =
                  ∑ a ∈ Finset.antidiagonal M, u3 a.1 *
                    ∑ b ∈ Finset.antidiagonal a.2, u1 b.1 * u2 b.2 := by
              intro M u1 u2 u3
              have hps :
                  PowerSeries.coeff M
                    (PowerSeries.mk u1 * (PowerSeries.mk u2 * PowerSeries.mk u3)) =
                  PowerSeries.coeff M
                    (PowerSeries.mk u3 * (PowerSeries.mk u1 * PowerSeries.mk u2)) := by
                congr 1; ring
              simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.mul_sum] using hps
            have hinner : ∀ p1 p2 : ℕ,
                (∑ q ∈ Finset.antidiagonal Q, ∑ p' ∈ Finset.antidiagonal p2,
                    ∑ q' ∈ Finset.antidiagonal q.2,
                      PowerSeries.coeff p1 e *
                        (PowerSeries.coeff q.1 e *
                          (Gf p'.1 q'.1 *
                            (PowerSeries.coeff p'.2 (PowerSeries.rescale (3 : ℚ) e) *
                              PowerSeries.coeff q'.2 em3)))) =
                  ∑ p' ∈ Finset.antidiagonal p2,
                    PowerSeries.coeff p1 e *
                      ((∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 *
                          ∑ q' ∈ Finset.antidiagonal q.2,
                            PowerSeries.coeff q'.1 e * Gf p'.1 q'.2) *
                        PowerSeries.coeff p'.2 (PowerSeries.rescale (3 : ℚ) e)) := by
              intro p1 p2
              trans (∑ p' ∈ Finset.antidiagonal p2,
                PowerSeries.coeff p1 e *
                  ((∑ q ∈ Finset.antidiagonal Q, ∑ q' ∈ Finset.antidiagonal q.2,
                      PowerSeries.coeff q.1 e * (Gf p'.1 q'.1 * PowerSeries.coeff q'.2 em3)) *
                    PowerSeries.coeff p'.2 (PowerSeries.rescale (3 : ℚ) e)))
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p' _ => ?_
                simp only [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
              · refine Finset.sum_congr rfl fun p' _ => ?_
                rw [hcauchy Q (fun n => PowerSeries.coeff n e) (Gf p'.1)
                  (fun n => PowerSeries.coeff n em3)]
            refine (Finset.sum_congr rfl fun p _ => hinner p.1 p.2).trans ?_
            rw [hcauchy P (fun n => PowerSeries.coeff n e)
              (fun a => ∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 *
                ∑ q' ∈ Finset.antidiagonal q.2, PowerSeries.coeff q'.1 e * Gf a q'.2)
              (fun n => PowerSeries.coeff n (PowerSeries.rescale (3 : ℚ) e))]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [T, PowerSeries.coeff_mul, PowerSeries.coeff_mk, Gf, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p' _ =>
              Finset.sum_congr rfl fun q' _ => by ring
          · simp only [T, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single (p.2, 0)]
            · rw [Finset.sum_eq_single (q.2, 0)]
              · simp
              · intro b _ hb
                have : b.2 ≠ 0 := by
                  intro h0; apply hb
                  have hs := Finset.mem_antidiagonal.mp ‹b ∈ _›
                  exact Prod.ext (by omega) h0
                simp [this]
              · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero q.2)) h
            · intro a _ ha
              have : a.2 ≠ 0 := by
                intro h0; apply ha
                have hs := Finset.mem_antidiagonal.mp ‹a ∈ _›
                exact Prod.ext (by omega) h0
              simp [this]
            · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero p.2)) h
        have hrhs_mult :
            ∑ p ∈ Finset.antidiagonal P, PowerSeries.coeff p.1 e *
              ∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 e *
                (PowerSeries.coeff p.2 (PowerSeries.rescale (1 : ℚ) e) *
                    PowerSeries.coeff q.2 (PowerSeries.rescale (-1 : ℚ) e) +
                  PowerSeries.coeff p.2 (PowerSeries.rescale (2 : ℚ) e) *
                    PowerSeries.coeff q.2 (PowerSeries.rescale (-2 : ℚ) e)) =
            PowerSeries.coeff P (PowerSeries.rescale (2 : ℚ) e) * (if Q = 0 then 1 else 0) +
              PowerSeries.coeff P (PowerSeries.rescale (3 : ℚ) e) *
                PowerSeries.coeff Q (PowerSeries.rescale (-1 : ℚ) e) := by
          have hmul_e : ∀ (c : ℚ) (M : ℕ),
              ∑ a ∈ Finset.antidiagonal M,
                  PowerSeries.coeff a.1 e * PowerSeries.coeff a.2 (PowerSeries.rescale c e) =
                PowerSeries.coeff M (PowerSeries.rescale (1 + c) e) := fun c M => by
            have h := congrArg (PowerSeries.coeff M)
              (PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) 1 c)
            simpa [e, PowerSeries.coeff_mul] using h
          simp only [mul_add, Finset.sum_add_distrib]
          have h1 :
              (∑ p ∈ Finset.antidiagonal P,
                  PowerSeries.coeff p.1 e *
                    ((∑ q ∈ Finset.antidiagonal Q,
                        PowerSeries.coeff q.1 e *
                          PowerSeries.coeff q.2 (PowerSeries.rescale (-1 : ℚ) e)) *
                      PowerSeries.coeff p.2 (PowerSeries.rescale (1 : ℚ) e))) =
                PowerSeries.coeff P (PowerSeries.rescale (2 : ℚ) e) *
                  (if Q = 0 then 1 else 0) := by
            have he0 : ∀ q : ℕ, PowerSeries.coeff q (PowerSeries.rescale (1 + -1 : ℚ) e) =
                if q = 0 then 1 else 0 := fun q => by
              rw [add_neg_cancel, PowerSeries.rescale_zero]; simp [e, PowerSeries.coeff_one]
            simp_rw [hmul_e (-1) Q, he0 Q, mul_comm (if Q = 0 then (1 : ℚ) else 0),
              ← mul_assoc, ← Finset.sum_mul, hmul_e 1 P,
              show (1 : ℚ) + 1 = 2 by norm_num]
          have h2 :
              (∑ p ∈ Finset.antidiagonal P,
                  PowerSeries.coeff p.1 e *
                    ((∑ q ∈ Finset.antidiagonal Q,
                        PowerSeries.coeff q.1 e *
                          PowerSeries.coeff q.2 (PowerSeries.rescale (-2 : ℚ) e)) *
                      PowerSeries.coeff p.2 (PowerSeries.rescale (2 : ℚ) e))) =
                PowerSeries.coeff P (PowerSeries.rescale (3 : ℚ) e) *
                  PowerSeries.coeff Q (PowerSeries.rescale (-1 : ℚ) e) := by
            simp_rw [hmul_e (-2) Q, show (1 : ℚ) + -2 = -1 by norm_num,
              mul_comm (PowerSeries.coeff Q _), ← mul_assoc, ← Finset.sum_mul,
              hmul_e 2 P, show (1 : ℚ) + 2 = 3 by norm_num]
          rw [← h1, ← h2]; congr 1 <;>
            (refine Finset.sum_congr rfl fun p _ => ?_;
             simp only [Finset.mul_sum, Finset.sum_mul];
             refine Finset.sum_congr rfl fun q _ => by ring)
        rw [← hlhs_mult, ← hrhs_mult]
        refine Finset.sum_congr rfl fun p _ => by
          congr 1; refine Finset.sum_congr rfl fun q _ => by rw [hid p.2 q.2]
      -- Now multiply hmul_em3 in P by em3 = rescale (-3) e!
      have hcancel_e3 : ∀ (f : ℕ → ℚ) (M : ℕ),
          ∑ a ∈ Finset.antidiagonal M, PowerSeries.coeff a.1 em3 *
            (∑ b ∈ Finset.antidiagonal a.2,
              PowerSeries.coeff b.1 (PowerSeries.rescale (3 : ℚ) e) * f b.2) = f M := by
        intro f M
        have h := congrArg (PowerSeries.coeff M)
          (show em3 * (PowerSeries.rescale (3 : ℚ) e * PowerSeries.mk f) = PowerSeries.mk f by
            rw [← mul_assoc, show em3 * PowerSeries.rescale (3 : ℚ) e = 1 by
              simpa [em3, e] using PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (-3) 3, one_mul])
        simpa [PowerSeries.coeff_mul] using h
      have hsum_eq := Finset.sum_congr (rfl : Finset.antidiagonal P = Finset.antidiagonal P)
        fun p _ => congrArg (PowerSeries.coeff p.1 em3 * ·) (hmul_em3 p.2 Q)
      simp only [mul_add, Finset.sum_add_distrib] at hsum_eq
      rw [hcancel_e3 (fun n => ∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 * T n q.2) P]
        at hsum_eq
      have hr1 :
          ∑ p ∈ Finset.antidiagonal P,
              PowerSeries.coeff p.1 em3 *
                (PowerSeries.coeff p.2 (PowerSeries.rescale (2 : ℚ) e) *
                  (if Q = 0 then 1 else 0)) =
            if Q = 0 then PowerSeries.coeff P (PowerSeries.rescale (-1 : ℚ) e) else 0 := by
        have h := congrArg (PowerSeries.coeff P)
          (PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (-3) 2)
        rw [show (-3 : ℚ) + 2 = -1 by norm_num, PowerSeries.coeff_mul] at h
        split_ifs
        · simp only [mul_one, em3, e]; exact h
        · simp
      have hr2 :
          ∑ p ∈ Finset.antidiagonal P,
              PowerSeries.coeff p.1 em3 *
                (PowerSeries.coeff p.2 (PowerSeries.rescale (3 : ℚ) e) *
                  PowerSeries.coeff Q (PowerSeries.rescale (-1 : ℚ) e)) =
            if P = 0 then PowerSeries.coeff Q (PowerSeries.rescale (-1 : ℚ) e) else 0 := by
        have h := congrArg (PowerSeries.coeff P)
          (PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (-3) 3)
        rw [neg_add_cancel, PowerSeries.rescale_zero, RingHom.comp_apply,
          PowerSeries.constantCoeff_exp, map_one, PowerSeries.coeff_one, PowerSeries.coeff_mul] at h
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        change (∑ p ∈ Finset.antidiagonal P,
            PowerSeries.coeff p.1 (PowerSeries.rescale (-3 : ℚ) e) *
              PowerSeries.coeff p.2 (PowerSeries.rescale (3 : ℚ) e)) * _ = _
        rw [h]; split_ifs <;> simp
      rw [hr1, hr2] at hsum_eq
      linarith
    -- Identical recurrence for TR (since (2 - u(X) - u(Y)) = em3(X) + em3(Y) and (2 - U - V) A =
    -- cb(U) + cb(V))!
    have hA_rec : ∀ m k : ℕ,
        2 * A m k - (if m = 0 then 0 else A (m - 1) k) - (if k = 0 then 0 else A m (k - 1)) =
          (if k = 0 then cb m else 0) + (if m = 0 then cb k else 0) := by
      intro m k
      have hhalf : ∀ (c : ℕ → ℚ) (a b : ℕ),
          2 * (∑ r ∈ Finset.range (a + 1),
              c r * (Nat.choose (a - r + b) b : ℚ) / (2 : ℚ) ^ (a - r + b + 1)) -
            (if a = 0 then 0 else ∑ r ∈ Finset.range a,
              c r * (Nat.choose (a - 1 - r + b) b : ℚ) / (2 : ℚ) ^ (a - 1 - r + b + 1)) -
            (if b = 0 then 0 else ∑ r ∈ Finset.range (a + 1),
              c r * (Nat.choose (a - r + (b - 1)) (b - 1) : ℚ) /
                (2 : ℚ) ^ (a - r + (b - 1) + 1)) =
          if b = 0 then c a else 0 := by
        intro c a b
        have h2mul : ∀ r ∈ Finset.range (a + 1),
            2 * (c r * (Nat.choose (a - r + b) b : ℚ) / (2 : ℚ) ^ (a - r + b + 1)) =
              c r * (Nat.choose (a - r + b) b : ℚ) / (2 : ℚ) ^ (a - r + b) := fun r _ => by
          rw [pow_succ]; have h2 : (2 : ℚ) ^ (a - r + b) ≠ 0 := by positivity
          field_simp [h2]
        rw [Finset.mul_sum, Finset.sum_congr rfl h2mul]
        rcases a with _ | a
        · rcases b with _ | b
          · simp
          · simp
        · rcases b with _ | b
          · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero,
              Nat.choose_zero_right, Nat.cast_one, mul_one, sub_zero]
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, div_one]
            have hsame : ∀ r ∈ Finset.range (a + 1),
                c r / (2 : ℚ) ^ (a + 1 - r) = c r / (2 : ℚ) ^ (a - r + 1) := fun r hr => by
              congr 2; have := Finset.mem_range.mp hr; omega
            rw [Finset.sum_congr rfl hsame]; ring
          · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [Finset.sum_range_succ, Finset.sum_range_succ
              (fun r => c r * (Nat.choose (a + 1 - r + b) b : ℚ) / (2 : ℚ) ^ (a + 1 - r + b + 1))]
            simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one]
            have hpascal : ∀ r ∈ Finset.range (a + 1),
                c r * (Nat.choose (a + 1 - r + (b + 1)) (b + 1) : ℚ) /
                    (2 : ℚ) ^ (a + 1 - r + (b + 1)) =
                  c r * (Nat.choose (a - r + (b + 1)) (b + 1) : ℚ) /
                      (2 : ℚ) ^ (a - r + (b + 1) + 1) +
                    c r * (Nat.choose (a + 1 - r + b) b : ℚ) /
                      (2 : ℚ) ^ (a + 1 - r + b + 1) := fun r hr => by
              have hra : r ≤ a := by have := Finset.mem_range.mp hr; omega
              have he1 : a + 1 - r + (b + 1) = (a + 1 - r + b) + 1 := by omega
              have he2 : a - r + (b + 1) = a + 1 - r + b := by omega
              rw [he1, he2, Nat.choose_succ_succ (a + 1 - r + b) b, Nat.cast_add]
              ring
            rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
            ring
      have h1 := hhalf cb m k
      have h2 := hhalf cb k m
      have hsym : ∀ a b,
          (∑ s ∈ Finset.range (b + 1),
              cb s * (Nat.choose (a + (b - s)) a : ℚ) / (2 : ℚ) ^ (a + (b - s) + 1)) =
            ∑ s ∈ Finset.range (b + 1),
              cb s * (Nat.choose (b - s + a) a : ℚ) / (2 : ℚ) ^ (b - s + a + 1) :=
        fun a b => Finset.sum_congr rfl fun s _ => by rw [add_comm a (b - s)]
      simp only [A, hsym] at h1 h2 ⊢
      rcases m with _ | m <;> rcases k with _ | k <;>
        simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel] at h1 h2 ⊢ <;>
        linarith
    have hTR_rec : ∀ P Q : ℕ,
        (∑ p ∈ Finset.antidiagonal P, PowerSeries.coeff p.1 em3 * TR p.2 Q) +
          (∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 * TR P q.2) =
        (if Q = 0 then PowerSeries.coeff P (PowerSeries.rescale (-1 : ℚ) e) else 0) +
          (if P = 0 then PowerSeries.coeff Q (PowerSeries.rescale (-1 : ℚ) e) else 0) := by
      intro P Q
      have hem3 : em3 = 1 - u := by simp [u]
      have hconv_u : ∀ (c : ℕ → ℚ) (N : ℕ),
          ∑ p ∈ Finset.antidiagonal N, PowerSeries.coeff p.1 (1 - u) *
            (∑ m ∈ Finset.range (p.2 + 1), c m * PowerSeries.coeff p.2 (u ^ m)) =
          ∑ m ∈ Finset.range (N + 1),
            (c m - if m = 0 then 0 else c (m - 1)) * PowerSeries.coeff N (u ^ m) := by
        intro c N
        have hext : ∀ (m p2 : ℕ), p2 ≤ N → p2 < m → PowerSeries.coeff p2 (u ^ m) = 0 :=
          fun _ _ _ h => hu_pow_zero h
        have hfix : ∀ p ∈ Finset.antidiagonal N,
            (∑ m ∈ Finset.range (p.2 + 1), c m * PowerSeries.coeff p.2 (u ^ m)) =
              ∑ m ∈ Finset.range (N + 1), c m * PowerSeries.coeff p.2 (u ^ m) := fun p hp => by
          have hs := Finset.mem_antidiagonal.mp hp
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnm => ?_
          rw [hu_pow_zero (by have := Finset.mem_range.not.mp hnm; omega), mul_zero]
        rw [Finset.sum_congr rfl fun p hp => by rw [hfix p hp]]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmul_u : ∀ m : ℕ,
            ∑ p ∈ Finset.antidiagonal N,
                PowerSeries.coeff p.1 (1 - u) * (c m * PowerSeries.coeff p.2 (u ^ m)) =
              c m * PowerSeries.coeff N (u ^ m) - c m * PowerSeries.coeff N (u ^ (m + 1)) :=
          fun m => by
            have h := congrArg (PowerSeries.coeff N)
              (show (1 - u) * (u ^ m) = u ^ m - u ^ (m + 1) by
                rw [sub_mul, one_mul, ← pow_succ'])
            rw [PowerSeries.coeff_mul, map_sub] at h
            simp_rw [← mul_assoc, mul_comm (PowerSeries.coeff _ (1 - u)) (c m), mul_assoc]
            rw [← Finset.mul_sum, h, mul_sub]
        simp_rw [hmul_u, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
        congr 1
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hu_pow_zero (Nat.lt_succ_self N), mul_zero, add_zero]
        simp only [↓reduceIte, zero_mul, add_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel]
      have hP_part :
          ∑ p ∈ Finset.antidiagonal P, PowerSeries.coeff p.1 em3 * TR p.2 Q =
            ∑ m ∈ Finset.range (P + 1), ∑ k ∈ Finset.range (Q + 1),
              (A m k - if m = 0 then 0 else A (m - 1) k) *
                PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k) := by
        rw [hem3]
        have htr : ∀ n, TR n Q = ∑ m ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (Q + 1), A m k * PowerSeries.coeff Q (u ^ k)) *
              PowerSeries.coeff n (u ^ m) := fun n =>
          Finset.sum_congr rfl fun m _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [htr, hconv_u]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases m with _ | m
        · simp
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            ← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      have hQ_part :
          ∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 * TR P q.2 =
            ∑ m ∈ Finset.range (P + 1), ∑ k ∈ Finset.range (Q + 1),
              (A m k - if k = 0 then 0 else A m (k - 1)) *
                PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k) := by
        rw [hem3]
        have htr : ∀ n, TR P n = ∑ k ∈ Finset.range (n + 1),
            (∑ m ∈ Finset.range (P + 1), A m k * PowerSeries.coeff P (u ^ m)) *
              PowerSeries.coeff n (u ^ k) := fun n => by
          simp only [TR]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
        simp_rw [htr, hconv_u]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases k with _ | k
        · simp
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            ← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
      rw [hP_part, hQ_part, ← Finset.sum_add_distrib]
      have hcomb : ∀ m ∈ Finset.range (P + 1),
          (∑ k ∈ Finset.range (Q + 1),
              (A m k - if m = 0 then 0 else A (m - 1) k) *
                PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k)) +
            (∑ k ∈ Finset.range (Q + 1),
              (A m k - if k = 0 then 0 else A m (k - 1)) *
                PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k)) =
          ∑ k ∈ Finset.range (Q + 1),
            ((if k = 0 then cb m else 0) + (if m = 0 then cb k else 0)) *
              PowerSeries.coeff P (u ^ m) * PowerSeries.coeff Q (u ^ k) := fun m _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hA_rec m k]; ring
      rw [Finset.sum_congr rfl hcomb]
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · have hk0 : ∀ m : ℕ,
            ∑ k ∈ Finset.range (Q + 1),
                (if k = 0 then cb m else 0) * PowerSeries.coeff P (u ^ m) *
                  PowerSeries.coeff Q (u ^ k) =
              if Q = 0 then cb m * PowerSeries.coeff P (u ^ m) else 0 := fun m => by
          rw [Finset.sum_eq_single 0]
          · simp [PowerSeries.coeff_one]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos Q)) h
        simp_rw [hk0]
        rcases Nat.eq_zero_or_pos Q with rfl | hQ
        · simp [hcb_id P]
        · simp [hQ.ne']
      · rw [Finset.sum_eq_single 0]
        · simp only [↓reduceIte, pow_zero, PowerSeries.coeff_one, mul_ite, mul_one, mul_zero]
          rcases Nat.eq_zero_or_pos P with rfl | hP
          · simp [hcb_id Q]
          · simp [hP.ne']
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos P)) h
    -- By strong induction on P + Q, T P Q = TR P Q (since constantCoeff em3 = 1, 2 * (T - TR) = 0)!
    intro P Q
    rw [hlhs_eval]
    suffices heq : ∀ S P Q : ℕ, P + Q = S → T P Q = TR P Q from heq (P + Q) P Q rfl
    intro S
    induction S using Nat.strong_induction_on with
    | h S ih =>
      intro P Q hPQ
      have hdiff :
          (∑ p ∈ Finset.antidiagonal P, PowerSeries.coeff p.1 em3 * (T p.2 Q - TR p.2 Q)) +
            (∑ q ∈ Finset.antidiagonal Q,
              PowerSeries.coeff q.1 em3 * (T P q.2 - TR P q.2)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith [hT_rec P Q, hTR_rec P Q]
      have h1 : ∑ p ∈ Finset.antidiagonal P, PowerSeries.coeff p.1 em3 * (T p.2 Q - TR p.2 Q) =
          T P Q - TR P Q := by
        rw [Finset.sum_eq_single (0, P)]
        · simp [em3, e]
        · intro p hp hne
          have hs := Finset.mem_antidiagonal.mp hp
          have hlt : p.2 < P := by
            by_contra hge; apply hne; exact Prod.ext (by omega) (by omega)
          rw [ih (p.2 + Q) (by omega) p.2 Q rfl, sub_self, mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add P)) h
      have h2 : ∑ q ∈ Finset.antidiagonal Q, PowerSeries.coeff q.1 em3 * (T P q.2 - TR P q.2) =
          T P Q - TR P Q := by
        rw [Finset.sum_eq_single (0, Q)]
        · simp [em3, e]
        · intro q hq hne
          have hs := Finset.mem_antidiagonal.mp hq
          have hlt : q.2 < Q := by
            by_contra hge; apply hne; exact Prod.ext (by omega) (by omega)
          rw [ih (P + q.2) (by omega) P q.2 rfl, sub_self, mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add Q)) h
      rw [h1, h2] at hdiff; linarith
  -- Step 5: Since coeff m (u^m) = 3^m ≠ 0 and coeff P (u^m) = 0 for P < m, M m k = A m k for ALL
  -- m, k!
  have hu_diag : ∀ m : ℕ, PowerSeries.coeff m (u ^ m) = (3 : ℚ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (m, 1)]
      · have hu1 : PowerSeries.coeff 1 u = 3 := by simp [u, em3, e]
        rw [ih, hu1, pow_succ]
      · intro p hp hne
        have hs := Finset.mem_antidiagonal.mp hp
        rcases Nat.eq_zero_or_pos p.2 with h0 | hp2
        · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hu0, mul_zero]
        · have hlt : p.1 < m := by
            by_contra hge; apply hne; exact Prod.ext (by omega) (by omega)
          rw [hu_pow_zero hlt, zero_mul]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + 1 = m + 1)) h
  have hMA : ∀ S m k : ℕ, m + k = S → M m k = A m k := by
    intro S
    induction S using Nat.strong_induction_on with
    | h S ih =>
      intro m k hmk
      have hb := hbivar m k
      have hdiff :
          ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
              (M i j - A i j) * PowerSeries.coeff m (u ^ i) * PowerSeries.coeff k (u ^ j) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
      rw [Finset.sum_eq_single m] at hdiff
      · rw [Finset.sum_eq_single k] at hdiff
        · rw [hu_diag m, hu_diag k] at hdiff
          have h3m : (3 : ℚ) ^ m ≠ 0 := by positivity
          have h3k : (3 : ℚ) ^ k ≠ 0 := by positivity
          have h0 : M m k - A m k = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right h3k)).resolve_right h3m
          linarith
        · intro j hj hjk
          have : j < k := by have := Finset.mem_range.mp hj; omega
          rw [ih (m + j) (by omega) m j rfl, sub_self, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
      · intro i hi him
        have hil : i < m := by have := Finset.mem_range.mp hi; omega
        exact Finset.sum_eq_zero fun j hj => by
          have : j ≤ k := by have := Finset.mem_range.mp hj; omega
          rw [ih (i + j) (by omega) i j rfl, sub_self, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  -- Step 6: Specialize m = k and apply gauss_quadratic_poly_identity k (1 / 3)!
  intro k
  have hdiag := hMA (k + k) k k rfl
  have hAkk : A k k = (∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1)) /
      ((3 : ℚ) ^ k * (k.factorial : ℚ)) := by
    have hgq := gauss_quadratic_poly_identity k (1 / 3 : ℚ)
    have hlhs : A k k =
        ∑ r ∈ Finset.range (k + 1),
          cb r * (Nat.choose (2 * k - r) k : ℚ) * (2 : ℚ) ^ r / (2 : ℚ) ^ (2 * k) := by
      have hsame :
          (∑ s ∈ Finset.range (k + 1),
              cb s * (Nat.choose (k + (k - s)) k : ℚ) / (2 : ℚ) ^ (k + (k - s) + 1)) =
            ∑ r ∈ Finset.range (k + 1),
              cb r * (Nat.choose (k - r + k) k : ℚ) / (2 : ℚ) ^ (k - r + k + 1) :=
        Finset.sum_congr rfl fun r _ => by rw [add_comm k (k - r)]
      simp only [A, hsame, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      have he : k - r + k = 2 * k - r := by omega
      have hpow : (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ r * (2 : ℚ) ^ (2 * k - r) := by
        rw [← pow_add, show r + (2 * k - r) = 2 * k by omega]
      have h2r : (2 : ℚ) ^ r ≠ 0 := by positivity
      have h2s : (2 : ℚ) ^ (2 * k - r) ≠ 0 := by positivity
      rw [he, pow_succ, hpow]; field_simp [h2r, h2s]
    have hrhs :
        (∏ j ∈ Finset.range k, ((1 - (1 / 3 : ℚ)) / 2 + (j : ℚ))) / (k.factorial : ℚ) =
          (∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1)) / ((3 : ℚ) ^ k * (k.factorial : ℚ)) := by
      have hpr : ∏ j ∈ Finset.range k, ((1 - (1 / 3 : ℚ)) / 2 + (j : ℚ)) =
          (∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1)) / (3 : ℚ) ^ k := by
        have h1 : ∀ j : ℕ, (1 - (1 / 3 : ℚ)) / 2 + (j : ℚ) = (3 * (j : ℚ) + 1) / 3 :=
          fun _ => by ring
        simp_rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      rw [hpr, div_div]
    rw [hlhs, hgq, hrhs]
  rw [hAkk] at hdiag
  simp only [M, ← two_mul] at hdiag
  have h3k : (3 : ℚ) ^ k ≠ 0 := by positivity
  have h3kk : (3 : ℚ) ^ (k + k) = (3 : ℚ) ^ k * (3 : ℚ) ^ k := pow_add 3 k k
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [show 2 * k = k + k by omega, h3kk] at hdiag
  field_simp [h3k, hkf] at hdiag
  linarith

/-- **Theorem 3a (Exact rising factorial moments)**: for every `k : ℕ`,
`L(∏_{j=0}^{k-1} (X + 2 j (3 j + 2))) = 2^k k! ∏_{j=0}^{k-1} (3 j + 1)`. -/
theorem momentFunctional_dualHahnBasis (k : ℕ) :
    momentFunctional (dualHahnBasis k) =
      (2 : ℚ) ^ k * (k.factorial : ℚ) * ∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1) := by
  rw [momentFunctional_eq_diffOp]
  set Dlin : Module.End ℚ (PowerSeries ℚ) :=
    (PowerSeries.derivative ℚ).toLinearMap
  set A : Module.End ℚ (PowerSeries ℚ) := (2 / 3 : ℚ) • (LinearMap.id - Dlin * Dlin)
  have hprod :
      (Polynomial.aeval A (dualHahnBasis k)) (2 * formalCosh - 1)⁻¹ =
        (2 / 3 : ℚ) ^ k •
          risingDiffProd 1 k (risingDiffProd (-1) k (2 * formalCosh - 1)⁻¹) := by
    rw [risingDiffProd_pair_eq]
    induction k with
    | zero => simp [dualHahnBasis]
    | succ k ih =>
      unfold dualHahnBasis
      rw [Finset.prod_range_succ, mul_comm, map_mul, Module.End.mul_apply]
      change (Polynomial.aeval A
          (Polynomial.X + Polynomial.C ((2 * k * (3 * k + 2) : ℕ) : ℚ)))
        ((Polynomial.aeval A (dualHahnBasis k)) (2 * formalCosh - 1)⁻¹) = _
      rw [ih, map_smul, pow_succ, ← smul_smul]
      congr 1
      set g := Nat.rec (motive := fun _ => PowerSeries ℚ) (2 * formalCosh - 1)⁻¹
        (fun j g => ((3 * (j : ℚ) + 1) ^ 2) • g -
          PowerSeries.derivative ℚ (PowerSeries.derivative ℚ g)) k
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, A]
      ext n
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Module.End.one_apply, Module.End.mul_apply, Dlin,
        map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
      push_cast; ring
  change PowerSeries.coeff 0 ((Polynomial.aeval A (dualHahnBasis k)) (2 * formalCosh - 1)⁻¹) = _
  rw [hprod, PowerSeries.coeff_smul, smul_eq_mul, risingDiffProd_moment_matrix k, div_pow]
  have h3k : (3 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [h3k]

private lemma momentFunctional_add (P Q : Polynomial ℚ) :
    momentFunctional (P + Q) = momentFunctional P + momentFunctional Q := by
  unfold momentFunctional
  exact Polynomial.sum_add_index P Q _ (fun _ => zero_mul _) (fun _ b1 b2 => add_mul b1 b2 _)

private lemma momentFunctional_C_mul (c : ℚ) (P : Polynomial ℚ) :
    momentFunctional (Polynomial.C c * P) = c * momentFunctional P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, momentFunctional_add, momentFunctional_add, ihp, ihq, mul_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
    unfold momentFunctional
    have h1 : (Polynomial.monomial m (c * a)).sum (fun i b => b * a209832 i) =
        c * a * a209832 m := Polynomial.sum_monomial_index (c * a) _ (zero_mul _)
    have h2 : (Polynomial.monomial m a).sum (fun i b => b * a209832 i) = a * a209832 m :=
      Polynomial.sum_monomial_index a _ (zero_mul _)
    rw [Polynomial.C_mul_X_pow_eq_monomial, h1, h2, mul_assoc]

private lemma momentFunctional_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    momentFunctional (∑ i ∈ s, f i) = ∑ i ∈ s, momentFunctional (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [momentFunctional]
  | insert a s ha ih => rw [Finset.sum_insert ha, momentFunctional_add, ih, Finset.sum_insert ha]

private lemma sFracCoeff_odd (m : ℕ) :
    sFracCoeff (2 * m + 1) = 2 * ((m : ℚ) + 1) * (3 * ((m : ℚ) + 1) - 2) := by
  unfold sFracCoeff
  simp only [Nat.mul_mod_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.cast_add, Nat.cast_one]

private lemma sFracCoeff_even (m : ℕ) :
    sFracCoeff (2 * (m + 1)) = 2 * ((m : ℚ) + 1) * (3 * ((m : ℚ) + 1) - 1) := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
  unfold sFracCoeff
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hmod, hdiv]

private lemma sFracCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sFracCoeff k := by
  rcases Nat.even_or_odd' (k - 1) with ⟨m, hm | hm⟩
  · rw [show k = 2 * m + 1 by omega, sFracCoeff_odd]
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    exact mul_pos (by linarith) (by linarith)
  · rw [show k = 2 * (m + 1) by omega, sFracCoeff_even]
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    exact mul_pos (by linarith) (by linarith)

private lemma dualHahnBasis_monic_natDegree (k : ℕ) :
    (dualHahnBasis k).Monic ∧ (dualHahnBasis k).natDegree = k := by
  induction k with
  | zero => simp [dualHahnBasis]
  | succ k ih =>
    have heq : dualHahnBasis (k + 1) =
        dualHahnBasis k * (Polynomial.X + Polynomial.C ((2 * k * (3 * k + 2) : ℕ) : ℚ)) := by
      unfold dualHahnBasis; exact Finset.prod_range_succ _ k
    have hlin : (Polynomial.X + Polynomial.C ((2 * k * (3 * k + 2) : ℕ) : ℚ)).Monic :=
      Polynomial.monic_X_add_C _
    rw [heq]
    refine ⟨ih.1.mul hlin, ?_⟩
    rw [Polynomial.natDegree_mul ih.1.ne_zero hlin.ne_zero, ih.2, Polynomial.natDegree_X_add_C]

private lemma dualHahnPoly_monic_natDegree (n : ℕ) :
    (dualHahnPoly n).Monic ∧ (dualHahnPoly n).natDegree = n := by
  have htop : dualHahnPoly n = dualHahnBasis n +
      ∑ k ∈ Finset.range n,
        Polynomial.C
          ((-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ) ^ 2) * ((n - k).factorial : ℚ) *
            (2 : ℚ) ^ (n - k) * ∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1)) *
          dualHahnBasis k := by
    unfold dualHahnPoly
    rw [Finset.sum_range_succ, add_comm]
    simp
  have hlow : (∑ k ∈ Finset.range n,
      Polynomial.C
        ((-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ) ^ 2) * ((n - k).factorial : ℚ) *
          (2 : ℚ) ^ (n - k) * ∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1)) *
        dualHahnBasis k).degree < (dualHahnBasis n).degree := by
    rw [Polynomial.degree_eq_natDegree (dualHahnBasis_monic_natDegree n).1.ne_zero,
      (dualHahnBasis_monic_natDegree n).2]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk => ?_)
      refine lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans
          (add_le_of_nonpos_left Polynomial.degree_C_le)) ?_
      rw [Polynomial.degree_eq_natDegree (dualHahnBasis_monic_natDegree k).1.ne_zero,
        (dualHahnBasis_monic_natDegree k).2]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)
  rw [htop]
  exact ⟨(dualHahnBasis_monic_natDegree n).1.add_of_left hlow,
    (Polynomial.natDegree_add_eq_left_of_degree_lt hlow).trans
      (dualHahnBasis_monic_natDegree n).2⟩

/-- **Theorem 3b (Three-term recurrence of the continuous dual Hahn polynomials)**: for all `n : ℕ`,
`X P_n(X) = P_{n+1}(X) + (c_{2n} + c_{2n+1}) P_n(X) + c_{2n-1} c_{2n} P_{n-1}(X)` (with the last
term `0` at `n = 0`). -/
theorem dualHahnPoly_three_term_recurrence (n : ℕ) :
    Polynomial.X * dualHahnPoly n =
      dualHahnPoly (n + 1) +
        Polynomial.C (sFracCoeff (2 * n) + sFracCoeff (2 * n + 1)) * dualHahnPoly n +
        (if n = 0 then 0
         else Polynomial.C (sFracCoeff (2 * n - 1) * sFracCoeff (2 * n)) *
           dualHahnPoly (n - 1)) := by
  let cf : ℕ → ℕ → ℚ := fun m k =>
    if k ≤ m then
      (-1 : ℚ) ^ (m - k) * ((Nat.choose m k : ℚ) ^ 2) * ((m - k).factorial : ℚ) *
        (2 : ℚ) ^ (m - k) * ∏ j ∈ Finset.Ico k m, (3 * (j : ℚ) + 1)
    else 0
  have hP_eq : ∀ m M : ℕ, m ≤ M →
      dualHahnPoly m = ∑ k ∈ Finset.range (M + 1), Polynomial.C (cf m k) * dualHahnBasis k := by
    intro m M hm
    unfold dualHahnPoly
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ M + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      simp [cf, hkm]
    · intro k _ hnk
      have hgt : ¬ k ≤ m := by have := Finset.mem_range.not.mp hnk; omega
      simp [cf, hgt]
  have hX_basis : ∀ k : ℕ,
      Polynomial.X * dualHahnBasis k =
        dualHahnBasis (k + 1) -
          Polynomial.C (2 * (k : ℚ) * (3 * (k : ℚ) + 2)) * dualHahnBasis k := fun k => by
    have hs : dualHahnBasis (k + 1) =
        dualHahnBasis k * (Polynomial.X + Polynomial.C ((2 * k * (3 * k + 2) : ℕ) : ℚ)) :=
      Finset.prod_range_succ _ k
    rw [hs]; push_cast; ring
  have hcoeff_id : ∀ k ∈ Finset.range (n + 2),
      (if k = 0 then 0 else cf n (k - 1)) - 2 * (k : ℚ) * (3 * (k : ℚ) + 2) * cf n k =
        cf (n + 1) k + (sFracCoeff (2 * n) + sFracCoeff (2 * n + 1)) * cf n k +
          (if n = 0 then 0
           else sFracCoeff (2 * n - 1) * sFracCoeff (2 * n) * cf (n - 1) k) := by
    intro k hk
    have hkn1 : k ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
    -- Express every cf term as a rational multiple of cf n k (or handle k = n + 1 directly)!
    rcases eq_or_lt_of_le hkn1 with rfl | hklt
    · have hgt : ¬ n + 1 ≤ n := by omega
      have hgt2 : ¬ n + 1 ≤ n - 1 := by omega
      have hnn : cf n n = 1 := by simp [cf]
      have hn1 : cf (n + 1) (n + 1) = 1 := by simp [cf]
      simp [cf, hgt, hgt2]
    · have hkn : k ≤ n := by omega
      have hbin_succ : (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) =
          ((n + 1 : ℕ) : ℚ) * (Nat.choose n k : ℚ) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
        have h2 := Nat.choose_mul_factorial_mul_factorial hkn
        have h3 : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
          rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
        have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hnkf : ((n - k).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        have hq1 : (Nat.choose (n + 1) k : ℚ) * (k.factorial : ℚ) *
            (((n + 1 - k : ℕ) : ℚ) * ((n - k).factorial : ℚ)) =
            ((n + 1 : ℕ) : ℚ) * ((Nat.choose n k : ℚ) * (k.factorial : ℚ) *
              ((n - k).factorial : ℚ)) := by
          have h3q : (((n + 1 - k : ℕ) : ℚ) * ((n - k).factorial : ℚ)) =
              (((n + 1 - k).factorial : ℕ) : ℚ) := by exact_mod_cast h3.symm
          rw [h3q]
          have : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
          exact_mod_cast h1.trans (this.trans (congrArg ((n + 1) * ·) h2.symm))
        exact mul_right_cancel₀ hnkf (mul_right_cancel₀ hkf (by linear_combination hq1))
      have hcf_succ : cf (n + 1) k =
          -(2 * ((n : ℚ) + 1) ^ 2 * (3 * (n : ℚ) + 1) / ((n : ℚ) + 1 - (k : ℚ))) * cf n k := by
        have hne : ((n : ℚ) + 1 - (k : ℚ)) ≠ 0 := by
          have : (k : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hkn; linarith
        have hne' : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hch : (Nat.choose (n + 1) k : ℚ) =
            ((n : ℚ) + 1) / ((n : ℚ) + 1 - (k : ℚ)) * (Nat.choose n k : ℚ) := by
          rw [hne'] at hbin_succ; push_cast at hbin_succ
          field_simp [hne] at hbin_succ ⊢; linear_combination hbin_succ
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        simp only [cf, hkn, show k ≤ n + 1 by omega, ↓reduceIte, hsub, pow_succ,
          Nat.factorial_succ, Finset.prod_Ico_succ_top hkn, hch]
        have hcast : ((n - k : ℕ) : ℚ) + 1 = (n : ℚ) + 1 - (k : ℚ) := by
          rw [Nat.cast_sub hkn]; ring
        push_cast; rw [hcast]; field_simp [hne]
      have hcf_km1 :
          (if k = 0 then 0 else cf n (k - 1)) =
            -(2 * (k : ℚ) ^ 2 * (3 * (k : ℚ) - 2) / ((n : ℚ) + 1 - (k : ℚ))) * cf n k := by
        rcases k with _ | k
        · simp
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hne : ((n : ℚ) + 1 - ((k + 1 : ℕ) : ℚ)) ≠ 0 := by
            have : ((k + 1 : ℕ) : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hkn; linarith
          have hch : (Nat.choose n k : ℚ) =
              (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + 1 - ((k + 1 : ℕ) : ℚ))) *
                (Nat.choose n (k + 1) : ℚ) := by
            have h1 := (Nat.choose_succ_right_eq n k).symm
            have hq : (Nat.choose n k : ℚ) * ((n - k : ℕ) : ℚ) =
                (Nat.choose n (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by exact_mod_cast h1
            have hnk : ((n - k : ℕ) : ℚ) = (n : ℚ) + 1 - ((k + 1 : ℕ) : ℚ) := by
              rw [Nat.cast_sub (by omega : k ≤ n)]; push_cast; ring
            rw [hnk] at hq; field_simp [hne]; linear_combination hq
          have hsub : n - k = (n - (k + 1)) + 1 := by omega
          have hico : ∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1) =
              (3 * (k : ℚ) + 1) * ∏ j ∈ Finset.Ico (k + 1) n, (3 * (j : ℚ) + 1) := by
            have hins : Finset.Ico k n = insert k (Finset.Ico (k + 1) n) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hins, Finset.prod_insert (by simp)]
          simp only [cf, hkn, show k ≤ n by omega, ↓reduceIte, hsub, pow_succ,
            Nat.factorial_succ, hico, hch]
          have hcast : ((n - (k + 1) : ℕ) : ℚ) + 1 = (n : ℚ) + 1 - ((k + 1 : ℕ) : ℚ) := by
            rw [Nat.cast_sub hkn]; ring
          push_cast at hne hcast ⊢; rw [hcast]; field_simp [hne]; ring
      rcases n with _ | m
      · obtain rfl : k = 0 := by omega
        simp [hcf_succ, sFracCoeff, cf]
        ring
      · have hne : (((m + 1 : ℕ) : ℚ) + 1 - (k : ℚ)) ≠ 0 := by
          have : (k : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := Nat.cast_le.mpr hkn; linarith
        have hcf_prev : cf m k =
            -(((m : ℚ) + 1 - (k : ℚ)) /
                (2 * ((m : ℚ) + 1) ^ 2 * (3 * (m : ℚ) + 1))) * cf (m + 1) k := by
          by_cases hkm : k ≤ m
          · have hm_pos : (2 * ((m : ℚ) + 1) ^ 2 * (3 * (m : ℚ) + 1)) ≠ 0 := by positivity
            have hne_m : ((m : ℚ) + 1 - (k : ℚ)) ≠ 0 := by
              have : (k : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hkm; linarith
            -- Mirror of hcf_succ at m!
            have hbin_m : (Nat.choose (m + 1) k : ℚ) * ((m : ℚ) + 1 - (k : ℚ)) =
                ((m : ℚ) + 1) * (Nat.choose m k : ℚ) := by
              have h1 := Nat.choose_mul_factorial_mul_factorial hkn
              have h2 := Nat.choose_mul_factorial_mul_factorial hkm
              have h3 : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
                rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
              have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              have hmkf : ((m - k).factorial : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
              have hq1 : (Nat.choose (m + 1) k : ℚ) * (k.factorial : ℚ) *
                  (((m + 1 - k : ℕ) : ℚ) * ((m - k).factorial : ℚ)) =
                  ((m + 1 : ℕ) : ℚ) * ((Nat.choose m k : ℚ) * (k.factorial : ℚ) *
                    ((m - k).factorial : ℚ)) := by
                have h3q : (((m + 1 - k : ℕ) : ℚ) * ((m - k).factorial : ℚ)) =
                    (((m + 1 - k).factorial : ℕ) : ℚ) := by exact_mod_cast h3.symm
                rw [h3q]
                exact_mod_cast h1.trans
                  ((Nat.factorial_succ m).trans (congrArg ((m + 1) * ·) h2.symm))
              have h4 : (Nat.choose (m + 1) k : ℚ) * ((m + 1 - k : ℕ) : ℚ) =
                  ((m + 1 : ℕ) : ℚ) * (Nat.choose m k : ℚ) :=
                mul_right_cancel₀ hmkf (mul_right_cancel₀ hkf (by linear_combination hq1))
              rw [Nat.cast_sub (by omega : k ≤ m + 1)] at h4
              push_cast at h4; exact h4
            have hch_m : (Nat.choose (m + 1) k : ℚ) =
                ((m : ℚ) + 1) / ((m : ℚ) + 1 - (k : ℚ)) * (Nat.choose m k : ℚ) := by
              field_simp [hne_m]; linear_combination hbin_m
            have hsub : m + 1 - k = (m - k) + 1 := by omega
            have hrel : cf (m + 1) k =
                -(2 * ((m : ℚ) + 1) ^ 2 * (3 * (m : ℚ) + 1) / ((m : ℚ) + 1 - (k : ℚ))) *
                  cf m k := by
              simp only [cf, hkm, hkn, ↓reduceIte, hsub, pow_succ, Nat.factorial_succ,
                Finset.prod_Ico_succ_top hkm, hch_m]
              have hcast : ((m - k : ℕ) : ℚ) + 1 = (m : ℚ) + 1 - (k : ℚ) := by
                rw [Nat.cast_sub hkm]; ring
              push_cast; rw [hcast]; field_simp [hne_m]
            rw [hrel]; field_simp [hm_pos, hne_m]
          · obtain rfl : k = m + 1 := by omega
            simp [cf, show ¬ m + 1 ≤ m by omega]
        have hs1 : sFracCoeff (2 * (m + 1) - 1) =
            2 * ((m : ℚ) + 1) * (3 * ((m : ℚ) + 1) - 2) := by
          rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; exact sFracCoeff_odd m
        have hs2 := sFracCoeff_even m
        have hs3 := sFracCoeff_odd (m + 1)
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hcf_km1, hcf_succ,
          hcf_prev, hs1, hs2, hs3]
        have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
        have h3m1 : (3 * (m : ℚ) + 1) ≠ 0 := by positivity
        push_cast at hne ⊢
        field_simp [hne, hm1, h3m1]
        ring
  -- Assemble polynomial equality from hcoeff_id!
  have hlhs :
      Polynomial.X * dualHahnPoly n =
        ∑ k ∈ Finset.range (n + 2),
          Polynomial.C
            ((if k = 0 then 0 else cf n (k - 1)) -
              2 * (k : ℚ) * (3 * (k : ℚ) + 2) * cf n k) * dualHahnBasis k := by
    rw [hP_eq n n le_rfl, Finset.mul_sum]
    have hmul : ∀ k : ℕ,
        Polynomial.X * (Polynomial.C (cf n k) * dualHahnBasis k) =
          Polynomial.C (cf n k) * dualHahnBasis (k + 1) -
            Polynomial.C (2 * (k : ℚ) * (3 * (k : ℚ) + 2) * cf n k) * dualHahnBasis k :=
      fun k => by
        rw [← mul_assoc, mul_comm Polynomial.X, mul_assoc, hX_basis k, mul_sub,
          ← mul_assoc, ← map_mul, mul_comm (cf n k)]
    simp_rw [hmul, Finset.sum_sub_distrib, map_sub, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.range (n + 1), Polynomial.C (cf n k) * dualHahnBasis (k + 1) =
        ∑ k ∈ Finset.range (n + 2),
          Polynomial.C (if k = 0 then 0 else cf n (k - 1)) * dualHahnBasis k := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    have h2 : ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (2 * (k : ℚ) * (3 * (k : ℚ) + 2) * cf n k) * dualHahnBasis k =
        ∑ k ∈ Finset.range (n + 2),
          Polynomial.C (2 * (k : ℚ) * (3 * (k : ℚ) + 2) * cf n k) * dualHahnBasis k := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp [cf]
    rw [h1, h2]
  rw [hlhs, Finset.sum_congr rfl fun k hk => by rw [hcoeff_id k hk]]
  rw [hP_eq (n + 1) (n + 1) le_rfl, hP_eq n (n + 1) (by omega)]
  rcases n with _ | m
  · simp [Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, map_add, map_mul, mul_assoc]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hP_eq m (m + 2) (by omega)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, map_add, map_mul, add_mul, mul_assoc]

private lemma momentFunctional_dualHahnPoly (n : ℕ) :
    momentFunctional (dualHahnPoly n) = if n = 0 then 1 else 0 := by
  unfold dualHahnPoly
  rw [momentFunctional_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      momentFunctional
          (Polynomial.C
            ((-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ) ^ 2) * ((n - k).factorial : ℚ) *
              (2 : ℚ) ^ (n - k) * ∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1)) *
            dualHahnBasis k) =
        ((2 : ℚ) ^ n * (n.factorial : ℚ) * ∏ j ∈ Finset.range n, (3 * (j : ℚ) + 1)) *
          ((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)) := by
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [momentFunctional_C_mul, momentFunctional_dualHahnBasis]
    have hpr : (∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1)) *
        (∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1)) =
        ∏ j ∈ Finset.range n, (3 * (j : ℚ) + 1) :=
      Finset.prod_range_mul_prod_Ico _ hkn
    have hpow : (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ k = (2 : ℚ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hfac : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    linear_combination
      ((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)) *
        ((2 : ℚ) ^ n * (n.factorial : ℚ) * hpr +
          (n.factorial : ℚ) * (∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1)) *
            (∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1)) * hpow +
          (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ k * (∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1)) *
            (∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1)) * hfac)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hzero : ∑ k ∈ Finset.range (n + 1 + 1),
        (-1 : ℚ) ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℚ) = 0 := by
      have h := add_pow (1 : ℚ) (-1 : ℚ) (n + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero n)] at h
      simpa [mul_comm] using h.symm
    rw [hzero, mul_zero]

/-- **Theorem 3c (Favard orthogonality of the continuous dual Hahn polynomials)**: for all
`n, m : ℕ`, `L(P_n P_m) = δ_{n, m} ∏_{r=1}^{2n} c_r`. -/
theorem dualHahnPoly_orthogonality (n m : ℕ) :
    momentFunctional (dualHahnPoly n * dualHahnPoly m) =
      if n = m then ∏ r ∈ Finset.range (2 * n), sFracCoeff (r + 1) else 0 := by
  have hpow_orth : ∀ p k : ℕ, k ≤ p →
      momentFunctional (Polynomial.X ^ k * dualHahnPoly p) =
        if k = p then ∏ r ∈ Finset.range (2 * p), sFracCoeff (r + 1) else 0 := by
    intro p k
    induction k generalizing p with
    | zero =>
      intro _
      rw [pow_zero, one_mul, momentFunctional_dualHahnPoly]
      rcases p with _ | p <;> simp
    | succ k ih =>
      intro hkp
      have hrec := dualHahnPoly_three_term_recurrence p
      have hmul : Polynomial.X ^ (k + 1) * dualHahnPoly p =
          Polynomial.X ^ k * (Polynomial.X * dualHahnPoly p) := by rw [pow_succ]; ring
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [hmul, hrec]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hlin :
          Polynomial.X ^ k *
              (dualHahnPoly (q + 2) +
                Polynomial.C (sFracCoeff (2 * (q + 1)) + sFracCoeff (2 * (q + 1) + 1)) *
                  dualHahnPoly (q + 1) +
                Polynomial.C (sFracCoeff (2 * (q + 1) - 1) * sFracCoeff (2 * (q + 1))) *
                  dualHahnPoly q) =
            Polynomial.X ^ k * dualHahnPoly (q + 2) +
              Polynomial.C (sFracCoeff (2 * (q + 1)) + sFracCoeff (2 * (q + 1) + 1)) *
                (Polynomial.X ^ k * dualHahnPoly (q + 1)) +
              Polynomial.C (sFracCoeff (2 * (q + 1) - 1) * sFracCoeff (2 * (q + 1))) *
                (Polynomial.X ^ k * dualHahnPoly q) := by ring
      rw [hlin, momentFunctional_add, momentFunctional_add, momentFunctional_C_mul,
        momentFunctional_C_mul, ih (q + 2) (by omega), if_neg (by omega),
        ih (q + 1) (by omega), if_neg (by omega), mul_zero, add_zero, zero_add,
        ih q (by omega)]
      rcases eq_or_lt_of_le (show k ≤ q by omega) with rfl | hlt
      · simp only [↓reduceIte, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
          show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega]
        rw [Finset.prod_range_succ, Finset.prod_range_succ]; ring
      · simp [hlt.ne]
  have hpoly_orth : ∀ (Q : Polynomial ℚ) (p : ℕ), Q.natDegree < p →
      momentFunctional (Q * dualHahnPoly p) = 0 := by
    intro Q p hQ
    rw [Polynomial.as_sum_range_C_mul_X_pow Q, Finset.sum_mul, momentFunctional_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkp : k < p := lt_of_lt_of_le (Finset.mem_range.mp hk) hQ
    rw [mul_assoc, momentFunctional_C_mul, hpow_orth p k hkp.le, if_neg hkp.ne, mul_zero]
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · rw [if_neg hlt.ne]
    exact hpoly_orth (dualHahnPoly n) m (by rw [(dualHahnPoly_monic_natDegree n).2]; exact hlt)
  · simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : dualHahnPoly 0 = 1 := by simp [dualHahnPoly, dualHahnBasis]
      rw [h0, one_mul, ← h0, momentFunctional_dualHahnPoly]; simp
    · set R : Polynomial ℚ := dualHahnPoly n - Polynomial.X ^ n
      have hsplit : dualHahnPoly n = Polynomial.X ^ n + R := by simp [R]
      have hR : R * dualHahnPoly n = 0 ∨ R.natDegree < n := by
        by_cases hR0 : R = 0
        · exact Or.inl (by simp [hR0])
        · refine Or.inr ?_
          have hdeg : R.natDegree ≤ n :=
            (Polynomial.natDegree_sub_le _ _).trans
              (max_le (dualHahnPoly_monic_natDegree n).2.le (Polynomial.natDegree_X_pow_le n))
          rcases lt_or_eq_of_le hdeg with h | heq
          · exact h
          · exfalso
            have hlc : R.coeff n ≠ 0 := heq ▸ Polynomial.leadingCoeff_ne_zero.mpr hR0
            apply hlc
            simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte]
            have hm : (dualHahnPoly n).coeff n = 1 := by
              have hlc := (dualHahnPoly_monic_natDegree n).1.leadingCoeff
              rwa [Polynomial.leadingCoeff, (dualHahnPoly_monic_natDegree n).2] at hlc
            rw [hm, sub_self]
      rw [show dualHahnPoly n * dualHahnPoly n =
          Polynomial.X ^ n * dualHahnPoly n + R * dualHahnPoly n by
        conv_lhs => arg 1; rw [hsplit]
        exact add_mul _ _ _,
        momentFunctional_add, hpow_orth n n le_rfl]
      simp only [↓reduceIte]
      rcases hR with h0 | hlt
      · rw [h0]; simp [momentFunctional]
      · rw [hpoly_orth R n hlt, add_zero]
  · rw [if_neg hgt.ne', mul_comm]
    exact hpoly_orth (dualHahnPoly m) n (by rw [(dualHahnPoly_monic_natDegree m).2]; exact hgt)
/-! ### General Stieltjes--Flajolet continuant engine -/

private noncomputable def genConvergent (c : ℕ → ℚ) : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | k + 2 =>
    let p1 := genConvergent c (k + 1)
    let p2 := genConvergent c k
    let t := Polynomial.C (c (k + 1)) * Polynomial.X
    (p1.1 - t * p2.1, p1.2 - t * p2.2)

private lemma genConvergent_sFrac (N : ℕ) : genConvergent sFracCoeff N = sFracConvergent N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N with _ | _ | k
    · rfl
    · rfl
    · simp only [genConvergent, sFracConvergent, ih (k + 1) (by omega), ih k (by omega)]

private lemma genConvergent_recip (N : ℕ) :
    genConvergent reciprocalSFracCoeff N = reciprocalSFracConvergent N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N with _ | _ | k
    · rfl
    · rfl
    · simp only [genConvergent, reciprocalSFracConvergent, ih (k + 1) (by omega), ih k (by omega)]

private lemma genConvergent_const (c : ℕ → ℚ) (N : ℕ) :
    (genConvergent c N).2.coeff 0 = 1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N with _ | _ | k
    · simp [genConvergent]
    · simp [genConvergent]
    · simp [genConvergent, ih (k + 1) (by omega)]

private lemma genConvergent_wallis (c : ℕ → ℚ) (k : ℕ) :
    (genConvergent c (k + 1)).1 * (genConvergent c k).2 -
        (genConvergent c k).1 * (genConvergent c (k + 1)).2 =
      Polynomial.C (∏ r ∈ Finset.range k, c (r + 1)) * Polynomial.X ^ k := by
  induction k with
  | zero => simp [genConvergent]
  | succ k ih =>
    have hstep :
        (genConvergent c (k + 2)).1 * (genConvergent c (k + 1)).2 -
          (genConvergent c (k + 1)).1 * (genConvergent c (k + 2)).2 =
        Polynomial.C (c (k + 1)) * Polynomial.X *
          ((genConvergent c (k + 1)).1 * (genConvergent c k).2 -
            (genConvergent c k).1 * (genConvergent c (k + 1)).2) := by
      simp only [genConvergent]; ring
    rw [hstep, ih, Finset.prod_range_succ, map_mul, pow_succ]; ring

private lemma genConvergent_even_rec (c : ℕ → ℚ) (h0 : c 0 = 0) (n : ℕ) :
    (genConvergent c (2 * (n + 1))).1 =
        (1 - Polynomial.C (c (2 * n) + c (2 * n + 1)) * Polynomial.X) *
          (genConvergent c (2 * n)).1 -
        (if n = 0 then -1
         else Polynomial.C (c (2 * n - 1) * c (2 * n)) * Polynomial.X ^ 2 *
           (genConvergent c (2 * (n - 1))).1) ∧
      (genConvergent c (2 * (n + 1))).2 =
        (1 - Polynomial.C (c (2 * n) + c (2 * n + 1)) * Polynomial.X) *
          (genConvergent c (2 * n)).2 -
        (if n = 0 then 0
         else Polynomial.C (c (2 * n - 1) * c (2 * n)) * Polynomial.X ^ 2 *
           (genConvergent c (2 * (n - 1))).2) := by
  rcases n with _ | m
  · simp [genConvergent, h0]
  · have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h2m3 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    have h2m4 : 2 * (m + 1 + 1) = (2 * m + 2) + 2 := by omega
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub]
    have e1 : genConvergent c (2 * m + 2) =
        ((genConvergent c (2 * m + 1)).1 -
            Polynomial.C (c (2 * m + 1)) * Polynomial.X * (genConvergent c (2 * m)).1,
         (genConvergent c (2 * m + 1)).2 -
            Polynomial.C (c (2 * m + 1)) * Polynomial.X * (genConvergent c (2 * m)).2) := rfl
    have e2 : genConvergent c (2 * m + 3) =
        ((genConvergent c (2 * m + 2)).1 -
            Polynomial.C (c (2 * m + 2)) * Polynomial.X * (genConvergent c (2 * m + 1)).1,
         (genConvergent c (2 * m + 2)).2 -
            Polynomial.C (c (2 * m + 2)) * Polynomial.X * (genConvergent c (2 * m + 1)).2) := rfl
    have e3 : genConvergent c (2 * m + 4) =
        ((genConvergent c (2 * m + 3)).1 -
            Polynomial.C (c (2 * m + 3)) * Polynomial.X * (genConvergent c (2 * m + 2)).1,
         (genConvergent c (2 * m + 3)).2 -
            Polynomial.C (c (2 * m + 3)) * Polynomial.X * (genConvergent c (2 * m + 2)).2) := rfl
    rw [show 2 * (m + 1 + 1) = 2 * m + 4 by omega, h2m2,
      show 2 * m + 2 + 1 = 2 * m + 3 by omega, e3, e2, map_add]
    refine ⟨?_, ?_⟩
    · have h1 : (genConvergent c (2 * m + 1)).1 =
          (genConvergent c (2 * m + 2)).1 +
            Polynomial.C (c (2 * m + 1)) * Polynomial.X * (genConvergent c (2 * m)).1 := by
        rw [e1]; ring
      simp only; rw [h1, map_mul]; ring
    · have h2 : (genConvergent c (2 * m + 1)).2 =
          (genConvergent c (2 * m + 2)).2 +
            Polynomial.C (c (2 * m + 1)) * Polynomial.X * (genConvergent c (2 * m)).2 := by
        rw [e1]; ring
      simp only; rw [h2, map_mul]; ring

private lemma sfrac_from_orthogonal_polys (c : ℕ → ℚ) (h0 : c 0 = 0) (mu : ℕ → ℚ)
    (P : ℕ → Polynomial ℚ)
    (hmon : ∀ n, (P n).Monic ∧ (P n).natDegree = n)
    (hrec : ∀ n, Polynomial.X * P n =
      P (n + 1) + Polynomial.C (c (2 * n) + c (2 * n + 1)) * P n +
        (if n = 0 then 0 else Polynomial.C (c (2 * n - 1) * c (2 * n)) * P (n - 1)))
    (horth : ∀ n k, k < n → (Polynomial.X ^ k * P n).sum (fun i a => a * mu i) = 0)
    (hmu0 : mu 0 = 1) :
    ∀ N : ℕ, 1 ≤ N →
      (genConvergent c N).2.coeff 0 = 1 ∧
        ∀ m : ℕ, m < N →
          PowerSeries.coeff m
            (((genConvergent c N).1 : PowerSeries ℚ) *
              ((genConvergent c N).2 : PowerSeries ℚ)⁻¹) = mu m := by
  -- 1. B_{2n}(X) = reverse_n(P_n)(X), i.e. coeff i B_{2n} = coeff (n - i) P_n for i ≤ n (0 for i
  -- > n)
  have hB_rev : ∀ n i : ℕ,
      (genConvergent c (2 * n)).2.coeff i = if i ≤ n then (P n).coeff (n - i) else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · intro i
        have hP0 : P 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hmon 0).1 (hmon 0).2
        rcases i with _ | i <;> simp [genConvergent, hP0, Polynomial.coeff_one]
      · intro i
        rw [(genConvergent_even_rec c h0 n).2]
        have hrec_coeff := congrArg (fun Q => Q.coeff (n + 1 - i)) (hrec n)
        rcases le_or_gt i (n + 1) with hle | hgt
        · rw [if_pos hle]
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · have h1 : (P (n + 1)).coeff (n + 1) = 1 := by
              have hlc := (hmon (n + 1)).1.leadingCoeff
              rwa [Polynomial.leadingCoeff, (hmon (n + 1)).2] at hlc
            have h0' : (genConvergent c (2 * n)).2.coeff 0 = 1 := genConvergent_const c (2 * n)
            rcases n with _ | m
            · simp [h1, genConvergent_const c 0, sub_mul, one_mul]
            · simp [h1, h0', sub_mul, one_mul]
          · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            have hjn : j ≤ n := by omega
            have hsub : n + 1 - (j + 1) = n - j := by omega
            rw [hsub] at hrec_coeff ⊢
            have hX : (Polynomial.X * P n).coeff (n - j) =
                if j = n then 0 else (P n).coeff (n - (j + 1)) := by
              rcases eq_or_lt_of_le hjn with rfl | hlt
              · simp
              · rw [if_neg hlt.ne, show n - j = (n - (j + 1)) + 1 by omega,
                  Polynomial.coeff_X_mul]
            rcases n with _ | m
            · obtain rfl : j = 0 := by omega
              simp only [Nat.sub_self, ↓reduceIte, sub_zero, Polynomial.coeff_add,
                Polynomial.coeff_C_mul, hX] at hrec_coeff ⊢
              have hP0 : (P 0).coeff 0 = 1 := by
                have hlc := (hmon 0).1.leadingCoeff
                rwa [Polynomial.leadingCoeff, (hmon 0).2] at hlc
              have hmulX : (Polynomial.C (c 0 + c 1) * Polynomial.X *
                  (genConvergent c 0).2).coeff 1 = c 0 + c 1 := by
                rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
                  ih 0 (by omega)]; simp [hP0]
              rw [sub_mul, one_mul, Polynomial.coeff_sub, hmulX, ih 0 (by omega),
                if_neg (by omega)]
              simp only [hP0, mul_one, mul_zero, zero_add, h0,
                Polynomial.coeff_zero] at hrec_coeff ⊢
              linarith
            · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                Polynomial.coeff_add, Polynomial.coeff_C_mul, hX] at hrec_coeff
              simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sub_mul, one_mul,
                Polynomial.coeff_sub, mul_assoc, mul_comm _ Polynomial.X,
                Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
                show Polynomial.C (c (2 * (m + 1) - 1) * c (2 * (m + 1))) *
                    (Polynomial.X ^ 2 * (genConvergent c (2 * m)).2) =
                  Polynomial.X ^ 2 *
                    (Polynomial.C (c (2 * (m + 1) - 1) * c (2 * (m + 1))) *
                      (genConvergent c (2 * m)).2) by ring,
                Polynomial.coeff_X_pow_mul', ih (m + 1) (by omega), hjn, ↓reduceIte]
              rcases j with _ | j
              · have hgt_m : (P m).coeff (m + 1) = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hmon m).2]; omega)
                simp only [Nat.sub_zero, show ¬ (2 : ℕ) ≤ 1 by omega, ↓reduceIte, sub_zero,
                  show (1 : ℕ) ≤ m + 1 by omega, hgt_m, mul_zero, add_zero] at hrec_coeff ⊢
                rcases eq_or_lt_of_le (show 0 ≤ m + 1 by omega) with h0m | h0m
                · omega
                · rw [if_neg (by omega : (0 : ℕ) ≠ m + 1)] at hrec_coeff; linarith
              · simp only [show 2 ≤ j + 1 + 1 by omega, ↓reduceIte,
                  show j + 1 + 1 - 2 = j by omega, ih m (by omega),
                  show j + 1 + 1 ≤ m + 1 ↔ ¬ j + 1 = m + 1 by omega]
                rcases eq_or_lt_of_le hjn with hjm | hlt
                · obtain rfl : j = m := by omega
                  simp only [not_true_eq_false, ↓reduceIte, Nat.sub_self]
                  simp only [le_rfl, ↓reduceIte, Nat.sub_self] at hrec_coeff ⊢
                  linarith
                · have hjm : j ≤ m := by omega
                  have he : m + 1 - (j + 1) = m - j := by omega
                  simp only [hlt.ne, ↓reduceIte, not_false_eq_true, hjm, he] at hrec_coeff ⊢
                  linarith
        · rw [if_neg (not_le.mpr hgt)]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          rcases n with _ | m
          · simp only [↓reduceIte, sub_zero]
            rw [sub_mul, one_mul, Polynomial.coeff_sub, ih 0 (by omega), if_neg (by omega),
              mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih 0 (by omega),
              if_neg (by omega), mul_zero, sub_zero]
          · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sub_mul, one_mul,
              Polynomial.coeff_sub, mul_comm _ Polynomial.X,
              Polynomial.coeff_C_mul,
              show Polynomial.C (c (2 * (m + 1) - 1) * c (2 * (m + 1))) *
                  Polynomial.X ^ 2 * (genConvergent c (2 * m)).2 =
                Polynomial.X ^ 2 *
                  (Polynomial.C (c (2 * (m + 1) - 1) * c (2 * (m + 1))) *
                    (genConvergent c (2 * m)).2) by ring,
              Polynomial.coeff_X_pow_mul', show 2 ≤ j + 2 by omega, Nat.add_sub_cancel,
              ih (m + 1) (by omega), ih m (by omega),
              show ¬ j + 2 ≤ m + 1 by omega, show ¬ j ≤ m by omega, ↓reduceIte, mul_zero,
              sub_zero]
            rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
              ih (m + 1) (by omega), if_neg (by omega), mul_zero, sub_zero]
  -- 2. For all n ≥ 0 and m < 2 * n, coeff m (B_{2n} * F - A_{2n}) = 0!
  let F : PowerSeries ℚ := PowerSeries.mk mu
  have horth_coeff : ∀ n m : ℕ, n ≤ m → m < 2 * n →
      PowerSeries.coeff m (((genConvergent c (2 * n)).2 : PowerSeries ℚ) * F) = 0 := by
    intro n m hnm hm2
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, hB_rev n, F, PowerSeries.coeff_mk]
    have htrunc :
        ∑ i ∈ Finset.range (m + 1),
            (if i ≤ n then (P n).coeff (n - i) else 0) * mu (m - i) =
          ∑ j ∈ Finset.range (n + 1), (P n).coeff j * mu (m - n + j) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ m + 1))]
      · have href := Finset.sum_range_reflect
          (fun i => (if i ≤ n then (P n).coeff (n - i) else 0) * mu (m - i)) (n + 1)
        simp only [Nat.add_sub_cancel] at href
        rw [← href]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
        simp [show n - j ≤ n by omega, Nat.sub_sub_self hjn, show m - (n - j) = m - n + j by omega]
      · intro i _ hni
        have : ¬ i ≤ n := by have := Finset.mem_range.not.mp hni; omega
        simp [this]
    rw [htrunc]
    have h0' := horth n (m - n) (by omega)
    rw [Polynomial.sum_over_range' _ (fun _ => zero_mul _) (m + 1) (by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (hmon n).1.ne_zero,
        Polynomial.natDegree_X_pow, (hmon n).2]; omega)] at h0'
    rw [← h0']
    symm
    refine Finset.sum_bij_ne_zero (fun i _ _ => i - (m - n)) ?_ ?_ ?_ ?_
    · intro i hi hne
      have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
      exact Finset.mem_range.mpr (by omega)
    · intro i1 _ h1 i2 _ h2 heq
      have hge1 : m - n ≤ i1 := by
        by_contra hlt; apply h1
        rw [Polynomial.coeff_X_pow_mul', if_neg hlt, zero_mul]
      have hge2 : m - n ≤ i2 := by
        by_contra hlt; apply h2
        rw [Polynomial.coeff_X_pow_mul', if_neg hlt, zero_mul]
      omega
    · intro j hj hne
      have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
      refine ⟨m - n + j, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      rwa [Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    · intro i _ hne
      have hge : m - n ≤ i := by
        by_contra hlt; apply hne
        rw [Polynomial.coeff_X_pow_mul', if_neg hlt, zero_mul]
      rw [Polynomial.coeff_X_pow_mul', if_pos hge, show m - n + (i - (m - n)) = i by omega]
  have hA_deg : ∀ n i : ℕ, n ≤ i → (genConvergent c (2 * n)).1.coeff i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · intro i _; simp [genConvergent]
      · intro i hi
        rw [(genConvergent_even_rec c h0 n).1]
        rcases n with _ | m
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp [genConvergent, Polynomial.coeff_one]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sub_mul, one_mul,
            Polynomial.coeff_sub, mul_comm _ Polynomial.X,
            Polynomial.coeff_C_mul,
            show Polynomial.C (c (2 * (m + 1) - 1) * c (2 * (m + 1))) *
                Polynomial.X ^ 2 * (genConvergent c (2 * m)).1 =
              Polynomial.X ^ 2 *
                (Polynomial.C (c (2 * (m + 1) - 1) * c (2 * (m + 1))) *
                  (genConvergent c (2 * m)).1) by ring,
            Polynomial.coeff_X_pow_mul', show 2 ≤ j + 2 by omega, Nat.add_sub_cancel,
            ih (m + 1) (by omega) (j + 2) (by omega),
            ih m (by omega) j (by omega), mul_zero, sub_zero]
          rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
            ih (m + 1) (by omega) (j + 1) (by omega), mul_zero, sub_zero]
  have heven_match : ∀ n m : ℕ, m < 2 * n →
      PowerSeries.coeff m
        (((genConvergent c (2 * n)).2 : PowerSeries ℚ) * F -
          ((genConvergent c (2 * n)).1 : PowerSeries ℚ)) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hm
      rcases le_or_gt n m with hnm | hlt
      · rw [map_sub, horth_coeff n m hnm hm, Polynomial.coeff_coe, hA_deg n m hnm, sub_self]
      · -- m < n: follows from 3-term recurrence of A_{2n} and B_{2n}!
        obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
        rcases q with _ | q
        · obtain rfl : m = 0 := by omega
          simp [genConvergent, F, hmu0]
        · obtain ⟨rA, rB⟩ := genConvergent_even_rec c h0 (q + 1)
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at rA rB
          set R : PowerSeries ℚ → PowerSeries ℚ := fun G => G
          let D : ℕ → PowerSeries ℚ := fun s =>
            ((genConvergent c (2 * s)).2 : PowerSeries ℚ) * F -
              ((genConvergent c (2 * s)).1 : PowerSeries ℚ)
          have hDrec : D (q + 2) =
              ((1 - Polynomial.C (c (2 * (q + 1)) + c (2 * (q + 1) + 1)) *
                  Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) * D (q + 1) -
                ((Polynomial.C (c (2 * (q + 1) - 1) * c (2 * (q + 1))) *
                  Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ) * D q := by
            simp only [D, show 2 * (q + 2) = 2 * (q + 1 + 1) by omega, rA, rB,
              Polynomial.coe_sub, Polynomial.coe_mul]
            ring
          change PowerSeries.coeff m (D (q + 2)) = 0
          rw [hDrec, map_sub]
          have h1 : PowerSeries.coeff m
              (((1 - Polynomial.C (c (2 * (q + 1)) + c (2 * (q + 1) + 1)) *
                  Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) * D (q + 1)) = 0 := by
            rw [PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hs := Finset.mem_antidiagonal.mp hp
            rw [ih (q + 1) (by omega) p.2 (by omega), mul_zero]
          have h2 : PowerSeries.coeff m
              (((Polynomial.C (c (2 * (q + 1) - 1) * c (2 * (q + 1))) *
                  Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ) * D q) = 0 := by
            rw [PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hs := Finset.mem_antidiagonal.mp hp
            rcases lt_or_ge p.1 2 with hp1 | hp1
            · rw [Polynomial.coeff_coe, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                if_neg (by omega), mul_zero, zero_mul]
            · rw [ih q (by omega) p.2 (by omega), mul_zero]
          rw [h1, h2, sub_self]
  -- 3. Deduce A_N / B_N ≡ F (mod X^N) for ALL N ≥ 1 (even from heven_match, odd from Wallis)!
  have hB_unit : ∀ k : ℕ, PowerSeries.constantCoeff ((genConvergent c k).2 : PowerSeries ℚ) ≠ 0 :=
    fun k => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, genConvergent_const]
      exact one_ne_zero
  have heven_div : ∀ n m : ℕ, m < 2 * n →
      PowerSeries.coeff m
        (((genConvergent c (2 * n)).1 : PowerSeries ℚ) *
          ((genConvergent c (2 * n)).2 : PowerSeries ℚ)⁻¹) = mu m := by
    intro n m hm
    have hid :
        ((genConvergent c (2 * n)).1 : PowerSeries ℚ) *
            ((genConvergent c (2 * n)).2 : PowerSeries ℚ)⁻¹ - F =
          -((((genConvergent c (2 * n)).2 : PowerSeries ℚ) * F -
              ((genConvergent c (2 * n)).1 : PowerSeries ℚ)) *
            ((genConvergent c (2 * n)).2 : PowerSeries ℚ)⁻¹) := by
      have hmul := PowerSeries.mul_inv_cancel _ (hB_unit (2 * n))
      linear_combination F * hmul
    have hc := congrArg (PowerSeries.coeff m) hid
    rw [map_sub, map_neg, coeff_mul_eq_zero_of_lt (fun j hj => heven_match n j hj) hm,
      neg_zero, PowerSeries.coeff_mk] at hc
    linarith
  intro N hN
  refine ⟨genConvergent_const c N, fun m hm => ?_⟩
  rcases Nat.even_or_odd' N with ⟨n, rfl | rfl⟩
  · exact heven_div n m hm
  · -- Odd N = 2 n + 1: compare with even 2 n + 2 = 2 (n + 1) via Wallis determinant!
    have hev := heven_div (n + 1) m (by omega)
    rw [← hev]
    have hwal := congrArg (fun Q : Polynomial ℚ => (Q : PowerSeries ℚ))
      (genConvergent_wallis c (2 * n + 1))
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X] at hwal
    have hdiff :
        ((genConvergent c (2 * (n + 1))).1 : PowerSeries ℚ) *
            ((genConvergent c (2 * (n + 1))).2 : PowerSeries ℚ)⁻¹ -
          ((genConvergent c (2 * n + 1)).1 : PowerSeries ℚ) *
            ((genConvergent c (2 * n + 1)).2 : PowerSeries ℚ)⁻¹ =
        PowerSeries.X ^ (2 * n + 1) *
          (PowerSeries.C (∏ r ∈ Finset.range (2 * n + 1), c (r + 1)) *
            ((genConvergent c (2 * (n + 1))).2 : PowerSeries ℚ)⁻¹ *
            ((genConvergent c (2 * n + 1)).2 : PowerSeries ℚ)⁻¹) := by
      set A1 : PowerSeries ℚ := ((genConvergent c (2 * n + 1)).1 : PowerSeries ℚ)
      set B1 : PowerSeries ℚ := ((genConvergent c (2 * n + 1)).2 : PowerSeries ℚ)
      set A2 : PowerSeries ℚ := ((genConvergent c (2 * (n + 1))).1 : PowerSeries ℚ)
      set B2 : PowerSeries ℚ := ((genConvergent c (2 * (n + 1))).2 : PowerSeries ℚ)
      have u1 := PowerSeries.mul_inv_cancel B1 (hB_unit (2 * n + 1))
      have u2 := PowerSeries.mul_inv_cancel B2 (hB_unit (2 * (n + 1)))
      change A2 * B1 - A1 * B2 = _ at hwal
      linear_combination B2⁻¹ * B1⁻¹ * hwal + A2 * B2⁻¹ * (-u1) + A1 * B1⁻¹ * u2
    have hc := congrArg (PowerSeries.coeff m) hdiff
    rw [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at hc
    linarith

/-- **Main Theorem (Peter Bala's 2012 OEIS A209832 Stieltjes continued fraction conjecture)**:
for every `N ≥ 1` (even or odd), the `N`-th convergent `(A_N(x), B_N(x))` of the `S`-fraction with
coefficients `c_{2n-1} = 2 n (3 n - 2)`, `c_{2n} = 2 n (3 n - 1)` satisfies `B_N(0) = 1` and
`[x^m] (A_N(x) / B_N(x)) = a(m)` for every `0 ≤ m < N`. -/
theorem bala_s_fraction :
    ∀ N : ℕ, 1 ≤ N →
      Polynomial.coeff (sFracConvergent N).2 0 = 1 ∧
        ∀ m : ℕ, m < N →
          PowerSeries.coeff m
            (((sFracConvergent N).1 : PowerSeries ℚ) *
              ((sFracConvergent N).2 : PowerSeries ℚ)⁻¹) = a209832 m := by
  intro N hN
  rw [← genConvergent_sFrac N]
  refine sfrac_from_orthogonal_polys sFracCoeff rfl a209832 dualHahnPoly
    dualHahnPoly_monic_natDegree dualHahnPoly_three_term_recurrence
    (fun n k hkn => ?_) ?_ N hN
  · change momentFunctional (Polynomial.X ^ k * dualHahnPoly n) = 0
    have hdeg : (Polynomial.X ^ k : Polynomial ℚ).natDegree < n := by
      rw [Polynomial.natDegree_X_pow]; exact hkn
    -- Express X^k in the monic basis dualHahnPoly 0, ..., dualHahnPoly k (all < n)!
    suffices hspan : ∀ (d : ℕ) (Q : Polynomial ℚ), Q.natDegree ≤ d → d < n →
        momentFunctional (Q * dualHahnPoly n) = 0 from
      hspan k (Polynomial.X ^ k) (Polynomial.natDegree_X_pow_le k) hkn
    intro d
    induction d with
    | zero =>
      intro Q hQ hn
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ),
        momentFunctional_C_mul, momentFunctional_dualHahnPoly, if_neg (by omega), mul_zero]
    | succ d ih =>
      intro Q hQ hdn
      set ctop : ℚ := Q.coeff (d + 1)
      set R : Polynomial ℚ := Q - Polynomial.C ctop * dualHahnPoly (d + 1)
      have hsplit : Q = Polynomial.C ctop * dualHahnPoly (d + 1) + R := by simp [R]
      have hRd : R.natDegree ≤ d := by
        by_cases hR0 : R = 0
        · simp [hR0]
        · have hle : R.natDegree ≤ d + 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le hQ
              ((Polynomial.natDegree_C_mul_le _ _).trans
                (dualHahnPoly_monic_natDegree (d + 1)).2.le))
          rcases lt_or_eq_of_le hle with hlt | heq
          · omega
          · exfalso
            apply Polynomial.leadingCoeff_ne_zero.mpr hR0
            rw [Polynomial.leadingCoeff, heq]
            simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have hm : (dualHahnPoly (d + 1)).coeff (d + 1) = 1 := by
              have hlc := (dualHahnPoly_monic_natDegree (d + 1)).1.leadingCoeff
              rwa [Polynomial.leadingCoeff, (dualHahnPoly_monic_natDegree (d + 1)).2] at hlc
            rw [hm, mul_one]; simp [ctop]
      rw [hsplit, add_mul, momentFunctional_add, mul_assoc, momentFunctional_C_mul,
        dualHahnPoly_orthogonality (d + 1) n, if_neg (by omega), mul_zero, zero_add,
        ih R hRd (by omega)]
  · rw [a209832_eq_eulerThird_sum 0]; simp [eulerThirdNumber_recurrence.1]

/-- Exact equality between the literal top-down finite nested `S`-fraction
`1 / (1 - c_1 X / (1 - c_2 X / (1 - ... / (1 - c_{N-1} X))))` and the convergent ratio
`A_N(X) / B_N(X)` in `PowerSeries ℚ` for every `N ≥ 1`. -/
private noncomputable def nestedStep :
    ℕ → ℕ → Polynomial ℚ × Polynomial ℚ → Polynomial ℚ × Polynomial ℚ →
      Polynomial ℚ × Polynomial ℚ
  | _, 0, _, p1 => p1
  | k, r + 1, p0, p1 =>
    let c := Polynomial.C (sFracCoeff k) * Polynomial.X
    nestedStep (k + 1) r p1 (p1.1 - c * p0.1, p1.2 - c * p0.2)

private lemma nestedStep_sFracConvergent (r m : ℕ) :
    nestedStep (m + 1) r (sFracConvergent m) (sFracConvergent (m + 1)) =
      sFracConvergent (m + 1 + r) := by
  induction r generalizing m with
  | zero => simp [nestedStep]
  | succ r ih =>
    simp only [nestedStep]
    have hnext :
        ((sFracConvergent (m + 1)).1 -
            Polynomial.C (sFracCoeff (m + 1)) * Polynomial.X * (sFracConvergent m).1,
          (sFracConvergent (m + 1)).2 -
            Polynomial.C (sFracCoeff (m + 1)) * Polynomial.X * (sFracConvergent m).2) =
        sFracConvergent (m + 2) := rfl
    rw [hnext, ih (m + 1), show m + 1 + 1 + r = m + 1 + (r + 1) by omega]

/-- Exact equality between the literal top-down finite nested `S`-fraction
`1 / (1 - c_1 X / (1 - c_2 X / (1 - ... / (1 - c_{N-1} X))))` and the convergent ratio
`A_N(X) / B_N(X)` in `PowerSeries ℚ` for every `N ≥ 1`. -/
theorem nestedSFrac_eq_convergent (N : ℕ) (hN : 1 ≤ N) :
    nestedSFracTail 1 (N - 1) =
      ((sFracConvergent N).1 : PowerSeries ℚ) * ((sFracConvergent N).2 : PowerSeries ℚ)⁻¹ := by
  have hmob : ∀ (d k : ℕ) (p0 p1 : Polynomial ℚ × Polynomial ℚ),
      p1.2.coeff 0 = 1 →
      ((p1.1 : PowerSeries ℚ) -
          PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.1 : PowerSeries ℚ) *
            nestedSFracTail (k + 1) d) *
        ((p1.2 : PowerSeries ℚ) -
          PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.2 : PowerSeries ℚ) *
            nestedSFracTail (k + 1) d)⁻¹ =
      (((nestedStep k (d + 1) p0 p1).1 : PowerSeries ℚ) *
        ((nestedStep k (d + 1) p0 p1).2 : PowerSeries ℚ)⁻¹) := by
    intro d
    induction d with
    | zero =>
      intro k p0 p1 _
      simp [nestedSFracTail, nestedStep, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X]
    | succ d ih =>
      intro k p0 p1 hp1
      let p2 : Polynomial ℚ × Polynomial ℚ :=
        (p1.1 - Polynomial.C (sFracCoeff k) * Polynomial.X * p0.1,
         p1.2 - Polynomial.C (sFracCoeff k) * Polynomial.X * p0.2)
      have hp2 : p2.2.coeff 0 = 1 := by simp [p2, hp1]
      set tail : PowerSeries ℚ := nestedSFracTail (k + 2) d
      set D : PowerSeries ℚ :=
        1 - PowerSeries.C (sFracCoeff (k + 1)) * PowerSeries.X * tail
      have hD0 : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
      have hinvD : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hD0
      have hnum :
          ((p1.1 : PowerSeries ℚ) -
              PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.1 : PowerSeries ℚ) * D⁻¹) * D =
            (p2.1 : PowerSeries ℚ) -
              PowerSeries.C (sFracCoeff (k + 1)) * PowerSeries.X * (p1.1 : PowerSeries ℚ) *
                tail := by
        have hc : (p2.1 : PowerSeries ℚ) = (p1.1 : PowerSeries ℚ) -
            PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.1 : PowerSeries ℚ) := by
          simp [p2, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
        rw [hc]
        linear_combination
          -(PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.1 : PowerSeries ℚ)) * hinvD
      have hden :
          ((p1.2 : PowerSeries ℚ) -
              PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.2 : PowerSeries ℚ) * D⁻¹) * D =
            (p2.2 : PowerSeries ℚ) -
              PowerSeries.C (sFracCoeff (k + 1)) * PowerSeries.X * (p1.2 : PowerSeries ℚ) *
                tail := by
        have hc : (p2.2 : PowerSeries ℚ) = (p1.2 : PowerSeries ℚ) -
            PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.2 : PowerSeries ℚ) := by
          simp [p2, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
        rw [hc]
        linear_combination
          -(PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.2 : PowerSeries ℚ)) * hinvD
      set U := (p1.2 : PowerSeries ℚ) -
        PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.2 : PowerSeries ℚ) * D⁻¹
      set V := (p1.1 : PowerSeries ℚ) -
        PowerSeries.C (sFracCoeff k) * PowerSeries.X * (p0.1 : PowerSeries ℚ) * D⁻¹
      have hU0 : PowerSeries.constantCoeff U ≠ 0 := by
        simp [U, hp1, PowerSeries.constantCoeff_X]
      have hUD0 : PowerSeries.constantCoeff (U * D) ≠ 0 := by
        rw [map_mul]; exact mul_ne_zero hU0 hD0
      have hcancel : V * U⁻¹ = (V * D) * (U * D)⁻¹ := by
        have u1 := PowerSeries.mul_inv_cancel U hU0
        have u2 := PowerSeries.mul_inv_cancel (U * D) hUD0
        calc V * U⁻¹ = V * U⁻¹ * ((U * D) * (U * D)⁻¹) := by rw [u2, mul_one]
          _ = V * D * (U * D)⁻¹ * (U * U⁻¹) := by ring
          _ = (V * D) * (U * D)⁻¹ := by rw [u1, mul_one]
      change V * U⁻¹ = _
      rw [hcancel, hnum, hden, ih (k + 1) p1 p2 hp2]
      rfl
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases M with _ | d
  · simp [nestedSFracTail, sFracConvergent]
  · have h := hmob d 1 (sFracConvergent 0) (sFracConvergent 1) (by simp [sFracConvergent])
    rw [nestedStep_sFracConvergent (d + 1) 0, show 0 + 1 + (d + 1) = d + 2 by omega] at h
    simpa [nestedSFracTail, sFracConvergent] using h

/-- **Theorem 3d (Reciprocal `S`-fraction for `exp(2 x) F(exp(x))`)**: for every `N ≥ 1`, the
`N`-th convergent of the `S`-fraction with swapped coefficients `d_{2n-1} = 2 n (3 n - 1)`,
`d_{2n} = 2 n (3 n - 2)` (`[4, 2, 20, 16, 48, 42, ...]`) has constant denominator term `1` and
agrees with `∑_{m ≥ 0} a^*(m) x^m` for all `m < N`, where
`a^*(m) = m! [x^m] (exp(2 x) F(exp(x)))` (`1, 4, 24, 304, 8544, 428224, ...`). -/
theorem reciprocal_bala_s_fraction :
    ∀ N : ℕ, 1 ≤ N →
      Polynomial.coeff (reciprocalSFracConvergent N).2 0 = 1 ∧
        ∀ m : ℕ, m < N →
          PowerSeries.coeff m
            (((reciprocalSFracConvergent N).1 : PowerSeries ℚ) *
              ((reciprocalSFracConvergent N).2 : PowerSeries ℚ)⁻¹) = reciprocalA209832 m := by
  have hrec_binom : ∀ m : ℕ,
      reciprocalA209832 m =
        ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℚ) * (2 : ℚ) ^ (m - j) * a209832 j := by
    intro m
    unfold reciprocalA209832
    rw [PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    have href := Finset.sum_range_reflect
      (fun i => (m.factorial : ℚ) *
        (PowerSeries.coeff i (PowerSeries.rescale ((2 : ℕ) : ℚ) (PowerSeries.exp ℚ)) *
          PowerSeries.coeff (m - i) (∑ n ∈ Finset.range (m + 1), balaSummand n))) (m + 1)
    simp only [Nat.add_sub_cancel] at href
    rw [← href]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
    rw [Nat.sub_sub_self hjm, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Nat.cast_ofNat,
      ← a209832_truncation_stable j (by omega : j + 1 ≤ m + 1)]
    have hch : (Nat.choose m j : ℚ) * (j.factorial : ℚ) * ((m - j).factorial : ℚ) =
        (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hfmj : ((m - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    rw [← hch, show (algebraMap ℚ ℚ) = RingHom.id ℚ from rfl, RingHom.id_apply]
    field_simp [hfmj]
  have hfunc_shift : ∀ Q : Polynomial ℚ,
      Q.sum (fun i a => a * reciprocalA209832 i) =
        momentFunctional (Q.comp (Polynomial.X + Polynomial.C 2)) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hsa : (p + q).sum (fun i b => b * reciprocalA209832 i) =
          p.sum (fun i b => b * reciprocalA209832 i) +
            q.sum (fun i b => b * reciprocalA209832 i) :=
        Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ b1 b2 => add_mul b1 b2 _)
      rw [hsa, Polynomial.add_comp, momentFunctional_add, ihp, ihq]
    | monomial m a =>
      have hsm : (Polynomial.monomial m a).sum (fun i b => b * reciprocalA209832 i) =
          a * reciprocalA209832 m := Polynomial.sum_monomial_index a _ (zero_mul _)
      rw [hsm, Polynomial.monomial_comp,
        momentFunctional_C_mul, hrec_binom m,
        Commute.add_pow (Commute.all _ _) m, momentFunctional_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Polynomial.C_pow, ← map_natCast Polynomial.C (Nat.choose m j),
        show Polynomial.X ^ j * Polynomial.C ((2 : ℚ) ^ (m - j)) *
            Polynomial.C (Nat.choose m j : ℚ) =
          Polynomial.C ((Nat.choose m j : ℚ) * (2 : ℚ) ^ (m - j)) * Polynomial.X ^ j by
          rw [map_mul]; ring,
        momentFunctional_C_mul]
      have hXj : momentFunctional (Polynomial.X ^ j) = a209832 j := by
        unfold momentFunctional
        have hs : (Polynomial.monomial j (1 : ℚ)).sum (fun i b => b * a209832 i) =
            1 * a209832 j := Polynomial.sum_monomial_index 1 _ (zero_mul _)
        rw [Polynomial.X_pow_eq_monomial, hs, one_mul]
      rw [hXj]
  let Ps : ℕ → Polynomial ℚ := fun n => (dualHahnPoly n).comp (Polynomial.X - Polynomial.C 2)
  have hd_odd : ∀ m : ℕ,
      reciprocalSFracCoeff (2 * m + 1) = 2 * ((m : ℚ) + 1) * (3 * ((m : ℚ) + 1) - 1) := fun m => by
    unfold reciprocalSFracCoeff
    simp [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  have hd_even : ∀ m : ℕ,
      reciprocalSFracCoeff (2 * (m + 1)) = 2 * ((m : ℚ) + 1) * (3 * ((m : ℚ) + 1) - 2) := fun m =>
        by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    unfold reciprocalSFracCoeff
    have hm : (2 * m + 1) % 2 = 1 := by omega
    have hd : (2 * m + 1) / 2 = m := by omega
    simp [hm, hd]
  have hd_sum : ∀ n : ℕ,
      reciprocalSFracCoeff (2 * n) + reciprocalSFracCoeff (2 * n + 1) =
        sFracCoeff (2 * n) + sFracCoeff (2 * n + 1) + 2 := fun n => by
    rcases n with _ | m
    · simp [reciprocalSFracCoeff, sFracCoeff]; norm_num
    · rw [hd_even m, hd_odd (m + 1), sFracCoeff_even m, sFracCoeff_odd (m + 1)]; push_cast; ring
  have hd_prod : ∀ m : ℕ,
      reciprocalSFracCoeff (2 * (m + 1) - 1) * reciprocalSFracCoeff (2 * (m + 1)) =
        sFracCoeff (2 * (m + 1) - 1) * sFracCoeff (2 * (m + 1)) := fun m => by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hd_odd m, hd_even m,
      sFracCoeff_odd m, sFracCoeff_even m]; ring
  intro N hN
  rw [← genConvergent_recip N]
  refine sfrac_from_orthogonal_polys reciprocalSFracCoeff rfl reciprocalA209832 Ps
    (fun n => ?_) (fun n => ?_) (fun n k hkn => ?_) ?_ N hN
  · obtain ⟨hm, hd⟩ := dualHahnPoly_monic_natDegree n
    refine ⟨hm.comp (Polynomial.monic_X_sub_C 2) (by simp), ?_⟩
    rw [Polynomial.natDegree_comp, hd, Polynomial.natDegree_X_sub_C, mul_one]
  · have h := congrArg (fun Q : Polynomial ℚ => Q.comp (Polynomial.X - Polynomial.C 2))
      (dualHahnPoly_three_term_recurrence n)
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp] at h
    rcases n with _ | m
    · simp only [↓reduceIte, Polynomial.zero_comp, add_zero, Ps, hd_sum 0, map_add] at h ⊢
      linear_combination h
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.mul_comp,
        Polynomial.C_comp, Ps, hd_sum (m + 1), hd_prod m, map_add] at h ⊢
      linear_combination h
  · rw [hfunc_shift, Polynomial.mul_comp, Polynomial.comp_assoc]
    have hid : (Polynomial.X - Polynomial.C 2 : Polynomial ℚ).comp
        (Polynomial.X + Polynomial.C 2) = Polynomial.X := by simp
    simp only [hid, Polynomial.comp_X, Polynomial.pow_comp, Polynomial.X_comp]
    -- deg((X + 2)^k) = k < n, orthogonal to dualHahnPoly n!
    have hdeg : ((Polynomial.X + Polynomial.C (2 : ℚ)) ^ k).natDegree = k := by
      rw [Polynomial.natDegree_pow' (by
        rw [(Polynomial.monic_X_add_C (2 : ℚ)).leadingCoeff, one_pow]; exact one_ne_zero),
        Polynomial.natDegree_X_add_C, mul_one]
    suffices hspan : ∀ (d : ℕ) (Q : Polynomial ℚ), Q.natDegree ≤ d → d < n →
        momentFunctional (Q * dualHahnPoly n) = 0 from
      hspan k _ hdeg.le hkn
    intro d
    induction d with
    | zero =>
      intro Q hQ hn
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ),
        momentFunctional_C_mul, momentFunctional_dualHahnPoly, if_neg (by omega), mul_zero]
    | succ d ih =>
      intro Q hQ hdn
      set ctop : ℚ := Q.coeff (d + 1)
      set R : Polynomial ℚ := Q - Polynomial.C ctop * dualHahnPoly (d + 1)
      have hRd : R.natDegree ≤ d := by
        by_cases hR0 : R = 0
        · simp [hR0]
        · have hle : R.natDegree ≤ d + 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le hQ
              ((Polynomial.natDegree_C_mul_le _ _).trans
                (dualHahnPoly_monic_natDegree (d + 1)).2.le))
          rcases lt_or_eq_of_le hle with hlt | heq
          · omega
          · exfalso; apply Polynomial.leadingCoeff_ne_zero.mpr hR0
            rw [Polynomial.leadingCoeff, heq]
            simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have hm : (dualHahnPoly (d + 1)).coeff (d + 1) = 1 := by
              have hlc := (dualHahnPoly_monic_natDegree (d + 1)).1.leadingCoeff
              rwa [Polynomial.leadingCoeff, (dualHahnPoly_monic_natDegree (d + 1)).2] at hlc
            rw [hm, mul_one]; simp [ctop]
      rw [show Q = Polynomial.C ctop * dualHahnPoly (d + 1) + R by simp [R], add_mul,
        momentFunctional_add, mul_assoc, momentFunctional_C_mul,
        dualHahnPoly_orthogonality (d + 1) n, if_neg (by omega), mul_zero, zero_add,
        ih R hRd (by omega)]
  · rw [hrec_binom 0]; simp [a209832_eq_eulerThird_sum 0, eulerThirdNumber_recurrence.1]
/-! ### Closed-form Hankel determinants `det[a(i + j)]` and `det[a(i + j + 1)]` -/

private lemma hankel_det_of_monic_orth (mu : ℕ → ℚ) (Q : ℕ → Polynomial ℚ) (h : ℕ → ℚ)
    (hmon : ∀ k, (Q k).Monic ∧ (Q k).natDegree = k)
    (horth : ∀ a b, (Q a * Q b).sum (fun m c => c * mu m) = if a = b then h a else 0)
    (n : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n => mu (i.1 + j.1)) =
      ∏ k ∈ Finset.range n, h k := by
  let L : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i k => (Q i.1).coeff k.1
  let H : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => mu (i.1 + j.1)
  have hL_det : L.det = 1 := by
    refine (Matrix.det_of_isLowerTriangular L fun i k hik => ?_).trans ?_
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hmon i.1).2]; exact hik)
    · refine Finset.prod_eq_one fun i _ => ?_
      have hlc := (hmon i.1).1.leadingCoeff
      simpa only [L, Matrix.of_apply, Polynomial.leadingCoeff, (hmon i.1).2] using hlc
  have hprod : L * H * L.transpose = Matrix.diagonal (fun i : Fin n => h i.1) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, L, H,
      Matrix.diagonal_apply, Finset.sum_mul]
    have hbilin :
        ∑ a : Fin n, ∑ b : Fin n, (Q i.1).coeff b.1 * mu (b.1 + a.1) * (Q j.1).coeff a.1 =
          (Q i.1 * Q j.1).sum (fun m c => c * mu m) := by
      have hexp' : ∀ r : Fin n, Q r.1 = ∑ k ∈ Finset.range n,
          Polynomial.C ((Q r.1).coeff k) * Polynomial.X ^ k := fun r => by
        conv_lhs => rw [Polynomial.as_sum_range' (Q r.1) n (by rw [(hmon r.1).2]; exact r.2)]
        exact Finset.sum_congr rfl fun k _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
      conv_rhs => rw [hexp' i, hexp' j, Finset.sum_mul_sum]
      have hsum_lin : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
          (∑ x ∈ s, f x).sum (fun m c => c * mu m) =
            ∑ x ∈ s, (f x).sum (fun m c => c * mu m) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          have hadd := Polynomial.sum_add_index (f x) (∑ y ∈ s, f y)
            (fun i b => b * mu i) (fun _ => zero_mul _) (fun _ b1 b2 => add_mul b1 b2 _)
          rw [Finset.sum_insert hx, hadd, ih, Finset.sum_insert hx]
      have hrhs :
          (∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
              Polynomial.C ((Q i.1).coeff u) * Polynomial.X ^ u *
                (Polynomial.C ((Q j.1).coeff v) * Polynomial.X ^ v)).sum
            (fun m c => c * mu m) =
          ∑ a : Fin n, ∑ b : Fin n,
            (Polynomial.C ((Q i.1).coeff b.1) * Polynomial.X ^ b.1 *
              (Polynomial.C ((Q j.1).coeff a.1) * Polynomial.X ^ a.1)).sum
              (fun m c => c * mu m) := by
        rw [hsum_lin, Finset.sum_congr rfl fun u _ =>
            (hsum_lin _ _).trans (Fin.sum_univ_eq_sum_range _ n).symm,
          ← Fin.sum_univ_eq_sum_range, Finset.sum_comm]
      rw [hrhs]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hterm : Polynomial.C ((Q i.1).coeff b.1) * Polynomial.X ^ b.1 *
          (Polynomial.C ((Q j.1).coeff a.1) * Polynomial.X ^ a.1) =
          Polynomial.monomial (b.1 + a.1) ((Q i.1).coeff b.1 * (Q j.1).coeff a.1) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, pow_add]; ring
      have hsm :
          (Polynomial.monomial (b.1 + a.1) ((Q i.1).coeff b.1 * (Q j.1).coeff a.1)).sum
            (fun m c => c * mu m) =
          ((Q i.1).coeff b.1 * (Q j.1).coeff a.1) * mu (b.1 + a.1) :=
        Polynomial.sum_monomial_index _ _ (zero_mul _)
      rw [hterm, hsm]; ring
    rw [hbilin, horth i.1 j.1]
    simp [Fin.ext_iff]
  have hd := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one,
    Matrix.det_diagonal, Fin.prod_univ_eq_prod_range] at hd
  exact hd

/-- **Theorem 3e (Closed-form primary Hankel determinant of OEIS A209832)**: for every `n : ℕ`,
`det_{0 ≤ i, j < n}[a(i + j)] = ∏_{k=1}^{n-1} (4 k^2 (3 k - 2) (3 k - 1))^{n - k}`. -/
theorem hankel_det_a209832 (n : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n => a209832 (i.1 + j.1)) =
      ∏ k ∈ Finset.range (n - 1),
        (4 * ((k : ℚ) + 1) ^ 2 * (3 * ((k : ℚ) + 1) - 2) *
          (3 * ((k : ℚ) + 1) - 1)) ^ (n - 1 - k) := by
  rw [hankel_det_of_monic_orth a209832 dualHahnPoly
    (fun m => ∏ r ∈ Finset.range (2 * m), sFracCoeff (r + 1))
    dualHahnPoly_monic_natDegree dualHahnPoly_orthogonality]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.add_sub_cancel]
    have hpair : ∀ q : ℕ,
        ∏ r ∈ Finset.range (2 * q), sFracCoeff (r + 1) =
          ∏ k ∈ Finset.range q,
            (4 * ((k : ℚ) + 1) ^ 2 * (3 * ((k : ℚ) + 1) - 2) * (3 * ((k : ℚ) + 1) - 1)) := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.prod_range_succ,
          Finset.prod_range_succ, ihq, Finset.prod_range_succ, sFracCoeff_odd q,
          show 2 * q + 1 + 1 = 2 * (q + 1) by omega, sFracCoeff_even q]
        ring
    rw [hpair m]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      conv_rhs => rw [Finset.prod_range_succ]
      simp only [Nat.add_sub_cancel_left, pow_one]
      have hmerge :
          (∏ k ∈ Finset.range m,
              (4 * ((k : ℚ) + 1) ^ 2 * (3 * ((k : ℚ) + 1) - 2) *
                (3 * ((k : ℚ) + 1) - 1)) ^ (m - k)) *
            (∏ k ∈ Finset.range m,
              (4 * ((k : ℚ) + 1) ^ 2 * (3 * ((k : ℚ) + 1) - 2) *
                (3 * ((k : ℚ) + 1) - 1))) =
          ∏ k ∈ Finset.range m,
            (4 * ((k : ℚ) + 1) ^ 2 * (3 * ((k : ℚ) + 1) - 2) *
              (3 * ((k : ℚ) + 1) - 1)) ^ (m + 1 - k) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [← pow_succ, show m - k + 1 = m + 1 - k by omega]
      conv_lhs => arg 2; rw [Finset.prod_range_succ]
      rw [← mul_assoc, hmerge]

/-- **Theorem 3f (Closed-form shifted Hankel determinant of OEIS A209832)**: for every `n : ℕ`,
`det_{0 ≤ i, j < n}[a(i + j + 1)] = 2^n ∏_{k=1}^{n-1} (4 k (k + 1) (3 k - 1) (3 k + 1))^{n - k}`. -/
theorem shifted_hankel_det_a209832 (n : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n => a209832 (i.1 + j.1 + 1)) =
      (2 : ℚ) ^ n *
        ∏ k ∈ Finset.range (n - 1),
          (4 * ((k : ℚ) + 1) * ((k : ℚ) + 2) * (3 * ((k : ℚ) + 1) - 1) *
            (3 * ((k : ℚ) + 1) + 1)) ^ (n - 1 - k) := by
  -- Constant term P_m(0) = (-1)^m ∏_{k=0}^{m-1} c_{2k+1}, and Christoffel kernel Q_m(X)!
  have hP0 : ∀ m : ℕ,
      (dualHahnPoly m).eval 0 = (-1 : ℚ) ^ m * ∏ k ∈ Finset.range m, sFracCoeff (2 * k + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | m
      · simp [dualHahnPoly, dualHahnBasis]
      · have hrec := congrArg (Polynomial.eval 0) (dualHahnPoly_three_term_recurrence m)
        simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_add,
          Polynomial.eval_C] at hrec
        rcases m with _ | q
        · simp only [↓reduceIte, ih 0 (by omega), pow_zero, Finset.prod_range_zero,
            mul_one, sFracCoeff, zero_add, pow_one, Finset.prod_range_one] at hrec ⊢
          norm_num at hrec ⊢; linarith
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            show 2 * (q + 1) - 1 = 2 * q + 1 by omega,
            ih (q + 1) (by omega)] at hrec
          rw [Finset.prod_range_succ] at hrec
          rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, pow_succ]
          have hpow1 : (-1 : ℚ) ^ (q + 1) = (-1 : ℚ) ^ q * (-1) := pow_succ (-1) q
          rw [hpow1] at hrec
          simp only [Polynomial.eval_mul, Polynomial.eval_C, ih q (by omega),
            show 2 * (q + 1) = 2 * q + 2 by omega] at hrec ⊢
          linear_combination -hrec
  let Q : ℕ → Polynomial ℚ := fun m =>
    (dualHahnPoly (m + 1) + Polynomial.C (sFracCoeff (2 * m + 1)) * dualHahnPoly m) /ₘ
      Polynomial.X
  have hXQ : ∀ m : ℕ,
      Polynomial.X * Q m =
        dualHahnPoly (m + 1) + Polynomial.C (sFracCoeff (2 * m + 1)) * dualHahnPoly m := by
    intro m
    set S := dualHahnPoly (m + 1) + Polynomial.C (sFracCoeff (2 * m + 1)) * dualHahnPoly m
    have hS0 : S.eval 0 = 0 := by
      simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hP0,
        Finset.prod_range_succ, pow_succ]; ring
    have hdvd : Polynomial.X ∣ S :=
      Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
    have hmod : S %ₘ Polynomial.X = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr hdvd
    have hda := Polynomial.modByMonic_add_div S Polynomial.X
    rw [hmod, zero_add] at hda
    exact hda
  have hQ_mon : ∀ m : ℕ, (Q m).Monic ∧ (Q m).natDegree = m := fun m => by
    have hS_mon : (Polynomial.X * Q m).Monic ∧ (Polynomial.X * Q m).natDegree = m + 1 := by
      rw [hXQ m]
      have hlt : (Polynomial.C (sFracCoeff (2 * m + 1)) * dualHahnPoly m).degree <
          (dualHahnPoly (m + 1)).degree := by
        refine lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans
          (add_le_of_nonpos_left Polynomial.degree_C_le)) ?_
        rw [Polynomial.degree_eq_natDegree (dualHahnPoly_monic_natDegree m).1.ne_zero,
          Polynomial.degree_eq_natDegree (dualHahnPoly_monic_natDegree (m + 1)).1.ne_zero,
          (dualHahnPoly_monic_natDegree m).2, (dualHahnPoly_monic_natDegree (m + 1)).2]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
      exact ⟨(dualHahnPoly_monic_natDegree (m + 1)).1.add_of_left hlt,
        (Polynomial.natDegree_add_eq_left_of_degree_lt hlt).trans
          (dualHahnPoly_monic_natDegree (m + 1)).2⟩
    have hQne : Q m ≠ 0 := fun h0 => by simpa [h0] using hS_mon.1.ne_zero
    have hd : (Q m).natDegree = m := by
      have := hS_mon.2
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQne, Polynomial.natDegree_X] at this
      omega
    have hlc : (Q m).leadingCoeff = 1 := by
      have := hS_mon.1.leadingCoeff
      rwa [Polynomial.leadingCoeff_mul, Polynomial.monic_X.leadingCoeff, one_mul] at this
    exact ⟨hlc, hd⟩
  have hL1 : ∀ R : Polynomial ℚ,
      R.sum (fun k c => c * a209832 (k + 1)) = momentFunctional (Polynomial.X * R) := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hsa : (p + q).sum (fun k b => b * a209832 (k + 1)) =
          p.sum (fun k b => b * a209832 (k + 1)) + q.sum (fun k b => b * a209832 (k + 1)) :=
        Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ b1 b2 => add_mul b1 b2 _)
      rw [hsa, mul_add, momentFunctional_add, ihp, ihq]
    | monomial k c =>
      have hs1 : (Polynomial.monomial k c).sum (fun i b => b * a209832 (i + 1)) =
          c * a209832 (k + 1) := Polynomial.sum_monomial_index c _ (zero_mul _)
      have hs2 : momentFunctional (Polynomial.monomial (k + 1) c) = c * a209832 (k + 1) :=
        Polynomial.sum_monomial_index c _ (zero_mul _)
      rw [hs1, ← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ',
        Polynomial.C_mul_X_pow_eq_monomial, hs2]
  have hQ_orth : ∀ a b : ℕ,
      (Q a * Q b).sum (fun k c => c * a209832 (k + 1)) =
        if a = b then ∏ r ∈ Finset.range (2 * a + 1), sFracCoeff (r + 1) else 0 := by
    intro a b
    have hsym : ∀ u v : ℕ, u ≤ v →
        momentFunctional (Polynomial.X * (Q u * Q v)) =
          if u = v then ∏ r ∈ Finset.range (2 * u + 1), sFracCoeff (r + 1) else 0 := by
      intro u v huv
      rw [mul_comm (Q u) (Q v), ← mul_assoc, hXQ v, add_mul, momentFunctional_add,
        mul_assoc, momentFunctional_C_mul]
      -- deg(Q u) = u < v + 1, so L(P_{v+1} * Q u) = 0; and L(P_v * Q u) = δ_{u,v} ∏_{r<2u} c_{r+1}!
      have horth_lt : ∀ (R : Polynomial ℚ) (p : ℕ), R.natDegree < p →
          momentFunctional (dualHahnPoly p * R) = 0 := by
        intro R p hRp
        suffices hsp : ∀ (d : ℕ) (S : Polynomial ℚ), S.natDegree ≤ d → d < p →
            momentFunctional (dualHahnPoly p * S) = 0 from hsp R.natDegree R le_rfl hRp
        intro d
        induction d with
        | zero =>
          intro S hS hp
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hS), mul_comm,
            momentFunctional_C_mul, momentFunctional_dualHahnPoly, if_neg (by omega), mul_zero]
        | succ d ih =>
          intro S hS hdp
          set ct := S.coeff (d + 1)
          set T := S - Polynomial.C ct * dualHahnPoly (d + 1)
          have hTd : T.natDegree ≤ d := by
            by_cases hT0 : T = 0
            · simp [hT0]
            · have hle : T.natDegree ≤ d + 1 :=
                (Polynomial.natDegree_sub_le _ _).trans (max_le hS
                  ((Polynomial.natDegree_C_mul_le _ _).trans
                    (dualHahnPoly_monic_natDegree (d + 1)).2.le))
              rcases lt_or_eq_of_le hle with hlt | heq
              · omega
              · exfalso; apply Polynomial.leadingCoeff_ne_zero.mpr hT0
                rw [Polynomial.leadingCoeff, heq]
                simp only [T, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
                have hm : (dualHahnPoly (d + 1)).coeff (d + 1) = 1 := by
                  have hlc := (dualHahnPoly_monic_natDegree (d + 1)).1.leadingCoeff
                  rwa [Polynomial.leadingCoeff, (dualHahnPoly_monic_natDegree (d + 1)).2] at hlc
                rw [hm, mul_one]; simp [ct]
          rw [show S = Polynomial.C ct * dualHahnPoly (d + 1) + T by simp [T], mul_add,
            momentFunctional_add, mul_left_comm, momentFunctional_C_mul,
            dualHahnPoly_orthogonality p (d + 1), if_neg (by omega), mul_zero, zero_add,
            ih T hTd (by omega)]
      rw [horth_lt (Q u) (v + 1) (by rw [(hQ_mon u).2]; omega), zero_add]
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp only [↓reduceIte]
        set T := Q u - dualHahnPoly u
        have hT : T = 0 ∨ T.natDegree < u := by
          by_cases hT0 : T = 0
          · exact Or.inl hT0
          · refine Or.inr ?_
            have hle : T.natDegree ≤ u :=
              (Polynomial.natDegree_sub_le _ _).trans
                (max_le (hQ_mon u).2.le (dualHahnPoly_monic_natDegree u).2.le)
            rcases lt_or_eq_of_le hle with h | heq
            · exact h
            · exfalso; apply Polynomial.leadingCoeff_ne_zero.mpr hT0
              rw [Polynomial.leadingCoeff, heq]
              simp only [T, Polynomial.coeff_sub]
              have h1 : (Q u).coeff u = 1 := by
                have hlc := (hQ_mon u).1.leadingCoeff
                rwa [Polynomial.leadingCoeff, (hQ_mon u).2] at hlc
              have h2 : (dualHahnPoly u).coeff u = 1 := by
                have hlc := (dualHahnPoly_monic_natDegree u).1.leadingCoeff
                rwa [Polynomial.leadingCoeff, (dualHahnPoly_monic_natDegree u).2] at hlc
              rw [h1, h2, sub_self]
        rw [show Q u = dualHahnPoly u + T by simp [T], mul_add, momentFunctional_add,
          dualHahnPoly_orthogonality u u, if_pos rfl]
        have hT0 : momentFunctional (dualHahnPoly u * T) = 0 := by
          rcases hT with h0 | hlt
          · simp [h0, momentFunctional]
          · exact horth_lt T u hlt
        rw [hT0, add_zero, Finset.prod_range_succ, mul_comm]
      · rw [if_neg hlt.ne, horth_lt (Q u) v (by rw [(hQ_mon u).2]; exact hlt), mul_zero]
    rw [hL1]
    rcases le_total a b with hab | hba
    · exact hsym a b hab
    · rw [mul_comm (Q a) (Q b), hsym b a hba]
      by_cases h : a = b
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
  rw [hankel_det_of_monic_orth (fun k => a209832 (k + 1)) Q
    (fun m => ∏ r ∈ Finset.range (2 * m + 1), sFracCoeff (r + 1)) hQ_mon hQ_orth]
  have hodd_prod : ∀ q : ℕ,
      ∏ r ∈ Finset.range (2 * q + 1), sFracCoeff (r + 1) =
        2 * ∏ k ∈ Finset.range q,
          (4 * ((k : ℚ) + 1) * ((k : ℚ) + 2) * (3 * ((k : ℚ) + 1) - 1) *
            (3 * ((k : ℚ) + 1) + 1)) := by
    intro q
    induction q with
    | zero => simp [sFracCoeff_odd 0]; norm_num
    | succ q ihq =>
      rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, ihq, Finset.prod_range_succ,
        show 2 * q + 1 + 1 = 2 * (q + 1) by omega, sFracCoeff_even q, sFracCoeff_odd (q + 1)]
      push_cast; ring
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, hodd_prod m, Nat.add_sub_cancel, pow_succ]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      set g : ℕ → ℚ := fun k =>
        4 * ((k : ℚ) + 1) * ((k : ℚ) + 2) * (3 * ((k : ℚ) + 1) - 1) * (3 * ((k : ℚ) + 1) + 1)
      rw [Finset.prod_range_succ g m,
        Finset.prod_range_succ (fun k => g k ^ (m + 1 - k)) m,
        show m + 1 - m = 1 by omega, pow_one]
      have hmerge :
          (∏ k ∈ Finset.range m, g k ^ (m - k)) * (∏ k ∈ Finset.range m, g k) =
            ∏ k ∈ Finset.range m, g k ^ (m + 1 - k) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => by
          have := Finset.mem_range.mp hk
          rw [← pow_succ, show m - k + 1 = m + 1 - k by omega]
      rw [← hmerge]; ring
/-! ## Section 4: Positive Stieltjes measure, Kotesovec asymptotic, all-prime congruences -/

private lemma dirichletL_chi6_odd (j : ℕ) :
    HasSum
      (fun k : ℕ =>
        1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
          1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1))
      (Real.pi ^ (2 * j + 1) /
          (2 * Real.sqrt 3 * (9 : ℝ) ^ j * ((2 * j).factorial : ℝ)) *
        (eulerThirdNumber j : ℝ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- j = 0: ∑_{k ≥ 0} (1/(6k+1) - 1/(6k+5)) = ∫_0^1 (1 - x^4)/(1 - x^6) dx = π / (2 √3)!
    simp only [pow_zero, mul_one,
      eulerThirdNumber_recurrence.1, Rat.cast_one]
    have hpair_nn : ∀ k : ℕ, 0 ≤ 1 / ((6 * k + 1 : ℕ) : ℝ) - 1 / ((6 * k + 5 : ℕ) : ℝ) :=
      fun k => sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    have hint_total : (∫ x in (0 : ℝ)..1, (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4)) =
        Real.pi / (2 * Real.sqrt 3) := by
      let F : ℝ → ℝ := fun x =>
        (1 / Real.sqrt 3) *
          (Real.arctan ((2 * x + 1) / Real.sqrt 3) + Real.arctan ((2 * x - 1) / Real.sqrt 3))
      have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hs3_ne : Real.sqrt 3 ≠ 0 := hs3.ne'
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hdF : ∀ x : ℝ, HasDerivAt F ((1 + x ^ 2) / (1 + x ^ 2 + x ^ 4)) x := fun x => by
        have d1 : HasDerivAt (fun y : ℝ => Real.arctan ((2 * y + 1) / Real.sqrt 3))
            ((1 + ((2 * x + 1) / Real.sqrt 3) ^ 2)⁻¹ * (2 / Real.sqrt 3)) x := by
          have hlin : HasDerivAt (fun y : ℝ => (2 * y + 1) / Real.sqrt 3) (2 / Real.sqrt 3) x := by
            simpa using (((hasDerivAt_id x).const_mul 2).add_const 1).div_const (Real.sqrt 3)
          simpa only [div_eq_mul_inv, one_mul, mul_comm] using hlin.arctan
        have d2 : HasDerivAt (fun y : ℝ => Real.arctan ((2 * y - 1) / Real.sqrt 3))
            ((1 + ((2 * x - 1) / Real.sqrt 3) ^ 2)⁻¹ * (2 / Real.sqrt 3)) x := by
          have hlin : HasDerivAt (fun y : ℝ => (2 * y - 1) / Real.sqrt 3) (2 / Real.sqrt 3) x := by
            simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).div_const (Real.sqrt 3)
          simpa only [div_eq_mul_inv, one_mul, mul_comm] using hlin.arctan
        have hpos1 : 0 < x ^ 2 + x + 1 := by linarith [sq_nonneg (x + 1 / 2)]
        have hpos2 : 0 < x ^ 2 - x + 1 := by linarith [sq_nonneg (x - 1 / 2)]
        have hpos4 : 0 < 1 + x ^ 2 + x ^ 4 := by
          have : 1 + x ^ 2 + x ^ 4 = (x ^ 2 + x + 1) * (x ^ 2 - x + 1) := by ring
          rw [this]; exact mul_pos hpos1 hpos2
        have hsimp :
            (1 / Real.sqrt 3) *
                ((1 + ((2 * x + 1) / Real.sqrt 3) ^ 2)⁻¹ * (2 / Real.sqrt 3) +
                  (1 + ((2 * x - 1) / Real.sqrt 3) ^ 2)⁻¹ * (2 / Real.sqrt 3)) =
              (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4) := by
          have e1 : 1 + ((2 * x + 1) / Real.sqrt 3) ^ 2 = 4 * (x ^ 2 + x + 1) / 3 := by
            rw [div_pow, hsq3]; ring
          have e2 : 1 + ((2 * x - 1) / Real.sqrt 3) ^ 2 = 4 * (x ^ 2 - x + 1) / 3 := by
            rw [div_pow, hsq3]; ring
          have hp1 : x ^ 2 + x + 1 ≠ 0 := hpos1.ne'
          have hp2 : x ^ 2 - x + 1 ≠ 0 := hpos2.ne'
          have hcomb : (1 / Real.sqrt 3) *
              (3 / (4 * (x ^ 2 + x + 1)) * (2 / Real.sqrt 3) +
                3 / (4 * (x ^ 2 - x + 1)) * (2 / Real.sqrt 3)) =
              (3 / (2 * Real.sqrt 3 ^ 2)) *
                (1 / (x ^ 2 + x + 1) + 1 / (x ^ 2 - x + 1)) := by
            field_simp [hs3_ne, hp1, hp2]; ring
          have hfac4 : 1 + x ^ 2 + x ^ 4 = (x ^ 2 + x + 1) * (x ^ 2 - x + 1) := by ring
          have hne4 : (x ^ 2 + x + 1) * (x ^ 2 - x + 1) ≠ 0 := mul_ne_zero hp1 hp2
          rw [e1, e2, inv_div, inv_div, hcomb, hsq3, hfac4]
          have hsum12 : 1 / (x ^ 2 + x + 1) + 1 / (x ^ 2 - x + 1) =
              (2 * (1 + x ^ 2)) / ((x ^ 2 + x + 1) * (x ^ 2 - x + 1)) := by
            rw [div_add_div _ _ hp1 hp2]; congr 1; ring
          rw [hsum12, div_mul_div_comm,
            div_eq_div_iff (mul_ne_zero (by norm_num : (2 * 3 : ℝ) ≠ 0) hne4) hne4]
          ring
        have hd3 := (d1.add d2).const_mul (1 / Real.sqrt 3)
        rwa [hsimp] at hd3
      have hcont : Continuous fun x : ℝ => (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4) :=
        (continuous_const.add (continuous_pow 2)).div
          ((continuous_const.add (continuous_pow 2)).add (continuous_pow 4))
          fun x => (by linarith [sq_nonneg x, sq_nonneg (x ^ 2)] : (0 : ℝ) < 1 + x ^ 2 + x ^ 4).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdF x)
        (hcont.intervalIntegrable 0 1)]
      have hF0 : F 0 = 0 := by
        simp only [F, mul_zero, zero_add, zero_sub, neg_div, Real.arctan_neg, add_neg_cancel,
          mul_zero]
      have hF1 : F 1 = Real.pi / (2 * Real.sqrt 3) := by
        have ha1 : (2 * (1 : ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 := by
          field_simp [hs3_ne]; linarith [hsq3]
        have ha2 : (2 * (1 : ℝ) - 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ := by
          rw [inv_eq_one_div]; ring
        have hat1 : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
          rw [← Real.tan_pi_div_three]
          exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        have hat2 : Real.arctan (Real.sqrt 3)⁻¹ = Real.pi / 6 := by
          rw [Real.arctan_inv_of_pos hs3, hat1]; ring
        simp only [F, ha1, ha2, hat1, hat2]; ring
      rw [hF1, hF0, sub_zero]
    have hpartial : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 / ((6 * k + 1 : ℕ) : ℝ) - 1 / ((6 * k + 5 : ℕ) : ℝ)) =
          (∫ x in (0 : ℝ)..1, (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4)) -
            (∫ x in (0 : ℝ)..1, x ^ (6 * N) * (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4)) := by
      intro N
      have hpow_int : ∀ m : ℕ, (∫ x in (0 : ℝ)..1, x ^ m) = 1 / ((m + 1 : ℕ) : ℝ) := fun m => by
        rw [integral_pow]; simp
      have halg : ∀ x : ℝ,
          (∑ k ∈ Finset.range N, (x ^ (6 * k) - x ^ (6 * k + 4))) =
            (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4) -
              x ^ (6 * N) * (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4) := fun x => by
        have hd : 0 < 1 + x ^ 2 + x ^ 4 := by linarith [sq_nonneg x, sq_nonneg (x ^ 2)]
        have hgeom : (∑ k ∈ Finset.range N, (x ^ 6) ^ k) * (1 - x ^ 6) = 1 - (x ^ 6) ^ N := by
          induction N with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
        have hsum : ∑ k ∈ Finset.range N, (x ^ (6 * k) - x ^ (6 * k + 4)) =
            (1 - x ^ 4) * ∑ k ∈ Finset.range N, (x ^ 6) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
            rw [← pow_mul, pow_add]; ring
        have hfac : (1 - x ^ 4) * (1 + x ^ 2 + x ^ 4) = (1 + x ^ 2) * (1 - x ^ 6) := by ring
        rw [hsum, pow_mul x 6 N]
        field_simp [hd.ne']
        linear_combination (∑ k ∈ Finset.range N, (x ^ 6) ^ k) * hfac + (1 + x ^ 2) * hgeom
      have hden_ne : ∀ x : ℝ, 1 + x ^ 2 + x ^ 4 ≠ 0 := fun x =>
        (by linarith [sq_nonneg x, sq_nonneg (x ^ 2)] : (0 : ℝ) < _).ne'
      have hint_lhs :
          (∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range N, (x ^ (6 * k) - x ^ (6 * k + 4))) =
            ∑ k ∈ Finset.range N,
              (1 / ((6 * k + 1 : ℕ) : ℝ) - 1 / ((6 * k + 5 : ℕ) : ℝ)) := by
        have hsi := intervalIntegral.integral_finsetSum (a := (0 : ℝ)) (b := 1)
          (μ := MeasureTheory.volume) (s := Finset.range N)
          (f := fun k (x : ℝ) => x ^ (6 * k) - x ^ (6 * k + 4)) fun k _ =>
            ((continuous_pow (6 * k)).sub (continuous_pow (6 * k + 4))).intervalIntegrable 0 1
        exact hsi.trans (Finset.sum_congr rfl fun k _ => by
          rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
            ((continuous_pow _).intervalIntegrable 0 1), hpow_int (6 * k), hpow_int (6 * k + 4)])
      have hi1 : IntervalIntegrable (fun x : ℝ => (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4))
          MeasureTheory.volume 0 1 :=
        ((continuous_const.add (continuous_pow 2)).div
          ((continuous_const.add (continuous_pow 2)).add (continuous_pow 4))
            hden_ne).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun x : ℝ => x ^ (6 * N) * (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4))
          MeasureTheory.volume 0 1 :=
        (((continuous_pow (6 * N)).mul (continuous_const.add (continuous_pow 2))).div
          ((continuous_const.add (continuous_pow 2)).add (continuous_pow 4))
            hden_ne).intervalIntegrable 0 1
      rw [← hint_lhs, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun x _ => halg x
    have hrem_zero : Filter.Tendsto
        (fun N : ℕ => ∫ x in (0 : ℝ)..1, x ^ (6 * N) * (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero
        (fun N => intervalIntegral.integral_nonneg zero_le_one fun x hx =>
          div_nonneg (mul_nonneg (pow_nonneg hx.1 _) (by positivity)) (by positivity))
        (fun N => ?_)
        (show Filter.Tendsto (fun N : ℕ => 2 / ((6 * N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) from by
          have h1 : Filter.Tendsto (fun N : ℕ => ((6 * N + 1 : ℕ) : ℝ))
              Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.comp
              (Filter.tendsto_atTop_mono (fun N : ℕ => by dsimp; omega) Filter.tendsto_id)
          simpa using tendsto_const_nhds.div_atTop h1)
      have hden_ne : ∀ x : ℝ, 1 + x ^ 2 + x ^ 4 ≠ 0 := fun x =>
        (by linarith [sq_nonneg x, sq_nonneg (x ^ 2)] : (0 : ℝ) < _).ne'
      calc
        (∫ x in (0 : ℝ)..1, x ^ (6 * N) * (1 + x ^ 2) / (1 + x ^ 2 + x ^ 4))
          ≤ ∫ x in (0 : ℝ)..1, 2 * x ^ (6 * N) :=
            intervalIntegral.integral_mono_on zero_le_one
              ((((continuous_pow (6 * N)).mul (continuous_const.add (continuous_pow 2))).div
                ((continuous_const.add (continuous_pow 2)).add (continuous_pow 4))
                hden_ne).intervalIntegrable _ _)
              ((continuous_const.mul (continuous_pow (6 * N))).intervalIntegrable _ _)
              fun x hx => by
                have h1 : 1 + x ^ 2 ≤ 2 * (1 + x ^ 2 + x ^ 4) := by
                  linarith [sq_nonneg x, sq_nonneg (x ^ 2)]
                rw [div_le_iff₀ (by positivity)]
                calc x ^ (6 * N) * (1 + x ^ 2)
                    ≤ x ^ (6 * N) * (2 * (1 + x ^ 2 + x ^ 4)) :=
                      mul_le_mul_of_nonneg_left h1 (pow_nonneg hx.1 _)
                  _ = 2 * x ^ (6 * N) * (1 + x ^ 2 + x ^ 4) := by ring
        _ = 2 / ((6 * N + 1 : ℕ) : ℝ) := by
            rw [intervalIntegral.integral_const_mul, integral_pow]; simp; ring
    simp only [mul_zero, zero_add, pow_one]
    refine (hasSum_iff_tendsto_nat_of_nonneg hpair_nn _).mpr ?_
    simp_rw [hpartial, hint_total]
    simpa using tendsto_const_nhds.sub hrem_zero
  · -- j ≥ 1: direct from hasSum_one_div_nat_pow_mul_sin at x = 1/6 and x = 1/3!
    have hbern := eulerThirdNumber_eq_bernoulli j
    have hsin1 := hasSum_one_div_nat_pow_mul_sin (k := j) hj.ne'
      (x := (1 / 6 : ℝ)) ⟨by norm_num, by norm_num⟩
    have hsin2 := hasSum_one_div_nat_pow_mul_sin (k := j) hj.ne'
      (x := (1 / 3 : ℝ)) ⟨by norm_num, by norm_num⟩
    have hsum := hsin1.add hsin2
    have hchi : ∀ n : ℕ,
        1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 6)) +
          1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 3)) =
        Real.sqrt 3 *
          (if n % 6 = 1 then 1 / (n : ℝ) ^ (2 * j + 1)
           else if n % 6 = 5 then -(1 / (n : ℝ) ^ (2 * j + 1)) else 0) := by
      intro n
      have hq : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
      have ha1 : 2 * Real.pi * (n : ℝ) * (1 / 6) =
          ((n % 6 : ℕ) : ℝ) * (Real.pi / 3) + ((n / 6 : ℕ) : ℝ) * (2 * Real.pi) := by
        (conv_lhs => rw [hq]); push_cast; ring
      have ha2 : 2 * Real.pi * (n : ℝ) * (1 / 3) =
          ((n % 6 : ℕ) : ℝ) * (2 * Real.pi / 3) + ((2 * (n / 6) : ℕ) : ℝ) * (2 * Real.pi) := by
        (conv_lhs => rw [hq]); push_cast; ring
      rw [ha1, ha2, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      have hcases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
        omega
      rcases hcases with h | h | h | h | h | h
      · simp [h]
      · simp only [h, Nat.cast_one, one_mul, ↓reduceIte]
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]; ring
      · simp only [h, Nat.cast_ofNat, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ 5 by omega,
          ↓reduceIte]
        rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
          show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
          Real.sin_pi_sub, Real.sin_add_pi, Real.sin_pi_div_three]; ring
      · simp only [h, Nat.cast_ofNat, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 5 by omega,
          ↓reduceIte, mul_zero, show 3 * (Real.pi / 3) = Real.pi by ring,
          show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring, Real.sin_pi, Real.sin_two_pi]; ring
      · simp only [h, Nat.cast_ofNat, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 5 by omega,
          ↓reduceIte, mul_zero, show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
          show 4 * (2 * Real.pi / 3) = (Real.pi - Real.pi / 3) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_sub, Real.sin_pi_div_three]; ring
      · simp only [h, Nat.cast_ofNat, show (5 : ℕ) ≠ 1 by omega, ↓reduceIte,
          show 5 * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
          show 5 * (2 * Real.pi / 3) = (Real.pi / 3 + Real.pi) + 2 * Real.pi by ring,
          Real.sin_two_pi_sub, Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]; ring
    have hblock : ∀ N : ℕ,
        ∑ n ∈ Finset.range (6 * N),
          (1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 6)) +
            1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 3))) =
        Real.sqrt 3 * ∑ k ∈ Finset.range N,
          (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
            1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 6 * (N + 1) = 6 * N + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        iterate 6 rw [Finset.sum_range_succ]
        rw [ih, Finset.sum_range_succ]
        simp only [hchi, Nat.mul_mod_right,
          show (6 * N + 1) % 6 = 1 by omega, show (6 * N + 2) % 6 = 2 by omega,
          show (6 * N + 3) % 6 = 3 by omega, show (6 * N + 4) % 6 = 4 by omega,
          show (6 * N + 5) % 6 = 5 by omega, ↓reduceIte]
        norm_num; ring
    have hpair_nn : ∀ k : ℕ,
        0 ≤ 1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
          1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1) := fun k =>
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _))
    have hmono6 : Filter.Tendsto (fun N : ℕ => 6 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun N : ℕ => (by omega : N ≤ 6 * N)) Filter.tendsto_id
    have ht1 := (hsum.tendsto_sum_nat.comp hmono6).const_mul (Real.sqrt 3)⁻¹
    dsimp only [Function.comp_def] at ht1
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp_rw [hblock, inv_mul_cancel_left₀ hs3] at ht1
    refine (hasSum_iff_tendsto_nat_of_nonneg hpair_nn _).mpr ?_
    convert ht1 using 2
    have hbr : (-1 : ℝ) ^ j * (eulerThirdNumber j : ℝ) =
        -2 * (6 : ℝ) ^ (2 * j) / (2 * (j : ℝ) + 1) *
          (bpolyReal (2 * j + 1) (1 / 6) + bpolyReal (2 * j + 1) (1 / 3)) := by
      have hq := congrArg (fun z : ℚ => (z : ℝ)) hbern
      have hc : ∀ q : ℚ, bpolyReal (2 * j + 1) (q : ℝ) =
          (((Polynomial.bernoulli (2 * j + 1)).eval q : ℚ) : ℝ) := fun q => by
        rw [bpolyReal, Polynomial.eval_map]
        exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) _
      rw [show (1 / 6 : ℝ) = ((1 / 6 : ℚ) : ℝ) by norm_num,
        show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num, hc, hc]
      push_cast at hq; linarith
    have h6 : (6 : ℝ) ^ (2 * j) ≠ 0 := by positivity
    have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have hf2j : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h9 : (9 : ℝ) ^ j ≠ 0 := by positivity
    have hbs : ((Polynomial.bernoulli (2 * j + 1)).map (algebraMap ℚ ℝ)).eval (1 / 6) +
        ((Polynomial.bernoulli (2 * j + 1)).map (algebraMap ℚ ℝ)).eval (1 / 3) =
        -((2 * (j : ℝ) + 1) / (2 * (6 : ℝ) ^ (2 * j))) *
          ((-1 : ℝ) ^ j * (eulerThirdNumber j : ℝ)) := by
      unfold bpolyReal at hbr; field_simp [h6, h2j1] at hbr ⊢; linarith
    have hsum_val :
        (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 / ((2 * j + 1).factorial : ℝ) *
            ((Polynomial.bernoulli (2 * j + 1)).map (algebraMap ℚ ℝ)).eval (1 / 6) +
          (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 / ((2 * j + 1).factorial : ℝ) *
            ((Polynomial.bernoulli (2 * j + 1)).map (algebraMap ℚ ℝ)).eval (1 / 3) =
        (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 / ((2 * j + 1).factorial : ℝ) *
          (((Polynomial.bernoulli (2 * j + 1)).map (algebraMap ℚ ℝ)).eval (1 / 6) +
            ((Polynomial.bernoulli (2 * j + 1)).map (algebraMap ℚ ℝ)).eval (1 / 3)) := by ring
    have hjj : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j = -1 := by
      rw [pow_succ, mul_comm ((-1 : ℝ) ^ j) (-1), mul_assoc, ← mul_pow,
        show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, mul_one]
    have hfac : ((2 * j + 1).factorial : ℝ) = (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h269 : (2 : ℝ) ^ (2 * j + 1) = 2 * (2 : ℝ) ^ (2 * j) ∧
        (6 : ℝ) ^ (2 * j) = (2 : ℝ) ^ (2 * j) * (9 : ℝ) ^ j := by
      refine ⟨by rw [pow_succ]; ring, ?_⟩
      rw [show (9 : ℝ) ^ j = (3 : ℝ) ^ (2 * j) by rw [pow_mul]; norm_num, ← mul_pow]; norm_num
    have h2p : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
    rw [hsum_val, hbs, hfac, mul_pow 2 Real.pi, h269.1, h269.2]
    field_simp [hs3, h2p, h9, h2j1, hf2j]
    rw [mul_assoc _ ((-1 : ℝ) ^ (j + 1)), hjj]; ring

private lemma gamma_laplace_integral (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-a * y)) = (n.factorial : ℝ) / a ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (f := fun y : ℝ => -(Real.exp (-a * y) / a))
      (f' := fun y : ℝ => Real.exp (-a * y))
      (fun y _ => by
        have hd := ((((hasDerivAt_id y).const_mul (-a)).exp).div_const a).neg
        exact hd.congr_deriv (by simp only [id_eq]; field_simp [ha.ne']))
      (exp_neg_integrableOn_Ioi 0 ha)
      (by
        have ht : Filter.Tendsto (fun y : ℝ => Real.exp (-(a * y))) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp
            (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop ha))
        simpa only [neg_mul, zero_div, neg_zero] using (ht.div_const a).neg)
    simpa only [mul_zero, Real.exp_zero, zero_sub, neg_neg, zero_add, pow_one] using hftc
  | succ n ih =>
    -- Integration by parts on (0, ∞): d/dy (-y^{n+1} exp(-a y) / a) = y^{n+1} exp(-a y) - (n+1)/a
    -- y^n exp(-a y)
    let F : ℝ → ℝ := fun y => -(y ^ (n + 1) * Real.exp (-a * y)) / a
    have hdF : ∀ y : ℝ,
        HasDerivAt F (y ^ (n + 1) * Real.exp (-a * y) -
          (((n + 1 : ℕ) : ℝ) / a) * (y ^ n * Real.exp (-a * y))) y := fun y => by
      have d1 : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
        simpa using hasDerivAt_pow (n + 1) y
      have d2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (Real.exp (-a * y) * (-a)) y := by
        simpa using ((hasDerivAt_id y).const_mul (-a)).exp
      have d3 := ((d1.mul d2).neg).div_const a
      refine d3.congr_deriv ?_
      field_simp [ha.ne']; push_cast; ring
    have hF_top : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun y : ℝ => y ^ (n + 1) * Real.exp (-a * y))
          Filter.atTop (nhds 0) := by
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)
        have hcomp := (h1.comp (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)).const_mul
          (a ^ (n + 1))⁻¹
        simpa [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (n + 1) ha.ne'), neg_mul]
          using hcomp
      simpa [F] using h0.neg.div_const a
    have hint_pow : ∀ m : ℕ,
        MeasureTheory.IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-a * y)) (Set.Ioi 0) := by
      intro m
      set C : ℝ := (m.factorial : ℝ) / (a / 2) ^ m
      have hdom : MeasureTheory.IntegrableOn
          (fun y : ℝ => C * Real.exp (-(a / 2) * y)) (Set.Ioi 0) :=
        (exp_neg_integrableOn_Ioi 0 (half_pos ha)).const_mul C
      refine hdom.mono'
        ((continuous_pow m).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 ≤ y := hy.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy0 m) (Real.exp_pos _).le)]
      have hle := Real.pow_div_factorial_le_exp (a / 2 * y) (by positivity) m
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), mul_pow] at hle
      have hym : y ^ m ≤ C * Real.exp (a / 2 * y) := by
        have ha2 : 0 < (a / 2) ^ m := pow_pos (half_pos ha) m
        simp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ ha2]
        linarith
      calc y ^ m * Real.exp (-a * y)
          ≤ C * Real.exp (a / 2 * y) * Real.exp (-a * y) :=
            mul_le_mul_of_nonneg_right hym (Real.exp_pos _).le
        _ = C * Real.exp (-(a / 2) * y) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun y _ => hdF y) ((hint_pow (n + 1)).sub ((hint_pow n).const_mul _)) hF_top
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, zero_sub, MeasureTheory.integral_sub (hint_pow (n + 1)) ((hint_pow n).const_mul _),
      MeasureTheory.integral_const_mul, ih] at hftc
    have heq : ∫ y in Set.Ioi (0 : ℝ), y ^ (n + 1) * Real.exp (-a * y) =
        (((n + 1 : ℕ) : ℝ) / a) * ((n.factorial : ℝ) / a ^ (n + 1)) := by linarith
    rw [heq, Nat.factorial_succ, pow_succ a (n + 1)]
    push_cast; field_simp [ha.ne']

/-- **Theorem 4a (Exact positive Stieltjes moment representation)**: for every `y > 0`,
`stieltjesWeight y > 0`, and for every `m : ℕ`,
`a(m) = 4 √3 ∫_0^∞ (6 y^2 + 2 / 3)^m (cosh(π y) / (2 cosh(2 π y) + 1)) dy`. -/
theorem a209832_stieltjes_integral (m : ℕ) :
    (∀ y : ℝ, 0 < y → 0 < stieltjesWeight y) ∧
      (a209832 m : ℝ) =
        ∫ y in Set.Ioi (0 : ℝ), (6 * y ^ 2 + 2 / 3) ^ m * stieltjesWeight y := by
  have hw_pos : ∀ y : ℝ, 0 < stieltjesWeight y := fun y => by
    unfold stieltjesWeight
    have hc1 : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
    have hc2 : 0 < Real.cosh (2 * Real.pi * y) := Real.cosh_pos _
    positivity
  have hw_series : ∀ y : ℝ, 0 < y →
      HasSum (fun k : ℕ =>
        2 * Real.sqrt 3 *
          (Real.exp (-((6 * k + 1 : ℕ) : ℝ) * Real.pi * y) -
            Real.exp (-((6 * k + 5 : ℕ) : ℝ) * Real.pi * y)))
        (stieltjesWeight y) := by
    intro y hy
    set z : ℝ := Real.exp (-Real.pi * y)
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos
      Real.pi_pos) hy)
    have hz6 : z ^ 6 < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
    have hgeom : HasSum (fun k : ℕ => (2 * Real.sqrt 3 * (z - z ^ 5)) * (z ^ 6) ^ k)
        (2 * Real.sqrt 3 * (z - z ^ 5) / (1 - z ^ 6)) := by
      simpa [div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one (pow_nonneg hz0.le 6) hz6).mul_left
          (2 * Real.sqrt 3 * (z - z ^ 5))
    have hterm : ∀ k : ℕ,
        (2 * Real.sqrt 3 * (z - z ^ 5)) * (z ^ 6) ^ k =
          2 * Real.sqrt 3 *
            (Real.exp (-((6 * k + 1 : ℕ) : ℝ) * Real.pi * y) -
              Real.exp (-((6 * k + 5 : ℕ) : ℝ) * Real.pi * y)) := fun k => by
      have hp : ∀ n : ℕ, z ^ n = Real.exp (-(n : ℝ) * Real.pi * y) := fun n => by
        simp only [z, ← Real.exp_nat_mul]; congr 1; ring
      rw [show (2 * Real.sqrt 3 * (z - z ^ 5)) * (z ^ 6) ^ k =
          2 * Real.sqrt 3 * (z ^ (6 * k + 1) - z ^ (6 * k + 5)) by
          rw [← pow_mul, pow_add, pow_add]; ring, hp, hp]
    have hval : 2 * Real.sqrt 3 * (z - z ^ 5) / (1 - z ^ 6) = stieltjesWeight y := by
      unfold stieltjesWeight
      rw [Real.cosh_eq, Real.cosh_eq]
      have he1 : Real.exp (Real.pi * y) = z⁻¹ := by
        simp only [z, neg_mul, Real.exp_neg, inv_inv]
      have he1n : Real.exp (-(Real.pi * y)) = z := by simp only [z, neg_mul]
      have he2 : Real.exp (2 * Real.pi * y) = (z ^ 2)⁻¹ := by
        have hz2 : z ^ 2 = Real.exp (-(2 * Real.pi * y)) := by
          simp only [z, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hz2, ← Real.exp_neg, neg_neg]
      have he2n : Real.exp (-(2 * Real.pi * y)) = z ^ 2 := by
        rw [show -(2 * Real.pi * y) = (2 : ℕ) * (-Real.pi * y) by push_cast; ring,
          Real.exp_nat_mul]
      rw [he1, he1n, he2, he2n]
      have hd1 : 1 - z ^ 6 ≠ 0 := (sub_pos.mpr hz6).ne'
      have hd2 : 1 + z ^ 2 + z ^ 4 ≠ 0 := by positivity
      have hd3 : 2 * (((z ^ 2)⁻¹ + z ^ 2) / 2) + 1 ≠ 0 := by positivity
      field_simp [hz0.ne', hd1, hd2, hd3]; ring
    simpa only [hterm, hval] using hgeom
  have hmoment : ∀ j : ℕ,
      MeasureTheory.IntegrableOn (fun y : ℝ => y ^ (2 * j) * stieltjesWeight y) (Set.Ioi 0) ∧
        (∫ y in Set.Ioi (0 : ℝ), (6 * y ^ 2) ^ j * stieltjesWeight y) =
          (2 / 3 : ℝ) ^ j * (eulerThirdNumber j : ℝ) := by
    intro j
    let fk : ℕ → ℝ → ℝ := fun k y =>
      2 * Real.sqrt 3 * y ^ (2 * j) *
        (Real.exp (-((6 * k + 1 : ℕ) : ℝ) * Real.pi * y) -
          Real.exp (-((6 * k + 5 : ℕ) : ℝ) * Real.pi * y))
    have hfk_nn : ∀ k : ℕ, ∀ y : ℝ, 0 < y → 0 ≤ fk k y := fun k y hy => by
      refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
      have : ((6 * k + 1 : ℕ) : ℝ) ≤ ((6 * k + 5 : ℕ) : ℝ) := by push_cast; linarith
      linarith [mul_le_mul_of_nonneg_right this (mul_pos Real.pi_pos hy).le]
    have hfk_int : ∀ k : ℕ,
        MeasureTheory.IntegrableOn (fk k) (Set.Ioi 0) ∧
          (∫ y in Set.Ioi (0 : ℝ), fk k y) =
            2 * Real.sqrt 3 * ((2 * j).factorial : ℝ) / Real.pi ^ (2 * j + 1) *
              (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
                1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)) := by
      intro k
      have hint_a : ∀ a : ℕ, 0 < a →
          MeasureTheory.IntegrableOn
            (fun y : ℝ => y ^ (2 * j) * Real.exp (-(a : ℝ) * Real.pi * y)) (Set.Ioi 0) := by
        intro a ha
        have hap : 0 < (a : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr ha) Real.pi_pos
        set C : ℝ := ((2 * j).factorial : ℝ) / ((a : ℝ) * Real.pi / 2) ^ (2 * j)
        refine ((exp_neg_integrableOn_Ioi 0 (half_pos hap)).const_mul C).mono'
          ((continuous_pow (2 * j)).mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hle := Real.pow_div_factorial_le_exp ((a : ℝ) * Real.pi / 2 * y) (by positivity) (2 *
          j)
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_pow] at hle
        have hym : y ^ (2 * j) ≤ C * Real.exp ((a : ℝ) * Real.pi / 2 * y) := by
          simp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos hap) _)]; linarith
        calc y ^ (2 * j) * Real.exp (-(a : ℝ) * Real.pi * y)
            ≤ C * Real.exp ((a : ℝ) * Real.pi / 2 * y) * Real.exp (-(a : ℝ) * Real.pi * y) :=
              mul_le_mul_of_nonneg_right hym (Real.exp_pos _).le
          _ = C * Real.exp (-((a : ℝ) * Real.pi / 2) * y) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have i1 := hint_a (6 * k + 1) (by omega)
      have i5 := hint_a (6 * k + 5) (by omega)
      have heq_fk : fk k = fun y => 2 * Real.sqrt 3 *
          (y ^ (2 * j) * Real.exp (-((6 * k + 1 : ℕ) : ℝ) * Real.pi * y) -
            y ^ (2 * j) * Real.exp (-((6 * k + 5 : ℕ) : ℝ) * Real.pi * y)) := by
        ext y; simp only [fk]; ring
      refine ⟨heq_fk ▸ (i1.sub i5).const_mul _, ?_⟩
      rw [heq_fk, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub i1 i5]
      have g1 := gamma_laplace_integral (2 * j)
        (show 0 < ((6 * k + 1 : ℕ) : ℝ) * Real.pi by positivity)
      have g5 := gamma_laplace_integral (2 * j)
        (show 0 < ((6 * k + 5 : ℕ) : ℝ) * Real.pi by positivity)
      simp only [neg_mul] at g1 g5 ⊢
      rw [g1, g5, mul_pow, mul_pow]
      have hpi : Real.pi ^ (2 * j + 1) ≠ 0 := (pow_pos Real.pi_pos _).ne'
      field_simp [hpi]
    -- Integrability of y^{2j} * stieltjesWeight y (bounded by 4 √3 y^{2j} exp(-π y)):
    have hw_int :
        MeasureTheory.IntegrableOn (fun y : ℝ => y ^ (2 * j) * stieltjesWeight y) (Set.Ioi 0) := by
      have hw_le : ∀ y : ℝ, 0 < y → stieltjesWeight y ≤ 4 * Real.sqrt 3 * Real.exp (-Real.pi * y) :=
        fun y hy => by
          unfold stieltjesWeight
          rw [Real.cosh_eq, Real.cosh_eq]
          set e1 := Real.exp (Real.pi * y)
          have he1_ge : 1 ≤ e1 := Real.one_le_exp (mul_pos Real.pi_pos hy).le
          have he1n : Real.exp (-(Real.pi * y)) = e1⁻¹ := Real.exp_neg _
          have he2 : Real.exp (2 * Real.pi * y) = e1 ^ 2 := by
            simp only [e1, ← Real.exp_nat_mul]; congr 1; push_cast; ring
          have he2n : Real.exp (-(2 * Real.pi * y)) = (e1 ^ 2)⁻¹ := by rw [Real.exp_neg, he2]
          have he1n' : Real.exp (-Real.pi * y) = e1⁻¹ := by rw [neg_mul, he1n]
          rw [he1n, he2, he2n, he1n', div_le_iff₀ (by positivity)]
          have h1 : (e1 + e1⁻¹) / 2 ≤ e1⁻¹ * (2 * ((e1 ^ 2 + (e1 ^ 2)⁻¹) / 2) + 1) := by
            have he1p : 0 < e1 := by positivity
            field_simp [he1p.ne']
            have he1_2 : 1 ≤ e1 ^ 2 := one_le_pow₀ he1_ge
            nlinarith [pow_nonneg he1p.le 3, sq_nonneg (e1 ^ 2 - 1), he1_ge]
          calc 4 * Real.sqrt 3 * ((e1 + e1⁻¹) / 2)
              ≤ 4 * Real.sqrt 3 * (e1⁻¹ * (2 * ((e1 ^ 2 + (e1 ^ 2)⁻¹) / 2) + 1)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * Real.sqrt 3 * e1⁻¹ * (2 * ((e1 ^ 2 + (e1 ^ 2)⁻¹) / 2) + 1) := by ring
      have hdom : MeasureTheory.IntegrableOn
          (fun y : ℝ => 4 * Real.sqrt 3 * (y ^ (2 * j) * Real.exp (-Real.pi * y))) (Set.Ioi 0) := by
        set C : ℝ := ((2 * j).factorial : ℝ) / (Real.pi / 2) ^ (2 * j)
        refine (((exp_neg_integrableOn_Ioi 0 (half_pos Real.pi_pos)).const_mul C).mono'
          ((continuous_pow (2 * j)).mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).aestronglyMeasurable ?_).const_mul _
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
        change ‖y ^ (2 * j) * Real.exp (-Real.pi * y)‖ ≤ _
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg hy.le _) (Real.exp_pos _).le)]
        have hle := Real.pow_div_factorial_le_exp (Real.pi / 2 * y) (by positivity) (2 * j)
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_pow] at hle
        have hym : y ^ (2 * j) ≤ C * Real.exp (Real.pi / 2 * y) := by
          simp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos Real.pi_pos) _)]
          linarith
        calc y ^ (2 * j) * Real.exp (-Real.pi * y)
            ≤ C * Real.exp (Real.pi / 2 * y) * Real.exp (-Real.pi * y) :=
              mul_le_mul_of_nonneg_right hym (Real.exp_pos _).le
          _ = C * Real.exp (-(Real.pi / 2) * y) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hcont_w : Continuous stieltjesWeight := by
        unfold stieltjesWeight
        exact (continuous_const.mul (Real.continuous_cosh.comp
          (continuous_const.mul continuous_id))).div
          ((continuous_const.mul (Real.continuous_cosh.comp
            (continuous_const.mul continuous_id))).add continuous_const)
          fun y => (by linarith [Real.cosh_pos (2 * Real.pi * y)] : (0 : ℝ) < _).ne'
      refine hdom.mono' ((continuous_pow (2 * j)).mul hcont_w).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy.le _) (hw_pos y).le)]
      calc y ^ (2 * j) * stieltjesWeight y
          ≤ y ^ (2 * j) * (4 * Real.sqrt 3 * Real.exp (-Real.pi * y)) :=
            mul_le_mul_of_nonneg_left (hw_le y hy) (pow_nonneg hy.le _)
        _ = 4 * Real.sqrt 3 * (y ^ (2 * j) * Real.exp (-Real.pi * y)) := by ring
    refine ⟨hw_int, ?_⟩
    -- Dominated convergence on partial sums ∑_{k < N} fk k → y^{2j} * stieltjesWeight y!
    have hdct : Filter.Tendsto
        (fun N : ℕ => ∫ y in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range N, fk k y)
        Filter.atTop (nhds (∫ y in Set.Ioi (0 : ℝ), y ^ (2 * j) * stieltjesWeight y)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun y => y ^ (2 * j) * stieltjesWeight y)
        (fun N => (MeasureTheory.integrable_finsetSum _ fun k _ => (hfk_int
          k).1).aestronglyMeasurable)
        hw_int (fun N => ?_) ?_
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
        have hhas_y : HasSum (fun k => fk k y) (y ^ (2 * j) * stieltjesWeight y) := by
          have hfn : (fun k => fk k y) = fun k : ℕ => y ^ (2 * j) *
              (2 * Real.sqrt 3 * (Real.exp (-((6 * k + 1 : ℕ) : ℝ) * Real.pi * y) -
                Real.exp (-((6 * k + 5 : ℕ) : ℝ) * Real.pi * y))) := by
            ext k; dsimp only [fk]; ring
          rw [hfn]; exact (hw_series y hy).mul_left (y ^ (2 * j))
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => hfk_nn k y hy)]
        exact (hhas_y.summable.sum_le_tsum (Finset.range N)
          (fun k _ => hfk_nn k y hy)).trans_eq hhas_y.tsum_eq
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
        have hhas_y : HasSum (fun k => fk k y) (y ^ (2 * j) * stieltjesWeight y) :=
          by
            have hfn : (fun k => fk k y) = fun k : ℕ => y ^ (2 * j) *
                (2 * Real.sqrt 3 * (Real.exp (-((6 * k + 1 : ℕ) : ℝ) * Real.pi * y) -
                  Real.exp (-((6 * k + 5 : ℕ) : ℝ) * Real.pi * y))) := by
              ext k; dsimp only [fk]; ring
            rw [hfn]; exact (hw_series y hy).mul_left (y ^ (2 * j))
        exact hhas_y.tendsto_sum_nat
    have hL := (dirichletL_chi6_odd j).mul_left
      (2 * Real.sqrt 3 * ((2 * j).factorial : ℝ) / Real.pi ^ (2 * j + 1))
    have hdct2 : Filter.Tendsto
        (fun N : ℕ => ∫ y in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range N, fk k y)
        Filter.atTop
        (nhds ((2 * Real.sqrt 3 * ((2 * j).factorial : ℝ) / Real.pi ^ (2 * j + 1)) *
          (Real.pi ^ (2 * j + 1) /
            (2 * Real.sqrt 3 * (9 : ℝ) ^ j * ((2 * j).factorial : ℝ)) *
            (eulerThirdNumber j : ℝ)))) := by
      have heq : ∀ N : ℕ,
          (∫ y in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range N, fk k y) =
            ∑ k ∈ Finset.range N,
              (2 * Real.sqrt 3 * ((2 * j).factorial : ℝ) / Real.pi ^ (2 * j + 1)) *
                (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
                  1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)) := fun N => by
        rw [MeasureTheory.integral_finsetSum _ fun k _ => (hfk_int k).1]
        exact Finset.sum_congr rfl fun k _ => (hfk_int k).2
      simp_rw [heq]
      exact hL.tendsto_sum_nat
    have hint_val := tendsto_nhds_unique hdct hdct2
    have hpow6 : ∀ y : ℝ, (6 * y ^ 2) ^ j * stieltjesWeight y =
        (6 : ℝ) ^ j * (y ^ (2 * j) * stieltjesWeight y) := fun y => by
      rw [mul_pow, ← pow_mul, mul_assoc]
    simp_rw [hpow6]
    rw [MeasureTheory.integral_const_mul, hint_val]
    have hpi : Real.pi ^ (2 * j + 1) ≠ 0 := (pow_pos Real.pi_pos _).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hf2j : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h9 : (9 : ℝ) ^ j ≠ 0 := by positivity
    have h69 : (6 : ℝ) ^ j / (9 : ℝ) ^ j = (2 / 3 : ℝ) ^ j := by
      rw [← div_pow]; congr 1; norm_num
    have hsimp :
        (6 : ℝ) ^ j *
            (2 * Real.sqrt 3 * ((2 * j).factorial : ℝ) / Real.pi ^ (2 * j + 1) *
              (Real.pi ^ (2 * j + 1) /
                (2 * Real.sqrt 3 * (9 : ℝ) ^ j * ((2 * j).factorial : ℝ)) *
                (eulerThirdNumber j : ℝ))) =
          ((6 : ℝ) ^ j / (9 : ℝ) ^ j) * (eulerThirdNumber j : ℝ) := by
      field_simp [hpi, hs3, hf2j, h9]
    rw [hsimp, h69]
  refine ⟨fun y _ => hw_pos y, ?_⟩
  have hexp : ∀ y : ℝ,
      (6 * y ^ 2 + 2 / 3) ^ m * stieltjesWeight y =
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) * (2 / 3 : ℝ) ^ (m - j)) *
            ((6 * y ^ 2) ^ j * stieltjesWeight y) := fun y => by
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ fun j _ => by
    have h1 := ((hmoment j).1.const_mul ((6 : ℝ) ^ j)).const_mul
      ((Nat.choose m j : ℝ) * (2 / 3 : ℝ) ^ (m - j))
    exact MeasureTheory.Integrable.congr h1
      (Filter.Eventually.of_forall fun y => by simp only [mul_pow, ← pow_mul]; ring)]
  simp_rw [MeasureTheory.integral_const_mul, (hmoment _).2]
  rw [a209832_eq_eulerThird_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
  have hpow : (2 / 3 : ℝ) ^ (m - j) * (2 / 3 : ℝ) ^ j = (2 / 3 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  linear_combination (Nat.choose m j : ℝ) * (eulerThirdNumber j : ℝ) * (-hpow)

/-- **Theorem 4b (Vaclav Kotesovec's 2023 / Hwang--Jin's 2021 exact asymptotic for OEIS A209832)**:
`a(m) / (2^{3m+2} 3^{m+1/2} m^{2m+1/2} / (exp(2 m) π^{2m+1/2})) → 1` as `m → ∞`. -/
theorem a209832_kotesovec_asymptotic :
    Filter.Tendsto (fun m : ℕ => (a209832 m : ℝ) / kotesovecAsymptotic m)
      Filter.atTop (nhds 1) := by
  -- Step 1: exact bounds on R_j from dirichletL_chi6_odd: 1 - 1/5^{2j+1} ≤ L(2j+1, χ_6) ≤ 1 + 1/7
  let Rmain : ℕ → ℝ := fun j =>
    2 * Real.sqrt 3 * (9 : ℝ) ^ j * ((2 * j).factorial : ℝ) / Real.pi ^ (2 * j + 1)
  have hR_bounds : ∀ j : ℕ,
      (1 - (1 / 5 : ℝ) ^ (2 * j + 1)) * Rmain j ≤ (eulerThirdNumber j : ℝ) ∧
        (eulerThirdNumber j : ℝ) ≤ (1 + 2 * (1 / 6 : ℝ) ^ (2 * j + 1)) * Rmain j := by
    intro j
    have hL := dirichletL_chi6_odd j
    let fk : ℕ → ℝ := fun k =>
      1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) - 1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1)
    have hfk_nn : ∀ k : ℕ, 0 ≤ fk k := fun k =>
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _))
    have hlow : 1 - (1 / 5 : ℝ) ^ (2 * j + 1) ≤ (∑' k : ℕ,
      (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) - 1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1))) := by
      have h0 := hL.summable.sum_le_tsum (Finset.range 1) (fun k _ => hfk_nn k)
      simp only [Finset.sum_range_one, fk, mul_zero, zero_add, Nat.cast_one, one_pow,
        Nat.cast_ofNat, one_div] at h0
      simpa [one_div, inv_pow] using h0
    have hhigh : (∑' k : ℕ, (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1)
      - 1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1))) ≤ 1 + 2 * (1 / 6 : ℝ) ^ (2 * j + 1) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · -- L(1, χ_6) = π / (2 √3) < 1 < 6 / 5!
        rw [hL.tsum_eq]
        simp only [mul_zero, zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero,
          eulerThirdNumber_recurrence.1, Rat.cast_one]
        have hs3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hpi : Real.pi ≤ 4 := Real.pi_le_four
        rw [div_le_iff₀ (by positivity)]
        linarith
      · -- Split off k = 0 and bound tail by (1/5)^(2*j+1)
        rw [hL.summable.tsum_eq_zero_add]
        have hf0 : fk 0 ≤ 1 := by
          have h5 : (0 : ℝ) ≤ 1 / (5 : ℝ) ^ (2 * j + 1) := by positivity
          simp only [fk, mul_zero, zero_add, Nat.cast_one, one_pow, div_one, Nat.cast_ofNat]
          linarith
        have htail : ∑' k : ℕ, fk (k + 1) ≤ 2 * (1 / 6 : ℝ) ^ (2 * j + 1) := by
          have hdom : Summable fun k : ℕ =>
              (1 / 6 : ℝ) ^ (2 * j + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
            (((summable_nat_add_iff 1).mpr
              (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2))).mul_left _)
          have hle_k : ∀ k : ℕ, fk (k + 1) ≤
              (1 / 6 : ℝ) ^ (2 * j + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := fun k => by
            have h1 : fk (k + 1) ≤ 1 / ((6 * (k + 1) + 1 : ℕ) : ℝ) ^ (2 * j + 1) := by
              simp only [fk]
              linarith [show (0 : ℝ) ≤ 1 / ((6 * (k + 1) + 5 : ℕ) : ℝ) ^ (2 * j + 1) by positivity]
            have h2 : (6 : ℝ) ^ (2 * j + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
                ((6 * (k + 1) + 1 : ℕ) : ℝ) ^ (2 * j + 1) := by
              have hbase : (6 * ((k + 1 : ℕ) : ℝ)) ^ (2 * j + 1) ≤
                  ((6 * (k + 1) + 1 : ℕ) : ℝ) ^ (2 * j + 1) :=
                pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
              rw [mul_pow] at hbase
              refine (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos k) (by omega : 2 ≤ 2 * j + 1))
                (by positivity)).trans hbase
            refine h1.trans ?_
            rw [one_div_pow, one_div_mul_one_div]
            exact one_div_le_one_div_of_le (by positivity) h2
          calc ∑' k : ℕ, fk (k + 1)
              ≤ ∑' k : ℕ, (1 / 6 : ℝ) ^ (2 * j + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
                Summable.tsum_le_tsum hle_k ((summable_nat_add_iff 1).mpr hL.summable) hdom
            _ = (1 / 6 : ℝ) ^ (2 * j + 1) * (Real.pi ^ 2 / 6) := by
                rw [tsum_mul_left]
                have hz2 := hasSum_zeta_two
                have hz2' : ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
                  have := hz2.tsum_eq
                  rw [hz2.summable.tsum_eq_zero_add] at this
                  simpa using this
                rw [hz2']
            _ ≤ 2 * (1 / 6 : ℝ) ^ (2 * j + 1) := by
                have hpi2 : Real.pi ^ 2 / 6 ≤ 2 := by
                  have hz2 := hasSum_zeta_two
                  have hpart : ∀ N : ℕ,
                      ∑ n ∈ Finset.range (N + 2), 1 / ((n : ℝ) ^ 2) ≤
                        2 - 1 / ((N + 1 : ℕ) : ℝ) := fun N => by
                    induction N with
                    | zero => norm_num
                    | succ N ih =>
                      rw [Finset.sum_range_succ]
                      have h1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
                      have h2 : (0 : ℝ) < ((N + 1 + 1 : ℕ) : ℝ) := by positivity
                      have hstep : 1 / ((N + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
                          1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 1 + 1 : ℕ) : ℝ) := by
                        rw [div_sub_div _ _ h1.ne' h2.ne',
                          div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
                        have : ((N + 1 + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by
                          push_cast; ring
                        nlinarith
                      linarith
                  exact le_of_tendsto hz2.tendsto_sum_nat
                    (Filter.Eventually.of_forall fun N => by
                      rcases N with _ | _ | N
                      · norm_num
                      · norm_num
                      · have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
                        linarith [hpart N])
                have := mul_le_mul_of_nonneg_left hpi2
                  (show (0 : ℝ) ≤ (1 / 6 : ℝ) ^ (2 * j + 1) by positivity)
                linarith
        have hf0' : (1 : ℝ) / ((6 * 0 + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
            1 / ((6 * 0 + 5 : ℕ) : ℝ) ^ (2 * j + 1) ≤ 1 := hf0
        have ht' : (∑' k : ℕ, (1 / ((6 * (k + 1) + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
            1 / ((6 * (k + 1) + 5 : ℕ) : ℝ) ^ (2 * j + 1))) ≤
            2 * (1 / 6 : ℝ) ^ (2 * j + 1) := htail
        linarith
    have hRpos : 0 < Rmain j := by simp only [Rmain]; positivity
    have heq : (eulerThirdNumber j : ℝ) = (∑' k : ℕ,
        (1 / ((6 * k + 1 : ℕ) : ℝ) ^ (2 * j + 1) -
          1 / ((6 * k + 5 : ℕ) : ℝ) ^ (2 * j + 1))) * Rmain j := by
      rw [hL.tsum_eq]; simp only [Rmain]
      have hpi : Real.pi ^ (2 * j + 1) ≠ 0 := (pow_pos Real.pi_pos _).ne'
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h9 : (9 : ℝ) ^ j ≠ 0 := by positivity
      have hf2j : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hpi, hs3, h9, hf2j]
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right hlow hRpos.le,
      mul_le_mul_of_nonneg_right hhigh hRpos.le⟩
  -- Step 2: (a(m) : ℝ) / ((2/3)^m * Rmain m) → 1 as m → ∞!
  have hratio1 : Filter.Tendsto
      (fun m : ℕ => (a209832 m : ℝ) / ((2 / 3 : ℝ) ^ m * Rmain m))
      Filter.atTop (nhds 1) := by
    have hlow : ∀ m : ℕ, 1 - (1 / 5 : ℝ) ^ (2 * m + 1) ≤
        (a209832 m : ℝ) / ((2 / 3 : ℝ) ^ m * Rmain m) := fun m => by
      have hRm : 0 < Rmain m := by simp only [Rmain]; positivity
      rw [a209832_eq_eulerThird_sum, Rat.cast_mul, Rat.cast_pow,
        show ((2 / 3 : ℚ) : ℝ) = 2 / 3 by norm_num,
        mul_div_mul_left _ _ (by positivity : (2 / 3 : ℝ) ^ m ≠ 0), le_div_iff₀ hRm,
        Rat.cast_sum, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
      have hrest : 0 ≤ ∑ j ∈ Finset.range m,
          (((Nat.choose m j : ℚ) * eulerThirdNumber j : ℚ) : ℝ) := by
        refine Finset.sum_nonneg fun j _ => ?_
        rw [Rat.cast_mul]
        refine mul_nonneg (by exact_mod_cast Nat.zero_le _) ?_
        have h1 : (1 - (1 / 5 : ℝ) ^ (2 * j + 1)) * Rmain j ≤ (eulerThirdNumber j : ℝ) :=
          (hR_bounds j).1
        have h2 : 0 ≤ 1 - (1 / 5 : ℝ) ^ (2 * j + 1) :=
          sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        have h3 : 0 < Rmain j := by simp only [Rmain]; positivity
        linarith [mul_nonneg h2 h3.le]
      linarith [(hR_bounds m).1]
    have hhigh : ∀ m : ℕ, 1 ≤ m →
        (a209832 m : ℝ) / ((2 / 3 : ℝ) ^ m * Rmain m) ≤
          (1 + 2 * (1 / 6 : ℝ) ^ (2 * m + 1)) * (1 + 3 / (m : ℝ)) := by
      intro m hm
      have hRm : 0 < Rmain m := by simp only [Rmain]; positivity
      rw [a209832_eq_eulerThird_sum, Rat.cast_mul, Rat.cast_pow,
        show ((2 / 3 : ℚ) : ℝ) = 2 / 3 by norm_num,
        mul_div_mul_left _ _ (by positivity : (2 / 3 : ℝ) ^ m ≠ 0), div_le_iff₀ hRm,
        Rat.cast_sum]
      -- For j < m: C(m, j) * Rmain j / Rmain m ≤ (π^2 / (18 * m))^(m - j) ≤ (1 / m)^(m - j)!
      have hstep_R : ∀ j : ℕ, j < m →
          (Nat.choose m j : ℝ) * Rmain j ≤ (1 / (m : ℝ)) ^ (m - j) * Rmain m := by
        intro j hjm
        set d : ℕ := m - j
        have hd_pos : 1 ≤ d := by omega
        have hmj : j + d = m := by omega
        have hR_step : ∀ r : ℕ,
            ((r + 1 : ℕ) : ℝ) * Rmain r ≤ (1 / ((r + 1 : ℕ) : ℝ)) * Rmain (r + 1) := fun r => by
          simp only [Rmain, show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
            show (2 * r + 1) + 1 + 1 = (2 * r + 1) + 2 by omega,
            pow_succ (9 : ℝ) r, Nat.factorial_succ, pow_add Real.pi (2 * r + 1) 2]
          have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have hpi2 : Real.pi ^ 2 ≤ 18 := by
            have := Real.pi_le_four; nlinarith [Real.pi_pos]
          have hpi_p : 0 < Real.pi ^ (2 * r + 1) := pow_pos Real.pi_pos _
          have hpi2_p : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hr1]
          have hrew1 : ((r + 1 : ℕ) : ℝ) *
              (2 * Real.sqrt 3 * (9 : ℝ) ^ r * ((2 * r).factorial : ℝ) /
                Real.pi ^ (2 * r + 1)) * ((r + 1 : ℕ) : ℝ) =
              (2 * Real.sqrt 3 * (9 : ℝ) ^ r * ((2 * r).factorial : ℝ) *
                ((r + 1 : ℕ) : ℝ) ^ 2) / Real.pi ^ (2 * r + 1) := by ring
          rw [hrew1, div_le_div_iff₀ hpi_p (mul_pos hpi_p hpi2_p)]
          have hineq : Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 ≤
              9 * ((2 * r + 1 + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) := by
            have h1 : 2 * ((r + 1 : ℕ) : ℝ) ^ 2 ≤
                ((2 * r + 1 + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) := by
              push_cast; have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; nlinarith
            calc Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2
                ≤ 18 * ((r + 1 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hpi2 (sq_nonneg _)
              _ = 9 * (2 * ((r + 1 : ℕ) : ℝ) ^ 2) := by ring
              _ ≤ 9 * (((2 * r + 1 + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (by norm_num)
              _ = _ := by ring
          set C0 : ℝ := 2 * Real.sqrt 3 * (9 : ℝ) ^ r * ((2 * r).factorial : ℝ) *
            Real.pi ^ (2 * r + 1)
          have hC0 : 0 ≤ C0 := by positivity
          calc 2 * Real.sqrt 3 * (9 : ℝ) ^ r * ((2 * r).factorial : ℝ) *
                ((r + 1 : ℕ) : ℝ) ^ 2 * (Real.pi ^ (2 * r + 1) * Real.pi ^ 2)
              = C0 * (Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2) := by simp only [C0]; ring
            _ ≤ C0 * (9 * ((2 * r + 1 + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hineq hC0
            _ = 2 * Real.sqrt 3 * ((9 : ℝ) ^ r * 9) *
                (((2 * r + 1 + 1) * ((2 * r + 1) * (2 * r).factorial) : ℕ) : ℝ) *
                Real.pi ^ (2 * r + 1) := by simp only [C0, Nat.cast_mul]; ring
        -- Iterate hR_step from j to j + d = m!
        have hiter2 : ∀ s : ℕ,
            (∏ i ∈ Finset.range s, ((j + i + 1 : ℕ) : ℝ)) * Rmain j ≤
              (∏ i ∈ Finset.range s, (1 / ((j + i + 1 : ℕ) : ℝ))) * Rmain (j + s) := by
          intro s
          induction s with
          | zero => simp
          | succ s ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_comm _ ((j + s + 1 : ℕ) : ℝ),
              mul_assoc]
            calc ((j + s + 1 : ℕ) : ℝ) *
                  ((∏ i ∈ Finset.range s, ((j + i + 1 : ℕ) : ℝ)) * Rmain j)
                ≤ ((j + s + 1 : ℕ) : ℝ) *
                  ((∏ i ∈ Finset.range s, (1 / ((j + i + 1 : ℕ) : ℝ))) * Rmain (j + s)) :=
                  mul_le_mul_of_nonneg_left ih (by positivity)
              _ = (∏ i ∈ Finset.range s, (1 / ((j + i + 1 : ℕ) : ℝ))) *
                  (((j + s + 1 : ℕ) : ℝ) * Rmain (j + s)) := by ring
              _ ≤ (∏ i ∈ Finset.range s, (1 / ((j + i + 1 : ℕ) : ℝ))) *
                  ((1 / ((j + s + 1 : ℕ) : ℝ)) * Rmain (j + s + 1)) :=
                  mul_le_mul_of_nonneg_left (hR_step (j + s))
                    (Finset.prod_nonneg fun _ _ => by positivity)
              _ = _ := by rw [show j + (s + 1) = j + s + 1 by omega]; ring
        have hch_le : (Nat.choose (j + d) j : ℝ) * (d.factorial : ℝ) =
            ∏ i ∈ Finset.range d, ((j + i + 1 : ℕ) : ℝ) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j d)
          rw [Nat.add_sub_cancel_left] at h1
          have h2 : ∀ s : ℕ, (j + s).factorial =
              j.factorial * ∏ i ∈ Finset.range s, (j + i + 1) := fun s => by
            induction s with
            | zero => simp
            | succ s ih =>
              rw [show j + (s + 1) = (j + s) + 1 by omega, Nat.factorial_succ, ih,
                Finset.prod_range_succ]; ring
          have h3 : Nat.choose (j + d) j * d.factorial = ∏ i ∈ Finset.range d, (j + i + 1) :=
            Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) (by rw [h2 d] at h1; linarith)
          exact_mod_cast h3
        -- Divide by d! and compare ∏_{i<d} 1/((i+1)*(j+i+1)) ≤ 1/m^d since (i+1)*(j+i+1) ≥ j+d = m!
        have hprod_rev : (m : ℝ) ^ d ≤
            (d.factorial : ℝ) * ∏ i ∈ Finset.range d, ((j + i + 1 : ℕ) : ℝ) := by
          have hfac_rev : (d.factorial : ℝ) = ∏ i ∈ Finset.range d, ((d - i : ℕ) : ℝ) := by
            have h1 : (d.factorial : ℝ) = ∏ i ∈ Finset.range d, ((i + 1 : ℕ) : ℝ) := by
              induction d with
              | zero => simp
              | succ s ih =>
              rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih]; push_cast; ring
            rw [h1, ← Finset.prod_range_reflect (fun i => ((i + 1 : ℕ) : ℝ)) d]
            exact Finset.prod_congr rfl fun i hi => by
              congr 2; have := Finset.mem_range.mp hi; omega
          rw [hfac_rev, ← Finset.prod_mul_distrib, show (m : ℝ) ^ d = ∏ _i ∈ Finset.range d, (m : ℝ)
            by simp]; generalize hS : Finset.range d = S; replace hS := hS.symm.subset
          induction S using Finset.cons_induction with | empty => simp | cons i s his ih =>
          rw [Finset.prod_cons, Finset.prod_cons]; refine mul_le_mul ?_ (ih fun x hx =>
            hS (Finset.mem_cons_of_mem hx)) (by positivity) (by positivity)
          have hid : i < d := Finset.mem_range.mp (hS (s.mem_cons_self i))
          have hnat : j + d ≤ (d - i) * (j + i + 1) := by
            have h1 : 1 ≤ d - i := by omega
            set a : ℕ := d - i - 1
            have hda : d - i = a + 1 := by omega
            have hdeq : d = a + i + 1 := by omega
            rw [hda, hdeq]
            have : (a + 1) * (j + i + 1) = (j + (a + i + 1)) + a * (j + i) := by ring
            omega
          rw [← hmj]; exact_mod_cast hnat
        have hit := hiter2 d
        rw [hmj, ← hch_le] at hit
        have hdf : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
        have hinv_le : (1 / (d.factorial : ℝ)) *
            (∏ i ∈ Finset.range d, (1 / ((j + i + 1 : ℕ) : ℝ))) ≤ (1 / (m : ℝ)) ^ d := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one, one_div_mul_one_div, one_div_pow]
          exact one_div_le_one_div_of_le (pow_pos (by positivity) d) hprod_rev
        have hit' : (Nat.choose m j : ℝ) * Rmain j ≤
            ((1 / (d.factorial : ℝ)) *
              ∏ i ∈ Finset.range d, (1 / ((j + i + 1 : ℕ) : ℝ))) * Rmain m := by
          rw [← hmj]
          have := mul_le_mul_of_nonneg_left hit (one_div_nonneg.mpr hdf.le)
          have hl : 1 / (d.factorial : ℝ) * ((Nat.choose (j + d) j : ℝ) * (d.factorial : ℝ) *
              Rmain j) = (Nat.choose (j + d) j : ℝ) * Rmain j := by field_simp [hdf.ne']
          rwa [hl, ← mul_assoc, ← hmj] at this
        exact hit'.trans (mul_le_mul_of_nonneg_right hinv_le hRm.le)
      -- Sum over j = 0 .. m!
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
      have htail_sum :
          ∑ j ∈ Finset.range m, (((Nat.choose m j : ℚ) * eulerThirdNumber j : ℚ) : ℝ) ≤
            (3 / (m : ℝ)) * ((1 + 2 * (1 / 6 : ℝ) ^ (2 * m + 1)) * Rmain m) := by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
            eulerThirdNumber_recurrence.1, Rat.cast_one, div_one]
          have hR1 : (1 : ℝ) ≤ Rmain 1 := by
            change (1 : ℝ) ≤ 2 * Real.sqrt 3 * (9 : ℝ) ^ 1 * ((2 : ℕ) : ℝ) / Real.pi ^ 3
            rw [pow_one, Nat.cast_ofNat, one_le_div (pow_pos Real.pi_pos 3)]
            have hpi2 : Real.pi ^ 2 ≤ 12 := by
              have hz2 := hasSum_zeta_two
              have hpart : ∀ N : ℕ,
                  ∑ n ∈ Finset.range (N + 2), 1 / ((n : ℝ) ^ 2) ≤
                    2 - 1 / ((N + 1 : ℕ) : ℝ) := fun N => by
                induction N with
                | zero => norm_num
                | succ N ih =>
                  rw [Finset.sum_range_succ]
                  have h1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
                  have h2 : (0 : ℝ) < ((N + 1 + 1 : ℕ) : ℝ) := by positivity
                  have hstep : 1 / ((N + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
                      1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 1 + 1 : ℕ) : ℝ) := by
                    rw [div_sub_div _ _ h1.ne' h2.ne',
                      div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
                    have : ((N + 1 + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
                    nlinarith
                  linarith
              have h6 : Real.pi ^ 2 / 6 ≤ 2 :=
                le_of_tendsto hz2.tendsto_sum_nat (Filter.Eventually.of_forall fun N => by
                  rcases N with _ | _ | N
                  · norm_num
                  · norm_num
                  · have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
                    linarith [hpart N])
              linarith
            have hpi3 : Real.pi ^ 3 ≤ 48 := by
              rw [pow_succ]
              nlinarith [Real.pi_pos, Real.pi_le_four, sq_nonneg Real.pi]
            have hs3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
              exact Real.sqrt_le_sqrt (by norm_num)
            linarith
          have : (0 : ℝ) ≤ 2 * (1 / 6 : ℝ) ^ 3 * Rmain 1 := by positivity
          linarith
        · have hterm_j : ∀ j ∈ Finset.range m,
              (((Nat.choose m j : ℚ) * eulerThirdNumber j : ℚ) : ℝ) ≤
                (4 / 3 : ℝ) * (1 / (m : ℝ)) ^ (m - j) * Rmain m := fun j hj => by
            have hjm : j < m := Finset.mem_range.mp hj
            rw [Rat.cast_mul, Rat.cast_natCast]
            have hRj : (eulerThirdNumber j : ℝ) ≤ (4 / 3 : ℝ) * Rmain j := by
              refine ((hR_bounds j).2).trans (mul_le_mul_of_nonneg_right ?_
                (by simp only [Rmain]; positivity))
              have : (1 / 6 : ℝ) ^ (2 * j + 1) ≤ (1 / 6 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
            calc (Nat.choose m j : ℝ) * (eulerThirdNumber j : ℝ)
                ≤ (Nat.choose m j : ℝ) * ((4 / 3 : ℝ) * Rmain j) :=
                  mul_le_mul_of_nonneg_left hRj (Nat.cast_nonneg _)
              _ = (4 / 3 : ℝ) * ((Nat.choose m j : ℝ) * Rmain j) := by ring
              _ ≤ (4 / 3 : ℝ) * ((1 / (m : ℝ)) ^ (m - j) * Rmain m) :=
                  mul_le_mul_of_nonneg_left (hstep_R j hjm) (by norm_num)
              _ = _ := by ring
          have hgeom_sum : ∑ j ∈ Finset.range m, (1 / (m : ℝ)) ^ (m - j) ≤
              (5 / 3 : ℝ) / (m : ℝ) := by
            have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            have href : ∑ j ∈ Finset.range m, (1 / (m : ℝ)) ^ (m - j) =
                (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, (1 / (m : ℝ)) ^ k := by
              rw [← Finset.sum_range_reflect (fun j => (1 / (m : ℝ)) ^ (m - j)) m, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk => by
                have := Finset.mem_range.mp hk
                rw [show m - (m - 1 - k) = k + 1 by omega, pow_succ']
            have h12 : ∀ k : ℕ, (1 / (m : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ k := fun k =>
              pow_le_pow_left₀ (by positivity)
                (one_div_le_one_div_of_le (by norm_num) h2m) k
            have hgs : ∑ k ∈ Finset.range m, (1 / (m : ℝ)) ^ k ≤ 5 / 3 := by
              have hm2' : 2 ≤ m := hm2
              rcases eq_or_lt_of_le hm2' with rfl | hm3
              · norm_num
              · have h3m : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
                have hr1 : (1 / (m : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
                have hfl : ((1 / (m : ℝ)) ^ m - 1) / (1 / (m : ℝ) - 1) =
                    (1 - (1 / (m : ℝ)) ^ m) / (1 - 1 / (m : ℝ)) := by
                  rw [div_eq_div_iff (by linarith) (by linarith)]; ring
                rw [geom_sum_eq hr1.ne, hfl]
                calc (1 - (1 / (m : ℝ)) ^ m) / (1 - 1 / (m : ℝ))
                    ≤ 1 / (1 - 1 / (m : ℝ)) :=
                      div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) (by linarith)
                  _ ≤ 1 / (1 - 1 / 3) :=
                      one_div_le_one_div_of_le (by norm_num)
                        (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) h3m])
                  _ ≤ 5 / 3 := by norm_num
            rw [href]
            calc (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, (1 / (m : ℝ)) ^ k
                ≤ (1 / (m : ℝ)) * (5 / 3) := mul_le_mul_of_nonneg_left hgs (by positivity)
              _ = (5 / 3 : ℝ) / (m : ℝ) := by ring
          calc ∑ j ∈ Finset.range m, (((Nat.choose m j : ℚ) * eulerThirdNumber j : ℚ) : ℝ)
              ≤ ∑ j ∈ Finset.range m, (4 / 3 : ℝ) * (1 / (m : ℝ)) ^ (m - j) * Rmain m :=
                Finset.sum_le_sum hterm_j
            _ = (4 / 3 : ℝ) * (∑ j ∈ Finset.range m, (1 / (m : ℝ)) ^ (m - j)) * Rmain m := by
                simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            _ ≤ (4 / 3 : ℝ) * ((5 / 3 : ℝ) / (m : ℝ)) * Rmain m :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hgeom_sum (by norm_num)) hRm.le
            _ ≤ (3 / (m : ℝ)) * (1 * Rmain m) := by
                have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
                have h20 : (4 / 3 : ℝ) * ((5 / 3 : ℝ) / (m : ℝ)) ≤ 3 / (m : ℝ) := by
                  rw [show (4 / 3 : ℝ) * ((5 / 3 : ℝ) / (m : ℝ)) = (20 / 9 : ℝ) / (m : ℝ) by ring]
                  exact div_le_div_of_nonneg_right (by norm_num) hm_pos.le
                simpa [one_mul] using mul_le_mul_of_nonneg_right h20 hRm.le
            _ ≤ (3 / (m : ℝ)) * ((1 + 2 * (1 / 6 : ℝ) ^ (2 * m + 1)) * Rmain m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (by have : (0 : ℝ) ≤ 2 * (1 / 6 : ℝ) ^ (2 * m + 1) := by positivity
                        linarith) hRm.le) (by positivity)
      linarith [(hR_bounds m).2]
    have ht_low : Filter.Tendsto (fun m : ℕ => 1 - (1 / 5 : ℝ) ^ (2 * m + 1))
        Filter.atTop (nhds 1) := by
      have hp : Filter.Tendsto (fun m : ℕ => (1 / 5 : ℝ) ^ (2 * m + 1))
          Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_atTop_mono (fun m : ℕ => by dsimp; omega) Filter.tendsto_id)
      simpa using tendsto_const_nhds.sub hp
    have ht_high : Filter.Tendsto
        (fun m : ℕ => (1 + 2 * (1 / 6 : ℝ) ^ (2 * m + 1)) * (1 + 3 / (m : ℝ)))
        Filter.atTop (nhds 1) := by
      have hp : Filter.Tendsto (fun m : ℕ => 2 * (1 / 6 : ℝ) ^ (2 * m + 1))
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num)).comp
          (Filter.tendsto_atTop_mono (fun m : ℕ => (by omega : m ≤ 2 * m + 1))
            Filter.tendsto_id)).const_mul 2
      have hm : Filter.Tendsto (fun m : ℕ => (3 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h11 := ((tendsto_const_nhds (x := (1 : ℝ))).add hp).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add hm)
      simpa using h11
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low ht_high
      (Filter.Eventually.of_forall hlow)
      ((Filter.eventually_ge_atTop 1).mono hhigh)
  -- Step 3: ((2/3)^m * Rmain m) / kotesovecAsymptotic m = Stirling.stirlingSeq (2 * m) / √π → 1!
  have hratio2 : Filter.Tendsto
      (fun m : ℕ => ((2 / 3 : ℝ) ^ m * Rmain m) / kotesovecAsymptotic m)
      Filter.atTop (nhds 1) := by
    have hst : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi)
        Filter.atTop (nhds 1) := by
      have hsub : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun m : ℕ => (by omega : m ≤ 2 * m)) Filter.tendsto_id
      have h1 := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hsub).div_const (Real.sqrt Real.pi)
      rwa [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h1
    refine hst.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm => ?_)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    simp only [Stirling.stirlingSeq, Rmain, kotesovecAsymptotic]
    have hsq_4m : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (2 * (m : ℝ)) = 2 ^ 2 * (m : ℝ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h2m_pow : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
        (2 : ℝ) ^ (2 * m) * (m : ℝ) ^ (2 * m) / Real.exp (2 * (m : ℝ)) := by
      rw [div_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← Real.exp_nat_mul, Nat.cast_mul,
        Nat.cast_ofNat, mul_one]
    have h9_eq : (9 : ℝ) ^ m = (3 : ℝ) ^ m * (3 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    have h2_3m2 : (2 : ℝ) ^ (3 * m + 2) = 4 * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m) := by
      rw [show 3 * m + 2 = 2 + m + 2 * m by omega, pow_add, pow_add]; norm_num
    have hpi_split : Real.pi ^ (2 * m + 1) = Real.pi ^ (2 * m) * (Real.sqrt Real.pi * Real.sqrt
      Real.pi) := by
      rw [pow_succ, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq_4m, h2m_pow, div_pow (2 : ℝ) 3 m, h9_eq, h2_3m2, hpi_split]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_m : Real.pi ^ (2 * m) ≠ 0 := (pow_pos Real.pi_pos _).ne'
    have he2m : Real.exp (2 * (m : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hm2m : (m : ℝ) ^ (2 * m) ≠ 0 := (pow_pos hm_pos _).ne'
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have h22m : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hs3, hsm, hspi, hpi_m, he2m, hm2m, h2m, h22m, h3m]; norm_num
  have hprod := hratio1.mul hratio2
  rw [mul_one] at hprod
  refine hprod.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm => ?_)
  have h23m : (2 / 3 : ℝ) ^ m ≠ 0 := by positivity
  have hRm : Rmain m ≠ 0 := by simp only [Rmain]; positivity
  have hkot : kotesovecAsymptotic m ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    simp only [kotesovecAsymptotic]; positivity
  field_simp [h23m, hRm, hkot]
/-! ### Exact integrality, `2^m`-divisibility, shifted Gauss congruences, and Dwork integrality -/

private lemma bala_partial_sum_exp_decomp (K : ℕ) :
    ∃ (S : ℕ) (lam : ℕ → ℤ),
      ∀ m : ℕ,
        (m.factorial : ℚ) * PowerSeries.coeff m (∑ n ∈ Finset.range K, balaSummand n) =
          ∑ c ∈ Finset.range S, (lam c : ℚ) * ((c : ℚ) ^ m) := by
  -- Every finite sum of Z-linear combinations of exp(c X) has this form!
  have hterm : ∀ n : ℕ, ∃ (S : ℕ) (lam : ℕ → ℤ),
      balaSummand n = ∑ c ∈ Finset.range S, (lam c : ℚ) • (PowerSeries.exp ℚ ^ c) := by
    intro n
    have hprod : ∀ d : ℕ, ∃ (S : ℕ) (lam : ℕ → ℤ),
        (∏ k ∈ Finset.range d, (1 - PowerSeries.exp ℚ ^ (2 * k + 1))) =
          ∑ c ∈ Finset.range S, (lam c : ℚ) • (PowerSeries.exp ℚ ^ c) := by
      intro d
      induction d with
      | zero =>
        refine ⟨1, fun _ => 1, by simp⟩
      | succ d ih =>
        obtain ⟨S, lam, hlam⟩ := ih
        refine ⟨S + (2 * d + 1), fun c =>
          (if c < S then lam c else 0) -
            (if 2 * d + 1 ≤ c ∧ c < S + (2 * d + 1) then lam (c - (2 * d + 1)) else 0), ?_⟩
        rw [Finset.prod_range_succ, hlam, mul_sub, mul_one]
        simp_rw [sub_eq_add_neg, Int.cast_add, Int.cast_neg, add_smul, neg_smul,
          Finset.sum_add_distrib, Finset.sum_neg_distrib]
        congr 1
        · rw [← Finset.sum_subset (Finset.range_mono (by omega : S ≤ S + (2 * d + 1)))]
          · exact Finset.sum_congr rfl fun c hc => by simp [Finset.mem_range.mp hc]
          · intro c _ hnc; simp [show ¬ c < S by have := Finset.mem_range.not.mp hnc; omega]
        · congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_bij_ne_zero (fun c _ _ => c + (2 * d + 1)) ?_ ?_ ?_ ?_
          · intro c hc _; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hc; omega)
          · intro c1 _ _ c2 _ _ h; omega
          · intro b hb hne
            have hb' := Finset.mem_range.mp hb
            have hge : 2 * d + 1 ≤ b := by
              by_contra hlt; apply hne; simp [hlt]
            refine ⟨b - (2 * d + 1), Finset.mem_range.mpr (by omega), ?_, by omega⟩
            intro h0; apply hne
            simp only [hge, hb', and_self, ↓reduceIte]
            rw [smul_mul_assoc, ← pow_add, show b - (2 * d + 1) + (2 * d + 1) = b by omega] at h0
            exact h0
          · intro c hc _
            have hc' := Finset.mem_range.mp hc
            simp [show 2 * d + 1 ≤ c + (2 * d + 1) by omega,
              show c + (2 * d + 1) < S + (2 * d + 1) by omega,
              ← pow_add]
    obtain ⟨S, lam, hlam⟩ := hprod n
    refine ⟨S + (n + 1), fun c =>
      if n + 1 ≤ c ∧ c < S + (n + 1) then (-1 : ℤ) ^ n * lam (c - (n + 1)) else 0, ?_⟩
    unfold balaSummand
    rw [hlam, Finset.mul_sum]
    refine Finset.sum_bij_ne_zero (fun c _ _ => c + (n + 1)) ?_ ?_ ?_ ?_
    · intro c hc _; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hc; omega)
    · intro c1 _ _ c2 _ _ h; omega
    · intro b _ hne
      by_cases hcond : n + 1 ≤ b ∧ b < S + (n + 1)
      · refine ⟨b - (n + 1), Finset.mem_range.mpr (by omega), ?_, by omega⟩
        intro h0; apply hne
        simp only [hcond, and_self, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one]
        ext r
        have hr := congrArg (PowerSeries.coeff r) h0
        rw [mul_smul_comm, mul_assoc, ← pow_add,
          show n + 1 + (b - (n + 1)) = b by omega] at hr
        have hsign : ∀ G : PowerSeries ℚ, (-1 : PowerSeries ℚ) ^ n * G = ((-1 : ℚ) ^ n) • G :=
          fun G => by
            ext k
            have hc1 : (-1 : PowerSeries ℚ) ^ n = PowerSeries.C ((-1 : ℚ) ^ n) := by
              rw [map_pow, map_neg, map_one]
            rw [hc1, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul]
        rw [hsign, smul_smul] at hr
        simp only [PowerSeries.coeff_smul, smul_eq_mul, map_zero] at hr ⊢
        linarith
      · exfalso; apply hne
        dsimp only; rw [if_neg hcond, Int.cast_zero, zero_smul]
    · intro c hc _
      have hc' := Finset.mem_range.mp hc
      simp only [show n + 1 ≤ c + (n + 1) by omega, show c + (n + 1) < S + (n + 1) by omega,
        and_self, ↓reduceIte, Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
      have hc1 : (-1 : PowerSeries ℚ) ^ n = PowerSeries.C ((-1 : ℚ) ^ n) := by
        rw [map_pow, map_neg, map_one]
      rw [mul_smul_comm, mul_assoc, ← pow_add, add_comm (n + 1) c, hc1]
      ext r; simp only [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul]; ring
  choose Sn lamn hlamn using hterm
  set S : ℕ := 1 + ∑ n ∈ Finset.range K, Sn n
  refine ⟨S, fun c => ∑ n ∈ Finset.range K, if c < Sn n then lamn n c else 0, fun m => ?_⟩
  have hS_ge : ∀ n ∈ Finset.range K, Sn n ≤ S := fun n hn => by
    have : Sn n ≤ ∑ k ∈ Finset.range K, Sn k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
    omega
  have hsum_eq :
      ∑ n ∈ Finset.range K, balaSummand n =
        ∑ c ∈ Finset.range S,
          ((∑ n ∈ Finset.range K, if c < Sn n then lamn n c else 0 : ℤ) : ℚ) •
            (PowerSeries.exp ℚ ^ c) := by
    have hext : ∀ n ∈ Finset.range K,
        balaSummand n =
          ∑ c ∈ Finset.range S,
            ((if c < Sn n then lamn n c else 0 : ℤ) : ℚ) • (PowerSeries.exp ℚ ^ c) :=
      fun n hn => by
        rw [hlamn n, ← Finset.sum_subset (Finset.range_mono (hS_ge n hn))]
        · exact Finset.sum_congr rfl fun c hc => by simp [Finset.mem_range.mp hc]
        · intro c _ hnc
          simp [show ¬ c < Sn n by have := Finset.mem_range.not.mp hnc; omega]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by simp [Int.cast_sum, Finset.sum_smul]
  rw [hsum_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.exp_pow_eq_rescale_exp,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [show (algebraMap ℚ ℚ) = RingHom.id ℚ from rfl]
  simp only [RingHom.id_apply]
  field_simp [hmf]

/-- **Theorem 4c (Integrality, strict positivity, and `2^m`-divisibility of OEIS A209832)**:
for every `m : ℕ`, `a(m) = (aℤ(m) : ℚ)` with `aℤ(m) > 0` and `2^m ∣ aℤ(m)`. -/
theorem a209832_int_pos_and_two_pow_dvd (m : ℕ) :
    a209832 m = (a209832Int m : ℚ) ∧ 0 < a209832Int m ∧ (2 : ℤ) ^ m ∣ a209832Int m := by
  -- 1. Integrality from bala_partial_sum_exp_decomp (m + 1)
  obtain ⟨S, lam, hlam⟩ := bala_partial_sum_exp_decomp (m + 1)
  have hint : ∃ z : ℤ, a209832 m = (z : ℚ) :=
    ⟨∑ c ∈ Finset.range S, lam c * (c : ℤ) ^ m, by
      unfold a209832; rw [hlam m]; push_cast; rfl⟩
  obtain ⟨z, hz⟩ := hint
  have ha_eq : a209832Int m = z := by unfold a209832Int; rw [hz]; exact Rat.num_intCast z
  have hcast : a209832 m = (a209832Int m : ℚ) := by rw [ha_eq, hz]
  -- 2. Strict positivity from a209832_eq_eulerThird_sum + eulerThirdNumber_glaisher
  have hpos_q : 0 < a209832 m := by
    rw [a209832_eq_eulerThird_sum]
    refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ => ?_) ⟨0, by simp, ?_⟩)
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [eulerThirdNumber_glaisher.1]; norm_num
      · obtain ⟨H', hH', heq⟩ := eulerThirdNumber_glaisher.2 j hj
        rw [heq]; positivity
    · simp [eulerThirdNumber_glaisher.1]
  have hpos_z : 0 < a209832Int m := by rw [hcast] at hpos_q; exact_mod_cast hpos_q
  -- 3. 2^m ∣ aℤ(m) from 3^m * aℤ(m) = 2^m * (∑_{j ≤ m} C(m, j) R_j) in ℤ and gcd(2^m, 3^m) = 1!
  have hR_int : ∀ j : ℕ, ∃ r : ℤ, eulerThirdNumber j = (r : ℚ) := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨1, by simp [eulerThirdNumber_glaisher.1]⟩
    · obtain ⟨H', _, heq⟩ := eulerThirdNumber_glaisher.2 j hj
      exact ⟨2 * (H' : ℤ), by rw [heq]; push_cast; rfl⟩
  choose Rz hRz using hR_int
  have h3a : (3 : ℤ) ^ m * a209832Int m =
      (2 : ℤ) ^ m * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) * Rz j := by
    have hq := a209832_eq_eulerThird_sum m
    rw [hcast, div_pow] at hq
    simp_rw [hRz] at hq
    have h3 : (3 : ℚ) ^ m ≠ 0 := by positivity
    have hq' : (3 : ℚ) ^ m * (a209832Int m : ℚ) =
        (2 : ℚ) ^ m * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * (Rz j : ℚ) := by
      field_simp [h3] at hq ⊢; linear_combination hq
    exact_mod_cast hq'
  have hdvd3 : (2 : ℤ) ^ m ∣ (3 : ℤ) ^ m * a209832Int m := ⟨_, h3a⟩
  have hcop : IsCoprime ((2 : ℤ) ^ m) ((3 : ℤ) ^ m) :=
    (show IsCoprime (2 : ℤ) (3 : ℤ) from ⟨-1, 1, by norm_num⟩).pow
  exact ⟨hcast, hpos_z, hcop.dvd_of_dvd_mul_left hdvd3⟩

private lemma nat_pow_ge_self_of_prime {p : ℕ} (hp : Nat.Prime p) (r : ℕ) (hr : 1 ≤ r) :
    r ≤ p ^ (r - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  calc k + 1 ≤ 2 ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
    _ ≤ p ^ k := Nat.pow_le_pow_left hp2 k

/-- **Theorem 4d (Unconditional all-prime shifted Gauss supercongruences for OEIS A209832)**:
for every prime `p ≥ 2` (including `p = 2` and `p = 3`), every shift `i ≥ 0`, every `n ≥ 1`, and
every `r ≥ 1`, `aℤ(i + n p^r) ≡ aℤ(i + n p^{r-1}) (mod p^r)`. -/
theorem a209832_shifted_gauss_congruence {p : ℕ} (hp : Nat.Prime p) (i : ℕ) {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (p : ℤ) ^ r ∣ a209832Int (i + n * p ^ r) - a209832Int (i + n * p ^ (r - 1)) := by
  set M1 : ℕ := i + n * p ^ r
  set M0 : ℕ := i + n * p ^ (r - 1)
  have hM0_le : M0 ≤ M1 := by
    have : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
    dsimp only [M0, M1]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left n this) i
  obtain ⟨S, lam, hlam⟩ := bala_partial_sum_exp_decomp (M1 + 1)
  have heval : ∀ M : ℕ, M ≤ M1 →
      a209832Int M = ∑ c ∈ Finset.range S, lam c * (c : ℤ) ^ M := fun M hM => by
    have h1 := a209832_truncation_stable M (by omega : M + 1 ≤ M1 + 1)
    rw [hlam M, (a209832_int_pos_and_two_pow_dvd M).1] at h1
    exact_mod_cast h1.symm
  rw [heval M1 le_rfl, heval M0 hM0_le, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun c _ => ?_
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ (lam c)
  suffices hnat : c ^ M1 ≡ c ^ M0 [MOD p ^ r] by
    exact (Int.modEq_iff_dvd.mp (by exact_mod_cast hnat.symm))
  by_cases hpc : p ∣ c
  · have hr_le : r ≤ M0 := by
      have h1 := nat_pow_ge_self_of_prime hp r hr
      have h2 : p ^ (r - 1) ≤ n * p ^ (r - 1) := Nat.le_mul_of_pos_left _ hn
      omega
    have hd0 : p ^ r ∣ c ^ M0 :=
      (pow_dvd_pow_of_dvd hpc r).trans (Nat.pow_dvd_pow c hr_le)
    have hd1 : p ^ r ∣ c ^ M1 :=
      (pow_dvd_pow_of_dvd hpc r).trans (Nat.pow_dvd_pow c (hr_le.trans hM0_le))
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd1, Nat.mod_eq_zero_of_dvd hd0]
  · have hcop : Nat.Coprime c (p ^ r) := (hp.coprime_iff_not_dvd.mpr hpc).symm.pow_right r
    have htot : Nat.totient (p ^ r) = p ^ (r - 1) * (p - 1) := Nat.totient_prime_pow hp hr
    have hdiff : M1 = M0 + n * Nat.totient (p ^ r) := by
      dsimp only [M1, M0]
      rw [htot, show p ^ r = p ^ (r - 1) * p by
        rw [← pow_succ, show r - 1 + 1 = r by omega]]
      rw [add_assoc]; congr 1
      have h1p : 1 + (p - 1) = p := by have := hp.one_le; omega
      calc n * (p ^ (r - 1) * p)
          = (n * p ^ (r - 1)) * (1 + (p - 1)) := by rw [h1p, mul_assoc]
        _ = n * p ^ (r - 1) + n * (p ^ (r - 1) * (p - 1)) := by
          rw [mul_add, mul_one, mul_assoc]
    have heuler : c ^ Nat.totient (p ^ r) ≡ 1 [MOD p ^ r] := Nat.ModEq.pow_totient hcop
    rw [hdiff, pow_add, mul_comm n, pow_mul]
    simpa using (heuler.pow n).mul_left (c ^ M0)

/-- **Theorem 4e (Formal shifted Dwork exponential integrality)**: for every shift `i : ℕ` and
every degree `N : ℕ`, the coefficient `[X^N] exp(∑_{n ≥ 1} a(n + i) X^n / n)` is an integer. -/
theorem shiftedDworkSeries_int_coeff (i N : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff N (shiftedDworkSeries i) = (z : ℚ) := by
  obtain ⟨S, lam, hlam⟩ := bala_partial_sum_exp_decomp (N + i + 1)
  have ha_eq : ∀ n : ℕ, n ≤ N →
      a209832 (n + i) = ∑ c ∈ Finset.range S, (lam c * (c : ℤ) ^ i : ℚ) * (c : ℚ) ^ n := by
    intro n hn
    rw [← a209832_truncation_stable (n + i) (by omega : n + i + 1 ≤ N + i + 1), hlam (n + i)]
    refine Finset.sum_congr rfl fun c _ => by rw [pow_add]; push_cast; ring
  -- Truncated formal exp helper on zero-constant series:
  let fexp : PowerSeries ℚ → PowerSeries ℚ := fun g =>
    PowerSeries.mk fun m =>
      ∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℚ)) * PowerSeries.coeff m (g ^ k)
  have hfexp_add : ∀ g h : PowerSeries ℚ,
      PowerSeries.constantCoeff g = 0 → PowerSeries.constantCoeff h = 0 →
      fexp (g + h) = fexp g * fexp h := by
    intro g h hg0 hh0
    have hzero : ∀ (u : PowerSeries ℚ), PowerSeries.constantCoeff u = 0 →
        ∀ {k m : ℕ}, m < k → PowerSeries.coeff m (u ^ k) = 0 := fun u hu _ _ hmk => by
      simpa using coeff_eq_zero_of_prod_constantCoeff_zero (fun _ => u) (fun _ => hu) hmk
    ext m
    simp only [fexp, PowerSeries.coeff_mk]
    conv_lhs =>
      simp only [Commute.add_pow (Commute.all g h), map_sum, Finset.mul_sum]
    conv_rhs =>
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
    -- Expand product of sums on RHS over pairs (a, b) with a + b ≤ m
    have hlhs :
        ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1),
            (1 / (k.factorial : ℚ)) *
              PowerSeries.coeff m (g ^ a * h ^ (k - a) * (Nat.choose k a : PowerSeries ℚ)) =
          ∑ ab ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m),
            (1 / (ab.1.factorial : ℚ)) * (1 / (ab.2.factorial : ℚ)) *
              PowerSeries.coeff m (g ^ ab.1 * h ^ ab.2) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun ka _ => (ka.2, ka.1 - ka.2)) ?_ ?_ ?_ ?_
      · intro ⟨k, a⟩ hka
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
          Finset.mem_product] at hka ⊢
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro ⟨k1, a1⟩ h1 ⟨k2, a2⟩ h2 heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
        dsimp only at heq
        obtain ⟨rfl, hsub⟩ := Prod.mk.inj heq
        have hk : k1 = k2 := by omega
        subst hk; rfl
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        refine ⟨⟨a + b, a⟩, ?_, by simp⟩
        simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
      · intro ⟨k, a⟩ hka
        simp only [Finset.mem_sigma, Finset.mem_range] at hka
        have hak : a ≤ k := by omega
        have hch : (Nat.choose k a : ℚ) * (a.factorial : ℚ) * ((k - a).factorial : ℚ) =
            (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hak
        have hcast : PowerSeries.coeff m (g ^ a * h ^ (k - a) * (Nat.choose k a : PowerSeries ℚ)) =
            (Nat.choose k a : ℚ) * PowerSeries.coeff m (g ^ a * h ^ (k - a)) := by
          rw [mul_comm _ (Nat.choose k a : PowerSeries ℚ), ← map_natCast PowerSeries.C,
            PowerSeries.coeff_C_mul]
        have haf : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
        have hbf : ((k - a).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
        have hca : (Nat.choose k a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hak).ne'
        rw [hcast, ← hch]; field_simp [haf, hbf, hca]
    rw [hlhs]
    -- Remove filter a + b ≤ m (for a + b > m, coeff m (g^a * h^b) = 0!)
    rw [Finset.sum_subset (Finset.filter_subset _ _) fun ab _ hnab => by
      have hgt : m < ab.1 + ab.2 := by
        by_contra hle; apply hnab; exact Finset.mem_filter.mpr ⟨‹_›, not_lt.mp hle⟩
      have h0 : PowerSeries.coeff m (g ^ ab.1 * h ^ ab.2) = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hs := Finset.mem_antidiagonal.mp hp
        rcases lt_or_ge p.1 ab.1 with h1 | h1
        · rw [hzero g hg0 h1, zero_mul]
        · rw [hzero h hh0 (by omega), mul_zero]
      rw [h0, mul_zero]]
    -- Expand RHS Cauchy product and swap sums!
    have hrhs :
        ∑ p ∈ Finset.antidiagonal m,
            (∑ a ∈ Finset.range (p.1 + 1),
              (1 / (a.factorial : ℚ)) * PowerSeries.coeff p.1 (g ^ a)) *
            (∑ b ∈ Finset.range (p.2 + 1),
              (1 / (b.factorial : ℚ)) * PowerSeries.coeff p.2 (h ^ b)) =
          ∑ ab ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
            (1 / (ab.1.factorial : ℚ)) * (1 / (ab.2.factorial : ℚ)) *
              PowerSeries.coeff m (g ^ ab.1 * h ^ ab.2) := by
      have hext1 : ∀ p ∈ Finset.antidiagonal m,
          (∑ a ∈ Finset.range (p.1 + 1), (1 / (a.factorial : ℚ)) * PowerSeries.coeff p.1 (g ^ a)) =
            ∑ a ∈ Finset.range (m + 1), (1 / (a.factorial : ℚ)) * PowerSeries.coeff p.1 (g ^ a) :=
        fun p hp => Finset.sum_subset (Finset.range_mono (by
          have := Finset.mem_antidiagonal.mp hp; omega)) fun a _ hna => by
          rw [hzero g hg0 (by have := Finset.mem_range.not.mp hna; omega), mul_zero]
      have hext2 : ∀ p ∈ Finset.antidiagonal m,
          (∑ b ∈ Finset.range (p.2 + 1), (1 / (b.factorial : ℚ)) * PowerSeries.coeff p.2 (h ^ b)) =
            ∑ b ∈ Finset.range (m + 1), (1 / (b.factorial : ℚ)) * PowerSeries.coeff p.2 (h ^ b) :=
        fun p hp => Finset.sum_subset (Finset.range_mono (by
          have := Finset.mem_antidiagonal.mp hp; omega)) fun b _ hnb => by
          rw [hzero h hh0 (by have := Finset.mem_range.not.mp hnb; omega), mul_zero]
      rw [Finset.sum_congr rfl fun p hp => by rw [hext1 p hp, hext2 p hp]]
      have hpr : ∀ p : ℕ × ℕ,
          (∑ a ∈ Finset.range (m + 1), (1 / (a.factorial : ℚ)) * PowerSeries.coeff p.1 (g ^ a)) *
            (∑ b ∈ Finset.range (m + 1),
              (1 / (b.factorial : ℚ)) * PowerSeries.coeff p.2 (h ^ b)) =
          ∑ ab ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
            ((1 / (ab.1.factorial : ℚ)) * PowerSeries.coeff p.1 (g ^ ab.1)) *
              ((1 / (ab.2.factorial : ℚ)) * PowerSeries.coeff p.2 (h ^ ab.2)) := fun p => by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
      simp_rw [hpr]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [PowerSeries.coeff_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hrhs]
  -- Base case: fexp (log((1 - c X)^{-1})) = (1 - c X)^{-1} = ∑_{m ≥ 0} c^m X^m ∈ ℤ⟦X⟧!
  let logInv : ℕ → PowerSeries ℚ := fun c =>
    PowerSeries.mk fun n => if n = 0 then 0 else (c : ℚ) ^ n / (n : ℚ)
  have hfexp_log : ∀ c : ℕ, fexp (logInv c) = PowerSeries.mk fun m => (c : ℚ) ^ m := by
    intro c
    have hzero : ∀ {k m : ℕ}, m < k → PowerSeries.coeff m (logInv c ^ k) = 0 := fun hmk => by
      simpa using coeff_eq_zero_of_prod_constantCoeff_zero (fun _ => logInv c)
        (fun _ => by simp [logInv]) hmk
    have hd_log : PowerSeries.derivative ℚ (logInv c) =
        PowerSeries.mk fun m => (c : ℚ) ^ (m + 1) := by
      ext m
      simp only [PowerSeries.coeff_derivative, logInv, PowerSeries.coeff_mk,
        Nat.add_one_ne_zero, ↓reduceIte]
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hm1]; push_cast; ring
    have hd_fexp : PowerSeries.derivative ℚ (fexp (logInv c)) =
        fexp (logInv c) * PowerSeries.derivative ℚ (logInv c) := by
      ext m
      rw [PowerSeries.coeff_derivative]
      simp only [fexp, PowerSeries.coeff_mk]
      rw [Finset.sum_mul, Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, PowerSeries.coeff_one,
        Nat.add_one_ne_zero, ↓reduceIte, one_mul, zero_mul, add_zero]
      have hterm : ∀ k : ℕ,
          1 / ((k + 1).factorial : ℚ) * PowerSeries.coeff (m + 1) (logInv c ^ (k + 1)) *
              ((m : ℚ) + 1) =
            (1 / (k.factorial : ℚ)) *
              PowerSeries.coeff m (logInv c ^ k * PowerSeries.derivative ℚ (logInv c)) :=
        fun k => by
          have hdk : PowerSeries.derivative ℚ (logInv c ^ (k + 1)) =
              ((k + 1 : ℕ) : ℚ) • (logInv c ^ k * PowerSeries.derivative ℚ (logInv c)) := by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ (logInv c) (k + 1), Derivation.leibniz (PowerSeries.derivative ℚ), ih]
              ext r; simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]
              have hcomm : ((k + 1 : ℕ) : ℚ) •
                  (logInv c ^ k * PowerSeries.derivative ℚ (logInv c)) * logInv c =
                  ((k + 1 : ℕ) : ℚ) •
                    (logInv c ^ (k + 1) * PowerSeries.derivative ℚ (logInv c)) := by
                rw [smul_mul_assoc, pow_succ]; congr 1; ring
              have hcr : PowerSeries.coeff r
                  ((logInv c ^ k * PowerSeries.derivative ℚ (logInv c)) * logInv c) =
                  PowerSeries.coeff r
                    (logInv c ^ (k + 1) * PowerSeries.derivative ℚ (logInv c)) :=
                congrArg (PowerSeries.coeff r) (by rw [pow_succ]; ring)
              rw [mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul, mul_comm (logInv c), hcr]
              push_cast; ring
          have hc := congrArg (PowerSeries.coeff m) hdk
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_eq_mul] at hc
          have h1 : PowerSeries.coeff (m + 1) (logInv c ^ (k + 1)) * ((m : ℚ) + 1) =
              ((k : ℚ) + 1) *
                PowerSeries.coeff m (logInv c ^ k * PowerSeries.derivative ℚ (logInv c)) := by
            push_cast at hc; simpa [add_comm] using hc
          rw [mul_assoc, h1, Nat.factorial_succ]
          have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
          have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          push_cast; field_simp [hk1, hkf]
      simp_rw [hterm, PowerSeries.coeff_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hs := Finset.mem_antidiagonal.mp hp
      simp only [PowerSeries.coeff_mk, Finset.sum_mul]
      simp_rw [mul_assoc]
      refine (Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ m + 1))
        fun k _ hnk => ?_).symm
      have hk : p.1 < k := by have := Finset.mem_range.not.mp hnk; omega
      rw [hzero hk, zero_mul, mul_zero]
    -- Solve recurrence for coeff m (fexp (logInv c)) = c^m!
    ext m
    conv_rhs => rw [PowerSeries.coeff_mk]
    suffices hcm : ∀ q : ℕ, PowerSeries.coeff q (fexp (logInv c)) = (c : ℚ) ^ q from hcm m
    clear m; intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | m
      · simp [fexp]
      · have hc := congrArg (PowerSeries.coeff m) hd_fexp
        rw [PowerSeries.coeff_derivative, hd_log, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
        have hsum :
            ∑ r ∈ Finset.range (m + 1),
                PowerSeries.coeff r (fexp (logInv c)) *
                  PowerSeries.coeff (m - r) (PowerSeries.mk fun k => (c : ℚ) ^ (k + 1)) =
              ((m : ℚ) + 1) * (c : ℚ) ^ (m + 1) := by
          have hcon : ∀ r ∈ Finset.range (m + 1),
              PowerSeries.coeff r (fexp (logInv c)) *
                PowerSeries.coeff (m - r) (PowerSeries.mk fun k => (c : ℚ) ^ (k + 1)) =
              (c : ℚ) ^ (m + 1) := fun r hr => by
            have hrm : r ≤ m := by have := Finset.mem_range.mp hr; omega
            have hir : PowerSeries.coeff r (fexp (logInv c)) = (c : ℚ) ^ r := ih r (by omega)
            rw [hir, PowerSeries.coeff_mk, ← pow_add,
              show r + (m - r + 1) = m + 1 by omega]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
        rw [hsum] at hc
        have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
        exact mul_right_cancel₀ hm1 (by linarith)
  have hfexp_int_smul : ∀ (a : ℤ) (c : ℕ),
      ∃ F : PowerSeries ℤ,
        fexp ((a : ℚ) • logInv c) = PowerSeries.map (Int.castRingHom ℚ) F := by
    intro a c
    have hnat : ∀ d : ℕ, fexp ((d : ℚ) • logInv c) = (fexp (logInv c)) ^ d := fun d => by
      induction d with
      | zero =>
        ext m; rw [pow_zero, PowerSeries.coeff_one, Nat.cast_zero, zero_smul]
        simp only [fexp, PowerSeries.coeff_mk]
        rcases m with _ | m
        · simp
        · rw [if_neg (Nat.succ_ne_zero m)]
          refine Finset.sum_eq_zero fun k _ => ?_
          rcases k with _ | k <;> simp [PowerSeries.coeff_one]
      | succ d ih =>
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
          hfexp_add _ _ (by simp [logInv]) (by simp [logInv]), ih, pow_succ]
    obtain ⟨d, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · refine ⟨(PowerSeries.mk fun m => (c : ℤ) ^ m) ^ d, ?_⟩
      rw [Int.cast_natCast, hnat d, hfexp_log c, map_pow]
      congr 1; ext m; simp
    · refine ⟨(1 - PowerSeries.C (c : ℤ) * PowerSeries.X) ^ d, ?_⟩
      have hmul := hfexp_add ((d : ℚ) • logInv c) ((-(d : ℚ)) • logInv c)
        (by simp [logInv]) (by simp [logInv])
      rw [← add_smul, add_neg_cancel, zero_smul] at hmul
      have hf0 : fexp 0 = 1 := by
        ext m; rw [PowerSeries.coeff_one]
        simp only [fexp, PowerSeries.coeff_mk]
        rcases m with _ | m
        · simp
        · rw [if_neg (Nat.succ_ne_zero m)]
          refine Finset.sum_eq_zero fun k _ => ?_
          rcases k with _ | k <;> simp [PowerSeries.coeff_one]
      have hgeom_inv :
          fexp (logInv c) * (1 - PowerSeries.C (c : ℚ) * PowerSeries.X) = 1 := by
        rw [hfexp_log c]
        ext m
        rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one]
        rcases m with _ | m
        · simp
        · rw [show (PowerSeries.mk fun m => (c : ℚ) ^ m) *
              (PowerSeries.C (c : ℚ) * PowerSeries.X) =
              PowerSeries.X * (PowerSeries.C (c : ℚ) *
                PowerSeries.mk fun m => (c : ℚ) ^ m) by ring,
            PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
            PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero m), pow_succ']; ring
      have hinv_d :
          fexp ((d : ℚ) • logInv c) * (1 - PowerSeries.C (c : ℚ) * PowerSeries.X) ^ d = 1 := by
        rw [hnat d, ← mul_pow, hgeom_inv, one_pow]
      rw [hf0] at hmul
      have hcc : PowerSeries.constantCoeff (fexp ((d : ℚ) • logInv c)) ≠ 0 := by
        rw [hnat d, map_pow, hfexp_log c, ← PowerSeries.coeff_zero_eq_constantCoeff]; simp
      have heq : fexp ((-(d : ℚ)) • logInv c) =
          (1 - PowerSeries.C (c : ℚ) * PowerSeries.X) ^ d :=
        mul_left_cancel₀ (a := fexp ((d : ℚ) • logInv c))
          (fun h0 => hcc (by rw [h0]; exact map_zero _))
          (by rw [← hmul, hinv_d])
      rw [Int.cast_neg, Int.cast_natCast, heq, map_pow]
      congr 1; ext m; simp [PowerSeries.coeff_one]
  -- Sum over c ∈ Finset.range S: fexp (∑_c (lam c * c^i) • logInv c) ∈ ℤ⟦X⟧!
  have hfexp_sum : ∀ T : ℕ, ∃ F : PowerSeries ℤ,
      fexp (∑ c ∈ Finset.range T, ((lam c * (c : ℤ) ^ i : ℤ) : ℚ) • logInv c) =
        PowerSeries.map (Int.castRingHom ℚ) F := by
    intro T
    induction T with
    | zero =>
      refine ⟨1, ?_⟩
      ext m; rw [map_one, PowerSeries.coeff_one, Finset.sum_range_zero]
      simp only [fexp, PowerSeries.coeff_mk]
      rcases m with _ | m
      · simp
      · rw [if_neg (Nat.succ_ne_zero m)]
        refine Finset.sum_eq_zero fun k _ => ?_
        rcases k with _ | k <;> simp [PowerSeries.coeff_one]
    | succ T ih =>
      obtain ⟨F1, hF1⟩ := ih
      obtain ⟨F2, hF2⟩ := hfexp_int_smul (lam T * (T : ℤ) ^ i) T
      refine ⟨F1 * F2, ?_⟩
      rw [Finset.sum_range_succ, hfexp_add _ _ (by simp [map_sum, logInv]) (by simp [logInv]),
        hF1, hF2, map_mul]
  obtain ⟨F, hF⟩ := hfexp_sum S
  refine ⟨PowerSeries.coeff N F, ?_⟩
  -- Up to degree N, shiftedDworkSeries i agrees with fexp (∑_{c < S} (lam c * c^i) • logInv c)!
  let g1 : PowerSeries ℚ :=
    PowerSeries.mk fun n => if n = 0 then 0 else a209832 (n + i) / (n : ℚ)
  let g2 : PowerSeries ℚ :=
    ∑ c ∈ Finset.range S, ((lam c * (c : ℤ) ^ i : ℤ) : ℚ) • logInv c
  have hg_agree : ∀ n ≤ N, PowerSeries.coeff n g1 = PowerSeries.coeff n g2 := fun n hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hnp
    · simp [g1, g2, map_sum, logInv]
    · simp only [g1, g2, PowerSeries.coeff_mk, hnp.ne', ↓reduceIte, ha_eq n hn, map_sum,
        PowerSeries.coeff_smul, smul_eq_mul, logInv, Finset.sum_div, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, mul_div_assoc]
  have hpow_agree : ∀ k : ℕ, ∀ n ≤ N, PowerSeries.coeff n (g1 ^ k) = PowerSeries.coeff n (g2 ^ k) :=
    fun k => by
      induction k with
      | zero => intro n _; rfl
      | succ k ih =>
        intro n hn
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hs := Finset.mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), hg_agree p.2 (by omega)]
  have hcoeff : PowerSeries.coeff N (shiftedDworkSeries i) = PowerSeries.coeff N (fexp g2) := by
    simp only [shiftedDworkSeries, fexp, PowerSeries.coeff_mk]
    exact Finset.sum_congr rfl fun k _ => by rw [hpow_agree k N le_rfl]
  rw [hcoeff, hF]; simp

/-- Concrete verification of the opening OEIS A209832 terms
`a(0) = 1`, `a(1) = 2`, `a(2) = 12`, `a(3) = 200`, `a(4) = 6576`, `a(5) = 353312`. -/
theorem a209832_initial_values :
    a209832 0 = 1 ∧ a209832 1 = 2 ∧ a209832 2 = 12 ∧
      a209832 3 = 200 ∧ a209832 4 = 6576 ∧ a209832 5 = 353312 := by
  have r0 : eulerThirdNumber 0 = 1 := eulerThirdNumber_recurrence.1
  have r1 : eulerThirdNumber 1 = 2 := by
    rw [eulerThirdNumber_recurrence.2 0]; simp [r0]
  have r2 : eulerThirdNumber 2 = 22 := by
    rw [eulerThirdNumber_recurrence.2 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [r0, r1]; norm_num [Nat.choose]
  have r3 : eulerThirdNumber 3 = 602 := by
    rw [eulerThirdNumber_recurrence.2 2]
    iterate 3 rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, r0, r1, r2]; norm_num [Nat.choose]
  have r4 : eulerThirdNumber 4 = 30742 := by
    rw [eulerThirdNumber_recurrence.2 3]
    iterate 4 rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, r0, r1, r2, r3]; norm_num [Nat.choose]
  have r5 : eulerThirdNumber 5 = 2523002 := by
    rw [eulerThirdNumber_recurrence.2 4]
    iterate 5 rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, r0, r1, r2, r3, r4]; norm_num [Nat.choose]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a209832_eq_eulerThird_sum 0]; simp [r0]
  · rw [a209832_eq_eulerThird_sum 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [r0, r1]; norm_num [Nat.choose]
  · rw [a209832_eq_eulerThird_sum 2]
    iterate 3 rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, r0, r1, r2]; norm_num [Nat.choose]
  · rw [a209832_eq_eulerThird_sum 3]
    iterate 4 rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, r0, r1, r2, r3]; norm_num [Nat.choose]
  · rw [a209832_eq_eulerThird_sum 4]
    iterate 5 rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, r0, r1, r2, r3, r4]; norm_num [Nat.choose]
  · rw [a209832_eq_eulerThird_sum 5]
    iterate 6 rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, r0, r1, r2, r3, r4, r5]; norm_num [Nat.choose]

end OeisA209832

end
