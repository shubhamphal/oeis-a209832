module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

@[expose] public section

namespace OeisA209832

noncomputable def balaSummand (n : ℕ) : PowerSeries ℚ :=
  (-1 : PowerSeries ℚ) ^ n * PowerSeries.exp ℚ ^ (n + 1) *
    ∏ k ∈ Finset.range n, (1 - PowerSeries.exp ℚ ^ (2 * k + 1))

noncomputable def a209832 (m : ℕ) : ℚ :=
  (m.factorial : ℚ) *
    PowerSeries.coeff m (∑ n ∈ Finset.range (m + 1), balaSummand n)

noncomputable def a209832Int (m : ℕ) : ℤ :=
  (a209832 m).num

def sFracCoeff : ℕ → ℚ
  | 0 => 0
  | k + 1 =>
    let n : ℚ := (k / 2 + 1 : ℕ)
    if k % 2 = 0 then 2 * n * (3 * n - 2) else 2 * n * (3 * n - 1)

noncomputable def sFracConvergent : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | k + 2 =>
    let prev1 := sFracConvergent (k + 1)
    let prev2 := sFracConvergent k
    let c := Polynomial.C (sFracCoeff (k + 1)) * Polynomial.X
    (prev1.1 - c * prev2.1, prev1.2 - c * prev2.2)

noncomputable def nestedSFracTail : ℕ → ℕ → PowerSeries ℚ
  | _, 0 => 1
  | k, d + 1 =>
    (1 - PowerSeries.C (sFracCoeff k) * PowerSeries.X * nestedSFracTail (k + 1) d)⁻¹

def reciprocalSFracCoeff : ℕ → ℚ
  | 0 => 0
  | k + 1 =>
    let n : ℚ := (k / 2 + 1 : ℕ)
    if k % 2 = 0 then 2 * n * (3 * n - 1) else 2 * n * (3 * n - 2)

noncomputable def reciprocalSFracConvergent : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | k + 2 =>
    let prev1 := reciprocalSFracConvergent (k + 1)
    let prev2 := reciprocalSFracConvergent k
    let c := Polynomial.C (reciprocalSFracCoeff (k + 1)) * Polynomial.X
    (prev1.1 - c * prev2.1, prev1.2 - c * prev2.2)

noncomputable def reciprocalA209832 (m : ℕ) : ℚ :=
  (m.factorial : ℚ) *
    PowerSeries.coeff m
      (PowerSeries.exp ℚ ^ 2 * ∑ n ∈ Finset.range (m + 1), balaSummand n)

def habiroBalaTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  (-1 : R) ^ n * (q : R) ^ (n + 1) * ∏ k ∈ Finset.range n, (1 - (q : R) ^ (2 * k + 1))

def habiroDoubledTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  ((q⁻¹ : Rˣ) : R) ^ (2 * n) *
    ∏ k ∈ Finset.range n, (1 - ((q⁻¹ : Rˣ) : R) ^ (4 * k + 2))

def habiroBaseDoublingRemainder {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) : R :=
  (∏ k ∈ Finset.range (N + 1), ((q : R) ^ (2 * k + 1) - 1)) *
    ∑ j ∈ Finset.range (N + 1),
      ((q⁻¹ : Rˣ) : R) ^ (N + j * (2 * N + 1)) *
        ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * r + 1))

noncomputable def doubledSummand (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (2 * n) *
    ∏ k ∈ Finset.range n,
      (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (4 * k + 2))

def psi6 (r : ℕ) : ℤ :=
  match r % 6 with
  | 1 => 1
  | 2 => 1
  | 4 => -1
  | 5 => -1
  | _ => 0

noncomputable def formalCos : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) / (n.factorial : ℚ) else 0

noncomputable def eulerThirdNumber (j : ℕ) : ℚ :=
  ((2 * j).factorial : ℚ) * PowerSeries.coeff (2 * j) (2 * formalCos - 1)⁻¹

noncomputable def dualHahnBasis (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range k,
    (Polynomial.X + Polynomial.C ((2 * j * (3 * j + 2) : ℕ) : ℚ))

noncomputable def dualHahnPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C
      ((-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ) ^ 2) * ((n - k).factorial : ℚ) *
        (2 : ℚ) ^ (n - k) * ∏ j ∈ Finset.Ico k n, (3 * (j : ℚ) + 1)) *
      dualHahnBasis k

noncomputable def momentFunctional (P : Polynomial ℚ) : ℚ :=
  P.sum fun m c => c * a209832 m

noncomputable def stieltjesWeight (y : ℝ) : ℝ :=
  4 * Real.sqrt 3 * Real.cosh (Real.pi * y) / (2 * Real.cosh (2 * Real.pi * y) + 1)

noncomputable def kotesovecAsymptotic (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (3 * m + 2) * ((3 : ℝ) ^ m * Real.sqrt 3) *
    (((m : ℝ) ^ (2 * m)) * Real.sqrt (m : ℝ)) /
    (Real.exp (2 * (m : ℝ)) * (Real.pi ^ (2 * m) * Real.sqrt Real.pi))

noncomputable def shiftedDworkSeries (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun N =>
    ∑ k ∈ Finset.range (N + 1),
      (1 / (k.factorial : ℚ)) *
        PowerSeries.coeff N
          ((PowerSeries.mk fun n => if n = 0 then 0 else a209832 (n + i) / (n : ℚ)) ^ k)
/-! ## Section 1: Universal Habiro-ring base-doubling identity -/

theorem habiro_base_doubling_finite {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), habiroBalaTerm q n) -
        (∑ n ∈ Finset.range (N + 1), habiroDoubledTerm q n) =
      habiroBaseDoublingRemainder q N := by
  sorry

theorem habiro_base_doubling_odd_root_of_unity {R : Type*} [CommRing R] (q : Rˣ) {M N : ℕ}
    (hq : (q : R) ^ (2 * M + 1) = 1) (hMN : M ≤ N) :
    ∑ n ∈ Finset.range (N + 1), habiroBalaTerm q n =
      ∑ n ∈ Finset.range (N + 1), habiroDoubledTerm q n := by
  sorry

theorem habiro_base_doubling_formal_int (q : (PowerSeries ℤ)ˣ)
    (hq : (q : PowerSeries ℤ) = 1 + PowerSeries.X) {m N : ℕ} (hm : m < N + 1) :
    PowerSeries.coeff m (∑ n ∈ Finset.range (N + 1), habiroBalaTerm q n) =
      PowerSeries.coeff m (∑ n ∈ Finset.range (N + 1), habiroDoubledTerm q n) := by
  sorry

theorem a209832_truncation_stable (m : ℕ) {K : ℕ} (hK : m + 1 ≤ K) :
    (m.factorial : ℚ) * PowerSeries.coeff m (∑ n ∈ Finset.range K, balaSummand n) =
      a209832 m := by
  sorry

theorem habiro_base_doubling_egf (m : ℕ) {K : ℕ} (hK : m + 1 ≤ K) :
    a209832 m =
      (m.factorial : ℚ) * PowerSeries.coeff m (∑ n ∈ Finset.range K, doubledSummand n) := by
  sorry

theorem rogers_false_theta_identity {p : ℝ} (hp : |p| < 1) :
    (∑' n : ℕ, p ^ n * ∏ k ∈ Finset.range n, (1 - p ^ (2 * k + 1))) =
        (∑' k : ℕ, (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1))) ∧
      (∑' k : ℕ, (-1 : ℝ) ^ k * p ^ (3 * k ^ 2 + 2 * k) * (1 + p ^ (2 * k + 1))) =
        (∑' r : ℕ, (psi6 r : ℝ) * p ^ ((r ^ 2 - 1) / 3)) := by
  sorry

theorem eulerThirdNumber_recurrence :
    eulerThirdNumber 0 = 1 ∧
      ∀ j : ℕ,
        eulerThirdNumber (j + 1) =
          -2 * ∑ k ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ (j + 1 - k) * (Nat.choose (2 * (j + 1)) (2 * k) : ℚ) *
              eulerThirdNumber k := by
  sorry

theorem a209832_eq_eulerThird_sum (m : ℕ) :
    a209832 m =
      (2 / 3 : ℚ) ^ m *
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * eulerThirdNumber j := by
  sorry

theorem eulerThirdNumber_glaisher :
    eulerThirdNumber 0 = 1 ∧
      ∀ j : ℕ, 1 ≤ j → ∃ H' : ℕ, 0 < H' ∧ eulerThirdNumber j = 2 * (H' : ℚ) := by
  sorry

theorem momentFunctional_dualHahnBasis (k : ℕ) :
    momentFunctional (dualHahnBasis k) =
      (2 : ℚ) ^ k * (k.factorial : ℚ) * ∏ j ∈ Finset.range k, (3 * (j : ℚ) + 1) := by
  sorry

theorem dualHahnPoly_three_term_recurrence (n : ℕ) :
    Polynomial.X * dualHahnPoly n =
      dualHahnPoly (n + 1) +
        Polynomial.C (sFracCoeff (2 * n) + sFracCoeff (2 * n + 1)) * dualHahnPoly n +
        (if n = 0 then 0
         else Polynomial.C (sFracCoeff (2 * n - 1) * sFracCoeff (2 * n)) *
           dualHahnPoly (n - 1)) := by
  sorry

theorem dualHahnPoly_orthogonality (n m : ℕ) :
    momentFunctional (dualHahnPoly n * dualHahnPoly m) =
      if n = m then ∏ r ∈ Finset.range (2 * n), sFracCoeff (r + 1) else 0 := by
  sorry

theorem bala_s_fraction :
    ∀ N : ℕ, 1 ≤ N →
      Polynomial.coeff (sFracConvergent N).2 0 = 1 ∧
        ∀ m : ℕ, m < N →
          PowerSeries.coeff m
            (((sFracConvergent N).1 : PowerSeries ℚ) *
              ((sFracConvergent N).2 : PowerSeries ℚ)⁻¹) = a209832 m := by
  sorry

theorem nestedSFrac_eq_convergent (N : ℕ) (hN : 1 ≤ N) :
    nestedSFracTail 1 (N - 1) =
      ((sFracConvergent N).1 : PowerSeries ℚ) * ((sFracConvergent N).2 : PowerSeries ℚ)⁻¹ := by
  sorry

theorem reciprocal_bala_s_fraction :
    ∀ N : ℕ, 1 ≤ N →
      Polynomial.coeff (reciprocalSFracConvergent N).2 0 = 1 ∧
        ∀ m : ℕ, m < N →
          PowerSeries.coeff m
            (((reciprocalSFracConvergent N).1 : PowerSeries ℚ) *
              ((reciprocalSFracConvergent N).2 : PowerSeries ℚ)⁻¹) = reciprocalA209832 m := by
  sorry

theorem hankel_det_a209832 (n : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n => a209832 (i.1 + j.1)) =
      ∏ k ∈ Finset.range (n - 1),
        (4 * ((k : ℚ) + 1) ^ 2 * (3 * ((k : ℚ) + 1) - 2) *
          (3 * ((k : ℚ) + 1) - 1)) ^ (n - 1 - k) := by
  sorry

theorem shifted_hankel_det_a209832 (n : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n => a209832 (i.1 + j.1 + 1)) =
      (2 : ℚ) ^ n *
        ∏ k ∈ Finset.range (n - 1),
          (4 * ((k : ℚ) + 1) * ((k : ℚ) + 2) * (3 * ((k : ℚ) + 1) - 1) *
            (3 * ((k : ℚ) + 1) + 1)) ^ (n - 1 - k) := by
  sorry

theorem a209832_stieltjes_integral (m : ℕ) :
    (∀ y : ℝ, 0 < y → 0 < stieltjesWeight y) ∧
      (a209832 m : ℝ) =
        ∫ y in Set.Ioi (0 : ℝ), (6 * y ^ 2 + 2 / 3) ^ m * stieltjesWeight y := by
  sorry

theorem a209832_kotesovec_asymptotic :
    Filter.Tendsto (fun m : ℕ => (a209832 m : ℝ) / kotesovecAsymptotic m)
      Filter.atTop (nhds 1) := by
  sorry

theorem a209832_int_pos_and_two_pow_dvd (m : ℕ) :
    a209832 m = (a209832Int m : ℚ) ∧ 0 < a209832Int m ∧ (2 : ℤ) ^ m ∣ a209832Int m := by
  sorry

theorem a209832_shifted_gauss_congruence {p : ℕ} (hp : Nat.Prime p) (i : ℕ) {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (p : ℤ) ^ r ∣ a209832Int (i + n * p ^ r) - a209832Int (i + n * p ^ (r - 1)) := by
  sorry

theorem shiftedDworkSeries_int_coeff (i N : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff N (shiftedDworkSeries i) = (z : ℚ) := by
  sorry

theorem a209832_initial_values :
    a209832 0 = 1 ∧ a209832 1 = 2 ∧ a209832 2 = 12 ∧
      a209832 3 = 200 ∧ a209832 4 = 6576 ∧ a209832 5 = 353312 := by
  sorry

end OeisA209832

end
