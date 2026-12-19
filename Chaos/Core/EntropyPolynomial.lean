module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Convert

@[expose] public section

/-!
# Complex polynomial paths and weighted degrees

The weighted Ornstein–Uhlenbeck equation bounds the weight of each monomial.
The diagonal term determines the weight of a maximal monomial, since taking
two partial derivatives strictly lowers weight.

Agent-ID: codex-4db8 · #1203
-/

open MvPolynomial

namespace Chaos.Core.Entropy

variable {n d : ℕ} {w : Fin n → ℕ} {P : MvPolynomial (Fin n) ℂ}

/-- Differentiate a complex polynomial along a real parameter, coordinate by coordinate. -/
theorem hasDerivAt_eval (P : MvPolynomial (Fin n) ℂ) {z : ℝ → Fin n → ℂ}
    {z' : Fin n → ℂ} {t : ℝ} (hz : ∀ i, HasDerivAt (fun s ↦ z s i) (z' i) t) :
    HasDerivAt (fun s ↦ eval (z s) P) (∑ i, eval (z t) (pderiv i P) * z' i) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
    convert hp.mul (hz i) using 1
    rw [Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [pderiv_X_of_ne (Ne.symm hji)]
      · simp

/-- All monomials with nonzero coefficient have weighted degree at most `d`. -/
def WDeg (w : Fin n → ℕ) (d : ℕ) (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ m ∈ P.support, ∑ i, w i * m i ≤ d

private lemma weight_add_single (w : Fin n → ℕ) (m : Fin n →₀ ℕ) (i : Fin n) :
    ∑ j, w j * (m + Finsupp.single i 1 : Fin n →₀ ℕ) j = (∑ j, w j * m j) + w i := by
  simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · simp

private lemma mem_of_mem_pderiv {i : Fin n} {m : Fin n →₀ ℕ}
    (hm : m ∈ (pderiv i P).support) : m + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff, coeff_pderiv] at hm
  exact mem_support_iff.mpr (left_ne_zero_of_mul hm)

/-- Taking a partial derivative removes the weight of that variable. -/
theorem WDeg.pderiv (h : WDeg w d P) (i : Fin n) :
    WDeg w (d - w i) (MvPolynomial.pderiv i P) := by
  intro m hm
  have hb := h _ (mem_of_mem_pderiv hm)
  rw [weight_add_single] at hb
  omega

/-- No variable whose weight exceeds the bound can contribute. -/
theorem WDeg.pderiv_eq_zero (h : WDeg w d P) {i : Fin n} (hi : d < w i) :
    MvPolynomial.pderiv i P = 0 := by
  ext m
  change (MvPolynomial.pderiv i P).coeff m = 0
  by_contra hm
  have hb := h _ (mem_of_mem_pderiv (mem_support_iff.mpr hm))
  rw [weight_add_single] at hb
  omega

private lemma coeff_euler (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) (i : Fin n) :
    (X i * pderiv i P).coeff m = (m i : ℂ) * P.coeff m := by
  rw [coeff_X_mul']
  split_ifs with hi
  · have hpos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos),
      Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hpos, Nat.cast_one,
      sub_add_cancel, mul_comm]
  · simp [Finsupp.notMem_support_iff.mp hi]

/-- Every solution of the weighted Ornstein–Uhlenbeck eigenvalue equation has
weighted degree at most its eigenvalue. -/
theorem wDeg_of_eigen (hw : ∀ i, 0 < w i)
    (he : ∑ i, C (w i : ℂ) * (X i * pderiv i P - pderiv i (pderiv i P)) =
      C (d : ℂ) * P) : WDeg w d P := by
  intro m hm
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image P.support
    (fun s ↦ ∑ i, w i * s i) ⟨m, hm⟩
  have hzero (i : Fin n) : (pderiv i (pderiv i P)).coeff k = 0 := by
    by_contra hne
    have hh := hmax _ (mem_of_mem_pderiv (mem_of_mem_pderiv (mem_support_iff.mpr hne)))
    rw [weight_add_single, weight_add_single] at hh
    have := hw i
    omega
  have h := congrArg (fun Q : MvPolynomial (Fin n) ℂ ↦ Q.coeff k) he
  simp only [coeff_sum, coeff_C_mul, coeff_sub, coeff_euler, hzero, sub_zero,
    ← mul_assoc, ← Finset.sum_mul] at h
  have hk' : ∑ i, w i * k i = d := by
    exact_mod_cast mul_right_cancel₀ (mem_support_iff.mp hk) h
  exact (hmax _ hm).trans_eq hk'

/-- A fixed real polynomial dominates the scaled evaluations for all large scales. -/
theorem WDeg.exists_eval_bound (h : WDeg w d P) :
    ∃ Q : MvPolynomial (Fin n) ℝ, ∀ q : ℝ, 1 ≤ q → ∀ (z : Fin n → ℂ) (x : Fin n → ℝ),
      (∀ i, ‖z i‖ ≤ √(q ^ w i) * x i) → ‖eval z P‖ ≤ √(q ^ d) * eval x Q := by
  refine ⟨∑ m ∈ P.support, monomial m ‖P.coeff m‖, ?_⟩
  intro q hq z x hx
  have hs : 1 ≤ √q := Real.one_le_sqrt.mpr hq
  have hpow (k : ℕ) : √(q ^ k) = (√q) ^ k := by
    have e : ((√q) ^ k) ^ 2 = q ^ k := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (zero_le_one.trans hq)]
    rw [← e, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg q) k)]
  have hx0 (i : Fin n) : 0 ≤ x i :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hx i))
      (Real.sqrt_pos.mpr (pow_pos (zero_lt_one.trans_le hq) _))
  rw [eval_eq' z, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), norm_mul, norm_prod,
    hpow, mul_left_comm ((√q) ^ d)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    _ ≤ ∏ i, (√(q ^ w i) * x i) ^ m i := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
    _ = (√q) ^ (∑ i, w i * m i) * ∏ i, x i ^ m i := by
      simp only [hpow, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (h m hm))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx0 i) _)

end Chaos.Core.Entropy
