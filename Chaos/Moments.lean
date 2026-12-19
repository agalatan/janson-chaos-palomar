module

public import Chaos.MainResult
public import Chaos.Core.MomentPowers
public import Chaos.Core.MomentExcess

@[expose] public section

/-!
# Sharp real moment comparisons in every positive order

A centered Gaussian with matching second moment gives an upper bound for
absolute moments between one and two and a lower bound above two. The sign
of `p - 2` expresses both inequalities in one statement. The squared-excess
comparison holds at every positive threshold, including when the polynomial is zero.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory MvPolynomial
open ProbabilityTheory hiding stdGaussian

namespace Chaos

open Chaos.Core Chaos.Core.Moments

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ} {p : ℝ}

private lemma normal_first_abs :
    (∫ y : ℝ, |y| ∂gaussianReal 0 1) = √(2 / Real.pi) := by
  have hc : IsRealChaos 1 (X (0 : Fin 1)) := by
    constructor
    · simp
    · simp [ornsteinUhlenbeck]
  have hl := (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).hasLaw
  have h₁ : (∫ x, |x 0| ∂gaussianMeasure 1) = ∫ y : ℝ, |y| ∂gaussianReal 0 1 :=
    hl.integral_comp (f := fun y : ℝ ↦ |y|) (by fun_prop)
  have h₂ : (∫ x, x 0 ^ 2 ∂gaussianMeasure 1) = 1 :=
    (hl.integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)).trans normal_second
  simpa only [eval_X, h₁, h₂, Real.sqrt_one, mul_one] using
    (real_l1_eq_iff zero_lt_one hc).mpr (Or.inl rfl)

private lemma linear_gaussian (hF : WienerChaos 1 F) :
    HasGaussianLaw (fun x ↦ eval x F) (stdGaussian n) := by
  let a := fun i ↦ constantCoeff (pderiv i F)
  have hc (i : Fin n) : pderiv i F = C (a i) :=
    eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero (hF.pderiv i).deg)
  have hlin : (fun x ↦ eval x F) = fun x ↦ ∑ i, a i * x i := by
    funext x
    have he := congrArg (eval x) hF.eig
    simp only [ouL_apply, hc, pderiv_C, map_sum, map_mul, eval_C,
      eval_X, zero_sub, Finset.sum_neg_distrib, Nat.cast_one, one_mul, map_neg, neg_inj] at he
    simpa only [mul_comm] using he.symm
  rw [hlin]
  have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ a i * x i) (stdGaussian n) :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (X := fun i y ↦ a i * y) (by fun_prop)
  refine hind.hasGaussianLaw_fun_sum fun i ↦ ?_
  have hi := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  exact hi.hasGaussianLaw.fun_smul (a i)

private lemma linear_moment (hF : WienerChaos 1 F) (p : ℝ) :
    (∫ x, |eval x F| ^ p ∂stdGaussian n) =
      √(gaussE n (F ^ 2)) ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1 := by
  let σ := √(gaussE n (F ^ 2))
  have hs : σ ^ 2 = gaussE n (F ^ 2) := Real.sq_sqrt (by
    rw [sq]; exact gaussE_mul_self_nonneg F)
  have hm : (∫ x, eval x F ∂stdGaussian n) = 0 := by
    have he := (gaussE_isGaussianExpectation n).ouL_eq_zero F
    simpa only [hF.eig, Nat.cast_one, one_mul, map_neg, neg_eq_zero, gaussE_apply] using he
  have hv : variance (fun x ↦ eval x F) (stdGaussian n) = σ ^ 2 := by
    rw [variance_eq_integral (MvPolynomial.continuous_eval F).aemeasurable, hm, hs, gaussE_apply]
    simp only [sub_zero, map_pow]
  have hl : IdentDistrib (fun x ↦ eval x F) (fun y : ℝ ↦ σ * y)
      (stdGaussian n) (gaussianReal 0 1) := by
    refine ⟨(MvPolynomial.continuous_eval F).aemeasurable, by fun_prop, ?_⟩
    rw [(linear_gaussian hF).map_eq_gaussianReal, hm, hv, gaussianReal_map_const_mul, mul_zero,
      mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (sq_nonneg _)
  have hs₀ : 0 ≤ σ := Real.sqrt_nonneg _
  simpa only [Function.comp_apply, abs_mul, abs_of_nonneg hs₀,
    Real.mul_rpow hs₀ (abs_nonneg _), integral_const_mul, σ] using
    (hl.comp (u := fun x : ℝ ↦ |x| ^ p) (by fun_prop)).integral_eq

private lemma scale_excess {σ : ℝ} (hσ : 0 < σ) (v b : ℝ) :
    σ ^ 2 * max (v - b / σ) 0 ^ 2 = max (σ * v - b) 0 ^ 2 := by
  rw [← mul_pow, mul_max_of_nonneg _ _ hσ.le, mul_sub, mul_zero,
    mul_div_cancel₀ _ hσ.ne']

private lemma scaled_excess (hd : 0 < d) (hF : WienerChaos d F) {b : ℝ} (hb : 0 < b) :
    (∫ y, max (√(gaussE n (F ^ 2)) * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n := by
  by_cases hz : F = 0
  · simp [hz]
  let σ := √(gaussE n (F ^ 2))
  have hv := gaussE_sq_pos hz
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have h := squared_excess (hF.const_mul _) hd (normalized_moments F hv).1 (div_pos hb hσ)
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg σ)
  rw [← integral_const_mul, ← integral_const_mul] at he
  have ha (x : Fin n → ℝ) :
      σ * |eval x (C σ⁻¹ * F)| = |eval x F| := by
    rw [map_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hσ), mul_inv_cancel_left₀ hσ.ne']
  simpa only [scale_excess hσ, ha, σ] using he

/-- Squared excesses dominate those of the centered Gaussian with matching
second moment at every positive threshold. -/
theorem real_squared_excess (hd : 0 < d) (hF : IsRealChaos d F) {b : ℝ} (hb : 0 < b) :
    let σ := √(∫ x, eval x F ^ 2 ∂gaussianMeasure n)
    (∫ y, max (σ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n := by
  simpa only [gaussE_apply, map_pow, gaussianMeasure, stdGaussian] using
    scaled_excess hd (F := F) ⟨hF.1, hF.2⟩ hb

/-- For a nonzero polynomial in order at least two the squared-excess gap is
strict at each positive threshold. -/
theorem real_squared_excess_strict (hd : 1 < d) (hF : IsRealChaos d F) (hn : F ≠ 0)
    {b : ℝ} (hb : 0 < b) :
    let σ := √(∫ x, eval x F ^ 2 ∂gaussianMeasure n)
    (∫ y, max (σ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) <
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n := by
  let σ := √(gaussE n (F ^ 2))
  have hv := gaussE_sq_pos hn
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hm : WienerChaos d F := ⟨hF.1, hF.2⟩
  have h := squared_excess_strict (hm.const_mul _) hd (normalized_moments F hv).1 (div_pos hb hσ)
  have he := mul_lt_mul_of_pos_left h (pow_pos hσ 2)
  rw [← integral_const_mul, ← integral_const_mul] at he
  have ha (x : Fin n → ℝ) :
      σ * |eval x (C σ⁻¹ * F)| = |eval x F| := by
    rw [map_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hσ), mul_inv_cancel_left₀ hσ.ne']
  have hs : (∫ y, max (σ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) <
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n := by
    simpa only [scale_excess hσ, ha, σ] using he
  simpa only [σ, gaussE_apply, map_pow, gaussianMeasure, stdGaussian] using hs

private lemma compare_aux (hd : 0 < d) (hF : WienerChaos d F) (hp : 1 ≤ p) :
    let σ := √(gaussE n (F ^ 2))
    let diff := (∫ x, |eval x F| ^ p ∂stdGaussian n) -
      σ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1
    0 ≤ (p - 2) * diff ∧ (p ≠ 2 → 1 < d → F ≠ 0 → 0 < (p - 2) * diff) := by
  let σ := √(gaussE n (F ^ 2))
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hs : σ ^ 2 = gaussE n (F ^ 2) := Real.sq_sqrt (by
    rw [sq]; exact gaussE_mul_self_nonneg F)
  have hX (k : ℕ) : Integrable (fun x ↦ eval x F ^ k) (stdGaussian n) := by
    simpa only [map_pow] using integrable_eval (F ^ k)
  have hY (k : ℕ) : Integrable (fun y : ℝ ↦ (σ * y) ^ k) (gaussianReal 0 1) := by
    simpa only [mul_pow] using (integrable_pow_gaussian k).const_mul (σ ^ k)
  have hv : (∫ x, eval x F ^ 2 ∂stdGaussian n) =
      ∫ y : ℝ, (σ * y) ^ 2 ∂gaussianReal 0 1 := by
    simp only [mul_pow, integral_const_mul, normal_second, mul_one, hs, gaussE_apply, map_pow]
  have h (b : ℝ) (hb : 0 < b) : (∫ y : ℝ, max (|σ * y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n := by
    simp only [abs_mul, abs_of_nonneg hσ]
    exact scaled_excess hd hF hb
  have mX := (MvPolynomial.continuous_eval F).measurable
  have mY : Measurable (fun y : ℝ ↦ σ * y) := by fun_prop
  have hm : (∫ y : ℝ, |σ * y| ^ p ∂gaussianReal 0 1) =
      σ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1 := by
    simp only [abs_mul, abs_of_nonneg hσ, Real.mul_rpow hσ (abs_nonneg _), integral_const_mul]
  dsimp only
  rw [← hm]
  refine ⟨moment_compare hp mX mY hX hY hv h, fun hp₂ hd₂ hn ↦ ?_⟩
  apply moment_compare_strict hp hp₂ mX mY hX hY hv h
  simp only [abs_mul, abs_of_nonneg hσ, integral_const_mul, normal_first_abs]
  rw [mul_comm σ]
  exact hF.l1_lt hd₂ (gaussE_sq_pos hn)

/-- The matching Gaussian bounds all absolute moments from one through two
from above, and all moments above two from below. -/
theorem real_moment_compare (hd : 0 < d) (hF : IsRealChaos d F) (hp : 1 ≤ p) :
    let σ := √(∫ x, eval x F ^ 2 ∂gaussianMeasure n)
    0 ≤ (p - 2) * ((∫ x, |eval x F| ^ p ∂gaussianMeasure n) -
      σ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) := by
  simpa only [gaussE_apply, map_pow, gaussianMeasure, stdGaussian] using
    (compare_aux hd (F := F) ⟨hF.1, hF.2⟩ hp).1

/-- Apart from the common second moment, all comparisons are strict for a
nonzero chaos of order greater than one. -/
theorem real_moment_compare_strict (hd : 1 < d) (hF : IsRealChaos d F) (hp : 1 ≤ p)
    (hp₂ : p ≠ 2) (hn : F ≠ 0) :
    let σ := √(∫ x, eval x F ^ 2 ∂gaussianMeasure n)
    0 < (p - 2) * ((∫ x, |eval x F| ^ p ∂gaussianMeasure n) -
      σ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) := by
  simpa only [gaussE_apply, map_pow, gaussianMeasure, stdGaussian] using
    (compare_aux (d := d) (by omega) (F := F) ⟨hF.1, hF.2⟩ hp).2 hp₂ hd hn

/-- Equality in the Gaussian comparison holds exactly at the second moment,
in the first chaos, or for the zero polynomial. -/
theorem real_moment_eq_iff (hd : 0 < d) (hF : IsRealChaos d F) (hp : 1 ≤ p) :
    let σ := √(∫ x, eval x F ^ 2 ∂gaussianMeasure n)
    ((∫ x, |eval x F| ^ p ∂gaussianMeasure n) =
      σ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) ↔ p = 2 ∨ d = 1 ∨ F = 0 := by
  dsimp only
  constructor
  · intro he
    by_contra! hne
    obtain ⟨hp₂, hd₂, hn⟩ := hne
    have h := real_moment_compare_strict (by omega : 1 < d) hF hp hp₂ hn
    dsimp only at h
    rw [he, sub_self, mul_zero] at h
    exact h.false
  · rintro (rfl | rfl | rfl)
    · simp only [Real.rpow_two, sq_abs, normal_second, mul_one]
      exact (Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))).symm
    · simpa only [gaussE_apply, map_pow, gaussianMeasure, stdGaussian] using
        linear_moment (F := F) ⟨hF.1, hF.2⟩ p
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]

/-- The two directions and the equality cases, with no normalization hypothesis. -/
theorem janson_moments (hd : 0 < d) (hF : IsRealChaos d F) (hp : 1 ≤ p) :
    let σ := √(∫ x, eval x F ^ 2 ∂gaussianMeasure n)
    let M := ∫ x, |eval x F| ^ p ∂gaussianMeasure n
    let G := σ ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
    (p ≤ 2 → M ≤ G) ∧ (2 ≤ p → G ≤ M) ∧ (M = G ↔ p = 2 ∨ d = 1 ∨ F = 0) := by
  have h := real_moment_compare hd hF hp
  have he := real_moment_eq_iff hd hF hp
  dsimp only at h he ⊢
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_, he⟩
  · rcases hle.eq_or_lt with h₂ | h₂
    · exact (he.mpr (.inl h₂)).le
    exact sub_nonpos.mp (nonpos_of_mul_nonneg_right h (sub_neg.mpr h₂))
  · rcases hge.eq_or_lt with h₂ | h₂
    · exact (he.mpr (.inl h₂.symm)).ge
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr h₂))

/-- The same moment bounds for a real coefficient tensor. Cancellation is
measured by the Wick polynomial, since the tensor need not be symmetric. -/
theorem realWick_moment_compare (hd : 0 < d) (T : (Fin d → Fin n) → ℝ) (hp : 1 ≤ p) :
    let σ := √(∫ x, realWick T x ^ 2 ∂gaussianMeasure n)
    let M := ∫ x, |realWick T x| ^ p ∂gaussianMeasure n
    let G := σ ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
    (p ≤ 2 → M ≤ G) ∧ (2 ≤ p → G ≤ M) ∧ (M = G ↔ p = 2 ∨ d = 1 ∨ wickPolynomial T = 0) :=
  janson_moments hd (wickPolynomial_mem T) hp

/-- The Ornstein–Uhlenbeck eigenvalue equation alone characterizes homogeneous
real Wiener chaos: the total-degree bound holds automatically. -/
theorem isRealChaos_iff_ornsteinUhlenbeck :
    IsRealChaos d F ↔ ornsteinUhlenbeck F = -((d : MvPolynomial (Fin n) ℝ) * F) :=
  ⟨fun h ↦ h.2, fun he ↦ ⟨(WienerChaos.of_ouL he).deg, he⟩⟩

/-- The Ornstein–Uhlenbeck eigenvalue equation alone gives both Gaussian moment
directions and the complete equality criterion for every finite `p ≥ 1`. -/
theorem janson_moments_of_ornsteinUhlenbeck (hd : 0 < d)
    (he : ornsteinUhlenbeck F = -((d : MvPolynomial (Fin n) ℝ) * F)) (hp : 1 ≤ p) :
    let σ := √(∫ x, eval x F ^ 2 ∂gaussianMeasure n)
    let M := ∫ x, |eval x F| ^ p ∂gaussianMeasure n
    let G := σ ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
    (p ≤ 2 → M ≤ G) ∧ (2 ≤ p → G ≤ M) ∧ (M = G ↔ p = 2 ∨ d = 1 ∨ F = 0) :=
  janson_moments hd (isRealChaos_iff_ornsteinUhlenbeck.mpr he) hp

end Chaos
