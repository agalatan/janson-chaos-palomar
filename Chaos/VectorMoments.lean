module

public import Chaos.Moments
public import Chaos.Core.MomentVector
public import Chaos.Core.MomentProjection

@[expose] public section

/-!
# Gaussian covariance comparison for vector outputs

A Gaussian projection turns the norm of the vector into a scalar absolute
moment. Its variance is the covariance quadratic form evaluated at the
projection direction. No rank or independence assumption is needed.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory MvPolynomial
open ProbabilityTheory hiding stdGaussian
open scoped NNReal
noncomputable section

namespace Chaos
open Chaos.Core Chaos.Core.Moments

variable {m n d : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ} {p : ℝ}

private lemma normal_moment_pos (hp : 1 ≤ p) :
    0 < ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1 := by
  let _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hi : Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (zero_le_one.trans hp)] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow'
  have h : 0 ≤ p := zero_le_one.trans hp
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1) (by fun_prop) hi
    (fun z ↦ by positivity) (by simp)

private lemma combination_mem (hF : ∀ i, IsRealChaos d (F i)) (a : Fin m → ℝ) :
    IsRealChaos d (linearCombination F a) := by
  have hi (i : Fin m) : WienerChaos d (F i) := ⟨(hF i).1, (hF i).2⟩
  have h : WienerChaos d (linearCombination F a) :=
    WienerChaos.finset_sum _ (fun i _ ↦ (hi i).const_mul (a i))
  exact ⟨h.deg, h.eig⟩

private def vectorGap (F : Fin m → MvPolynomial (Fin n) ℝ) (p : ℝ) :=
  (p - 2) * ((∫ x, (√(∑ i, eval x (F i) ^ 2)) ^ p ∂stdGaussian n) -
    ∫ a, (√(varianceForm F a)) ^ p ∂stdGaussian m)

private theorem projected_gap (hd : 0 < d) (hF : ∀ i, IsRealChaos d (F i)) (hp : 1 ≤ p) :
    0 ≤ vectorGap F p ∧ (1 < d → p ≠ 2 → (∃ i, F i ≠ 0) → 0 < vectorGap F p) := by
  let K := ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
  let T := fun (a : Fin m → ℝ) (x : Fin n → ℝ) ↦ |∑ i, a i * eval x (F i)| ^ p
  let D := fun a ↦ (p - 2) * ((∫ x, T a x ∂stdGaussian n) - (√(varianceForm F a)) ^ p * K)
  have he (a : Fin m → ℝ) : D a = (p - 2) *
      ((∫ x, |eval x (linearCombination F a)| ^ p ∂gaussianMeasure n) -
      (√(∫ x, eval x (linearCombination F a) ^ 2 ∂gaussianMeasure n)) ^ p * K) := by
    simp only [D, T, varianceForm, gaussE_apply, map_pow, linearCombination, map_sum,
      map_mul, eval_C, gaussianMeasure, stdGaussian]
  have hD : 0 ≤ D := by
    intro a
    change 0 ≤ D a
    rw [he]
    exact real_moment_compare hd (combination_mem hF a) hp
  have hi : Integrable (Function.uncurry T) ((stdGaussian m).prod (stdGaussian n)) :=
    projected_integrable F hp
  have hl : Integrable (fun a ↦ ∫ x, T a x ∂stdGaussian n) (stdGaussian m) :=
    hi.integral_prod_left
  have hr := (varianceForm_integrable F hp).mul_const K
  have hI : Integrable D (stdGaussian m) := (hl.sub hr).const_mul _
  have hid : (∫ a, D a ∂stdGaussian m) = vectorGap F p * K := by
    have ht (x : Fin n → ℝ) :
        (∫ a, T a x ∂stdGaussian m) = (√(∑ i, eval x (F i) ^ 2)) ^ p * K :=
      projection_moment (fun i ↦ eval x (F i)) hp
    unfold D
    rw [integral_const_mul, integral_sub hl hr, integral_integral_swap hi]
    simp_rw [ht]
    rw [integral_mul_const, integral_mul_const, vectorGap]
    ring
  have hk : 0 < K := normal_moment_pos hp
  constructor
  · rw [← mul_nonneg_iff_of_pos_right hk, ← hid]
    exact integral_nonneg hD
  intro hd₂ hp₂ hn
  rw [← mul_pos_iff_of_pos_right hk, ← hid, integral_pos_iff_support_of_nonneg hD hI]
  refine lt_of_lt_of_le (varianceForm_support F hn) (measure_mono ?_)
  intro a ha
  have hne : linearCombination F a ≠ 0 := by
    intro hz
    change 0 < varianceForm F a at ha
    simp [varianceForm, hz] at ha
  rw [Function.mem_support, he]
  exact (real_moment_compare_strict hd₂ (combination_mem hF a) hp hp₂ hne).ne'

/-- The covariance matrix determines the Gaussian reference moment. The right
integral evaluates the quadratic form on an independent standard Gaussian. -/
theorem vector_moment_compare (hd : 0 < d) (hF : ∀ i, IsRealChaos d (F i)) (hp : 1 ≤ p) :
    let gap := (p - 2) * ((∫ x, (√(∑ i, eval x (F i) ^ 2)) ^ p ∂gaussianMeasure n) -
      ∫ a, (√(∫ x, (∑ i, a i * eval x (F i)) ^ 2 ∂gaussianMeasure n)) ^ p ∂gaussianMeasure m)
    0 ≤ gap ∧ (1 < d → p ≠ 2 → (∃ i, F i ≠ 0) → 0 < gap) := by
  simpa only [vectorGap, varianceForm, gaussE_apply, map_pow, linearCombination, map_sum,
    map_mul, eval_C, gaussianMeasure, stdGaussian] using projected_gap hd hF hp

end Chaos
