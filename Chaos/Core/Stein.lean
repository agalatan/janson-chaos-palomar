module

public import Chaos.Core.Gaussian

@[expose] public section

open MeasureTheory MvPolynomial

namespace Chaos.Core

noncomputable section

/-- A `C¹` test function `g` with derivative `g'` bounded by `M (1 + t^{2k})`. -/
structure PolyBoundC1 (g g' : ℝ → ℝ) (M : ℝ) (k : ℕ) : Prop where
  deriv : ∀ t, HasDerivAt g (g' t) t
  nonneg : 0 ≤ M
  bound : ∀ t, |g t| ≤ M * (1 + t ^ (2 * k))
  bound' : ∀ t, |g' t| ≤ M * (1 + t ^ (2 * k))

section stein_ibp

variable {d : ℕ} {g g' : ℝ → ℝ} {M : ℝ} {k : ℕ} (hg : PolyBoundC1 g g' M k)
include hg

lemma PolyBoundC1.integrable (P F : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x ↦ eval x P * g (eval x F)) (stdGaussian d) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg.deriv t).continuousAt
  refine integrable_of_abs_le_eval
    ((continuous_eval P).mul (hgc.comp (continuous_eval F))).aestronglyMeasurable
    (C M * (1 + F ^ (2 * k)) * (1 + P * P)) fun x ↦ ?_
  have hP : |eval x P| ≤ 1 + eval x P * eval x P := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (eval x P - 1), sq_nonneg (eval x P + 1)]
  have hgb := hg.bound (eval x F)
  have hM := hg.nonneg
  have hprod : |eval x P * g (eval x F)|
      ≤ (1 + eval x P * eval x P) * (M * (1 + eval x F ^ (2 * k))) := by
    rw [abs_mul]
    exact mul_le_mul hP hgb (abs_nonneg _) (add_nonneg zero_le_one (mul_self_nonneg _))
  simp only [map_mul, map_add, map_one, map_pow, eval_C]
  linarith

lemma PolyBoundC1.integrable' (P F : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x ↦ eval x P * g' (eval x F)) (stdGaussian d) := by
  have hg'_eq : g' = _root_.deriv g := funext fun t ↦ (hg.deriv t).deriv.symm
  have hm : Measurable g' := hg'_eq ▸ measurable_deriv g
  refine integrable_of_abs_le_eval
    ((continuous_eval P).measurable.mul
      (hm.comp (continuous_eval F).measurable)).aestronglyMeasurable
    (C M * (1 + F ^ (2 * k)) * (1 + P * P)) fun x ↦ ?_
  have hP : |eval x P| ≤ 1 + eval x P * eval x P := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (eval x P - 1), sq_nonneg (eval x P + 1)]
  have hgb := hg.bound' (eval x F)
  have hM := hg.nonneg
  have hprod : |eval x P * g' (eval x F)|
      ≤ (1 + eval x P * eval x P) * (M * (1 + eval x F ^ (2 * k))) := by
    rw [abs_mul]
    exact mul_le_mul hP hgb (abs_nonneg _) (add_nonneg zero_le_one (mul_self_nonneg _))
  simp only [map_mul, map_add, map_one, map_pow, eval_C]
  linarith

lemma PolyBoundC1.stein_coord (P F : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    ∫ x, eval x (X j * P) * g (eval x F) ∂(stdGaussian d)
      = ∫ x, (eval x (pderiv j P) * g (eval x F)
          + eval x (P * pderiv j F) * g' (eval x F)) ∂(stdGaussian d) := by
  have h1 := hg.integrable (pderiv j P) F
  have h2 := hg.integrable' (P * pderiv j F) F
  have hxP : Integrable (fun x ↦ x j * (eval x P * g (eval x F))) (stdGaussian d) :=
    (hg.integrable (X j * P) F).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [map_mul, eval_X]; ring)
  have hsc := stein_coordinate j (fun x ↦ eval x P * g (eval x F))
    (fun x ↦ eval x (pderiv j P) * g (eval x F) + eval x (P * pderiv j F) * g' (eval x F))
    (hg.integrable P F) (h1.add h2) hxP fun x ↦ by
      have hp := hasDerivAt_eval_update P x j (x j)
      have hf := hasDerivAt_eval_update F x j (x j)
      rw [Function.update_eq_self] at hp hf
      have hdg : HasDerivAt g (g' (eval x F)) (eval (Function.update x j (x j)) F) := by
        rw [Function.update_eq_self]; exact hg.deriv _
      refine (hp.mul (hdg.comp (x j) hf)).congr_deriv ?_
      dsimp only [Function.comp_apply]
      rw [Function.update_eq_self]
      simp only [map_mul]; ring
  rw [hsc]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [map_mul, eval_X]; ring)

/-- **Universal Stein Identity A (degree-generic)**: for any `m : ℕ` with `ouL F = -(m * F)` and
any polynomial `W`, `E[(Γ(F, F) g'(F) - m F g(F)) W + Γ(F, W) g(F)] = 0`. -/
theorem PolyBoundC1.chaos_stein_F {m : ℕ} {F : MvPolynomial (Fin d) ℝ}
    (hF : ouL F = -((m : MvPolynomial (Fin d) ℝ) * F)) (W : MvPolynomial (Fin d) ℝ) :
    ∫ x, ((eval x (gam F F) * g' (eval x F) - (m : ℝ) * eval x F * g (eval x F)) * eval x W
        + eval x (gam F W) * g (eval x F)) ∂(stdGaussian d) = 0 := by
  have hsum : ∑ j : Fin d, ∫ x, (eval x (pderiv j (pderiv j F * W)) * g (eval x F)
        + eval x (pderiv j F * W * pderiv j F) * g' (eval x F)
        - eval x (X j * (pderiv j F * W)) * g (eval x F)) ∂(stdGaussian d) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hi1 : Integrable (fun x ↦ eval x (pderiv j (pderiv j F * W)) * g (eval x F)
        + eval x (pderiv j F * W * pderiv j F) * g' (eval x F)) (stdGaussian d) :=
      (hg.integrable (pderiv j (pderiv j F * W)) F).add
        (hg.integrable' (pderiv j F * W * pderiv j F) F)
    have hi2 := hg.integrable (X j * (pderiv j F * W)) F
    rw [integral_sub hi1 hi2, hg.stein_coord (pderiv j F * W) F j, sub_self]
  have hint : ∀ j : Fin d, Integrable (fun x ↦
      eval x (pderiv j (pderiv j F * W)) * g (eval x F)
        + eval x (pderiv j F * W * pderiv j F) * g' (eval x F)
        - eval x (X j * (pderiv j F * W)) * g (eval x F)) (stdGaussian d) := fun j ↦
    ((hg.integrable (pderiv j (pderiv j F * W)) F).add
      (hg.integrable' (pderiv j F * W * pderiv j F) F)).sub
      (hg.integrable (X j * (pderiv j F * W)) F)
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint j)] at hsum
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)) hsum
  have houL : -((m : ℝ) * eval x F) = ∑ j : Fin d,
      (eval x (pderiv j (pderiv j F)) - x j * eval x (pderiv j F)) := by
    have h1 := congrArg (eval x) hF
    rw [ouL_apply] at h1
    simp only [map_sum, map_sub, map_mul, eval_X, map_neg, map_natCast] at h1
    linarith
  have hgamF : eval x (gam F F) = ∑ j : Fin d, eval x (pderiv j F) ^ 2 := by
    simp only [gam, map_sum, map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgamW : eval x (gam F W) = ∑ j : Fin d, eval x (pderiv j F) * eval x (pderiv j W) := by
    simp only [gam, map_sum, map_mul]
  have hmF : -((m : ℝ) * eval x F) * g (eval x F) * eval x W
      = ∑ j : Fin d, (eval x (pderiv j (pderiv j F)) - x j * eval x (pderiv j F))
          * g (eval x F) * eval x W := by
    rw [houL, Finset.sum_mul, Finset.sum_mul]
  calc (eval x (gam F F) * g' (eval x F) - (m : ℝ) * eval x F * g (eval x F)) * eval x W
        + eval x (gam F W) * g (eval x F)
      = eval x (gam F F) * g' (eval x F) * eval x W
        + (-((m : ℝ) * eval x F) * g (eval x F) * eval x W)
        + eval x (gam F W) * g (eval x F) := by ring
    _ = (∑ j : Fin d, eval x (pderiv j F) ^ 2 * g' (eval x F) * eval x W)
        + (∑ j : Fin d, (eval x (pderiv j (pderiv j F)) - x j * eval x (pderiv j F))
            * g (eval x F) * eval x W)
        + (∑ j : Fin d, eval x (pderiv j F) * eval x (pderiv j W) * g (eval x F)) := by
        rw [hgamF, hmF, hgamW, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ j : Fin d, (eval x (pderiv j (pderiv j F * W)) * g (eval x F)
        + eval x (pderiv j F * W * pderiv j F) * g' (eval x F)
        - eval x (X j * (pderiv j F * W)) * g (eval x F)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [pderiv_mul, map_add, map_mul, eval_X]
        ring

end stein_ibp

end

end Chaos.Core
