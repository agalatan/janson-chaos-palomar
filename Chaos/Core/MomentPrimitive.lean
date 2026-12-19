module

public import Chaos.Core.MomentBoundary

@[expose] public section

/-!
# Integrating the uniform approximation of the radial kernel

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory

namespace Chaos.Core.Moments

private lemma B_sum_delta {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (c : Fin m → ℝ) (x : ℝ) :
    (∑ i, c i * B (a i) x) - (∑ i, c i * B (a i) 0) =
      2 * ∫ t in 0..|x|, (|x| - t) * ∑ i, c i * meanKernel (a i) t := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  have hi (i : Fin m) : IntervalIntegrable
      (fun t ↦ (|x| - t) * (c i * meanKernel (a i) t)) volume 0 |x| :=
    ((continuous_const.sub continuous_id').mul
      (continuous_const.mul (continuous_meanKernel (ha i)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hi i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B_eq_integral (ha i) x]
  simp_rw [mul_left_comm _ (c i), intervalIntegral.integral_const_mul]
  ring

private lemma primitive_const (x C : ℝ) :
    (∫ t in 0..|x|, (|x| - t) * C) = C * x ^ 2 / 2 := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul, sub_zero, ← sq, sq_abs]
  ring

/-- A uniform error on averaged kernels gives a quadratic error on their primitives. -/
theorem B_sum_approx {m : ℕ} {a c : Fin m → ℝ} {J : ℝ → ℝ} {C ε : ℝ}
    (ha : ∀ i, 0 < a i) (hJ : Continuous J) (he : 0 < ε)
    (h : ∀ t : ℝ, |(∑ i, c i * meanKernel (a i) t) - (J (t ^ 2) - C)| ≤ 5 * ε)
    (x : ℝ) :
    |((∑ i, c i * B (a i) x) - (∑ i, c i * B (a i) 0) + C * x ^ 2) -
      2 * (∫ t in 0..|x|, (|x| - t) * J (t ^ 2))| ≤ 10 * ε * x ^ 2 := by
  let K (t : ℝ) := ∑ i, c i * meanKernel (a i) t
  have hc : Continuous K := continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_meanKernel (ha i))
  have hl : Continuous (fun t ↦ |x| - t) := continuous_const.sub continuous_id'
  have hj : Continuous (fun t : ℝ ↦ J (t ^ 2)) := hJ.comp (continuous_id'.pow 2)
  have heq : ((∑ i, c i * B (a i) x) - (∑ i, c i * B (a i) 0) + C * x ^ 2) -
      2 * (∫ t in 0..|x|, (|x| - t) * J (t ^ 2)) =
      2 * (∫ t in 0..|x|, (|x| - t) * (K t - (J (t ^ 2) - C))) := by
    rw [B_sum_delta ha]
    simp_rw [mul_sub]
    have h₁ : Continuous (fun t ↦ (|x| - t) * K t) := hl.mul hc
    have h₂ : Continuous (fun t ↦ (|x| - t) * J (t ^ 2)) := hl.mul hj
    have h₃ : Continuous (fun t ↦ (|x| - t) * C) := hl.mul continuous_const
    have h₄ : Continuous (fun t ↦ (|x| - t) * J (t ^ 2) - (|x| - t) * C) := h₂.sub h₃
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₄.intervalIntegrable _ _),
      intervalIntegral.integral_sub (h₂.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
      primitive_const]
    unfold K
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := |x|)
    (f := fun t ↦ (|x| - t) * (K t - (J (t ^ 2) - C))) (C := |x| * (5 * ε))
    (fun t ht ↦ by
      rw [Set.uIoc_of_le (abs_nonneg x)] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (mul_le_mul_of_nonneg_left (h t) (sub_nonneg.mpr ht.2)).trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ ht.1.le) (by positivity)))
  rw [Real.norm_eq_abs, sub_zero, abs_abs] at hs
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [← sq_abs x]
  ring

end Chaos.Core.Moments
