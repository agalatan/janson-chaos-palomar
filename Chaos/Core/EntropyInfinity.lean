module

public import Chaos.Core.EntropyFlow

@[expose] public section

/-!
# The entropy slope at infinite scale

Every positive coordinate weight costs at least one degree on differentiation.
After division by the corresponding power of the scale, the gradient square
has a fixed integrable majorant. One further power forces the limit to vanish.

Agent-ID: codex-4db8 · #1203
-/

open Filter MeasureTheory MvPolynomial
open scoped Topology

namespace Chaos.Core.Entropy.Flow

variable {n : ℕ} (f : Flow n)

private noncomputable def radius (x : Sample n) (i : Fin n) : ℝ := |x.1 i| + |x.2 i|

private theorem norm_Z_le {q : ℝ} (hq : 1 ≤ q) (x : Sample n) (i : Fin n) :
    ‖f.Z q x i‖ ≤ √(q ^ f.w i) * radius x i := by
  have hp := one_le_pow₀ hq (n := f.w i)
  have hmaj : major (f.w i) q ≤ √(q ^ f.w i) := Real.sqrt_le_sqrt (by linarith)
  have hmin : minor (f.w i) q ≤ √(q ^ f.w i) := Real.sqrt_le_sqrt (by linarith)
  unfold Z ellipse radius
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (major_pos _ hq), abs_of_nonneg (show 0 ≤ minor (f.w i) q from
      Real.sqrt_nonneg _), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hmaj (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hmin (abs_nonneg _))

private theorem bound_radius (i : Fin n) :
    Bound (Set.Ici 1) (fun _ (x : Sample n) ↦ (radius x i : ℂ)) := by
  have h₁ : Bound (Set.Ici 1) (fun _ (x : Sample n) ↦ Complex.ofReal |x.1 i|) :=
    (Bound.fst i).mono fun _ _ _ ↦ by simp
  have h₂ : Bound (Set.Ici 1) (fun _ (x : Sample n) ↦ Complex.ofReal |x.2 i|) :=
    (Bound.snd i).mono fun _ _ _ ↦ by simp
  simpa only [radius, Complex.ofReal_add] using h₁.add h₂

private theorem bound_eval_radius (P : MvPolynomial (Fin n) ℝ) :
    Bound (Set.Ici 1) (fun _ (x : Sample n) ↦ (eval (radius x) P : ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (Bound.const (n := n) (s := Set.Ici 1) (a : ℂ))
  | add p q hp hq => simpa only [map_add, Complex.ofReal_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X, Complex.ofReal_mul] using hp.mul (bound_radius i)

private theorem bound_scaled_sq (i : Fin n) :
    Bound (Set.Ici 1) (fun q x ↦ f.u i q x ^ 2 / (q : ℂ) ^ (f.d - 1)) := by
  have hd : WDeg f.w (f.d - 1) (pderiv i f.H) := fun m hm ↦
    ((wDeg_of_eigen f.hw f.eigen).pderiv i m hm).trans (Nat.sub_le_sub_left (f.hw i) _)
  obtain ⟨Q, hQ⟩ := hd.exists_eval_bound
  refine ((bound_eval_radius Q).pow 2).mono fun q hq x ↦ ?_
  have hpos : 0 < q := zero_lt_one.trans_le hq
  have he := hQ q hq (f.Z q x) (radius x) (f.norm_Z_le hq x)
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_le_iff₀ (pow_pos hpos _)]
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow, Real.sq_sqrt (pow_pos hpos _).le, mul_comm] at hs
  exact hs

private theorem bound_scaled_G :
    Bound (Set.Ici 1) (fun q x ↦ f.G q x / (q : ℂ) ^ (f.d - 1)) := by
  have ha : Bound (Set.Ici 1) (fun q x ↦ f.a q x / (q : ℂ) ^ (f.d - 1)) := by
    simp only [a, val, A, map_sum, map_mul, eval_C, map_pow, Finset.sum_div, mul_div_assoc]
    exact Bound.sum _ fun i _ ↦ (Bound.const _).mul (f.bound_scaled_sq i)
  refine ha.mono fun q hq x ↦ ?_
  rw [norm_div, norm_div]
  exact div_le_div_of_nonneg_right
    (EntropyKernel.norm_mul_kernel_le _ _ (f.reg_pos hq)) (norm_nonneg _)

/-- The normalized entropy slope tends to zero at infinite scale. -/
theorem tendsto_infty :
    Tendsto (fun q : ℝ ↦ (∫ x, f.G q x ∂law n) / (q : ℂ) ^ f.d) atTop (𝓝 0) := by
  obtain ⟨b, hb, hle⟩ := f.bound_scaled_G.envelope
  have hlim : Tendsto (fun q : ℝ ↦ (∫ x, b x ∂law n) / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  have hp : (q : ℂ) ^ f.d = (q : ℂ) ^ (f.d - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel f.hd]
  rw [hp, div_mul_eq_div_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hq), ← integral_div]
  exact div_le_div_of_nonneg_right
    (norm_integral_le_of_norm_le hb (Eventually.of_forall (hle q hq))) (zero_le_one.trans hq)

end Chaos.Core.Entropy.Flow
