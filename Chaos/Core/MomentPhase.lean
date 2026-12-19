module

public import Chaos.Core.EntropyMass

@[expose] public section

/-!
# Positive combinations of regularized phases

The derivative is linear in the radial test. Its sign only requires positivity
of the combined kernel, so the coefficients themselves may have either sign.

Agent-ID: codex-4db8 · #1216
-/

noncomputable section
namespace Chaos.Core.Moments

open MeasureTheory MvPolynomial Entropy EntropyKernel Filter
open scoped Topology

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}

/-- Second derivative in s of the regularized potential s²/(s+e). -/
def bump (e s : ℝ) : ℝ := 2 * e ^ 2 / (s + e) ^ 3

private lemma mass_scale (H A : ℂ) {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    mass H A (e * t) = ‖A‖ ^ 2 / t * bump e (‖H‖ ^ 2 / t) := by
  unfold mass bump
  rw [show ‖H‖ ^ 2 / t + e = (‖H‖ ^ 2 + e * t) / t by field_simp]
  field_simp

variable {m : ℕ}

/-- A signed sum of phase values is nonnegative whenever its combined bump is
nonnegative on the positive half-line. The cone constraint is pointwise. -/
theorem phase_sum_nonneg (hF : WienerChaos d F) (hd : 0 < d)
    (c a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ s : ℝ, 0 ≤ s → 0 ≤ ∑ i, c i * bump (a i) s) :
    0 ≤ ∑ i, c i * phaseRegularized d F (a i) := by
  let f := fun i ↦ freshFlow hF hd (ha i)
  let g := fun t ↦ ∑ i, c i * (f i).slope t
  let r := fun i q x ↦ mass ((f i).h q x) ((f i).a q x) ((f i).reg q)
  let dg := fun q ↦ ∑ i, c i * (-(∫ x, r i q x ∂law (n+1)) / q ^ (d + 1))
  have der (q : ℝ) (hq : 1 < q) : HasDerivAt g (dg q) q :=
    HasDerivAt.fun_sum fun i _ ↦ ((f i).hasDerivAt_slope hq).const_mul (c i)
  have sign (q : ℝ) (hq : 1 < q) : dg q ≤ 0 := by
    have hq0 : 0 < q := by linarith
    have ht := pow_pos hq0 d
    have hp : 0 ≤ ∫ x, ∑ i, c i * r i q x ∂law (n+1) := by
      apply integral_nonneg
      intro x
      let f₀ := freshFlow hF hd zero_lt_one
      let H := f₀.h q x
      let A := f₀.a q x
      change 0 ≤ ∑ i, c i * mass H A (a i * q ^ d)
      simp_rw [fun i ↦ mass_scale H A ht (ha i), mul_left_comm (c _) (‖A‖ ^ 2 / q ^ d)]
      rw [← Finset.mul_sum]
      exact mul_nonneg (by positivity) (h _ (by positivity))
    rw [integral_finsetSum _ (fun i _ ↦ ((f i).integrable_mass hq.le).const_mul (c i))] at hp
    simp only [integral_const_mul] at hp
    unfold dg
    simp only [← mul_div_assoc, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (by positivity)
  have anti : AntitoneOn g (Set.Ioi 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
      (fun q hq ↦ (der q hq).continuousAt.continuousWithinAt)
      (f' := dg) (fun q hq ↦ (der q (interior_subset hq)).hasDerivWithinAt)
      (fun q hq ↦ sign q (interior_subset hq))
  have lim : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum (s := Finset.univ) (fun i _ ↦ (f i).tendsto_slope.const_mul (c i))
  have bd (i : Fin m) : Tendsto (f i).slope (𝓝[>] 1) (𝓝 (phaseRegularized d F (a i))) := by
    rw [← fresh_boundary hF hd (ha i)]
    simpa only [Flow.slope, one_pow, div_one] using (f i).tendsto_boundary
  refine ge_of_tendsto (tendsto_finsetSum (s := Finset.univ)
    (fun i _ ↦ (bd i).const_mul (c i))) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop q] with t ht
  exact anti hq (lt_of_lt_of_le (show 1 < q from hq) ht) ht

end Chaos.Core.Moments
