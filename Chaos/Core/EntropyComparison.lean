module

public import Chaos.Core.EntropyInfinity
public import Chaos.Core.EntropyMean

@[expose] public section

/-!
# A Gaussian phase inequality for weighted eigenpolynomials

For every positive regularization the normalized phase decreases to zero on
the entire expanding family of complex Gaussians. In particular its real
boundary is nonnegative. No variance normalization is needed for this theorem.

Agent-ID: codex-4db8 · #1203
-/

noncomputable section
namespace Chaos.Core.Entropy.Flow

open MeasureTheory Complex EntropyKernel Filter
open scoped Topology ComplexConjugate

variable {n : ℕ} (f : Flow n) {q : ℝ}

/-- The real part of the normalized phase expectation. -/
def slope (q : ℝ) : ℝ := (∫ x, f.G q x ∂law n).re / q ^ f.d

/-- Exact derivative, including the square needed for strict comparison. -/
theorem hasDerivAt_slope (hq : 1 < q) :
    HasDerivAt f.slope
      (-(∫ x, mass (f.h q x) (f.a q x) (f.reg q) ∂law n) / q ^ (f.d + 1)) q := by
  have hp : 0 < q := by linarith
  have hr : HasDerivAt (fun t ↦ (∫ x, f.G t x ∂law n).re)
      (∫ x, f.G' q x ∂law n).re q :=
    reCLM.hasFDerivAt.comp_hasDerivAt q (f.hasDerivAt_mean hq)
  have he := congrArg Complex.re (f.mean_square hq)
  rw [← ofReal_natCast f.d] at he
  simp only [sub_re, re_ofReal_mul, neg_re, ofReal_re] at he
  refine (hr.div (hasDerivAt_pow f.d q) (pow_pos hp _).ne').congr_deriv ?_
  have hpow : q ^ (f.d - 1) = q ^ f.d / q := by
    rw [eq_div_iff hp.ne', ← pow_succ, Nat.sub_add_cancel f.hd]
  rw [hpow, pow_succ, ← he]
  field_simp
  ring

theorem tendsto_slope : Tendsto f.slope atTop (𝓝 0) := by
  have h := continuous_re.continuousAt.tendsto.comp f.tendsto_infty
  simpa only [Function.comp_def, ← ofReal_pow, div_ofReal_re, zero_re] using! h

theorem antitone_slope : AntitoneOn f.slope (Set.Ioi 1) := by
  have hc : ContinuousOn f.slope (Set.Ioi 1) := fun _ hq ↦
    (f.hasDerivAt_slope hq).continuousAt.continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) hc
    (f' := fun t ↦ -(∫ x, mass (f.h t x) (f.a t x) (f.reg t) ∂law n) / t ^ (f.d + 1))
    (fun _ ht ↦ (f.hasDerivAt_slope (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have ht1 : 1 < t := interior_subset ht
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (integral_nonneg fun _ ↦ mass_nonneg _ _ (f.reg_pos ht1.le)))
    (pow_nonneg (zero_le_one.trans ht1.le) _)

theorem slope_nonneg (hq : 1 < q) : 0 ≤ f.slope q := by
  refine le_of_tendsto f.tendsto_slope ?_
  filter_upwards [eventually_ge_atTop q] with r hr
  exact f.antitone_slope hq (hq.trans_le hr) hr

theorem tendsto_boundary : Tendsto f.slope (𝓝[>] 1) (𝓝 (∫ x, f.G 1 x ∂law n).re) := by
  have h : Regular (Set.Icc 1 2) f.G := f.regular_G isCompact_Icc fun _ ht ↦ ht.1
  have hmem : ∀ᶠ t in 𝓝[>] (1 : ℝ), t ∈ Set.Icc (1 : ℝ) 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with t ht ht'
    exact ⟨le_of_lt ht, le_of_lt ht'⟩
  have hlim : Tendsto (fun q ↦ ∫ x, f.G q x ∂law n) (𝓝[>] 1) (𝓝 (∫ x, f.G 1 x ∂law n)) := by
    refine h.bound.tendsto_integral hmem h.2 fun x ↦ ?_
    have hc (P : MvPolynomial (Fin n) ℂ) : Continuous (fun t ↦ f.val P t x) :=
      (MvPolynomial.continuous_eval P).comp (continuous_pi fun i ↦ by
        unfold Z ellipse major minor
        fun_prop)
    have hh : Continuous (fun t ↦ f.h t x) := hc _
    have ha : Continuous (fun t ↦ f.a t x) := hc _
    have hr : Continuous (fun t ↦ (f.reg t : ℂ)) := by unfold reg; fun_prop
    exact (ha.continuousAt.mul (((continuous_conj.comp hh).pow 2).continuousAt.div
      ((hh.mul (continuous_conj.comp hh)).add hr).continuousAt
        (f.denom le_rfl x))).continuousWithinAt
  have hr := (continuous_re.continuousAt.tendsto.comp hlim).div
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow f.d) (by simp)
  simpa only [Function.comp_def, id_eq, one_pow, div_one] using! hr

/-- The sign at the real endpoint for every complex eigenpolynomial. -/
theorem boundary_nonneg : 0 ≤ (∫ x, f.G 1 x ∂law n).re :=
  ge_of_tendsto f.tendsto_boundary (eventually_mem_nhdsWithin.mono fun _ hq ↦ f.slope_nonneg hq)

end Chaos.Core.Entropy.Flow
