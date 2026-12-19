module

public import Mathlib

@[expose] public section

/-!
# Uniform mass of the regularized phase kernel

Restrict the two fresh Gaussian coordinates to a moving square.
Its area is proportional to the regularization, so the lower bound
survives the limit to zero.

Agent-ID: codex-8b2f · #1205
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Chaos.Core
noncomputable section

namespace PhaseBox

private lemma interval_mass {c R t : ℝ} (hc : |c| ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2 * t * gaussianPDFReal 0 1 (R + 1) ≤
      (gaussianReal 0 1).real (Icc (c - t) (c + t)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hi : IntegrableOn (fun _ : ℝ ↦ gaussianPDFReal 0 1 (R + 1))
      (Icc (c - t) (c + t)) volume := integrableOn_const (by simp)
  have he := setIntegral_mono_on hi (integrable_gaussianPDFReal 0 1).integrableOn
    measurableSet_Icc (fun x hx ↦ show gaussianPDFReal 0 1 (R + 1) ≤ gaussianPDFReal 0 1 x by
      have h : |x| ≤ R + 1 := abs_le.mpr
        ⟨by linarith [(abs_le.mp hc).1, hx.1], by linarith [(abs_le.mp hc).2, hx.2]⟩
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hh := pow_le_pow_left₀ (abs_nonneg x) h 2
      rw [sq_abs] at hh
      linarith)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
    show c + t - (c - t) = 2 * t by ring] at he
  exact he

/-- Add an independent imaginary Gaussian with unequal real and imaginary scales. -/
def shift (h : ℂ) (a b : ℝ) (p : ℝ × ℝ) : ℂ :=
  h + Complex.I * (a * p.1 : ℝ) - (b * p.2 : ℝ)

private lemma coord_bound {x c a B t : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hx : x ∈ Icc (c - t) (c + t)) :
    (a * (x - c)) ^ 2 ≤ (B * t) ^ 2 := by
  rw [← sq_abs (a * (x - c)), abs_mul, abs_of_pos ha]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul haB
    (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (abs_nonneg _) (ha.le.trans haB)) _

private lemma shift_bound {h : ℂ} {a b B t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haB : a ≤ B) (hbB : b ≤ B)
    {p : ℝ × ℝ}
    (hx : p.1 ∈ Icc (-h.im / a - t) (-h.im / a + t))
    (hy : p.2 ∈ Icc (h.re / b - t) (h.re / b + t)) :
    ‖shift h a b p‖ ^ 2 ≤ 2 * (B * t) ^ 2 := by
  have hre : (shift h a b p).re = -(b * (p.2 - h.re / b)) := by
    simp [shift]
    field_simp
    ring
  have him : (shift h a b p).im = a * (p.1 - -h.im / a) := by
    simp [shift]
    field_simp
    ring
  have he := Complex.sq_norm_sub_sq_re (shift h a b p)
  rw [hre, him, neg_sq] at he
  linarith only [he, coord_bound ha haB hx, coord_bound hb hbB hy]

/-- Uniform in the regularization, even when the center and scales vary.
The displayed integrand is the entropy square after conditioning on the old variables. -/
theorem mass_lower (h A : ℂ) {a b B R ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haB : a ≤ B) (hbB : b ≤ B) (hB : 1 ≤ B)
    (hx : |-h.im / a| ≤ R) (hy : |h.re / b| ≤ R) (he : 0 < ε) (he' : ε ≤ 1) :
    8 * gaussianPDFReal 0 1 (R + 1) ^ 2 * ‖A‖ ^ 2 / (27 * B ^ 2) ≤
      ∫ p : ℝ × ℝ, 2 * ‖A‖ ^ 2 * ε ^ 2 / (‖shift h a b p‖ ^ 2 + ε) ^ 3
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let μ := gaussianReal 0 1
  let t := Real.sqrt ε / B
  let κ := gaussianPDFReal 0 1 (R + 1)
  let box := Icc (-h.im / a - t) (-h.im / a + t) ×ˢ Icc (h.re / b - t) (h.re / b + t)
  let f := fun p : ℝ × ℝ ↦ 2 * ‖A‖ ^ 2 * ε ^ 2 / (‖shift h a b p‖ ^ 2 + ε) ^ 3
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := div_le_one_of_le₀
    ((Real.sqrt_le_one.mpr he').trans hB) hBp.le
  have hk : 0 ≤ κ := gaussianPDFReal_nonneg _ _ _
  have hs : (B * t) ^ 2 = ε := by
    rw [show B * t = Real.sqrt ε by unfold t; field_simp, Real.sq_sqrt he.le]
  have hmass : (2 * t * κ) ^ 2 ≤ (μ.prod μ).real box := by
    rw [measureReal_prod_prod, sq]
    exact mul_le_mul (interval_mass hx ht ht') (interval_mass hy ht ht')
      (by positivity) measureReal_nonneg
  have hf : Integrable f (μ.prod μ) := by
    refine (integrable_const (2 * ‖A‖ ^ 2 * ε ^ 2 / ε ^ 3)).mono' ?_
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · unfold f shift
      apply Measurable.aestronglyMeasurable
      fun_prop
    · dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ he.le (le_add_of_nonneg_left (sq_nonneg _)) _)
  let m := 2 * ‖A‖ ^ 2 * ε ^ 2 / (3 * ε) ^ 3
  have hm : 0 ≤ m := by unfold m; positivity
  have hmin (p : ℝ × ℝ) (hp : p ∈ box) : m ≤ f p := by
    have hu := shift_bound (h := h) ha hb haB hbB (p := p) hp.1 hp.2
    rw [hs] at hu
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only [hu]) 3)
  calc
    _ = (2 * t * κ) ^ 2 * m := by
      unfold κ m t
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt he.le]
      field_simp
      ring
    _ ≤ (μ.prod μ).real box * m := mul_le_mul_of_nonneg_right hmass hm
    _ = ∫ _ in box, m ∂μ.prod μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ p in box, f p ∂μ.prod μ :=
      setIntegral_mono_on (integrable_const m).integrableOn hf.integrableOn
        (measurableSet_Icc.prod measurableSet_Icc) hmin
    _ ≤ ∫ p, f p ∂μ.prod μ :=
      setIntegral_le_integral hf (ae_of_all _ fun p ↦ by dsimp only [f]; positivity)

/-- A pointwise lower bound independent of ε. The center and scales may
depend on the old variables, including an interpolation parameter. -/
def lower (h A : ℂ) (a b : ℝ) : ℝ :=
  8 * gaussianPDFReal 0 1 (max |-h.im / a| |h.re / b| + 1) ^ 2 * ‖A‖ ^ 2 /
    (27 * max 1 (max a b) ^ 2)

/-- After integrating the fresh pair, a positive mass remains whenever A
is nonzero on a set of positive measure. Only the upper integral needs an
integrability hypothesis. The same lower integral works for every ε. -/
theorem integrated_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {h A : Ω → ℂ} {a b ε : Ω → ℝ} (mh : Measurable h) (mA : Measurable A)
    (ma : Measurable a) (mb : Measurable b)
    (ha : ∀ᵐ x ∂μ, 0 < a x) (hb : ∀ᵐ x ∂μ, 0 < b x)
    (he : ∀ᵐ x ∂μ, 0 < ε x ∧ ε x ≤ 1) (hs : 0 < μ (Function.support A))
    (hi : Integrable (fun p : Ω × ℝ × ℝ ↦
      2 * ‖A p.1‖ ^ 2 * ε p.1 ^ 2 /
        (‖shift (h p.1) (a p.1) (b p.1) p.2‖ ^ 2 + ε p.1) ^ 3)
      (μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))) :
    0 < (∫ x, lower (h x) (A x) (a x) (b x) ∂μ) ∧
      (∫ x, lower (h x) (A x) (a x) (b x) ∂μ) ≤
        ∫ p : Ω × ℝ × ℝ, 2 * ‖A p.1‖ ^ 2 * ε p.1 ^ 2 /
          (‖shift (h p.1) (a p.1) (b p.1) p.2‖ ^ 2 + ε p.1) ^ 3
          ∂μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let L := fun x ↦ lower (h x) (A x) (a x) (b x)
  let J := fun x ↦ ∫ p : ℝ × ℝ, 2 * ‖A x‖ ^ 2 * ε x ^ 2 /
    (‖shift (h x) (a x) (b x) p‖ ^ 2 + ε x) ^ 3
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
  have hj : Integrable J μ := hi.integral_prod_left
  have hle : L ≤ᵐ[μ] J := by
    filter_upwards [ha, hb, he] with x hax hbx hex
    exact mass_lower (h x) (A x) hax hbx
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)
      (le_max_left _ _) (le_max_right _ _) hex.1 hex.2
  have hn : 0 ≤ L := by
    intro x
    dsimp only [L, lower, Pi.zero_apply]
    positivity
  have hm : Measurable L := by
    unfold L lower
    have mp := measurable_gaussianPDFReal 0 1
    fun_prop
  have hl : Integrable L μ := hj.mono' hm.aestronglyMeasurable
    (hle.mono fun x hx ↦ (abs_of_nonneg (hn x)).trans_le hx)
  rw [integral_prod _ hi]
  refine ⟨(integral_pos_iff_support_of_nonneg hn hl).mpr (hs.trans_le (measure_mono ?_)),
    integral_mono_ae hl hj hle⟩
  intro x hx
  have hAx : 0 < ‖A x‖ := norm_pos_iff.mpr hx
  have hp := gaussianPDFReal_pos 0 1 (max |-(h x).im / a x| |(h x).re / b x| + 1) one_ne_zero
  show lower (h x) (A x) (a x) (b x) ≠ 0
  unfold lower
  exact ne_of_gt (by positivity)

end PhaseBox

end
end Chaos.Core
