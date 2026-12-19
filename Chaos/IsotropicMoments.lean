module

public import Chaos.VectorMoments
public import Chaos.Core.MomentIsotropic

@[expose] public section

/-!
# Isotropic Gaussian comparisons for vectors and complex Wick polynomials

For a fixed total second moment, the isotropic reference has equal variance
in each coordinate. In two dimensions its unit-energy version is a standard
complex Gaussian, with real and imaginary parts of variance one half.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory MvPolynomial
namespace Chaos

open Chaos.Core Chaos.Core.Moments

variable {m n d : ℕ} {p : ℝ}

private lemma combine_gaps {A B C : Prop} {p x y z : ℝ}
    (h : 0 ≤ (p - 2) * (x - y) ∧ (A → B → C → 0 < (p - 2) * (x - y)))
    (hk : 0 ≤ (p - 2) * (y - z)) :
    0 ≤ (p - 2) * (x - z) ∧ (A → B → C → 0 < (p - 2) * (x - z)) := by
  rw [show x - z = (x - y) + (y - z) by ring, mul_add]
  exact ⟨add_nonneg h.1 hk, fun a b c ↦ add_pos_of_pos_of_nonneg (h.2 a b c) hk⟩

/-- Compare the norm of a vector of real chaoses of the same order with an
isotropic Gaussian of equal total second moment. The Gaussian moment is an
upper bound for `1 ≤ p < 2` and a lower bound for `2 < p`. -/
theorem vector_moment_isotropic {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hm : 0 < m) (hd : 0 < d) (hF : ∀ i, IsRealChaos d (F i)) (hp : 1 ≤ p) :
    let gap := (p - 2) * ((∫ x, (√(∑ i, eval x (F i) ^ 2)) ^ p ∂gaussianMeasure n) -
      (√((∫ x, ∑ i, eval x (F i) ^ 2 ∂gaussianMeasure n) / m)) ^ p *
        ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂gaussianMeasure m)
    0 ≤ gap ∧ (1 < d → p ≠ 2 → (∃ i, F i ≠ 0) → 0 < gap) := by
  have he : (∑ i, gaussE n (F i ^ 2)) =
      ∫ x, ∑ i, eval x (F i) ^ 2 ∂gaussianMeasure n := by
    rw [← map_sum, gaussE_apply]
    simp only [map_sum, map_pow, gaussianMeasure, stdGaussian]
  have hv (a : Fin m → ℝ) : varianceForm F a =
      ∫ x, (∑ i, a i * eval x (F i)) ^ 2 ∂gaussianMeasure n := by
    simp only [varianceForm, gaussE_apply, linearCombination, map_pow, map_sum,
      map_mul, eval_C, gaussianMeasure, stdGaussian]
  have hi := isotropic_moment hm F hp
  simp_rw [he, hv] at hi
  exact combine_gaps (vector_moment_compare hd hF hp) hi

private lemma norm_standard_complex (z : Fin 2 → ℝ) :
    ‖stdComplexCoord 1 0 z‖ = √(z 0 ^ 2 + z 1 ^ 2) / √2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  change √((z 0 / √2) ^ 2 + (z 1 / √2) ^ 2) = _
  rw [div_pow, div_pow, Real.sq_sqrt zero_le_two, ← add_div, Real.sqrt_div' _ zero_le_two]

private lemma pair_reference (e p : ℝ) :
    (√(e / 2)) ^ p * (∫ z, (√(z 0 ^ 2 + z 1 ^ 2)) ^ p ∂gaussianMeasure 2) =
      (√e) ^ p * ∫ z, ‖stdComplexCoord 1 0 z‖ ^ p ∂gaussianMeasure 2 := by
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), norm_standard_complex,
    Real.sqrt_div' e zero_le_two, div_mul_eq_mul_div, mul_div_assoc]

/-- Two components may share all Gaussian inputs. Their reference is a standard
complex Gaussian rescaled to match their combined second moment. -/
theorem pair_moment_compare {F G : MvPolynomial (Fin n) ℝ}
    (hd : 0 < d) (hF : IsRealChaos d F) (hG : IsRealChaos d G) (hp : 1 ≤ p) :
    let energy := ∫ x, eval x F ^ 2 + eval x G ^ 2 ∂gaussianMeasure n
    let gap := (p - 2) * ((∫ x, (√(eval x F ^ 2 + eval x G ^ 2)) ^ p ∂gaussianMeasure n) -
      (√energy) ^ p * ∫ z, ‖stdComplexCoord 1 0 z‖ ^ p ∂gaussianMeasure 2)
    0 ≤ gap ∧ (1 < d → p ≠ 2 → 0 < energy → 0 < gap) := by
  have hf (i : Fin 2) : IsRealChaos d (![F, G] i) := by
    fin_cases i
    · exact hF
    · exact hG
  have h := vector_moment_isotropic (by decide : 0 < 2) hd hf hp
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
    pair_reference] at h
  refine ⟨h.1, fun hd' hp' hv ↦ h.2 hd' hp' ?_⟩
  by_contra! hz
  simp [show F = 0 from hz 0, show G = 0 from hz 1] at hv

/-- Every mixed complex Wick bidegree of positive total order satisfies
the modulus comparison. Strictness refers to the resulting Wick polynomial. -/
theorem complexWick_moment_compare {k l : ℕ} (hd : 0 < k + l)
    (c : (Fin k → Fin n) → (Fin l → Fin n) → ℂ) (hp : 1 ≤ p) :
    let energy := ∫ x, ‖complexWick c x‖ ^ 2 ∂gaussianMeasure (n + n)
    let gap := (p - 2) * ((∫ x, ‖complexWick c x‖ ^ p ∂gaussianMeasure (n + n)) -
      (√energy) ^ p * ∫ z, ‖stdComplexCoord 1 0 z‖ ^ p ∂gaussianMeasure 2)
    0 ≤ gap ∧ (1 < k + l → p ≠ 2 → 0 < energy → 0 < gap) := by
  simp only [complexWick, norm_evalPair_sq]
  simp only [norm_evalPair]
  exact pair_moment_compare hd (complexWickPolynomial_mem c).1 (complexWickPolynomial_mem c).2 hp

section complex_gamma

open ProbabilityTheory Set
open scoped NNReal

private lemma gaussianMeasure_two_eq_prod {g : ℝ → ℝ → ℝ}
    (hg : Integrable (fun q : ℝ × ℝ ↦ g q.1 q.2) ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    (∫ z, g (z 0) (z 1) ∂gaussianMeasure 2) =
      ∫ q, g q.1 q.2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  change (∫ z, g (z 0) (z 1) ∂stdGaussian 2) = _
  have hmp0 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
      ((gaussianReal 0 1).prod (stdGaussian 1)) (stdGaussian 2) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).symm _
  have hmp1 : MeasurePreserving (fun y : Fin 1 → ℝ ↦ y 0) (stdGaussian 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hmp : MeasurePreserving
      (fun q : ℝ × (Fin 1 → ℝ) ↦ (q.1, q.2 0))
      ((gaussianReal 0 1).prod (stdGaussian 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (MeasurePreserving.id (gaussianReal 0 1)).prod hmp1
  have he1 : (∫ z, g (z 0) (z 1) ∂stdGaussian 2) =
      ∫ q : ℝ × (Fin 1 → ℝ), g q.1 (q.2 0) ∂(gaussianReal 0 1).prod (stdGaussian 1) := by
    rw [← hmp0.integral_comp' (fun z : Fin 2 → ℝ ↦ g (z 0) (z 1))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp [MeasurableEquiv.piFinSuccAbove]
    rfl
  have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g q.1 q.2)
      (Measure.map (fun q : ℝ × (Fin 1 → ℝ) ↦ (q.1, q.2 0))
        ((gaussianReal 0 1).prod (stdGaussian 1))) := by
    rw [hmp.map_eq]
    exact hg.aestronglyMeasurable
  rw [he1, ← integral_map hmp.measurable.aemeasurable hmeas, hmp.map_eq]

private lemma integrable_pdf_mul_iff (h : ℝ → ℝ) :
    Integrable h (gaussianReal 0 1) ↔
      Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t * h t) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (Filter.Eventually.of_forall fun x ↦ gaussianPDF_lt_top (μ := 0) (v := 1) (x := x))]
  simp only [toReal_gaussianPDF, mul_comm]

private lemma radial_gamma_integral {p : ℝ} (hp : 0 ≤ p) :
    (∫ r in Ioi (0 : ℝ), r * (Real.exp (-r ^ 2 / 2) * (r / √2) ^ p)) = Real.Gamma (1 + p / 2) := by
  let φ : ℝ → ℝ := fun r ↦ r ^ 2 / 2
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ r (Ioi 0) r := fun r _ ↦ by
    convert ((hasDerivAt_pow 2 r).div_const (2 : ℝ)).hasDerivWithinAt using 1
    ring
  have hinj : InjOn φ (Ioi 0) := fun r₁ hr₁ r₂ hr₂ he ↦ by
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by dsimp [φ] at he; linarith
    have hr₁' : 0 ≤ r₁ := le_of_lt hr₁
    have hr₂' : 0 ≤ r₂ := le_of_lt hr₂
    nlinarith [sq_nonneg (r₁ - r₂)]
  have himg : φ '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨r, hr, hru⟩ ↦ by rw [← hru]; dsimp [φ]; positivity, fun hu ↦ ?_⟩
    refine ⟨√(2 * u), Real.sqrt_pos.mpr (by positivity), ?_⟩
    dsimp [φ]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u ↦ Real.exp (-u) * u ^ (p / 2))
  rw [himg] at hsub
  rw [Real.Gamma_eq_integral (by positivity : 0 < 1 + p / 2)]
  rw [show (1 + p / 2) - 1 = p / 2 by ring, hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  simp only [abs_of_pos hr0, smul_eq_mul, φ]
  have hpow : (r ^ 2 / 2) ^ (p / 2) = (r / √2) ^ p := by
    rw [show r ^ 2 / 2 = (r / √2) ^ 2 by rw [div_pow, Real.sq_sqrt zero_le_two],
      ← Real.rpow_natCast (r / √2) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ r / √2)]
    ring_nf
  rw [hpow, show -(r ^ 2 / 2) = -r ^ 2 / 2 by ring]

/-- A standard complex Gaussian variable `Z = (G₁ + i G₂) / √2` has absolute `p`-th moment
`Γ(1 + p / 2)` for every `p ≥ 0`, because `|Z|²` has the unit exponential law. -/
theorem integral_norm_stdComplexCoord_rpow (hp : 0 ≤ p) :
    (∫ z, ‖stdComplexCoord 1 0 z‖ ^ p ∂gaussianMeasure 2) = Real.Gamma (1 + p / 2) := by
  let g : ℝ → ℝ → ℝ := fun x y ↦ (√(x ^ 2 + y ^ 2) / √2) ^ p
  have hg_cont : Continuous (fun q : ℝ × ℝ ↦ g q.1 q.2) := by
    dsimp [g]
    exact Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr hp)
  have hg_bound (q : ℝ × ℝ) :
      g q.1 q.2 ≤ (1 + |q.1| ^ p) * 2 ^ p + 2 ^ p * (1 + |q.2| ^ p) := by
    dsimp [g]
    have hrad : √(q.1 ^ 2 + q.2 ^ 2) / √2 ≤ |q.1| + |q.2| := by
      have hsq : q.1 ^ 2 + q.2 ^ 2 ≤ (|q.1| + |q.2|) ^ 2 := by
        nlinarith [abs_nonneg q.1, abs_nonneg q.2, sq_abs q.1, sq_abs q.2]
      have hs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hs
      exact (div_le_self (Real.sqrt_nonneg _) Real.one_lt_sqrt_two.le).trans hs
    calc (√(q.1 ^ 2 + q.2 ^ 2) / √2) ^ p
      _ ≤ (|q.1| + |q.2|) ^ p := Real.rpow_le_rpow (by positivity) hrad hp
      _ ≤ (2 * max |q.1| |q.2|) ^ p :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [le_max_left |q.1| |q.2|, le_max_right |q.1| |q.2|]) hp
      _ = 2 ^ p * (max |q.1| |q.2|) ^ p := Real.mul_rpow zero_le_two (by positivity)
      _ ≤ 2 ^ p * (|q.1| ^ p + |q.2| ^ p) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases max_choice |q.1| |q.2| with hm | hm <;> rw [hm]
          · linarith [Real.rpow_nonneg (abs_nonneg q.2) p]
          · linarith [Real.rpow_nonneg (abs_nonneg q.1) p]
      _ ≤ (1 + |q.1| ^ p) * 2 ^ p + 2 ^ p * (1 + |q.2| ^ p) := by
          nlinarith [Real.rpow_nonneg zero_le_two p]
  have h1_gauss : Integrable (fun t : ℝ ↦ 1 + |t| ^ p) (gaussianReal 0 1) :=
    (integrable_const 1).add
      (integrable_abs_rpow_of_nat hp measurable_id (fun k ↦ integrable_pow_gaussian k))
  have hc_gauss : Integrable (fun _ : ℝ ↦ (2 : ℝ) ^ p) (gaussianReal 0 1) :=
    integrable_const ((2 : ℝ) ^ p)
  have hg_int : Integrable (fun q : ℝ × ℝ ↦ g q.1 q.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ((h1_gauss.mul_prod hc_gauss).add
      (hc_gauss.mul_prod h1_gauss)).mono' hg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
    exact hg_bound q
  have heq : (∫ z, ‖stdComplexCoord 1 0 z‖ ^ p ∂gaussianMeasure 2) =
      ∫ z, g (z 0) (z 1) ∂gaussianMeasure 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [g]
    rw [norm_standard_complex]
  rw [heq, gaussianMeasure_two_eq_prod hg_int, integral_prod _ hg_int]
  let F : ℝ × ℝ → ℝ := fun q ↦
    gaussianPDFReal 0 1 q.1 * (gaussianPDFReal 0 1 q.2 * g q.1 q.2)
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hF_cont : Continuous F :=
    (hpdf_cont.comp continuous_fst).mul ((hpdf_cont.comp continuous_snd).mul hg_cont)
  have hF_int : Integrable F := by
    have h1_leb : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t * (1 + |t| ^ p)) :=
      (integrable_pdf_mul_iff _).mp h1_gauss
    have h0_leb : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t * 2 ^ p) :=
      (integrable_gaussianPDFReal 0 1).mul_const (2 ^ p)
    have hprod := (h1_leb.mul_prod h0_leb).add (h0_leb.mul_prod h1_leb)
    rw [← Measure.volume_eq_prod] at hprod
    refine hprod.mono' hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    have hp1 : 0 ≤ gaussianPDFReal 0 1 q.1 := gaussianPDFReal_nonneg 0 1 q.1
    have hp2 : 0 ≤ gaussianPDFReal 0 1 q.2 := gaussianPDFReal_nonneg 0 1 q.2
    have hg0 : 0 ≤ g q.1 q.2 := by dsimp [g]; positivity
    have hF0 : 0 ≤ F q := mul_nonneg hp1 (mul_nonneg hp2 hg0)
    rw [Real.norm_of_nonneg hF0]
    have hb := mul_le_mul_of_nonneg_left (hg_bound q) (mul_nonneg hp1 hp2)
    have hrew1 : F q = (gaussianPDFReal 0 1 q.1 * gaussianPDFReal 0 1 q.2) * g q.1 q.2 :=
      (mul_assoc _ _ _).symm
    have hrew2 : (gaussianPDFReal 0 1 q.1 * gaussianPDFReal 0 1 q.2) *
        ((1 + |q.1| ^ p) * 2 ^ p + 2 ^ p * (1 + |q.2| ^ p)) =
        (gaussianPDFReal 0 1 q.1 * (1 + |q.1| ^ p)) * (gaussianPDFReal 0 1 q.2 * 2 ^ p) +
        (gaussianPDFReal 0 1 q.1 * 2 ^ p) * (gaussianPDFReal 0 1 q.2 * (1 + |q.2| ^ p)) := by ring
    rw [hrew1]
    exact hb.trans_eq hrew2
  have hiter : (∫ x, ∫ y, g x y ∂gaussianReal 0 1 ∂gaussianReal 0 1) = ∫ q, F q := by
    have hinner (x : ℝ) : (∫ y, g x y ∂gaussianReal 0 1) =
        ∫ y, gaussianPDFReal 0 1 y * g x y := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
      simp only [smul_eq_mul]
    simp_rw [hinner]
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp only [smul_eq_mul]
    rw [Measure.volume_eq_prod, integral_prod F hF_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change gaussianPDFReal 0 1 x * (∫ y, gaussianPDFReal 0 1 y * g x y) = ∫ y, F (x, y)
    rw [← integral_const_mul]
  rw [hiter, ← integral_comp_polarCoord_symm]
  have hpolar : ∀ q ∈ polarCoord.target,
      q.1 • F (polarCoord.symm q) =
        ((2 * Real.pi)⁻¹ * (q.1 * (Real.exp (-q.1 ^ 2 / 2) * (q.1 / √2) ^ p))) * (1 : ℝ) := by
    intro q hq
    rw [polarCoord_target] at hq
    have hr : 0 < q.1 := hq.1
    simp only [polarCoord_symm_apply, F, g, gaussianPDFReal_def, NNReal.coe_one, mul_one,
      sub_zero, smul_eq_mul]
    have hrad2 : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    have hexp : Real.exp (-(q.1 * Real.cos q.2) ^ 2 / 2) *
        Real.exp (-(q.1 * Real.sin q.2) ^ 2 / 2) = Real.exp (-q.1 ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      linarith [hrad2]
    have hsqrt : √((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) = q.1 := by
      rw [hrad2, Real.sqrt_sq hr.le]
    have hpi : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [hsqrt]
    calc q.1 * ((√(2 * Real.pi))⁻¹ * Real.exp (-(q.1 * Real.cos q.2) ^ 2 / 2) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-(q.1 * Real.sin q.2) ^ 2 / 2) * (q.1 / √2) ^ p))
      _ = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
            (q.1 * ((Real.exp (-(q.1 * Real.cos q.2) ^ 2 / 2) *
              Real.exp (-(q.1 * Real.sin q.2) ^ 2 / 2)) * (q.1 / √2) ^ p)) := by ring
      _ = (2 * Real.pi)⁻¹ * (q.1 * (Real.exp (-q.1 ^ 2 / 2) * (q.1 / √2) ^ p)) := by
            rw [hpi, hexp]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar, polarCoord_target,
    Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul
      (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * (r * (Real.exp (-r ^ 2 / 2) * (r / √2) ^ p)))
      (fun _ : ℝ ↦ (1 : ℝ)),
    integral_const_mul, radial_gamma_integral hp, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  simp only [smul_eq_mul, mul_one]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-- Complex two-component chaos moment comparison written directly in terms of Euler's
Gamma function `Γ(1 + p / 2)`. -/
theorem pair_moment_compare_gamma {F G : MvPolynomial (Fin n) ℝ}
    (hd : 0 < d) (hF : IsRealChaos d F) (hG : IsRealChaos d G) (hp : 1 ≤ p) :
    let energy := ∫ x, eval x F ^ 2 + eval x G ^ 2 ∂gaussianMeasure n
    let gap := (p - 2) * ((∫ x, (√(eval x F ^ 2 + eval x G ^ 2)) ^ p ∂gaussianMeasure n) -
      (√energy) ^ p * Real.Gamma (1 + p / 2))
    0 ≤ gap ∧ (1 < d → p ≠ 2 → 0 < energy → 0 < gap) := by
  have h := pair_moment_compare hd hF hG hp
  simpa only [integral_norm_stdComplexCoord_rpow (zero_le_one.trans hp)] using h

/-- Complex Wick polynomial moment comparison written directly in terms of Euler's Gamma
function `Γ(1 + p / 2)`. -/
theorem complexWick_moment_compare_gamma {k l : ℕ} (hd : 0 < k + l)
    (c : (Fin k → Fin n) → (Fin l → Fin n) → ℂ) (hp : 1 ≤ p) :
    let energy := ∫ x, ‖complexWick c x‖ ^ 2 ∂gaussianMeasure (n + n)
    let gap := (p - 2) * ((∫ x, ‖complexWick c x‖ ^ p ∂gaussianMeasure (n + n)) -
      (√energy) ^ p * Real.Gamma (1 + p / 2))
    0 ≤ gap ∧ (1 < k + l → p ≠ 2 → 0 < energy → 0 < gap) := by
  have h := complexWick_moment_compare hd c hp
  simpa only [integral_norm_stdComplexCoord_rpow (zero_le_one.trans hp)] using h

end complex_gamma

end Chaos
