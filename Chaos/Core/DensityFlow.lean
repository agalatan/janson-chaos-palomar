module

public import Chaos.Core.EntropyMass
public import Chaos.Core.DensityPlane

@[expose] public section

/-!
# The density of the absolute-moment deficit at the origin

Substitute `q = 1/r` in the regularized phase flow of the fresh polynomial. After the
fresh Gaussian pair is integrated out, the derivative at scale `r` is `r` times the
expected squared amplitude against a planar Gaussian average of the regularized kernel.
The planar approximate identity removes the regularization: it converges to the
Gaussian density of the shifted output at the origin, with an integrable majorant
`(1 - r)^(-1/2)` on the unit interval.

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory ProbabilityTheory MvPolynomial Filter Set Complex
open scoped Topology NNReal

noncomputable section
namespace Chaos.Core.Entropy

open EntropyKernel

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ} {r ε : ℝ}

/-- The scaled complex lift `F_r = r^(d/2) F(z(1/r))`. -/
def liftF (F : MvPolynomial (Fin n) ℝ) (d : ℕ) (r : ℝ) (x : Sample n) : ℂ :=
  ((√r ^ d : ℝ) : ℂ) * oldVal F r⁻¹ x

/-- The scaled amplitude `A_r = r^(d-1) (∑ (∂ᵢF)² - d)` at the lifted point. -/
def liftA (F : MvPolynomial (Fin n) ℝ) (d : ℕ) (r : ℝ) (x : Sample n) : ℂ :=
  ((r ^ (d - 1) : ℝ) : ℂ) * amp F d r⁻¹ x

/-- Scaled coefficient of the fresh Gaussian in the imaginary part. -/
def freshIm (d : ℕ) (r : ℝ) : ℝ := √r ^ d * major d r⁻¹

/-- Scaled coefficient of the fresh Gaussian in the real part. -/
def freshRe (d : ℕ) (r : ℝ) : ℝ := -(√r ^ d * minor d r⁻¹)

/-- The quadratic form `Q_r` of the shifted output. -/
def quadForm (d : ℕ) (r : ℝ) (z : ℂ) : ℝ := z.re ^ 2 / (1 - r ^ d) + z.im ^ 2 / (1 + r ^ d)

/-- The regularized integrand at scale `r`. -/
def densityReg (F : MvPolynomial (Fin n) ℝ) (d : ℕ) (ε r : ℝ) : ℝ :=
  r * ∫ x, ‖liftA F d r x‖ ^ 2 *
    Density.planar ε (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r) ∂law n

/-- The limiting integrand at scale `r`. -/
def densityLim (F : MvPolynomial (Fin n) ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  r / √(1 - r ^ (2 * d)) *
    ∫ x, ‖liftA F d r x‖ ^ 2 * Real.exp (-quadForm d r (liftF F d r x)) ∂law n

/-! ### Scalar identities -/

lemma sqrt_pow_sq (hr : 0 ≤ r) : (√r ^ d) ^ 2 = r ^ d := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr]

lemma two_freshIm_sq (hr : 0 < r) : 2 * freshIm d r ^ 2 = 1 + r ^ d := by
  have hp : 0 < r⁻¹ ^ d := pow_pos (inv_pos.mpr hr) d
  unfold freshIm major
  rw [mul_pow, sqrt_pow_sq hr.le, Real.sq_sqrt (by linarith), inv_pow]
  field_simp

lemma two_freshRe_sq (hr : 0 < r) (hr1 : r ≤ 1) : 2 * freshRe d r ^ 2 = 1 - r ^ d := by
  have hp : 1 ≤ r⁻¹ ^ d := one_le_pow₀ ((one_le_inv₀ hr).mpr hr1)
  unfold freshRe minor
  rw [neg_sq, mul_pow, sqrt_pow_sq hr.le, Real.sq_sqrt (by linarith), inv_pow]
  field_simp

lemma freshIm_ne (hr : 0 < r) : freshIm d r ≠ 0 := by
  intro h
  have := two_freshIm_sq (d := d) hr
  rw [h] at this
  linarith [pow_pos hr d]

lemma freshRe_ne (hd : 0 < d) (hr : 0 < r) (hr1 : r < 1) : freshRe d r ≠ 0 := by
  intro h
  have := two_freshRe_sq (d := d) hr hr1.le
  rw [h] at this
  linarith [pow_lt_one₀ hr.le hr1 (Nat.pos_iff_ne_zero.mp hd)]

lemma four_sq (hr : 0 < r) (hr1 : r ≤ 1) :
    4 * freshIm d r ^ 2 * freshRe d r ^ 2 = 1 - r ^ (2 * d) := by
  have h1 := two_freshIm_sq (d := d) hr
  have h2 := two_freshRe_sq (d := d) hr hr1
  rw [mul_comm 2 d, pow_mul]
  linear_combination (1 - r ^ d) * h1 + (2 * freshIm d r ^ 2) * h2

lemma inv_sqrt_le (hd : 0 < d) (hr : 0 ≤ r) (hr1 : r < 1) :
    1 / √(1 - r ^ (2 * d)) ≤ (1 - r) ^ (-(1 / 2 : ℝ)) := by
  have hp : r ^ (2 * d) ≤ r := pow_le_of_le_one hr hr1.le (by omega)
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
  exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))

private lemma norm_shift_sq (h : ℂ) (a b : ℝ) (p : ℝ × ℝ) :
    ‖PhaseBox.shift h a b p‖ ^ 2 = (h.re - b * p.2) ^ 2 + (h.im + a * p.1) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [PhaseBox.shift]
  ring

/-- The fresh mass at scale `1/r` is the planar kernel of the scaled output. -/
private lemma mass_shift (hr : 0 < r) (hε : 0 < ε) (H A : ℂ) (p : ℝ × ℝ) :
    mass (PhaseBox.shift H (major d r⁻¹) (minor d r⁻¹) p) A (ε * r⁻¹ ^ d) =
      r ^ d * ‖A‖ ^ 2 * Density.bump ε
        (((((√r ^ d : ℝ) : ℂ) * H).im + freshIm d r * p.1) ^ 2 +
          ((((√r ^ d : ℝ) : ℂ) * H).re + freshRe d r * p.2) ^ 2) := by
  have ht : 0 < r ^ d := pow_pos hr d
  have hS : ((((√r ^ d : ℝ) : ℂ) * H).im + freshIm d r * p.1) ^ 2 +
      ((((√r ^ d : ℝ) : ℂ) * H).re + freshRe d r * p.2) ^ 2 =
        r ^ d * ‖PhaseBox.shift H (major d r⁻¹) (minor d r⁻¹) p‖ ^ 2 := by
    rw [norm_shift_sq, Complex.im_ofReal_mul, Complex.re_ofReal_mul, ← sqrt_pow_sq hr.le]
    unfold freshIm freshRe
    ring
  rw [hS]
  unfold mass Density.bump
  have hN : 0 ≤ ‖PhaseBox.shift H (major d r⁻¹) (minor d r⁻¹) p‖ ^ 2 := sq_nonneg _
  generalize ‖PhaseBox.shift H (major d r⁻¹) (minor d r⁻¹) p‖ ^ 2 = N at hN ⊢
  have h1 : 0 < r ^ d * N + ε := by nlinarith [mul_nonneg ht.le hN]
  have h2 : N + ε * r⁻¹ ^ d = (r ^ d * N + ε) / r ^ d := by
    rw [inv_pow]
    field_simp
  rw [h2, inv_pow]
  field_simp


/-! ### The flow in the variable `r` -/

/-- Integrating out the fresh pair turns the mass at scale `1/r` into the regularized
integrand at `r`. -/
private lemma mass_integral (hF : WienerChaos d F) (hd : 0 < d) (hε : 0 < ε)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ (d - 1) * ∫ x, mass ((freshFlow hF hd hε).h r⁻¹ x) ((freshFlow hF hd hε).a r⁻¹ x)
      ((freshFlow hF hd hε).reg r⁻¹) ∂law (n + 1) = densityReg F d ε r := by
  set f := freshFlow hF hd hε
  have hq : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
  have hs : ∀ p : Sample n × ℝ × ℝ,
      mass (f.h r⁻¹ (prepend p)) (f.a r⁻¹ (prepend p)) (f.reg r⁻¹) =
        mass (PhaseBox.shift (oldVal F r⁻¹ p.1) (major d r⁻¹) (minor d r⁻¹) p.2)
          (amp F d r⁻¹ p.1) (ε * r⁻¹ ^ d) := fun p ↦ split_mass hF hd hε r⁻¹ p
  have hi : Integrable (fun p : Sample n × ℝ × ℝ ↦
      mass (PhaseBox.shift (oldVal F r⁻¹ p.1) (major d r⁻¹) (minor d r⁻¹) p.2)
        (amp F d r⁻¹ p.1) (ε * r⁻¹ ^ d))
      ((law n).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
    ((integrable_comp_prepend _).mpr (f.integrable_mass hq)).congr
      (Eventually.of_forall hs)
  have hin (x : Sample n) :
      ∫ y, mass (PhaseBox.shift (oldVal F r⁻¹ x) (major d r⁻¹) (minor d r⁻¹) y)
        (amp F d r⁻¹ x) (ε * r⁻¹ ^ d) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      r ^ d * ‖amp F d r⁻¹ x‖ ^ 2 *
        Density.planar ε (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r) := by
    simp_rw [mass_shift hr hε]
    rw [integral_const_mul]
    rfl
  rw [← integral_comp_prepend, integral_congr_ae (Eventually.of_forall hs), integral_prod _ hi]
  unfold densityReg
  rw [← integral_const_mul (r ^ (d - 1)), ← integral_const_mul r]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hin x]
  unfold liftA
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _)]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- The regularized phase is the integral of the regularized integrand over `(0, 1)`. -/
theorem phase_eq_integral (hF : WienerChaos d F) (hd : 0 < d) (hε : 0 < ε) :
    IntervalIntegrable (densityReg F d ε) volume 0 1 ∧
      phaseRegularized d F ε = ∫ r in (0 : ℝ)..1, densityReg F d ε r := by
  set f := freshFlow hF hd hε
  have hfd : f.d = d := rfl
  let ψ : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else f.slope r⁻¹
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (densityReg F d ε r) r := by
    intro r hr
    have hq : 1 < r⁻¹ := (one_lt_inv₀ hr.1).mpr hr.2
    have h1 := (f.hasDerivAt_slope hq).comp r (hasDerivAt_inv hr.1.ne')
    have heq : ψ =ᶠ[𝓝 r] f.slope ∘ (fun t ↦ t⁻¹) := by
      filter_upwards [lt_mem_nhds hr.1] with t ht
      simp [ψ, not_le.mpr ht]
    refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [← mass_integral hF hd hε hr.1 hr.2.le, hfd]
    have hr0 := hr.1.ne'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel, inv_pow]
    field_simp
    ring
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = f.slope 1 := by simp [ψ]
  have hc0 : ContinuousWithinAt ψ (Icc 0 1) 0 := by
    rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ← continuousWithinAt_Ioi_iff_Ici,
      ContinuousWithinAt, hψ0]
    refine (f.tendsto_slope.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [ψ, not_le.mpr (show (0 : ℝ) < t from ht)]
  have hc1 : ContinuousWithinAt ψ (Icc 0 1) 1 := by
    rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic,
      ContinuousWithinAt, hψ1]
    have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[<] 1) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((continuousAt_inv₀ (one_ne_zero (α := ℝ))).tendsto).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact (one_lt_inv₀ ht.1).mpr ht.2
    have hs1 : f.slope 1 = (∫ x, f.G 1 x ∂law (n + 1)).re := by simp [Flow.slope]
    rw [hs1]
    refine (f.tendsto_boundary.comp hinv).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    simp [ψ, not_le.mpr ht.1]
  have hcont : ContinuousOn ψ (Icc 0 1) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0]
      exact hc0
    rcases eq_or_lt_of_le hr.2 with h1 | h1
    · rw [h1]
      exact hc1
    exact (hderiv r ⟨h0, h1⟩).continuousAt.continuousWithinAt
  have hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ densityReg F d ε r := fun r hr ↦
    mul_nonneg hr.1.le (integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (Density.planar_nonneg hε _ _ _ _))
  have hint : IntervalIntegrable (densityReg F d ε) volume 0 1 :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (by rwa [uIcc_of_le zero_le_one])
      (by simpa using hderiv) (by simpa using hpos)
  refine ⟨hint, ?_⟩
  rw [← fresh_boundary hF hd hε, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hcont hderiv hint, hψ0, hψ1, sub_zero]

/-! ### A uniform majorant for the amplitude -/

private lemma totalDegree_pderiv_le' (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  change (pderiv i P).support.sup (fun s ↦ s.sum fun _ e ↦ e) ≤ P.totalDegree - 1
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hmem : s + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hs
    rw [h0, zero_mul]
  have hle : (s + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

private lemma wDeg_gam (hF : WienerChaos d F) :
    WDeg (fun _ ↦ 1) (2 * (d - 1)) (MvPolynomial.map ofRealHom (gam F F)) := by
  intro m hm
  have hm' : m ∈ (gam F F).support := by
    rw [mem_support_iff] at hm ⊢
    simpa [MvPolynomial.coeff_map] using hm
  have hdeg : (gam F F).totalDegree ≤ 2 * (d - 1) := by
    unfold gam
    refine totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans ?_
    have := (totalDegree_pderiv_le' i F).trans (Nat.sub_le_sub_right hF.deg 1)
    omega
  simpa [Finsupp.sum_fintype] using (le_totalDegree hm').trans hdeg

private lemma norm_ellipse_le {q : ℝ} (hq : 1 ≤ q) (x y : ℝ) :
    ‖ellipse 1 q x y‖ ≤ √(q ^ 1) * (|x| + |y|) := by
  have hmaj : major 1 q ≤ √(q ^ 1) := Real.sqrt_le_sqrt (by rw [pow_one]; linarith)
  have hmin : minor 1 q ≤ √(q ^ 1) := Real.sqrt_le_sqrt (by rw [pow_one]; linarith)
  unfold ellipse
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (major_pos 1 hq), abs_of_nonneg (show 0 ≤ minor 1 q from Real.sqrt_nonneg _),
    mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hmaj (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hmin (abs_nonneg _))

private def radius (x : Sample n) (i : Fin n) : ℝ := |x.1 i| + |x.2 i|

private lemma bound_eval_radius (P : MvPolynomial (Fin n) ℝ) :
    Bound Set.univ (fun _ (x : Sample n) ↦ (eval (radius x) P : ℂ)) := by
  have hr (i : Fin n) : Bound Set.univ (fun _ (x : Sample n) ↦ (radius x i : ℂ)) := by
    have h₁ : Bound Set.univ (fun _ (x : Sample n) ↦ Complex.ofReal |x.1 i|) :=
      (Bound.fst i).mono fun _ _ _ ↦ by simp
    have h₂ : Bound Set.univ (fun _ (x : Sample n) ↦ Complex.ofReal |x.2 i|) :=
      (Bound.snd i).mono fun _ _ _ ↦ by simp
    simpa only [radius, Complex.ofReal_add] using h₁.add h₂
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (Bound.const (n := n) (s := Set.univ) (a : ℂ))
  | add p q hp hq => simpa only [map_add, Complex.ofReal_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X, Complex.ofReal_mul] using hp.mul (hr i)

/-- One integrable function bounds the squared amplitude at every scale in `(0, 1]`. -/
theorem liftA_envelope (hF : WienerChaos d F) :
    ∃ B : Sample n → ℝ, Integrable B (law n) ∧
      ∀ r, 0 < r → r ≤ 1 → ∀ x, ‖liftA F d r x‖ ^ 2 ≤ B x := by
  obtain ⟨Q, hQ⟩ := (wDeg_gam hF).exists_eval_bound
  have hb : Bound Set.univ (fun _ (x : Sample n) ↦ ((eval (radius x) Q + d : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using
      (bound_eval_radius Q).add (Bound.const (d : ℂ))
  obtain ⟨b, hbi, hble⟩ := hb.moments
  refine ⟨fun x ↦ b x ^ 2, hbi 2, fun r hr hr1 x ↦ ?_⟩
  set q := r⁻¹
  have hq : 1 ≤ q := (one_le_inv₀ hr).mpr hr1
  have hz : ‖eval (oldZ q x) (MvPolynomial.map ofRealHom (gam F F))‖ ≤
      √(q ^ (2 * (d - 1))) * eval (radius x) Q :=
    hQ q hq (oldZ q x) (radius x) fun i ↦ norm_ellipse_le hq _ _
  have hsq : √(q ^ (2 * (d - 1))) = q ^ (d - 1) := by
    rw [mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg (zero_le_one.trans hq) _)]
  have hrq : r ^ (d - 1) * q ^ (d - 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  have hr' : r ^ (d - 1) ≤ 1 := pow_le_one₀ hr.le hr1
  have hrpos : 0 ≤ r ^ (d - 1) := pow_nonneg hr.le _
  have key : ‖liftA F d r x‖ ≤ eval (radius x) Q + d := by
    unfold liftA amp oldVal
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrpos]
    have ht := norm_sub_le (eval (oldZ q x) (MvPolynomial.map ofRealHom (gam F F))) (d : ℂ)
    rw [Complex.norm_natCast] at ht
    rw [hsq] at hz
    calc r ^ (d - 1) * ‖eval (oldZ q x) (MvPolynomial.map ofRealHom (gam F F)) - d‖
        ≤ r ^ (d - 1) * (q ^ (d - 1) * eval (radius x) Q + d) :=
          mul_le_mul_of_nonneg_left (ht.trans (by linarith)) hrpos
      _ = eval (radius x) Q + r ^ (d - 1) * d := by rw [mul_add, ← mul_assoc, hrq, one_mul]
      _ ≤ eval (radius x) Q + d := by nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have h0 : ‖((eval (radius x) Q + d : ℝ) : ℂ)‖ ≤ b x := hble 0 trivial x
  rw [Complex.norm_real, Real.norm_eq_abs] at h0
  exact pow_le_pow_left₀ (norm_nonneg _) (key.trans ((le_abs_self _).trans h0)) 2

/-! ### Measurability and the limit of the regularization -/

lemma continuous_oldVal (P : MvPolynomial (Fin n) ℝ) (q : ℝ) :
    Continuous (oldVal P q) :=
  ((old_cont P).comp (Continuous.prodMk_right q)).congr fun _ ↦ rfl

lemma continuous_liftF (r : ℝ) : Continuous (liftF F d r) :=
  continuous_const.mul (continuous_oldVal F r⁻¹)

lemma continuous_liftA (r : ℝ) : Continuous (liftA F d r) :=
  continuous_const.mul ((continuous_oldVal (gam F F) r⁻¹).sub continuous_const)

private lemma aesm_reg (ε r : ℝ) :
    AEStronglyMeasurable (fun x ↦ ‖liftA F d r x‖ ^ 2 *
      Density.planar ε (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r))
      (law n) := by
  have hm : Measurable (fun z : Sample n × (ℝ × ℝ) ↦ Density.bump ε
      (((liftF F d r z.1).im + freshIm d r * z.2.1) ^ 2 +
        ((liftF F d r z.1).re + freshRe d r * z.2.2) ^ 2)) := by
    refine (Density.measurable_bump ε).comp (Continuous.measurable ?_)
    have h1 : Continuous (fun z : Sample n × (ℝ × ℝ) ↦ (liftF F d r z.1).im) :=
      (Complex.continuous_im.comp (continuous_liftF (F := F) (d := d) r)).comp continuous_fst
    have h2 : Continuous (fun z : Sample n × (ℝ × ℝ) ↦ (liftF F d r z.1).re) :=
      (Complex.continuous_re.comp (continuous_liftF (F := F) (d := d) r)).comp continuous_fst
    fun_prop
  have hp := (hm.stronglyMeasurable.integral_prod_right'
    (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))).aestronglyMeasurable (μ := law n)
  exact ((continuous_liftA (F := F) (d := d) r).norm.pow 2).aestronglyMeasurable.mul hp

private lemma reg_le (hd : 0 < d) (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1) (x : Sample n) :
    Density.planar ε (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r) ≤
      1 / √(1 - r ^ (2 * d)) := by
  rw [← four_sq hr hr1.le]
  exact Density.planar_le hε (freshIm_ne hr) (freshRe_ne hd hr hr1)

/-- For fixed `r ∈ (0, 1)` the regularization disappears under the expectation. -/
private lemma tendsto_inner (hd : 0 < d) (hr : 0 < r) (hr1 : r < 1) {B : Sample n → ℝ}
    (hB : Integrable B (law n)) (hBle : ∀ x, ‖liftA F d r x‖ ^ 2 ≤ B x) :
    Tendsto (fun ε ↦ ∫ x, ‖liftA F d r x‖ ^ 2 *
        Density.planar ε (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r)
          ∂law n) (𝓝[>] 0)
      (𝓝 (1 / √(1 - r ^ (2 * d)) *
        ∫ x, ‖liftA F d r x‖ ^ 2 * Real.exp (-quadForm d r (liftF F d r x)) ∂law n)) := by
  have ha := freshIm_ne (d := d) hr
  have hb := freshRe_ne hd hr hr1
  have h4 := four_sq (d := d) hr hr1.le
  have e1 := two_freshIm_sq (d := d) hr
  have e2 := two_freshRe_sq (d := d) hr hr1.le
  have hlim : (∫ x, ‖liftA F d r x‖ ^ 2 *
      (Real.exp (-((liftF F d r x).im ^ 2 / (2 * freshIm d r ^ 2)) -
        (liftF F d r x).re ^ 2 / (2 * freshRe d r ^ 2)) /
          √(4 * freshIm d r ^ 2 * freshRe d r ^ 2)) ∂law n) =
      1 / √(1 - r ^ (2 * d)) *
        ∫ x, ‖liftA F d r x‖ ^ 2 * Real.exp (-quadForm d r (liftF F d r x)) ∂law n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [e1, e2, h4, quadForm]
    rw [show -((liftF F d r x).im ^ 2 / (1 + r ^ d)) - (liftF F d r x).re ^ 2 / (1 - r ^ d) =
      -((liftF F d r x).re ^ 2 / (1 - r ^ d) + (liftF F d r x).im ^ 2 / (1 + r ^ d)) by ring]
    ring
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ B x * (1 / √(1 - r ^ (2 * d))))
    (Eventually.of_forall fun ε ↦ aesm_reg ε r) ?_ (hB.mul_const _)
    (Eventually.of_forall fun x ↦ (Density.tendsto_planar ha hb).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine Eventually.of_forall fun x ↦ ?_
  have hp := Density.planar_nonneg hε (liftF F d r x).im (freshIm d r) (liftF F d r x).re
    (freshRe d r)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
  exact mul_le_mul (hBle x) (reg_le hd hε hr hr1 x) hp ((sq_nonneg _).trans (hBle x))

lemma ae_ne_one : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 1 := by
  rw [ae_iff]
  simp

private lemma reg_bound (hd : 0 < d) (hε : 0 < ε) {B : Sample n → ℝ}
    (hB : Integrable B (law n)) (hBle : ∀ r, 0 < r → r ≤ 1 → ∀ x, ‖liftA F d r x‖ ^ 2 ≤ B x)
    (hB0 : ∀ x, 0 ≤ B x) (hr0 : 0 < r) (hlt : r < 1) :
    ‖densityReg F d ε r‖ ≤ (∫ x, B x ∂law n) * (1 - r) ^ (-(1 / 2 : ℝ)) := by
  have hC : 0 ≤ ∫ x, B x ∂law n := integral_nonneg hB0
  have hk := inv_sqrt_le hd hr0.le hlt
  have hint : Integrable (fun x ↦ B x * (1 / √(1 - r ^ (2 * d)))) (law n) := hB.mul_const _
  have hmono : (∫ x, ‖liftA F d r x‖ ^ 2 *
      Density.planar ε (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r)
        ∂law n) ≤ (∫ x, B x ∂law n) * (1 / √(1 - r ^ (2 * d))) := by
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _)
      (Density.planar_nonneg hε _ _ _ _)) hint (Eventually.of_forall fun x ↦ ?_)
    exact mul_le_mul (hBle r hr0 hlt.le x) (reg_le hd hε hr0 hlt x)
      (Density.planar_nonneg hε _ _ _ _) (hB0 x)
  have hnn : 0 ≤ densityReg F d ε r := mul_nonneg hr0.le (integral_nonneg fun x ↦
    mul_nonneg (sq_nonneg _) (Density.planar_nonneg hε _ _ _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hk0 : 0 ≤ 1 / √(1 - r ^ (2 * d)) := by positivity
  calc densityReg F d ε r ≤ r * ((∫ x, B x ∂law n) * (1 / √(1 - r ^ (2 * d)))) :=
        mul_le_mul_of_nonneg_left hmono hr0.le
    _ ≤ 1 * ((∫ x, B x ∂law n) * (1 / √(1 - r ^ (2 * d)))) :=
        mul_le_mul_of_nonneg_right hlt.le (mul_nonneg hC hk0)
    _ ≤ (∫ x, B x ∂law n) * (1 - r) ^ (-(1 / 2 : ℝ)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hk hC

private lemma reg_tendsto (hd : 0 < d) {B : Sample n → ℝ} (hB : Integrable B (law n))
    (hBle : ∀ r, 0 < r → r ≤ 1 → ∀ x, ‖liftA F d r x‖ ^ 2 ≤ B x) (hr0 : 0 < r) (hlt : r < 1) :
    Tendsto (fun ε ↦ densityReg F d ε r) (𝓝[>] 0) (𝓝 (densityLim F d r)) := by
  have he : densityLim F d r = r * (1 / √(1 - r ^ (2 * d)) *
      ∫ x, ‖liftA F d r x‖ ^ 2 * Real.exp (-quadForm d r (liftF F d r x)) ∂law n) := by
    unfold densityLim
    ring
  rw [he]
  exact (tendsto_inner hd hr0 hlt hB (hBle r hr0 hlt.le)).const_mul r

lemma bound_integrable (C : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ C * (1 - r) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1
  simp only [sub_zero, sub_self] at h
  exact h.symm.const_mul C

/-- The limiting density is integrable on the unit interval. -/
theorem densityLim_intervalIntegrable (hF : WienerChaos d F) (hd : 0 < d) :
    IntervalIntegrable (densityLim F d) volume 0 1 := by
  obtain ⟨B, hB, hBle⟩ := liftA_envelope hF
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ (sq_nonneg _).trans (hBle 1 one_pos le_rfl x)
  have hseq : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ by simp only [mem_Ioi]; positivity⟩
  have hk (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hae : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1), r ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_one] with r hr1 hr
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
  have hb := bound_integrable (∫ x, B x ∂law n)
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one] at hb
  refine hb.mono' ?_ ?_
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k : ℕ ↦ densityReg F d (1 / ((k : ℝ) + 1))) (fun k ↦ ?_) ?_
    · have h := (phase_eq_integral hF hd (hk k)).1
      rw [intervalIntegrable_iff, uIoc_of_le zero_le_one] at h
      exact h.aestronglyMeasurable
    · filter_upwards [hae] with r hr
      exact (reg_tendsto hd hB hBle hr.1 hr.2).comp hseq
  · filter_upwards [hae] with r hr
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (reg_tendsto hd hB hBle hr.1 hr.2)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact reg_bound hd hε hB hBle hB0 hr.1 hr.2

/-- The density formula at the origin, in the core normalization. -/
theorem density_endpoint_core (hF : WienerChaos d F) (hd : 0 < d) (hv : gaussE n (F ^ 2) = 1) :
    2 * (d : ℝ) * (1 - (∫ x, |eval x F| ∂stdGaussian n) / √(2 / Real.pi)) =
      ∫ r in (0 : ℝ)..1, densityLim F d r := by
  obtain ⟨B, hB, hBle⟩ := liftA_envelope hF
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ (sq_nonneg _).trans (hBle 1 one_pos le_rfl x)
  refine tendsto_nhds_unique (hF.tendsto_phaseRegularized hv) ?_
  have heq : (fun ε ↦ ∫ r in (0 : ℝ)..1, densityReg F d ε r) =ᶠ[𝓝[>] 0]
      phaseRegularized d F := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (phase_eq_integral hF hd hε).2.symm
  refine Tendsto.congr' heq ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun r ↦ (∫ x, B x ∂law n) * (1 - r) ^ (-(1 / 2 : ℝ))) ?_ ?_ (bound_integrable _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (intervalIntegrable_iff.mp (phase_eq_integral hF hd hε).1).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_ne_one] with r hr1 hr
    rw [uIoc_of_le zero_le_one] at hr
    exact reg_bound hd hε hB hBle hB0 hr.1 (lt_of_le_of_ne hr.2 hr1)
  · filter_upwards [ae_ne_one] with r hr1 hr
    rw [uIoc_of_le zero_le_one] at hr
    exact reg_tendsto hd hB hBle hr.1 (lt_of_le_of_ne hr.2 hr1)

end Chaos.Core.Entropy
