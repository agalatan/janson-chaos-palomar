module

public import Chaos.Core.DensityFlow
public import Chaos.Core.DensityPolar
public import Chaos.Core.MomentApproximation
public import Chaos.Core.MomentPrimitive
public import Chaos.Core.MomentCutoff
public import Chaos.Core.MomentTest

@[expose] public section

/-!
# The density of the squared-excess gap on spheres

Test the regularized phase identity against a finite bump combination that approximates a
smooth cutoff of the squared excess at radius `b`. The bump side becomes a planar Gaussian
average of the smoothed cutoff derivative, i.e. a three-dimensional Gaussian integral of a
radial profile concentrated near `b`. As the cutoff sharpens, the squared-excess side tends
to the gap at `b` and the Gaussian side to `b/2` times the surface integral of the Gaussian
density of the shifted output over the sphere of radius `b`.

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory ProbabilityTheory MvPolynomial Filter Set Complex
open scoped Topology NNReal Real

noncomputable section
namespace Chaos.Core.Entropy

open EntropyKernel

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ} {r : ℝ}

/-- The planar test integrand at scale `r` for a radial profile `φ`. -/
def testReg (F : MvPolynomial (Fin n) ℝ) (d : ℕ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * ∫ x, ‖liftA F d r x‖ ^ 2 *
    Density.planarWith φ (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r) ∂law n

/-- The shell integrand at radius `b`: the surface integral over the sphere of radius `b` of
the Gaussian density of the shifted output. -/
def shellCore (F : MvPolynomial (Fin n) ℝ) (d : ℕ) (b r : ℝ) : ℝ :=
  r * ∫ x, ‖liftA F d r x‖ ^ 2 *
    Density.shell (liftF F d r x).re (freshRe d r) (liftF F d r x).im (freshIm d r) b ∂law n

lemma densityReg_eq_testReg (ε : ℝ) : densityReg F d ε = testReg F d (Density.bump ε) := rfl

/-! ### Measurability -/

lemma measurable_liftF : Measurable (fun p : ℝ × Sample n ↦ liftF F d p.1 p.2) := by
  have hm : Measurable (Function.uncurry (oldVal F)) := (old_cont F).measurable
  have e : (fun p : ℝ × Sample n ↦ oldVal F p.1⁻¹ p.2) =
      Function.uncurry (oldVal F) ∘ (fun p : ℝ × Sample n ↦ (p.1⁻¹, p.2)) := funext fun _ ↦ rfl
  have h : Measurable (fun p : ℝ × Sample n ↦ oldVal F p.1⁻¹ p.2) := by
    rw [e]
    exact hm.comp (measurable_fst.inv.prodMk measurable_snd)
  unfold liftF
  exact (Complex.measurable_ofReal.comp
    ((Real.continuous_sqrt.measurable.comp measurable_fst).pow_const d)).mul h

lemma measurable_liftA : Measurable (fun p : ℝ × Sample n ↦ liftA F d p.1 p.2) := by
  have hm : Measurable (Function.uncurry (oldVal (gam F F))) := (old_cont (gam F F)).measurable
  have e : (fun p : ℝ × Sample n ↦ oldVal (gam F F) p.1⁻¹ p.2) =
      Function.uncurry (oldVal (gam F F)) ∘ (fun p : ℝ × Sample n ↦ (p.1⁻¹, p.2)) :=
    funext fun _ ↦ rfl
  have h : Measurable (fun p : ℝ × Sample n ↦ oldVal (gam F F) p.1⁻¹ p.2) := by
    rw [e]
    exact hm.comp (measurable_fst.inv.prodMk measurable_snd)
  unfold liftA amp
  exact (Complex.measurable_ofReal.comp (measurable_fst.pow_const (d - 1))).mul
    (h.sub measurable_const)

lemma measurable_freshIm : Measurable (freshIm d) := by
  unfold freshIm major
  have := Real.continuous_sqrt.measurable
  fun_prop

lemma measurable_freshRe : Measurable (freshRe d) := by
  unfold freshRe minor
  have := Real.continuous_sqrt.measurable
  fun_prop

lemma measurable_scale {Φ : ℝ → Sample n → ℝ} (hΦ : Measurable (fun p : ℝ × Sample n ↦ Φ p.1 p.2)) :
    Measurable (fun r ↦ r * ∫ x, Φ r x ∂law n) :=
  measurable_id.mul (hΦ.stronglyMeasurable.integral_prod_right' (ν := law n)).measurable

lemma measurable_planar_param {α : Type*} [MeasurableSpace α] {φ : ℝ → ℝ} (hφ : Measurable φ)
    {u a v b : α → ℝ} (hu : Measurable u) (ha : Measurable a) (hv : Measurable v)
    (hb : Measurable b) :
    Measurable (fun x ↦ Density.planarWith φ (u x) (a x) (v x) (b x)) := by
  have h : Measurable (fun z : α × (ℝ × ℝ) ↦
      φ ((u z.1 + a z.1 * z.2.1) ^ 2 + (v z.1 + b z.1 * z.2.2) ^ 2)) := by
    have g0 : Measurable (fun z : α × (ℝ × ℝ) ↦ u z.1) := hu.comp measurable_fst
    have g1 : Measurable (fun z : α × (ℝ × ℝ) ↦ a z.1) := ha.comp measurable_fst
    have g2 : Measurable (fun z : α × (ℝ × ℝ) ↦ v z.1) := hv.comp measurable_fst
    have g3 : Measurable (fun z : α × (ℝ × ℝ) ↦ b z.1) := hb.comp measurable_fst
    exact hφ.comp (by fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))).measurable

private lemma meas_re : Measurable (fun p : ℝ × Sample n ↦ (liftF F d p.1 p.2).re) :=
  Complex.measurable_re.comp measurable_liftF

private lemma meas_im : Measurable (fun p : ℝ × Sample n ↦ (liftF F d p.1 p.2).im) :=
  Complex.measurable_im.comp measurable_liftF

private lemma meas_amp : Measurable (fun p : ℝ × Sample n ↦ ‖liftA F d p.1 p.2‖ ^ 2) :=
  measurable_liftA.norm.pow_const 2

private lemma meas_fIm : Measurable (fun p : ℝ × Sample n ↦ freshIm d p.1) :=
  measurable_freshIm.comp measurable_fst

private lemma meas_fRe : Measurable (fun p : ℝ × Sample n ↦ freshRe d p.1) :=
  measurable_freshRe.comp measurable_fst

lemma measurable_test_joint {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Sample n ↦ ‖liftA F d p.1 p.2‖ ^ 2 *
      Density.planarWith φ (liftF F d p.1 p.2).im (freshIm d p.1) (liftF F d p.1 p.2).re
        (freshRe d p.1)) :=
  meas_amp.mul (measurable_planar_param hφ meas_im meas_fIm meas_re meas_fRe)

lemma measurable_shell_joint (b : ℝ) :
    Measurable (fun p : ℝ × Sample n ↦ ‖liftA F d p.1 p.2‖ ^ 2 *
      Density.shell (liftF F d p.1 p.2).re (freshRe d p.1) (liftF F d p.1 p.2).im
        (freshIm d p.1) b) :=
  meas_amp.mul (Density.measurable_shell meas_re meas_fRe meas_im meas_fIm b)

lemma measurable_testReg {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable (testReg F d φ) :=
  measurable_scale (measurable_test_joint hφ)

lemma measurable_shellCore (b : ℝ) : Measurable (shellCore F d b) :=
  measurable_scale (measurable_shell_joint b)

lemma aesm_test {φ : ℝ → ℝ} (hφ : Measurable φ) (r : ℝ) :
    AEStronglyMeasurable (fun x ↦ ‖liftA F d r x‖ ^ 2 *
      Density.planarWith φ (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r))
      (law n) :=
  ((measurable_test_joint hφ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

lemma aesm_shell (b r : ℝ) :
    AEStronglyMeasurable (fun x ↦ ‖liftA F d r x‖ ^ 2 *
      Density.shell (liftF F d r x).re (freshRe d r) (liftF F d r x).im (freshIm d r) b)
      (law n) :=
  ((measurable_shell_joint b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-! ### Linearity and monotonicity in the profile -/

section profile

variable {φ ψ : ℝ → ℝ} {K : ℝ}

lemma integrable_planar_arg (hφ : Measurable φ) (hK : ∀ s, 0 ≤ s → |φ s| ≤ K) (u a v b : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ φ ((u + a * p.1) ^ 2 + (v + b * p.2) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  Integrable.of_bound (hφ.comp (by fun_prop)).aestronglyMeasurable K
    (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hK _ (by positivity))

lemma planarWith_abs_le (hK : ∀ s, 0 ≤ s → |φ s| ≤ K) (u a v b : ℝ) :
    |Density.planarWith φ u a v b| ≤ K := by
  have h := norm_integral_le_of_norm_le_const (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun p : ℝ × ℝ ↦ φ ((u + a * p.1) ^ 2 + (v + b * p.2) ^ 2)) (C := K)
    (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hK _ (by positivity))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one, Density.planarWith] using h

lemma integrable_test (hF : WienerChaos d F) (hφ : Measurable φ) (hK : ∀ s, 0 ≤ s → |φ s| ≤ K)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    Integrable (fun x ↦ ‖liftA F d r x‖ ^ 2 *
      Density.planarWith φ (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r))
      (law n) := by
  obtain ⟨B, hB, hBle⟩ := liftA_envelope hF
  refine (hB.mul_const K).mono' (aesm_test hφ r)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (hBle r hr hr1 x) (planarWith_abs_le hK _ _ _ _) (abs_nonneg _)
    ((sq_nonneg _).trans (hBle r hr hr1 x))

lemma testReg_sum (hF : WienerChaos d F) {m : ℕ} (c : Fin m → ℝ) {Φ : Fin m → ℝ → ℝ}
    (hΦ : ∀ i, Measurable (Φ i)) {L : Fin m → ℝ} (hL : ∀ i s, 0 ≤ s → |Φ i s| ≤ L i)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    testReg F d (fun s ↦ ∑ i, c i * Φ i s) r = ∑ i, c i * testReg F d (Φ i) r := by
  have hp (u a v b : ℝ) : Density.planarWith (fun s ↦ ∑ i, c i * Φ i s) u a v b =
      ∑ i, c i * Density.planarWith (Φ i) u a v b := by
    unfold Density.planarWith
    rw [integral_finsetSum _ fun i _ ↦ (integrable_planar_arg (hΦ i) (hL i) u a v b).const_mul
      (c i)]
    simp_rw [integral_const_mul]
  unfold testReg
  simp_rw [hp, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ ((integrable_test hF (hΦ i) (hL i) hr hr1).const_mul (c i)).congr
    (Eventually.of_forall fun x ↦ by simp only; ring), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun x ↦ ‖liftA F d r x‖ ^ 2 * (c i * Density.planarWith (Φ i) (liftF F d r x).im
      (freshIm d r) (liftF F d r x).re (freshRe d r))) = fun x ↦ c i * (‖liftA F d r x‖ ^ 2 *
      Density.planarWith (Φ i) (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r))
      from funext fun x ↦ by ring, integral_const_mul]
  ring

lemma testReg_mono (hF : WienerChaos d F) (hφ : Measurable φ) (hψ : Measurable ψ) {Kφ Kψ : ℝ}
    (hKφ : ∀ s, 0 ≤ s → |φ s| ≤ Kφ) (hKψ : ∀ s, 0 ≤ s → |ψ s| ≤ Kψ)
    (hle : ∀ s, 0 ≤ s → φ s ≤ ψ s) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    testReg F d φ r ≤ testReg F d ψ r := by
  rcases eq_or_lt_of_le hr with h0 | hr0
  · simp [testReg, ← h0]
  unfold testReg
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_test hF hφ hKφ hr0 hr1)
    (integrable_test hF hψ hKψ hr0 hr1) fun x ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hr
  exact integral_mono (integrable_planar_arg hφ hKφ _ _ _ _) (integrable_planar_arg hψ hKψ _ _ _ _)
    fun p ↦ hle _ (by positivity)

end profile

/-! ### Testing the phase identity against bump combinations -/

section test

variable {f J : ℝ → ℝ} {M : ℝ}

private lemma bump_abs_le {e : ℝ} (he : 0 < e) (s : ℝ) (hs : 0 ≤ s) :
    |Density.bump e s| ≤ 2 / e := by
  rw [abs_of_nonneg (Density.bump_nonneg he hs)]
  exact Density.bump_le he hs

/-- A bump combination that dominates the smoothed profile with a small weighted error
squeezes the planar test integrand. -/
lemma test_sandwich (hF : WienerChaos d F) (hf : Continuous f) (hM : ∀ s, |f s| ≤ M)
    {m : ℕ} {c a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ s : ℝ, 0 ≤ s → 0 ≤ (∑ i, c i * Moments.bump (a i) s) - Moments.smooth f s ∧
      (∑ i, c i * Moments.bump (a i) s) - Moments.smooth f s ≤ ε * Moments.bump 1 s)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    testReg F d (Moments.smooth f) r ≤ ∑ i, c i * densityReg F d (a i) r ∧
      ∑ i, c i * densityReg F d (a i) r ≤
        testReg F d (Moments.smooth f) r + ε * densityReg F d 1 r := by
  rcases eq_or_lt_of_le hr with h0 | hr0
  · subst h0
    simp only [testReg, densityReg, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, le_refl,
      and_self]
  have hbm : ∀ e, Measurable (Density.bump e) := Density.measurable_bump
  have hsm : Measurable (Moments.smooth f) := (Moments.smooth_cont hf hM).measurable
  have hsK : ∀ s, 0 ≤ s → |Moments.smooth f s| ≤ M := fun s _ ↦ Moments.smooth_bound hM s
  have hsum : ∑ i, c i * densityReg F d (a i) r =
      testReg F d (fun s ↦ ∑ i, c i * Density.bump (a i) s) r :=
    (testReg_sum hF c (fun i ↦ hbm (a i)) (fun i ↦ bump_abs_le (ha i)) hr0 hr1).symm
  have hSm : Measurable (fun s ↦ ∑ i, c i * Density.bump (a i) s) :=
    Finset.measurable_sum _ fun i _ ↦ (hbm (a i)).const_mul (c i)
  have hSK : ∀ s, 0 ≤ s → |∑ i, c i * Density.bump (a i) s| ≤ ∑ i, |c i| * (2 / a i) := by
    intro s hs
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bump_abs_le (ha i) s hs) (abs_nonneg _)
  have hpair : testReg F d (fun s ↦ ∑ i : Fin 2, ![1, ε] i * ![Moments.smooth f, Density.bump 1] i s)
      r = testReg F d (Moments.smooth f) r + ε * densityReg F d 1 r := by
    rw [testReg_sum hF ![1, ε] (L := ![M, 2]) (fun i ↦ by fin_cases i <;> simp [hsm, hbm])
      (fun i s hs ↦ by
        fin_cases i
        · exact hsK s hs
        · simpa using bump_abs_le one_pos s hs) hr0 hr1]
    simp [Fin.sum_univ_two, densityReg_eq_testReg]
  have hpm : Measurable (fun s ↦ ∑ i : Fin 2, ![1, ε] i * ![Moments.smooth f, Density.bump 1] i s) := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have := hbm 1
    fun_prop
  have hpK : ∀ s, 0 ≤ s →
      |∑ i : Fin 2, ![1, ε] i * ![Moments.smooth f, Density.bump 1] i s| ≤ M + ε * 2 := by
    intro s hs
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine (abs_add_le _ _).trans (add_le_add (hsK s hs) ?_)
    rw [abs_mul, abs_of_pos hε]
    simpa using mul_le_mul_of_nonneg_left (bump_abs_le one_pos s hs) hε.le
  rw [hsum]
  constructor
  · exact testReg_mono hF hsm hSm hsK hSK (fun s hs0 ↦ by
      have := (hs s hs0).1
      change 0 ≤ (∑ i, c i * Density.bump (a i) s) - Moments.smooth f s at this
      linarith) hr hr1
  · rw [← hpair]
    exact testReg_mono hF hSm hpm hSK hpK (fun s hs0 ↦ by
      have := (hs s hs0).2
      change (∑ i, c i * Density.bump (a i) s) - Moments.smooth f s ≤ ε * Density.bump 1 s
        at this
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, one_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith) hr hr1

/-- The planar test integrand of a smoothed bounded profile is integrable on the unit
interval. -/
lemma test_intervalIntegrable (hF : WienerChaos d F) (hf : Continuous f) (hM : ∀ s, |f s| ≤ M) :
    IntervalIntegrable (testReg F d (Moments.smooth f)) volume 0 1 := by
  obtain ⟨B, hB, hBle⟩ := liftA_envelope hF
  have hsm : Measurable (Moments.smooth f) := (Moments.smooth_cont hf hM).measurable
  have hsK : ∀ s, 0 ≤ s → |Moments.smooth f s| ≤ M := fun s _ ↦ Moments.smooth_bound hM s
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
  refine (integrableOn_const (C := (∫ x, B x ∂law n) * M) (by simp)).mono'
    (measurable_testReg hsm).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun r hr ↦ ?_
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ (sq_nonneg _).trans (hBle 1 one_pos le_rfl x)
  unfold testReg
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
  have h1 : |∫ x, ‖liftA F d r x‖ ^ 2 *
      Density.planarWith (Moments.smooth f) (liftF F d r x).im (freshIm d r) (liftF F d r x).re
        (freshRe d r) ∂law n| ≤ ∫ x, B x * M ∂law n := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hB.mul_const M) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hBle r hr.1 hr.2 x) (planarWith_abs_le hsK _ _ _ _) (abs_nonneg _)
      (hB0 x)
  rw [integral_mul_const] at h1
  exact (mul_le_mul hr.2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end test

/-! ### The squared-excess side -/

section excess

private lemma excess_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (mX : Measurable X) (sX : Integrable (fun x ↦ X x ^ 2) μ) (b : ℝ) (hb : 0 ≤ b) :
    Integrable (fun x ↦ max (|X x| - b) 0 ^ 2) μ := by
  refine sX.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (le_max_right _ _)
    (max_le (sub_le_self _ hb) (abs_nonneg (X x))) 2).trans_eq (sq_abs _)

private lemma excess_step (y : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    max (|y| - b) 0 ^ 2 - δ * (1 + y ^ 2) ≤ max (|y| - (b + δ)) 0 ^ 2 ∧
      max (|y| - (b + δ)) 0 ^ 2 ≤ max (|y| - b) 0 ^ 2 := by
  have hy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have ht : 0 ≤ |y| := abs_nonneg y
  have hA' : 0 ≤ max (|y| - (b + δ)) 0 := le_max_right _ _
  have h1 : max (|y| - (b + δ)) 0 ≤ max (|y| - b) 0 := max_le_max (by linarith) le_rfl
  have h2 : max (|y| - b) 0 ≤ max (|y| - (b + δ)) 0 + δ :=
    max_le (by linarith [le_max_left (|y| - (b + δ)) 0]) (by linarith)
  have h3 : max (|y| - b) 0 ≤ |y| := max_le (by linarith) ht
  constructor
  · rw [hy]
    nlinarith [mul_le_mul_of_nonneg_left
        (show max (|y| - b) 0 + max (|y| - (b + δ)) 0 ≤ 2 * |y| by linarith) hδ,
      sq_nonneg (|y| - 1), mul_le_mul_of_nonneg_right
        (show max (|y| - b) 0 - max (|y| - (b + δ)) 0 ≤ δ by linarith)
        (show 0 ≤ max (|y| - b) 0 + max (|y| - (b + δ)) 0 by linarith)]
  · exact pow_le_pow_left₀ hA' h1 2

private lemma excess_gap_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (mX : Measurable X)
    (sX : Integrable (fun x ↦ X x ^ 2) μ) (hv : ∫ x, X x ^ 2 ∂μ = 1) {b δ : ℝ} (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) :
    (∫ x, max (|X x| - b) 0 ^ 2 ∂μ) - 2 * δ ≤ ∫ x, max (|X x| - (b + δ)) 0 ^ 2 ∂μ := by
  have i1 := excess_integrable mX sX b hb
  have i2 := excess_integrable mX sX (b + δ) (by linarith)
  have iE : Integrable (fun x ↦ δ * (1 + X x ^ 2)) μ := ((integrable_const 1).add sX).const_mul δ
  have h := integral_mono (i1.sub iE) i2 fun x ↦ (excess_step (X x) hb hδ).1
  simp only [Pi.sub_apply] at h
  rw [integral_sub i1 iE, integral_const_mul, integral_add (integrable_const 1) sX, hv] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  linarith

private def obs {m : ℕ} (c a : Fin m → ℝ) (C y : ℝ) : ℝ :=
  (∑ i, c i * Moments.B (a i) y) - (∑ i, c i * Moments.B (a i) 0) + C * y ^ 2

private lemma obs_phase (hF : WienerChaos d F) (hv : ∫ x, eval x F ^ 2 ∂stdGaussian n = 1)
    (hX : Integrable (fun x ↦ eval x F ^ 2) (stdGaussian n)) {m : ℕ} {c a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (C : ℝ) :
    Integrable (fun x ↦ obs c a C (eval x F)) (stdGaussian n) ∧
    Integrable (obs c a C) (gaussianReal 0 1) ∧
    ∑ i, c i * phaseRegularized d F (a i) =
      d * ((∫ x, obs c a C (eval x F) ∂stdGaussian n) - ∫ y, obs c a C y ∂gaussianReal 0 1) := by
  let L := ∑ i, c i * Moments.B (a i) 0
  have hi (i : Fin m) (_ : i ∈ Finset.univ) := (Moments.phase_eq_B hF (ha i)).1.const_mul (c i)
  have hj (i : Fin m) (_ : i ∈ Finset.univ) := (Moments.normal_B (ha i)).1.const_mul (c i)
  have hu := (integrable_finsetSum _ hi).sub' (integrable_const L)
  have hw := (integrable_finsetSum _ hj).sub' (integrable_const L)
  refine ⟨hu.add (hX.const_mul C), hw.add (Moments.normal_sq_integrable.const_mul C), ?_⟩
  have hΦ : ∑ i, c i * phaseRegularized d F (a i) =
      d * ∑ i, c i * ∫ x, Moments.B (a i) (eval x F) ∂stdGaussian n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(Moments.phase_eq_B hF (ha i)).2]; ring
  rw [hΦ]
  unfold obs
  rw [integral_add hw (Moments.normal_sq_integrable.const_mul C), integral_add hu (hX.const_mul C),
    integral_sub (integrable_finsetSum _ hj) (integrable_const L),
    integral_sub (integrable_finsetSum _ hi) (integrable_const L),
    integral_finsetSum _ hi, integral_finsetSum _ hj]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul,
    Moments.normal_second, hv, fun i ↦ (Moments.normal_B (ha i)).2, mul_zero,
    Finset.sum_const_zero]
  ring

end excess

/-! ### The tested identity -/

/-- For a smooth cutoff of the squared excess between `b` and `b + δ`, the integral of the
planar test integrand is within `2dδ` of `d` times the gap at `b`. -/
theorem test_gap (hF : WienerChaos d F) (hd : 0 < d) (hv : gaussE n (F ^ 2) = 1) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) {J f : ℝ → ℝ} {M : ℝ} (hJ : ∀ x, HasDerivAt J (f x) x)
    (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) (hJ1 : ∀ x, |J x| ≤ 1)
    (hR : ∀ x, (b + δ) ^ 2 ≤ x → f x = 0)
    (hcut : ∀ x : ℝ, max (|x| - (b + δ)) 0 ^ 2 ≤ 2 * (∫ t in (0 : ℝ)..|x|, (|x| - t) * J (t ^ 2)) ∧
      2 * (∫ t in (0 : ℝ)..|x|, (|x| - t) * J (t ^ 2)) ≤ max (|x| - b) 0 ^ 2) :
    |(∫ r in (0 : ℝ)..1, testReg F d (Moments.smooth f) r) -
      d * ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
        ∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1)| ≤ 2 * d * δ := by
  have hX : Integrable (fun x ↦ eval x F ^ 2) (stdGaussian n) :=
    (integrable_eval (F ^ 2)).congr (Eventually.of_forall fun x ↦ map_pow _ F 2)
  have hv' : (∫ x, eval x F ^ 2 ∂stdGaussian n) = 1 := by
    simpa only [gaussE_apply, map_pow] using hv
  have mF : Measurable (fun x ↦ eval x F) := (MvPolynomial.continuous_eval F).measurable
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun x ↦ (hJ x).continuousAt
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hTint := test_intervalIntegrable (d := d) hF hf hM
  have h1i := phase_eq_integral hF hd one_pos
  have hP1 : 0 ≤ phaseRegularized d F 1 := by
    rw [h1i.2]
    exact intervalIntegral.integral_nonneg zero_le_one fun r hr ↦ mul_nonneg hr.1
      (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Density.planar_nonneg one_pos _ _ _ _))
  set G := ∫ r in (0 : ℝ)..1, testReg F d (Moments.smooth f) r
  set EF := ∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n
  set EG := ∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1
  set P1 := phaseRegularized d F 1
  have key : ∀ ε, 0 < ε → |G - d * (EF - EG)| ≤ 2 * d * δ + ε * (P1 + 20 * d) := by
    intro ε hε
    obtain ⟨m, c, a, ha, hs, hk⟩ := Moments.approximate_meanKernel_twoSided hJ hf hM hJ1 hR hε
    have hDi : IntervalIntegrable (fun r ↦ ∑ i, c i * densityReg F d (a i) r) volume 0 1 := by
      have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) Finset.univ
        fun i _ ↦ (phase_eq_integral hF hd (ha i)).1.const_mul (c i)
      convert this using 1
      funext r
      simp [Finset.sum_apply]
    have hDint : ∫ r in (0 : ℝ)..1, ∑ i, c i * densityReg F d (a i) r =
        ∑ i, c i * phaseRegularized d F (a i) := by
      rw [intervalIntegral.integral_finsetSum fun i _ ↦
        (phase_eq_integral hF hd (ha i)).1.const_mul (c i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← (phase_eq_integral hF hd (ha i)).2]
    have hsand := fun r (hr : r ∈ Icc (0 : ℝ) 1) ↦ test_sandwich hF hf hM ha hε hs hr.1 hr.2
    have hlow : G ≤ ∑ i, c i * phaseRegularized d F (a i) := by
      rw [← hDint]
      exact intervalIntegral.integral_mono_on zero_le_one hTint hDi fun r hr ↦ (hsand r hr).1
    have hup : ∑ i, c i * phaseRegularized d F (a i) ≤ G + ε * P1 := by
      rw [← hDint]
      have := intervalIntegral.integral_mono_on zero_le_one hDi (hTint.add (h1i.1.const_mul ε))
        fun r hr ↦ (hsand r hr).2
      rwa [intervalIntegral.integral_add hTint (h1i.1.const_mul ε),
        intervalIntegral.integral_const_mul, ← h1i.2] at this
    obtain ⟨io, jo, hobs⟩ := obs_phase (d := d) hF hv' hX ha (Moments.smooth J 0)
    have hsq (y : ℝ) : max (|y| - (b + δ)) 0 ^ 2 - 10 * ε * y ^ 2 ≤
        obs c a (Moments.smooth J 0) y ∧
        obs c a (Moments.smooth J 0) y ≤ max (|y| - b) 0 ^ 2 + 10 * ε * y ^ 2 := by
      have herr := abs_le.mp (Moments.B_sum_approx ha hc hε hk y)
      unfold obs
      constructor <;> linarith [herr.1, herr.2, (hcut y).1, (hcut y).2]
    have sG := Moments.normal_sq_integrable
    have iFb := excess_integrable mF hX b hb.le
    have iFd := excess_integrable mF hX (b + δ) (by linarith)
    have iGb := excess_integrable (X := fun y : ℝ ↦ y) measurable_id sG b hb.le
    have iGd := excess_integrable (X := fun y : ℝ ↦ y) measurable_id sG (b + δ) (by linarith)
    have gF := excess_gap_int (δ := δ) mF hX hv' hb.le hδ.le
    have gG := excess_gap_int (δ := δ) (X := fun y : ℝ ↦ y) measurable_id sG
      Moments.normal_second hb.le hδ.le
    have uF : ∫ x, obs c a (Moments.smooth J 0) (eval x F) ∂stdGaussian n ≤ EF + 10 * ε := by
      have h := integral_mono io (iFb.add (hX.const_mul (10 * ε))) fun x ↦ (hsq (eval x F)).2
      simp only [Pi.add_apply] at h
      rwa [integral_add iFb (hX.const_mul _), integral_const_mul, hv', mul_one] at h
    have lF : (∫ x, max (|eval x F| - (b + δ)) 0 ^ 2 ∂stdGaussian n) - 10 * ε ≤
        ∫ x, obs c a (Moments.smooth J 0) (eval x F) ∂stdGaussian n := by
      have h := integral_mono (iFd.sub (hX.const_mul (10 * ε))) io fun x ↦ (hsq (eval x F)).1
      simp only [Pi.sub_apply] at h
      rwa [integral_sub iFd (hX.const_mul _), integral_const_mul, hv', mul_one] at h
    have uG : ∫ y, obs c a (Moments.smooth J 0) y ∂gaussianReal 0 1 ≤ EG + 10 * ε := by
      have h := integral_mono jo (iGb.add (sG.const_mul (10 * ε))) fun y ↦ (hsq y).2
      simp only [Pi.add_apply] at h
      rwa [integral_add iGb (sG.const_mul _), integral_const_mul, Moments.normal_second,
        mul_one] at h
    have lG : (∫ y, max (|y| - (b + δ)) 0 ^ 2 ∂gaussianReal 0 1) - 10 * ε ≤
        ∫ y, obs c a (Moments.smooth J 0) y ∂gaussianReal 0 1 := by
      have h := integral_mono (iGd.sub (sG.const_mul (10 * ε))) jo fun y ↦ (hsq y).1
      simp only [Pi.sub_apply] at h
      rwa [integral_sub iGd (sG.const_mul _), integral_const_mul, Moments.normal_second,
        mul_one] at h
    set W := (∫ x, obs c a (Moments.smooth J 0) (eval x F) ∂stdGaussian n) -
      ∫ y, obs c a (Moments.smooth J 0) y ∂gaussianReal 0 1
    have hW1 : W - (EF - EG) ≤ 2 * δ + 20 * ε := by
      simp only [W]
      linarith
    have hW2 : -(2 * δ + 20 * ε) ≤ W - (EF - EG) := by
      simp only [W]
      linarith
    have hdW1 := mul_le_mul_of_nonneg_left hW1 hdpos.le
    have hdW2 := mul_le_mul_of_nonneg_left hW2 hdpos.le
    rw [abs_le]
    constructor <;> nlinarith [hlow, hup, hobs, hdW1, hdW2]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hpos : 0 < P1 + 20 * d := by positivity
  have := key (η / (P1 + 20 * d)) (div_pos hη hpos)
  rwa [div_mul_cancel₀ _ hpos.ne'] at this

/-! ### Concentration of the cutoff derivative -/

/-- The derivative of a smooth cutoff of the squared excess is a concentrating profile. -/
lemma cutoff_concentrated {b δ : ℝ} {J f : ℝ → ℝ} (hJ : ∀ x, HasDerivAt J (f x) x)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hR : ∀ x, (b + δ) ^ 2 ≤ x → f x = 0)
    (hlo : ∀ x, x ≤ b ^ 2 → J x = 0) (hhi : ∀ x, (b + δ) ^ 2 ≤ x → J x = 1) :
    Density.Concentrated f b δ where
  cont := hf
  nonneg := hn
  low := by
    have hopen : Iio (b ^ 2) ⊆ {s | f s = 0} := by
      intro s hs
      have h0 : HasDerivAt J 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hs] with t ht
        exact hlo t (le_of_lt ht))
      exact (hJ s).unique h0
    have hcl : IsClosed {s | f s = 0} := isClosed_eq hf continuous_const
    intro s hs
    have hmem : s ∈ closure (Iio (b ^ 2)) := by rw [closure_Iio]; exact hs
    exact hcl.closure_subset_iff.mpr hopen hmem
  high := hR
  mass := by
    have hd : ∀ x ∈ uIcc b (b + δ), HasDerivAt (fun c ↦ J (c ^ 2)) (2 * x * f (x ^ 2)) x := by
      intro x _
      exact ((hJ (x ^ 2)).comp x (hasDerivAt_pow 2 x)).congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
    have hi : IntervalIntegrable (fun c ↦ 2 * c * f (c ^ 2)) volume b (b + δ) :=
      (by fun_prop : Continuous fun c ↦ 2 * c * f (c ^ 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hhi _ le_rfl, hlo _ le_rfl]
    norm_num

/-! ### Scalar facts for the fresh coefficients -/

lemma sqrt_fresh (hr : 0 < r) (hr1 : r ≤ 1) :
    √(2 * π * freshRe d r ^ 2) * √(2 * π * freshIm d r ^ 2) = π * √(1 - r ^ (2 * d)) := by
  have h4 := four_sq (d := d) hr hr1
  have hp := Real.pi_pos
  rw [← Real.sqrt_mul (by positivity), show 2 * π * freshRe d r ^ 2 * (2 * π * freshIm d r ^ 2) =
    π ^ 2 * (4 * freshIm d r ^ 2 * freshRe d r ^ 2) by ring, h4,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]

lemma densMax_fresh (hd : 0 < d) (hr : 0 < r) (hr1 : r < 1) :
    4 * π * Density.densMax (freshRe d r) (freshIm d r) ≤
      4 / √(2 * π) * (1 - r) ^ (-(1 / 2 : ℝ)) := by
  have he := sqrt_fresh (d := d) hr hr1.le
  have hp := Real.pi_pos
  have hs : 0 < √(1 - r ^ (2 * d)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hr.le hr1 (by omega)))
  have hq : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 4 * π * Density.densMax (freshRe d r) (freshIm d r) =
      4 / √(2 * π) * (1 / √(1 - r ^ (2 * d))) := by
    unfold Density.densMax
    rw [← mul_assoc (√(2 * π * freshRe d r ^ 2))⁻¹, ← mul_inv, he]
    field_simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left (inv_sqrt_le hd hr.le hr1) (by positivity)

lemma shell_abs_le (m₀ s₀ m₁ s₁ c : ℝ) :
    |Density.shell m₀ s₀ m₁ s₁ c| ≤ 4 * π * Density.densMax s₀ s₁ := by
  rw [abs_of_nonneg (Density.shell_nonneg _ _ _ _ _)]
  exact Density.shell_le _ _ _ _ _

/-- The Gaussian density at `w ∈ ℝ³` of the shifted output `z + (fresh pair)` together with an
independent standard normal third coordinate. -/
def sphereDensity (d : ℕ) (r : ℝ) (z : ℂ) (w : Density.E3) : ℝ :=
  Real.exp (-((w 0 - z.re) ^ 2 / (1 - r ^ d) + (w 1 - z.im) ^ 2 / (1 + r ^ d) + w 2 ^ 2 / 2)) /
    (π * √(2 * π) * √(1 - r ^ (2 * d)))

lemma dens3_fresh (hr : 0 < r) (hr1 : r < 1) (z : ℂ) (w : Density.E3) :
    Density.dens3 z.re (freshRe d r) z.im (freshIm d r) w = sphereDensity d r z w := by
  have e1 := two_freshRe_sq (d := d) hr hr1.le
  have e2 := two_freshIm_sq (d := d) hr
  have he := sqrt_fresh (d := d) hr hr1.le
  have hN : (√(2 * π * freshRe d r ^ 2))⁻¹ * ((√(2 * π * freshIm d r ^ 2))⁻¹ * (√(2 * π * 1))⁻¹) =
      (π * √(2 * π) * √(1 - r ^ (2 * d)))⁻¹ := by
    rw [mul_one, ← mul_assoc, ← mul_inv, ← mul_inv, he]
    ring
  rw [Density.dens3_def, e1, e2]
  calc _ = ((√(2 * π * freshRe d r ^ 2))⁻¹ * ((√(2 * π * freshIm d r ^ 2))⁻¹ *
        (√(2 * π * 1))⁻¹)) * (Real.exp (-(w 0 - z.re) ^ 2 / (1 - r ^ d)) *
          Real.exp (-(w 1 - z.im) ^ 2 / (1 + r ^ d)) * Real.exp (-(w 2 - 0) ^ 2 / (2 * 1))) := by
        ring
    _ = (π * √(2 * π) * √(1 - r ^ (2 * d)))⁻¹ * Real.exp (-(w 0 - z.re) ^ 2 / (1 - r ^ d) +
        -(w 1 - z.im) ^ 2 / (1 + r ^ d) + -(w 2 - 0) ^ 2 / (2 * 1)) := by
        rw [hN, Real.exp_add, Real.exp_add]
    _ = sphereDensity d r z w := by
        unfold sphereDensity
        rw [div_eq_inv_mul (Real.exp _)]
        congr 2
        ring

/-- A planar average of a smoothed profile in polar coordinates. -/
lemma planar_radial {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hM : ∀ s, |f s| ≤ M) (hd : 0 < d)
    (hr : 0 < r) (hr1 : r < 1) (z : ℂ) :
    Density.planarWith (Moments.smooth f) z.im (freshIm d r) z.re (freshRe d r) =
      ∫ c in Ioi (0 : ℝ), c ^ 2 *
        (f (c ^ 2) * Density.shell z.re (freshRe d r) z.im (freshIm d r) c) := by
  rw [Density.planarWith_smooth hf hM (freshIm_ne hr) (freshRe_ne hd hr hr1),
    Density.integral_dens3_radial hf hM]

lemma test_abs_le (hd : 0 < d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : ℝ → ℝ}
    {M : ℝ} (hc : Density.Concentrated f b δ) (hM : ∀ s, |f s| ≤ M) (hr : 0 < r) (hr1 : r < 1)
    (z : ℂ) :
    |Density.planarWith (Moments.smooth f) z.im (freshIm d r) z.re (freshRe d r)| ≤
      (b + 1) * (4 / √(2 * π) * (1 - r) ^ (-(1 / 2 : ℝ))) / 2 := by
  rw [planar_radial hc.cont hM hd hr hr1]
  have hT : Continuous (fun c ↦ Density.shell z.re (freshRe d r) z.im (freshIm d r) c) :=
    Density.continuous_shell_param continuous_const continuous_const continuous_id _ _
  have h := Density.conc_bound hb hδ hc hT
    (K := 4 * π * Density.densMax (freshRe d r) (freshIm d r)) fun c ↦ shell_abs_le _ _ _ _ _
  have hK := densMax_fresh hd hr hr1
  have hK0 : 0 ≤ 4 * π * Density.densMax (freshRe d r) (freshIm d r) :=
    (abs_nonneg _).trans (shell_abs_le z.re (freshRe d r) z.im (freshIm d r) 0)
  refine h.trans ?_
  have : (b + δ) * (4 * π * Density.densMax (freshRe d r) (freshIm d r)) ≤
      (b + 1) * (4 / √(2 * π) * (1 - r) ^ (-(1 / 2 : ℝ))) :=
    mul_le_mul (by linarith) hK hK0 (by linarith)
  linarith

/-! ### Sharpening the cutoff -/

lemma test_point (hF : WienerChaos d F) (hd : 0 < d) {b : ℝ} (hb : 0 < b) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k) (hδ1 : ∀ k, δ k ≤ 1) (hδ0 : Tendsto δ atTop (𝓝 0)) {g : ℕ → ℝ → ℝ}
    (hg : ∀ k, Density.Concentrated (g k) b (δ k)) {M : ℕ → ℝ} (hM : ∀ k s, |g k s| ≤ M k)
    (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k ↦ testReg F d (Moments.smooth (g k)) r) atTop
      (𝓝 (b / 2 * shellCore F d b r)) := by
  obtain ⟨B, hB, hBle⟩ := liftA_envelope hF
  set K := (b + 1) * (4 / √(2 * π) * (1 - r) ^ (-(1 / 2 : ℝ))) / 2
  have hrad : ∀ k (z : ℂ), Density.planarWith (Moments.smooth (g k)) z.im (freshIm d r) z.re
      (freshRe d r) = ∫ c in Ioi (0 : ℝ), c ^ 2 *
        (g k (c ^ 2) * Density.shell z.re (freshRe d r) z.im (freshIm d r) c) :=
    fun k z ↦ planar_radial (hg k).cont (hM k) hd hr hr1 z
  have hlim : Tendsto (fun k ↦ ∫ x, ‖liftA F d r x‖ ^ 2 *
      Density.planarWith (Moments.smooth (g k)) (liftF F d r x).im (freshIm d r)
        (liftF F d r x).re (freshRe d r) ∂law n) atTop
      (𝓝 (∫ x, ‖liftA F d r x‖ ^ 2 * (b * Density.shell (liftF F d r x).re (freshRe d r)
        (liftF F d r x).im (freshIm d r) b / 2) ∂law n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ B x * K)
      (Eventually.of_forall fun k ↦
        aesm_test (Moments.smooth_cont (hg k).cont (hM k)).measurable r) ?_ (hB.mul_const K) ?_
    · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hBle r hr hr1.le x)
        (test_abs_le hd hb (hδ k) (hδ1 k) (hg k) (hM k) hr hr1 _) (abs_nonneg _)
        ((sq_nonneg _).trans (hBle r hr hr1.le x))
    · refine Eventually.of_forall fun x ↦ Tendsto.const_mul _ ?_
      have hT : Continuous (fun c ↦ Density.shell (liftF F d r x).re (freshRe d r)
          (liftF F d r x).im (freshIm d r) c) :=
        Density.continuous_shell_param continuous_const continuous_const continuous_id _ _
      simp_rw [hrad]
      exact Density.conc_tendsto hT hb hδ hδ0 hg
  have e : b / 2 * shellCore F d b r = r * ∫ x, ‖liftA F d r x‖ ^ 2 *
      (b * Density.shell (liftF F d r x).re (freshRe d r) (liftF F d r x).im (freshIm d r) b / 2)
        ∂law n := by
    unfold shellCore
    rw [show (fun x ↦ ‖liftA F d r x‖ ^ 2 * (b * Density.shell (liftF F d r x).re (freshRe d r)
        (liftF F d r x).im (freshIm d r) b / 2)) = fun x ↦ b / 2 * (‖liftA F d r x‖ ^ 2 *
        Density.shell (liftF F d r x).re (freshRe d r) (liftF F d r x).im (freshIm d r) b) from
      funext fun x ↦ by ring, integral_const_mul]
    ring
  rw [e]
  exact hlim.const_mul r

lemma test_tendsto (hF : WienerChaos d F) (hd : 0 < d) {b : ℝ} (hb : 0 < b) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k) (hδ1 : ∀ k, δ k ≤ 1) (hδ0 : Tendsto δ atTop (𝓝 0)) {g : ℕ → ℝ → ℝ}
    (hg : ∀ k, Density.Concentrated (g k) b (δ k)) {M : ℕ → ℝ} (hM : ∀ k s, |g k s| ≤ M k) :
    Tendsto (fun k ↦ ∫ r in (0 : ℝ)..1, testReg F d (Moments.smooth (g k)) r) atTop
      (𝓝 (∫ r in (0 : ℝ)..1, b / 2 * shellCore F d b r)) := by
  obtain ⟨B, hB, hBle⟩ := liftA_envelope hF
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ (sq_nonneg _).trans (hBle 1 one_pos le_rfl x)
  set C := (∫ x, B x ∂law n) * ((b + 1) * (4 / √(2 * π)) / 2)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun r ↦ C * (1 - r) ^ (-(1 / 2 : ℝ))) ?_ ?_ (bound_integrable C) ?_
  · exact Eventually.of_forall fun k ↦
      (measurable_testReg (Moments.smooth_cont (hg k).cont (hM k)).measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun k ↦ ?_
    filter_upwards [ae_ne_one] with r hr1 hr
    rw [uIoc_of_le zero_le_one] at hr
    have hlt : r < 1 := lt_of_le_of_ne hr.2 hr1
    unfold testReg
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
    have hin : |∫ x, ‖liftA F d r x‖ ^ 2 * Density.planarWith (Moments.smooth (g k))
        (liftF F d r x).im (freshIm d r) (liftF F d r x).re (freshRe d r) ∂law n| ≤
        ∫ x, B x * ((b + 1) * (4 / √(2 * π) * (1 - r) ^ (-(1 / 2 : ℝ))) / 2) ∂law n := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hB.mul_const _) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hBle r hr.1 hr.2 x)
        (test_abs_le hd hb (hδ k) (hδ1 k) (hg k) (hM k) hr.1 hlt _) (abs_nonneg _) (hB0 x)
    rw [integral_mul_const] at hin
    calc r * _ ≤ 1 * ((∫ x, B x ∂law n) *
          ((b + 1) * (4 / √(2 * π) * (1 - r) ^ (-(1 / 2 : ℝ))) / 2)) :=
          mul_le_mul hr.2 hin (abs_nonneg _) zero_le_one
      _ = C * (1 - r) ^ (-(1 / 2 : ℝ)) := by simp only [C]; ring
  · filter_upwards [ae_ne_one] with r hr1 hr
    rw [uIoc_of_le zero_le_one] at hr
    exact test_point hF hd hb hδ hδ1 hδ0 hg hM hr.1 (lt_of_le_of_ne hr.2 hr1)

/-! ### The density formula on spheres -/

/-- The gap of the squared excess at a positive radius `b`, multiplied by `d`, is `b/2` times
the integral of the shell integrand. -/
theorem shell_identity (hF : WienerChaos d F) (hd : 0 < d) (hv : gaussE n (F ^ 2) = 1) {b : ℝ}
    (hb : 0 < b) :
    (d : ℝ) * ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
      ∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1) =
        b / 2 * ∫ r in (0 : ℝ)..1, shellCore F d b r := by
  set δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ1 : ∀ k, δ k ≤ 1 := fun k ↦ by
    simp only [δ]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ k, ∃ (J g : ℝ → ℝ) (M : ℝ), (∀ x, HasDerivAt J (g x) x) ∧ Continuous g ∧
      (∀ x, |g x| ≤ M) ∧ (∀ x, |J x| ≤ 1) ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, (b + δ k) ^ 2 ≤ x → g x = 0) ∧ (∀ x, x ≤ b ^ 2 → J x = 0) ∧
      (∀ x, (b + δ k) ^ 2 ≤ x → J x = 1) ∧ ∀ x : ℝ,
      max (|x| - (b + δ k)) 0 ^ 2 ≤ 2 * (∫ t in (0 : ℝ)..|x|, (|x| - t) * J (t ^ 2)) ∧
      2 * (∫ t in (0 : ℝ)..|x|, (|x| - t) * J (t ^ 2)) ≤ max (|x| - b) 0 ^ 2 :=
    fun k ↦ Moments.excess_cutoff hb (hδ k)
  choose J g M hJ hg hM hJ1 hn hR hlo hhi hcut using hex
  have hconc : ∀ k, Density.Concentrated (g k) b (δ k) := fun k ↦
    cutoff_concentrated (hJ k) (hg k) (hn k) (hR k) (hlo k) (hhi k)
  have hlim := test_tendsto hF hd hb hδ hδ1 hδ0 hconc hM
  have hlim2 : Tendsto (fun k ↦ ∫ r in (0 : ℝ)..1, testReg F d (Moments.smooth (g k)) r) atTop
      (𝓝 ((d : ℝ) * ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
        ∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1))) := by
    have hgap := fun k ↦ test_gap hF hd hv hb (hδ k) (hJ k) (hg k) (hM k) (hJ1 k) (hR k) (hcut k)
    have h0 : Tendsto (fun k ↦ 2 * (d : ℝ) * δ k) atTop (𝓝 0) := by
      simpa using hδ0.const_mul (2 * (d : ℝ))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ by rw [Real.norm_eq_abs]; exact hgap k) h0
  rw [← intervalIntegral.integral_const_mul]
  exact tendsto_nhds_unique hlim2 hlim

/-! ### Integrability and continuity of the shell side -/

lemma shellCore_abs_le (hd : 0 < d) {B : Sample n → ℝ} (hB0 : ∀ x, 0 ≤ B x)
    (hB : Integrable B (law n)) (hBle : ∀ r, 0 < r → r ≤ 1 → ∀ x, ‖liftA F d r x‖ ^ 2 ≤ B x)
    (b : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    |shellCore F d b r| ≤ (∫ x, B x ∂law n) * (4 / √(2 * π)) * (1 - r) ^ (-(1 / 2 : ℝ)) := by
  have hK := densMax_fresh hd hr hr1
  unfold shellCore
  rw [abs_mul, abs_of_pos hr]
  have hin : |∫ x, ‖liftA F d r x‖ ^ 2 * Density.shell (liftF F d r x).re (freshRe d r)
      (liftF F d r x).im (freshIm d r) b ∂law n| ≤
      ∫ x, B x * (4 / √(2 * π) * (1 - r) ^ (-(1 / 2 : ℝ))) ∂law n := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hB.mul_const _) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hBle r hr hr1.le x) ((shell_abs_le _ _ _ _ _).trans hK) (abs_nonneg _)
      (hB0 x)
  rw [integral_mul_const] at hin
  calc r * _ ≤ 1 * ((∫ x, B x ∂law n) * (4 / √(2 * π) * (1 - r) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul hr1.le hin (abs_nonneg _) zero_le_one
    _ = _ := by ring

/-- The shell integrand is integrable on the unit interval. -/
theorem shellCore_intervalIntegrable (hF : WienerChaos d F) (hd : 0 < d) (b : ℝ) :
    IntervalIntegrable (shellCore F d b) volume 0 1 := by
  obtain ⟨B, hB, hBle⟩ := liftA_envelope hF
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ (sq_nonneg _).trans (hBle 1 one_pos le_rfl x)
  have hae : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1), r ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_one] with r hr1 hr
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩
  have hb := bound_integrable ((∫ x, B x ∂law n) * (4 / √(2 * π)))
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one] at hb ⊢
  refine hb.mono' (measurable_shellCore b).aestronglyMeasurable ?_
  filter_upwards [hae] with r hr
  rw [Real.norm_eq_abs]
  exact shellCore_abs_le hd hB0 hB hBle b hr.1 hr.2

/-- The integral of the shell integrand depends continuously on the radius. -/
theorem continuous_shellIntegral (hF : WienerChaos d F) (hd : 0 < d) :
    Continuous (fun b ↦ ∫ r in (0 : ℝ)..1, shellCore F d b r) := by
  obtain ⟨B, hB, hBle⟩ := liftA_envelope hF
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ (sq_nonneg _).trans (hBle 1 one_pos le_rfl x)
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun r ↦ (∫ x, B x ∂law n) * (4 / √(2 * π)) * (1 - r) ^ (-(1 / 2 : ℝ)))
    (fun b ↦ (measurable_shellCore b).aestronglyMeasurable) (fun b ↦ ?_) (bound_integrable _) ?_
  · filter_upwards [ae_ne_one] with r hr1 hr
    rw [uIoc_of_le zero_le_one] at hr
    rw [Real.norm_eq_abs]
    exact shellCore_abs_le hd hB0 hB hBle b hr.1 (lt_of_le_of_ne hr.2 hr1)
  · filter_upwards [ae_ne_one] with r hr1 hr
    rw [uIoc_of_le zero_le_one] at hr
    unfold shellCore
    refine continuous_const.mul (continuous_of_dominated (fun b ↦ aesm_shell b r)
      (fun b ↦ Eventually.of_forall fun x ↦ ?_)
      (hB.mul_const (4 * π * Density.densMax (freshRe d r) (freshIm d r)))
      (Eventually.of_forall fun x ↦ continuous_const.mul
        (Density.continuous_shell_param continuous_const continuous_const continuous_id _ _)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hBle r hr.1 hr.2 x) (shell_abs_le _ _ _ _ _) (abs_nonneg _) (hB0 x)

lemma shell_zero (m₀ s₀ m₁ s₁ : ℝ) :
    Density.shell m₀ s₀ m₁ s₁ 0 = 4 * π * Density.dens3 m₀ s₀ m₁ s₁ 0 := by
  unfold Density.shell
  simp only [zero_smul, integral_const, smul_eq_mul]
  rw [Density.surface_real_univ]

/-- At radius zero the shell integrand is a multiple of the limiting density at the origin. -/
lemma shellCore_zero (hd : 0 < d) (hr : 0 < r) (hr1 : r < 1) :
    shellCore F d 0 r = 4 / √(2 * π) * densityLim F d r := by
  have hs : 0 < √(1 - r ^ (2 * d)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hr.le hr1 (by omega)))
  have hq : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hp := Real.pi_pos
  have h : ∀ z : ℂ, Density.shell z.re (freshRe d r) z.im (freshIm d r) 0 =
      4 / √(2 * π) * (1 / √(1 - r ^ (2 * d))) * Real.exp (-quadForm d r z) := by
    intro z
    rw [shell_zero, dens3_fresh hr hr1]
    unfold sphereDensity quadForm
    have h0 : ((0 : Density.E3) 0) = 0 ∧ ((0 : Density.E3) 1) = 0 ∧ ((0 : Density.E3) 2) = 0 :=
      ⟨by simp, by simp, by simp⟩
    rw [h0.1, h0.2.1, h0.2.2, show -((0 - z.re) ^ 2 / (1 - r ^ d) + (0 - z.im) ^ 2 / (1 + r ^ d) +
      (0 : ℝ) ^ 2 / 2) = -(z.re ^ 2 / (1 - r ^ d) + z.im ^ 2 / (1 + r ^ d)) by ring]
    field_simp
  unfold shellCore densityLim
  simp_rw [h]
  rw [show (fun x ↦ ‖liftA F d r x‖ ^ 2 * (4 / √(2 * π) * (1 / √(1 - r ^ (2 * d))) *
      Real.exp (-quadForm d r (liftF F d r x)))) = fun x ↦ (4 / √(2 * π) * (1 / √(1 - r ^ (2 * d))))
        * (‖liftA F d r x‖ ^ 2 * Real.exp (-quadForm d r (liftF F d r x))) from
      funext fun x ↦ by ring, integral_const_mul]
  ring

end Chaos.Core.Entropy
