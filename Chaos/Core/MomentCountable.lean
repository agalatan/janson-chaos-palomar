module

public import Chaos.Moments
public import Chaos.Core.MomentEven
public import Chaos.Core.EntropyCountable

@[expose] public section

/-!
# Squared excesses on closed Gaussian chaoses

The squared excess of an `L²` random variable is the squared norm of the
positive part of its absolute value minus the threshold. This expression
is continuous under `L²` convergence, including on the Gaussian side where
the scale is the norm of the input.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory MvPolynomial
open ProbabilityTheory hiding stdGaussian

namespace Chaos.Core

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n d : ℕ} {p b : ℝ}

private lemma continuous_squared_excess (μ : Measure Ω) [IsFiniteMeasure μ] (b : ℝ) :
    Continuous (fun g : Lp ℝ 2 μ ↦ ∫ ω, max (|g ω| - b) 0 ^ 2 ∂μ) := by
  have he : (fun g : Lp ℝ 2 μ ↦ ∫ ω, max (|g ω| - b) 0 ^ 2 ∂μ) =
      fun g ↦ ‖(|g| - Lp.const 2 μ b) ⊔ 0‖ ^ 2 := by
    funext g
    rw [l2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sup (|g| - Lp.const 2 μ b) 0, Lp.coeFn_abs g,
      Lp.coeFn_sub |g| (Lp.const 2 μ b), Lp.coeFn_const 2 μ b, Lp.coeFn_zero ℝ 2 μ]
      with ω hsup ha hsub hb hz
    rw [hsup, Pi.sup_apply, hsub, Pi.sub_apply, ha, hb, hz]
    rfl
  rw [he]
  have ha : Continuous (fun g : Lp ℝ 2 μ ↦ |g|) := continuous_id.sup continuous_neg
  exact ((ha.sub continuous_const).sup continuous_const).norm.pow 2

private lemma continuous_normal_excess (b : ℝ) :
    Continuous (fun r : ℝ ↦ ∫ y : ℝ, max (|r * y| - b) 0 ^ 2 ∂gaussianReal 0 1) := by
  have hi : MemLp id 2 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
  let Z := hi.toLp id
  have he : (fun r : ℝ ↦ ∫ y : ℝ, max (|r * y| - b) 0 ^ 2 ∂gaussianReal 0 1) =
      fun r ↦ ∫ y, max (|(r • Z) y| - b) 0 ^ 2 ∂gaussianReal 0 1 := by
    funext r
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r Z, hi.coeFn_toLp] with y hr hy
    rw [hr, Pi.smul_apply, smul_eq_mul]
    change Z y = y at hy
    rw [hy]
  rw [he]
  exact (continuous_squared_excess _ b).comp (continuous_id.smul continuous_const)

private lemma excess_pullback {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {T : Ω → E} (hT : MeasurePreserving T μ ν) (g : Lp ℝ 2 ν) (b : ℝ) :
    (∫ ω, max (|Lp.compMeasurePreserving T hT g ω| - b) 0 ^ 2 ∂μ) =
      ∫ x, max (|g x| - b) 0 ^ 2 ∂ν := by
  calc
    _ = ∫ ω, max (|g (T ω)| - b) 0 ^ 2 ∂μ :=
      integral_congr_ae ((Lp.coeFn_compMeasurePreserving g hT).fun_comp
        (fun a : ℝ ↦ max (|a| - b) 0 ^ 2))
    _ = _ := hT.hasLaw.integral_comp (f := fun x ↦ max (|g x| - b) 0 ^ 2) (by fun_prop)

/-- The squared-excess comparison for the closed finite Gaussian chaos. -/
theorem squared_excess_L2 {f : Lp ℝ 2 (stdGaussian n)}
    (hd : 0 < d) (hf : f ∈ wienerChaos n d) (hb : 0 < b) :
    (∫ y : ℝ, max (‖f‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ x, max (|f x| - b) 0 ^ 2 ∂stdGaussian n := by
  obtain ⟨F, hF, hr, _, hs, _⟩ := chaos_representative hf
  have he : (∫ x, max (|f x| - b) 0 ^ 2 ∂stdGaussian n) =
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n :=
    integral_congr_ae (hr.symm.fun_comp (fun a : ℝ ↦ max (|a| - b) 0 ^ 2))
  have hσ : √(∫ x, eval x F ^ 2 ∂gaussianMeasure n) = ‖f‖ := by
    simpa only [gaussE_apply, map_pow, gaussianMeasure, stdGaussian] using hs
  rw [he, ← hσ]
  exact real_squared_excess hd ⟨hF.deg, hF.eig⟩ hb

/-- All absolute moments from one onward on the closed finite Gaussian chaos,
with equality precisely at two, in order one, or for the zero class. -/
theorem moment_compare_L2 {f : Lp ℝ 2 (stdGaussian n)}
    (hd : 0 < d) (hf : f ∈ wienerChaos n d) (hp : 1 ≤ p) :
    let G := ‖f‖ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1
    0 ≤ (p - 2) * ((∫ x, |f x| ^ p ∂stdGaussian n) - G) ∧
    ((∫ x, |f x| ^ p ∂stdGaussian n) = G ↔ p = 2 ∨ d = 1 ∨ f = 0) := by
  obtain ⟨F, hF, hr, _, hs, hz⟩ := chaos_representative hf
  have he : (∫ x, |f x| ^ p ∂stdGaussian n) = ∫ x, |eval x F| ^ p ∂gaussianMeasure n :=
    integral_congr_ae (hr.symm.fun_comp (fun a : ℝ ↦ |a| ^ p))
  have hσ : √(∫ x, eval x F ^ 2 ∂gaussianMeasure n) = ‖f‖ := by
    simpa only [gaussE_apply, map_pow, gaussianMeasure, stdGaussian] using hs
  dsimp only
  rw [he, ← hσ, ← hz]
  exact ⟨real_moment_compare hd ⟨hF.deg, hF.eig⟩ hp, real_moment_eq_iff hd ⟨hF.deg, hF.eig⟩ hp⟩

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (stdGaussian n)}
  {f : Lp ℝ 2 μ}

/-- Squared excesses extend by continuity to the closed countable Gaussian chaos. -/
theorem squared_excess_countable (hd : 0 < d) (hf : f ∈ countableWienerChaos X hX d)
    (hb : 0 < b) :
    (∫ y : ℝ, max (‖f‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ := by
  have hc : Continuous (fun g : Lp ℝ 2 μ ↦
      ∫ y : ℝ, max (‖g‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) := by
    simpa only [Function.comp_def, abs_mul, abs_norm] using
      (continuous_normal_excess b).comp (continuous_norm (E := Lp ℝ 2 μ))
  suffices countableWienerChaos X hX d ⊆ {g : Lp ℝ 2 μ |
      (∫ y : ℝ, max (‖g‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
        ∫ ω, max (|g ω| - b) 0 ^ 2 ∂μ} from this hf
  refine closure_minimal ?_ (isClosed_le hc (continuous_squared_excess μ b))
  rintro _ ⟨n, g, hg, rfl⟩
  rw [Set.mem_ofPred_eq, excess_pullback, Lp.norm_compMeasurePreserving]
  exact squared_excess_L2 hd hg hb

open Filter
open scoped ENNReal Topology

private lemma finite_even_lintegral {g : Lp ℝ 2 (stdGaussian n)}
    (hg : g ∈ wienerChaos n d) (k : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((g x ^ 2) ^ (k + 1)) ∂stdGaussian n) ≤
      ENNReal.ofReal (((2 * k + 1 : ℝ) ^ d * ‖g‖ ^ 2) ^ (k + 1)) := by
  obtain ⟨F, hF, hr, hv, _, _⟩ := chaos_representative hg
  have he : (∫⁻ x, ENNReal.ofReal ((g x ^ 2) ^ (k + 1)) ∂stdGaussian n) =
      ENNReal.ofReal (gaussE n ((F ^ 2) ^ (k + 1))) := by
    rw [gaussE_apply, ofReal_integral_eq_lintegral_ofReal (integrable_eval _)
      (Eventually.of_forall fun x ↦ by simp only [map_pow, Pi.zero_apply]; positivity)]
    simp only [map_pow]
    exact lintegral_congr_ae (hr.symm.fun_comp (fun a : ℝ ↦ ENNReal.ofReal ((a ^ 2) ^ (k + 1))))
  rw [he, ← hv]
  exact ENNReal.ofReal_le_ofReal (hF.even_moment_le k)

omit [IsProbabilityMeasure μ] in
private lemma countable_even_lintegral (hf : f ∈ countableWienerChaos X hX d) (k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((f ω ^ 2) ^ (k + 1)) ∂μ) ≤
      ENNReal.ofReal (((2 * k + 1 : ℝ) ^ d * ‖f‖ ^ 2) ^ (k + 1)) := by
  obtain ⟨g, hg, ht⟩ := mem_closure_iff_seq_limit.mp hf
  let H := fun x : ℝ ↦ ENNReal.ofReal ((x ^ 2) ^ (k + 1))
  let B := fun z : Lp ℝ 2 μ ↦ ENNReal.ofReal (((2 * k + 1 : ℝ) ^ d * ‖z‖ ^ 2) ^ (k + 1))
  have hH : Continuous H := ENNReal.continuous_ofReal.comp (f := fun x : ℝ ↦ (x ^ 2) ^ (k + 1))
    (by fun_prop)
  have hB : Continuous B := ENNReal.continuous_ofReal.comp
    (f := fun z : Lp ℝ 2 μ ↦ ((2 * k + 1 : ℝ) ^ d * ‖z‖ ^ 2) ^ (k + 1)) (by fun_prop)
  have hu (j : ℕ) : (∫⁻ ω, H (g j ω) ∂μ) ≤ B (g j) := by
    obtain ⟨n, w, hw, hwg⟩ := hg j
    rw [← hwg]
    unfold B
    rw [Lp.norm_compMeasurePreserving]
    refine le_trans (le_of_eq ?_) (finite_even_lintegral hw k)
    calc
      _ = ∫⁻ ω, H (w (fun i : Fin n ↦ X i.val ω)) ∂μ :=
        lintegral_congr_ae ((Lp.coeFn_compMeasurePreserving w (hX n)).fun_comp H)
      _ = _ := (hX n).hasLaw.lintegral_comp (f := fun x ↦ H (w x))
        (hH.measurable.comp (Lp.stronglyMeasurable w).measurable).aemeasurable
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  calc
    _ = ∫⁻ ω, liminf (fun j ↦ H (g (s j) ω)) atTop ∂μ :=
      lintegral_congr_ae (hlim.mono fun ω hω ↦ ((hH.tendsto _).comp hω).liminf_eq.symm)
    _ ≤ liminf (fun j ↦ ∫⁻ ω, H (g (s j) ω) ∂μ) atTop :=
      lintegral_liminf_le (fun j ↦ hH.measurable.comp (Lp.stronglyMeasurable (g (s j))).measurable)
    _ ≤ liminf (fun j ↦ B (g (s j))) atTop :=
      liminf_le_liminf (Eventually.of_forall fun j ↦ hu (s j))
    _ = _ := ((hB.tendsto f).comp (ht.comp hs.tendsto_atTop)).liminf_eq

omit [IsProbabilityMeasure μ] in
/-- Dimension-free even-moment upper bounds pass to the countable Gaussian
chaos by Fatou's lemma. They also give finiteness of every absolute moment. -/
theorem even_moment_countable (hf : f ∈ countableWienerChaos X hX d) (k : ℕ) :
    Integrable (fun ω ↦ (f ω ^ 2) ^ (k + 1)) μ ∧
    (∫ ω, (f ω ^ 2) ^ (k + 1) ∂μ) ≤ ((2 * k + 1 : ℝ) ^ d * ‖f‖ ^ 2) ^ (k + 1) := by
  have he := countable_even_lintegral hf k
  have hn : 0 ≤ᵐ[μ] (fun ω ↦ (f ω ^ 2) ^ (k + 1)) :=
    Eventually.of_forall fun ω ↦ pow_nonneg (sq_nonneg _) _
  have hi : Integrable (fun ω ↦ (f ω ^ 2) ^ (k + 1)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hn).mp
      (lt_of_le_of_lt he ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he⟩

private lemma integrable_nat_countable (hf : f ∈ countableWienerChaos X hX d) (k : ℕ) :
    Integrable (fun ω ↦ f ω ^ k) μ := by
  cases k with
  | zero => simp
  | succ k =>
    have h : MemLp (fun ω ↦ f ω ^ (k + 1)) 2 μ := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      simpa only [← pow_mul, mul_comm 2] using (even_moment_countable hf k).1
    exact h.integrable (by norm_num)

/-- A countable Gaussian chaos has finite absolute moments of every
nonnegative real order. -/
theorem integrable_abs_rpow_countable (hf : f ∈ countableWienerChaos X hX d) (hp : 0 ≤ p) :
    Integrable (fun ω ↦ |f ω| ^ p) μ :=
  Moments.integrable_abs_rpow_of_nat hp (Lp.stronglyMeasurable f).measurable
    (integrable_nat_countable hf)

/-- The matching Gaussian bounds the absolute moments from above for
`1 ≤ p ≤ 2` and from below for `p ≥ 2`, even with countably many inputs. -/
theorem moment_compare_countable (hd : 0 < d) (hf : f ∈ countableWienerChaos X hX d)
    (hp : 1 ≤ p) :
    0 ≤ (p - 2) * ((∫ ω, |f ω| ^ p ∂μ) -
      ‖f‖ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) := by
  have hY (k : ℕ) : Integrable (fun y : ℝ ↦ (‖f‖ * y) ^ k) (gaussianReal 0 1) := by
    simpa only [mul_pow] using (integrable_pow_gaussian k).const_mul (‖f‖ ^ k)
  have hv : (∫ ω, f ω ^ 2 ∂μ) = ∫ y : ℝ, (‖f‖ * y) ^ 2 ∂gaussianReal 0 1 := by
    simp only [mul_pow, integral_const_mul, Moments.normal_second, mul_one, l2_norm_sq]
  have h (b : ℝ) (hb : 0 < b) : (∫ y : ℝ, max (|‖f‖ * y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ := by
    simp only [abs_mul, abs_norm]
    exact squared_excess_countable hd hf hb
  simpa only [abs_mul, abs_norm, Real.mul_rpow (norm_nonneg _) (abs_nonneg _), integral_const_mul]
    using Moments.moment_compare hp (Lp.stronglyMeasurable f).measurable
      (by fun_prop) (integrable_nat_countable hf) hY hv h

/-- Any strict first-moment deficiency on the countable Wiener chaos propagates
to strict Gaussian comparison at every finite real order `p ≥ 1`, `p ≠ 2`. -/
theorem moment_compare_countable_strict_of_l1 (hd : 0 < d)
    (hf : f ∈ countableWienerChaos X hX d) (hp : 1 ≤ p) (hp₂ : p ≠ 2)
    (hl1 : (∫ ω, |f ω| ∂μ) < ‖f‖ * ∫ y : ℝ, |y| ∂gaussianReal 0 1) :
    0 < (p - 2) * ((∫ ω, |f ω| ^ p ∂μ) -
      ‖f‖ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) := by
  have hY (k : ℕ) : Integrable (fun y : ℝ ↦ (‖f‖ * y) ^ k) (gaussianReal 0 1) := by
    simpa only [mul_pow] using (integrable_pow_gaussian k).const_mul (‖f‖ ^ k)
  have hv : (∫ ω, f ω ^ 2 ∂μ) = ∫ y : ℝ, (‖f‖ * y) ^ 2 ∂gaussianReal 0 1 := by
    simp only [mul_pow, integral_const_mul, Moments.normal_second, mul_one, l2_norm_sq]
  have h (b : ℝ) (hb : 0 < b) : (∫ y : ℝ, max (|‖f‖ * y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ := by
    simp only [abs_mul, abs_norm]
    exact squared_excess_countable hd hf hb
  have hl1' : (∫ ω, |f ω| ∂μ) < ∫ y : ℝ, |‖f‖ * y| ∂gaussianReal 0 1 := by
    simpa only [abs_mul, abs_norm, integral_const_mul] using hl1
  simpa only [abs_mul, abs_norm, Real.mul_rpow (norm_nonneg _) (abs_nonneg _), integral_const_mul]
    using Moments.moment_compare_strict hp hp₂ (Lp.stronglyMeasurable f).measurable
      (by fun_prop) (integrable_nat_countable hf) hY hv h hl1'

end Chaos.Core
