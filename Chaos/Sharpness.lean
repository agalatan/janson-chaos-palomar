module

public import Chaos.Statement
public import Chaos.Core.MomentEven
public import Chaos.Core.WickMembership
public import Chaos.IsotropicMoments

@[expose] public section

/-!
# Sharpness at a fixed order

For every order `d ≥ 1` the constants of the moment comparisons cannot be improved:
normalized sums of independent copies of the product `x₁ ⋯ x_d` lie in the chaos of
order `d`, have unit second moment, and their absolute moments and squared excesses
converge to those of a standard Gaussian.

The proof combines Mathlib's central limit theorem, in its characteristic-function
form, with the dimension-free even-moment bound `Core.WienerChaos.even_moment_le`,
which gives the uniform integrability needed to pass from convergence in law to
convergence of moments.

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory ProbabilityTheory MvPolynomial Filter Topology BoundedContinuousFunction
open ProbabilityTheory hiding stdGaussian

noncomputable section
namespace Chaos

namespace Sharp

/-! ## Moments along a weakly convergent sequence -/

/-- Clipping to `[-M, M]`. -/
def clip (M x : ℝ) : ℝ := max (-M) (min M x)

lemma continuous_clip (M : ℝ) : Continuous (clip M) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma abs_clip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_of_abs_le {M x : ℝ} (h : |x| ≤ M) : clip M x = x := by
  unfold clip
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma nonneg_of_growth {g : ℝ → ℝ} {C p : ℝ} (hgb : ∀ x, |g x| ≤ C * (1 + |x| ^ p)) :
    0 ≤ C := by
  by_contra hC
  rw [not_le] at hC
  have h1 : 0 < 1 + |(0 : ℝ)| ^ p := by positivity
  nlinarith [abs_nonneg (g 0), hgb 0]

/-- Outside `[-M, M]` a function of growth `|x| ^ p` is controlled by `|x| ^ m / M ^ (m - p)`. -/
lemma tail_le {g : ℝ → ℝ} {C p s M : ℝ} {m : ℕ} (hgb : ∀ x, |g x| ≤ C * (1 + |x| ^ p))
    (hp : 0 ≤ p) (hs : 0 < s) (hps : p + s = m) (hM : 1 ≤ M) (x : ℝ) :
    |g x - g (clip M x)| ≤ 4 * C / M ^ s * |x| ^ m := by
  have hC := nonneg_of_growth hgb
  have hMs0 : 0 < M ^ s := Real.rpow_pos_of_pos (by linarith) s
  by_cases hx : |x| ≤ M
  · rw [clip_of_abs_le hx, sub_self, abs_zero]
    positivity
  rw [not_le] at hx
  have hx1 : 1 ≤ |x| := hM.trans hx.le
  have hc : |clip M x| ≤ |x| := (abs_clip_le (by linarith) x).trans hx.le
  have hpow : |clip M x| ^ p ≤ |x| ^ p := Real.rpow_le_rpow (abs_nonneg _) hc hp
  have h1 : 1 ≤ |x| ^ p := Real.one_le_rpow hx1 hp
  have hMs : M ^ s ≤ |x| ^ s := Real.rpow_le_rpow (by linarith) hx.le hs.le
  have hxm : |x| ^ p * |x| ^ s = |x| ^ m := by
    rw [← Real.rpow_add (by linarith), hps, Real.rpow_natCast]
  have key : |g x - g (clip M x)| ≤ 4 * C * |x| ^ p := by
    calc |g x - g (clip M x)| ≤ |g x| + |g (clip M x)| := abs_sub _ _
      _ ≤ C * (1 + |x| ^ p) + C * (1 + |clip M x| ^ p) := add_le_add (hgb _) (hgb _)
      _ ≤ 4 * C * |x| ^ p := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hMs0]
  calc |g x - g (clip M x)| * M ^ s ≤ 4 * C * |x| ^ p * |x| ^ s :=
        mul_le_mul key hMs hMs0.le (by positivity)
    _ = 4 * C * |x| ^ m := by rw [mul_assoc, hxm]

/-- Truncation error for one finite measure. -/
lemma trunc_error {g : ℝ → ℝ} (hg : Continuous g) {C p s M : ℝ} {m : ℕ}
    (hgb : ∀ x, |g x| ≤ C * (1 + |x| ^ p)) (hp : 0 ≤ p) (hs : 0 < s) (hps : p + s = m)
    (hM : 1 ≤ M) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hint : Integrable (fun x ↦ |x| ^ m) ρ) :
    Integrable g ρ ∧ Integrable (fun x ↦ g (clip M x)) ρ ∧
      |∫ x, g x ∂ρ - ∫ x, g (clip M x) ∂ρ| ≤ 4 * C / M ^ s * ∫ x, |x| ^ m ∂ρ := by
  have hC := nonneg_of_growth hgb
  have hgc : Continuous fun x ↦ g (clip M x) := hg.comp (continuous_clip M)
  have hclip : Integrable (fun x ↦ g (clip M x)) ρ := by
    refine (integrable_const (C * (1 + M ^ p))).mono' hgc.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (hgb _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := Real.rpow_le_rpow (abs_nonneg _) (abs_clip_le (M := M) (by linarith) x) hp
    linarith
  have hdiff : Integrable (fun x ↦ g x - g (clip M x)) ρ :=
    (hint.const_mul (4 * C / M ^ s)).mono' (hg.sub hgc).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact tail_le hgb hp hs hps hM x)
  have hgint : Integrable g ρ := (hdiff.add hclip).congr (ae_of_all _ fun x ↦ by simp)
  refine ⟨hgint, hclip, ?_⟩
  rw [← integral_sub hgint hclip, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hint.const_mul _)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact tail_le hgb hp hs hps hM x)

/-- Weak convergence together with a uniform bound on a higher absolute moment gives
convergence of the integrals of every continuous function of lower polynomial growth. -/
theorem tendsto_integral_of_moment_bound {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hμ : Tendsto μ atTop (𝓝 ν)) {g : ℝ → ℝ} (hg : Continuous g)
    {C p : ℝ} {m : ℕ} (hgb : ∀ x, |g x| ≤ C * (1 + |x| ^ p)) (hp : 0 ≤ p) (hpm : p < m)
    {K : ℝ} (hint : ∀ n, Integrable (fun x ↦ |x| ^ m) (μ n : Measure ℝ))
    (hK : ∀ n, ∫ x, |x| ^ m ∂(μ n : Measure ℝ) ≤ K)
    (hintν : Integrable (fun x ↦ |x| ^ m) (ν : Measure ℝ)) :
    Tendsto (fun n ↦ ∫ x, g x ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ x, g x ∂(ν : Measure ℝ))) := by
  have hC := nonneg_of_growth hgb
  set s : ℝ := (m : ℝ) - p with hs_def
  have hs : 0 < s := sub_pos.2 hpm
  have hps : p + s = m := by rw [hs_def]; ring
  set K' := ∫ x, |x| ^ m ∂(ν : Measure ℝ)
  have hK0 : 0 ≤ K := (integral_nonneg fun x ↦ by positivity).trans (hK 0)
  have hK'0 : 0 ≤ K' := integral_nonneg fun x ↦ by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hMbig, hM1⟩ :=
    (((tendsto_rpow_atTop hs).eventually_ge_atTop (3 * (4 * C * (K + K') + 1) / ε)).and
      (eventually_ge_atTop 1)).exists
  have hMs0 : 0 < M ^ s := Real.rpow_pos_of_pos (by linarith) s
  have hsmall : 4 * C / M ^ s * K + 4 * C / M ^ s * K' ≤ ε / 3 := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hMs0]
    have := (div_le_iff₀ hε).1 hMbig
    nlinarith
  have hb : ∀ z, |g (clip M z)| ≤ C * (1 + M ^ p) := fun z ↦ by
    refine (hgb _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := Real.rpow_le_rpow (abs_nonneg _) (abs_clip_le (M := M) (by linarith) z) hp
    linarith
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ g (clip M x), hg.comp (continuous_clip M)⟩ (2 * (C * (1 + M ^ p)))
    (fun x y ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      calc |g (clip M x) - g (clip M y)| ≤ |g (clip M x)| + |g (clip M y)| := abs_sub _ _
        _ ≤ 2 * (C * (1 + M ^ p)) := by linarith [hb x, hb y])
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) f
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨N, hN⟩ := hconv (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have e1 := (trunc_error hg hgb hp hs hps hM1 (μ n : Measure ℝ) (hint n)).2.2
  have e2 := (trunc_error hg hgb hp hs hps hM1 (ν : Measure ℝ) hintν).2.2
  have e3 : |∫ x, g (clip M x) ∂(μ n : Measure ℝ) - ∫ x, g (clip M x) ∂(ν : Measure ℝ)|
      < ε / 3 := by
    simpa [Real.dist_eq, f] using hN n hn
  have hKn : 4 * C / M ^ s * ∫ x, |x| ^ m ∂(μ n : Measure ℝ) ≤ 4 * C / M ^ s * K :=
    mul_le_mul_of_nonneg_left (hK n) (by positivity)
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at e1 e2
  rw [abs_lt] at e3
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-! ## The polynomials -/

lemma pderiv_prod_X {N : ℕ} (i : Fin N) (l : List (Fin N)) (hi : i ∉ l) :
    pderiv i (l.map (X : Fin N → MvPolynomial (Fin N) ℝ)).prod = 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hi
    rw [List.map_cons, List.prod_cons, pderiv_mul, pderiv_X_of_ne (fun h ↦ hi.1 h.symm),
      ih hi.2]
    simp

/-- A Wick product of distinct coordinates is their ordinary product. -/
lemma wickWord_eq_prod {N : ℕ} (l : List (Fin N)) (hl : l.Nodup) :
    wickWord l = (l.map X).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [wickWord, create, ih hl.2, pderiv_prod_X i l hl.1, sub_zero, List.map_cons,
      List.prod_cons]

lemma wickWord_chaos {N : ℕ} (l : List (Fin N)) : Core.WienerChaos l.length (wickWord l) := by
  induction l with
  | nil => exact Core.WienerChaos.one
  | cons i l ih => exact ih.create i

end Sharp

open Sharp

/-- The coordinate `i` of block `j` among `n + 1` blocks of `d` coordinates. -/
def blockIdx (d n : ℕ) (j : Fin (n + 1)) (i : Fin d) : Fin ((n + 1) * d) :=
  finProdFinEquiv (j, i)

/-- The normalized sum `(n + 1)^(-1/2) ∑_{j ≤ n} ∏_{i < d} x_{j,i}` of `n + 1` independent
copies of the product of `d` distinct coordinates, written as a sum of Wick products. -/
def sharpPoly (d n : ℕ) : MvPolynomial (Fin ((n + 1) * d)) ℝ :=
  ∑ j : Fin (n + 1), C (√((n : ℝ) + 1))⁻¹ * wickWord (List.ofFn (blockIdx d n j))

/-- The normalized block sum lies in the chaos of order `d`. -/
theorem sharpPoly_chaos (d n : ℕ) : IsRealChaos d (sharpPoly d n) := by
  have h : Core.WienerChaos d (sharpPoly d n) := by
    unfold sharpPoly
    apply Core.WienerChaos.finset_sum
    intro j _
    simpa only [List.length_ofFn] using (wickWord_chaos (List.ofFn (blockIdx d n j))).const_mul _
  exact ⟨h.deg, h.eig⟩

lemma eval_sharpPoly (d n : ℕ) (x : Fin ((n + 1) * d) → ℝ) :
    eval x (sharpPoly d n) =
      (√((n : ℝ) + 1))⁻¹ * ∑ j : Fin (n + 1), ∏ i : Fin d, x (blockIdx d n j i) := by
  have hnd (j : Fin (n + 1)) : (List.ofFn (blockIdx d n j)).Nodup :=
    List.nodup_ofFn.2 fun a b h ↦ (Prod.ext_iff.1 (finProdFinEquiv.injective h)).2
  simp only [sharpPoly, map_sum, map_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wickWord_eq_prod _ (hnd j), map_list_prod, List.map_map, List.map_ofFn, List.prod_ofFn]
  simp

namespace Sharp

/-! ## The polynomial as a sum of independent blocks -/

/-- `n + 1` independent blocks of `d` standard Gaussian coordinates. -/
abbrev blockMeasure (d n : ℕ) : Measure (Fin (n + 1) → Fin d → ℝ) :=
  Measure.pi fun _ ↦ Core.stdGaussian d

/-- Regroup the coordinates into blocks. -/
def toBlocks (d n : ℕ) (x : Fin ((n + 1) * d) → ℝ) : Fin (n + 1) → Fin d → ℝ :=
  fun j i ↦ x (blockIdx d n j i)

lemma measurable_toBlocks (d n : ℕ) : Measurable (toBlocks d n) := by
  unfold toBlocks; fun_prop

lemma measurePreserving_toBlocks (d n : ℕ) :
    MeasurePreserving (toBlocks d n) (Core.stdGaussian ((n + 1) * d)) (blockMeasure d n) := by
  refine ⟨measurable_toBlocks d n, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ ↦ Set.pi Set.univ '' Set.pi Set.univ fun _ ↦ {s : Set ℝ | MeasurableSet s})
    (fun _ ↦ generateFrom_pi) (fun _ ↦ isPiSystem_pi)
    (fun _ ↦ Measure.FiniteSpanningSetsIn.pi fun _ ↦ (gaussianReal 0 1).toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hst using hs
  have hmeas : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi fun j ↦ by
    rw [← hst j]; exact MeasurableSet.univ_pi fun i ↦ ht j i (Set.mem_univ i)
  have hpre : toBlocks d n ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun k ↦ t (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, ← hst, toBlocks, blockIdx]
    constructor
    · intro h k
      have := h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
    · intro h j i
      have := h (finProdFinEquiv (j, i))
      rwa [Equiv.symm_apply_apply] at this
  rw [Measure.map_apply (measurable_toBlocks d n) hmeas, hpre, Core.stdGaussian, Measure.pi_pi]
  simp only [← hst, Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact Equiv.prod_comp finProdFinEquiv.symm (fun p ↦ gaussianReal 0 1 (t p.1 p.2))

/-- The normalized block sum. -/
def blockSum (d n : ℕ) (ψ : Fin (n + 1) → Fin d → ℝ) : ℝ :=
  (√((n : ℝ) + 1))⁻¹ * ∑ j, ∏ i, ψ j i

lemma continuous_blockSum (d n : ℕ) : Continuous (blockSum d n) := by
  unfold blockSum; fun_prop

lemma eval_sharpPoly_eq (d n : ℕ) (x : Fin ((n + 1) * d) → ℝ) :
    eval x (sharpPoly d n) = blockSum d n (toBlocks d n x) := by
  rw [eval_sharpPoly]; rfl

lemma integral_sharpPoly (d n : ℕ) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x, h (eval x (sharpPoly d n)) ∂Core.stdGaussian ((n + 1) * d) =
      ∫ ψ, h (blockSum d n ψ) ∂blockMeasure d n := by
  rw [← (measurePreserving_toBlocks d n).map_eq, integral_map (f := fun ψ ↦ h (blockSum d n ψ))
    (measurable_toBlocks d n).aemeasurable
    (hh.comp (continuous_blockSum d n)).aestronglyMeasurable]
  simp_rw [eval_sharpPoly_eq]

lemma law_eq (d n : ℕ) :
    (Core.stdGaussian ((n + 1) * d)).map (fun x ↦ eval x (sharpPoly d n)) =
      (blockMeasure d n).map (blockSum d n) := by
  rw [← (measurePreserving_toBlocks d n).map_eq,
    Measure.map_map (continuous_blockSum d n).measurable (measurable_toBlocks d n)]
  congr 1
  funext x
  exact eval_sharpPoly_eq d n x

/-! ## One block -/

lemma normal_sq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have hi := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  have hm : MemLp id 2 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
  simpa only [id_eq, ← sq, integral_const, probReal_univ, one_smul] using
    Core.stein_scalar (fun x ↦ hasDerivAt_id x) hi (integrable_const 1)
      (by simpa only [sq, id_eq] using hm.integrable_sq)

lemma continuous_prod_coord (d : ℕ) : Continuous fun y : Fin d → ℝ ↦ ∏ i, y i := by fun_prop

lemma measurable_prod_coord (d : ℕ) : Measurable fun y : Fin d → ℝ ↦ ∏ i, y i :=
  (continuous_prod_coord d).measurable

lemma integral_prod_coord {d : ℕ} (hd : 0 < d) :
    ∫ y, ∏ i : Fin d, y i ∂Core.stdGaussian d = 0 := by
  have h := integral_fintype_prod_eq_prod (fun (_ : Fin d) (t : ℝ) ↦ t)
    (μ := fun _ ↦ gaussianReal 0 1)
  simp only [integral_id_gaussianReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zero_pow hd.ne'] at h
  exact h

lemma integral_prod_coord_sq (d : ℕ) :
    ∫ y, (∏ i : Fin d, y i) ^ 2 ∂Core.stdGaussian d = 1 := by
  have h := integral_fintype_prod_eq_prod (fun (_ : Fin d) (t : ℝ) ↦ t ^ 2)
    (μ := fun _ ↦ gaussianReal 0 1)
  simp only [normal_sq, Finset.prod_const_one] at h
  simpa only [Finset.prod_pow, Core.stdGaussian] using h

lemma memLp_prod_coord (d : ℕ) :
    MemLp (fun y : Fin d → ℝ ↦ ∏ i, y i) 2 (Core.stdGaussian d) := by
  simpa using Core.memLp_eval (∏ i : Fin d, X i)

/-! ## Central limit theorem for the block sums -/

lemma charFun_blockSum (d n : ℕ) (t : ℝ) :
    charFun ((blockMeasure d n).map (blockSum d n)) t =
      charFun ((Core.stdGaussian d).map fun y ↦ ∏ i, y i) ((√((n : ℝ) + 1))⁻¹ * t) ^ (n + 1) := by
  have hY := measurable_prod_coord d
  have hind : iIndepFun (fun (j : Fin (n + 1)) (ψ : Fin (n + 1) → Fin d → ℝ) ↦ ∏ i, ψ j i)
      (blockMeasure d n) :=
    iIndepFun_pi (X := fun _ (y : Fin d → ℝ) ↦ ∏ i, y i) fun _ ↦ hY.aemeasurable
  have hmeas (j : Fin (n + 1)) :
      AEMeasurable (fun ψ : Fin (n + 1) → Fin d → ℝ ↦ ∏ i, ψ j i) (blockMeasure d n) :=
    (hY.comp (measurable_pi_apply j)).aemeasurable
  have hlaw (j : Fin (n + 1)) :
      (blockMeasure d n).map (fun ψ ↦ ∏ i, ψ j i) = (Core.stdGaussian d).map fun y ↦ ∏ i, y i := by
    rw [← (measurePreserving_eval (fun _ ↦ Core.stdGaussian d) j).map_eq,
      Measure.map_map hY (measurable_pi_apply j)]
    rfl
  unfold blockSum
  rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun j _ ↦ hmeas j),
    hind.charFun_map_fun_sum_eq_prod hmeas]
  simp only [hlaw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply]

/-- The law of a block sum. -/
def blockLaw (d n : ℕ) : ProbabilityMeasure ℝ := ⟨(blockMeasure d n).map (blockSum d n), inferInstance⟩

/-- The standard Gaussian law. -/
def stdLaw : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

/-- The laws of the block sums converge weakly to the standard Gaussian. -/
theorem tendsto_law {d : ℕ} (hd : 0 < d) : Tendsto (blockLaw d) atTop (𝓝 stdLaw) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hlim := (tendsto_charFun_inv_sqrt_mul_pow (measurable_prod_coord d).aemeasurable
    (integral_prod_coord hd) (by simpa only [Pi.pow_apply] using integral_prod_coord_sq d)
    t).comp (tendsto_add_atTop_nat 1)
  have hg : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp only [blockLaw, stdLaw, ProbabilityMeasure.coe_mk, hg]
  refine hlim.congr fun n ↦ ?_
  simp only [Function.comp_apply, charFun_blockSum]
  push_cast
  rfl

/-! ## Second and higher moments -/

lemma blockSum_second {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∫ ψ, blockSum d n ψ ^ 2 ∂blockMeasure d n = 1 := by
  let Y : Fin (n + 1) → (Fin (n + 1) → Fin d → ℝ) → ℝ := fun j ψ ↦ ∏ i, ψ j i
  have hY := measurable_prod_coord d
  have hind : iIndepFun Y (blockMeasure d n) :=
    iIndepFun_pi (X := fun _ (y : Fin d → ℝ) ↦ ∏ i, y i) fun _ ↦ hY.aemeasurable
  have hev (j : Fin (n + 1)) := measurePreserving_eval (fun _ ↦ Core.stdGaussian d) j
  have hmem (j : Fin (n + 1)) : MemLp (Y j) 2 (blockMeasure d n) :=
    (memLp_prod_coord d).comp_measurePreserving (hev j)
  have hint (j : Fin (n + 1)) {h : ℝ → ℝ} (hh : Continuous h) :
      ∫ ψ, h (Y j ψ) ∂blockMeasure d n = ∫ y, h (∏ i, y i) ∂Core.stdGaussian d := by
    have := integral_map (μ := blockMeasure d n) (measurable_pi_apply j).aemeasurable
      (f := fun y : Fin d → ℝ ↦ h (∏ i, y i))
      (by rw [(hev j).map_eq]; exact (hh.comp (continuous_prod_coord d)).aestronglyMeasurable)
    rw [(hev j).map_eq] at this
    exact this.symm
  have hmean (j : Fin (n + 1)) : ∫ ψ, Y j ψ ∂blockMeasure d n = 0 := by
    simpa using (hint j continuous_id).trans (integral_prod_coord hd)
  have hsq (j : Fin (n + 1)) : ∫ ψ, Y j ψ ^ 2 ∂blockMeasure d n = 1 :=
    (hint j (continuous_pow 2)).trans (integral_prod_coord_sq d)
  have hcov (j k : Fin (n + 1)) :
      cov[Y j, Y k; blockMeasure d n] = if j = k then 1 else 0 := by
    split_ifs with hjk
    · subst hjk
      rw [covariance_self (hmem j).aestronglyMeasurable.aemeasurable, variance_eq_sub (hmem j)]
      simp only [Pi.pow_apply, hsq, hmean]
      norm_num
    · exact (hind.indepFun hjk).covariance_eq_zero (hmem j) (hmem k)
  have hvar : Var[fun ψ ↦ ∑ j, Y j ψ; blockMeasure d n] = (n : ℝ) + 1 := by
    rw [variance_fun_sum hmem]
    simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hsum0 : ∫ ψ, ∑ j, Y j ψ ∂blockMeasure d n = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ (hmem j).integrable one_le_two]
    simp [hmean]
  have hsum2 : ∫ ψ, (∑ j, Y j ψ) ^ 2 ∂blockMeasure d n = (n : ℝ) + 1 := by
    rw [← hvar, variance_of_integral_eq_zero
      (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hmem j).aestronglyMeasurable.aemeasurable) hsum0]
  have hc : (√((n : ℝ) + 1))⁻¹ ^ 2 * ((n : ℝ) + 1) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  unfold blockSum
  simp_rw [mul_pow]
  rw [integral_const_mul]
  exact (congrArg _ hsum2).trans hc

lemma sharpPoly_second {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∫ x, eval x (sharpPoly d n) ^ 2 ∂Core.stdGaussian ((n + 1) * d) = 1 :=
  (integral_sharpPoly d n (continuous_pow 2)).trans (blockSum_second hd n)

lemma sharpPoly_even_moment {d : ℕ} (hd : 0 < d) (n k : ℕ) :
    ∫ x, |eval x (sharpPoly d n)| ^ (2 * (k + 1)) ∂Core.stdGaussian ((n + 1) * d) ≤
      ((2 * k + 1 : ℝ) ^ d) ^ (k + 1) := by
  have hF : Core.WienerChaos d (sharpPoly d n) := ⟨(sharpPoly_chaos d n).1, (sharpPoly_chaos d n).2⟩
  have h2 : Core.gaussE ((n + 1) * d) (sharpPoly d n ^ 2) = 1 := by
    simpa only [Core.gaussE_apply, map_pow] using sharpPoly_second hd n
  have h := hF.even_moment_le k
  rw [h2, mul_one] at h
  refine le_of_eq_of_le ?_ h
  simp only [Core.gaussE_apply, map_pow]
  congr 1
  funext x
  rw [← pow_mul, (even_two_mul (k + 1)).pow_abs]

end Sharp

/-! ## Sharpness -/

/-- Integrals of continuous functions of polynomial growth along `sharpPoly d n` converge
to their values at a standard Gaussian. -/
theorem sharpPoly_tendsto_integral {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ} (hg : Continuous g)
    {C p : ℝ} (hgb : ∀ x, |g x| ≤ C * (1 + |x| ^ p)) (hp : 0 ≤ p) :
    Tendsto (fun n ↦ ∫ x, g (eval x (sharpPoly d n)) ∂gaussianMeasure ((n + 1) * d)) atTop
      (𝓝 (∫ z, g z ∂gaussianReal 0 1)) := by
  set k := ⌈p⌉₊
  have hpm : p < ((2 * (k + 1) : ℕ) : ℝ) := by
    have := Nat.le_ceil p
    push_cast
    linarith
  have hev : Even (2 * (k + 1)) := even_two_mul (k + 1)
  have hcont : Continuous fun x : ℝ ↦ |x| ^ (2 * (k + 1)) := by fun_prop
  have hint : ∀ n, Integrable (fun x ↦ |x| ^ (2 * (k + 1))) (blockLaw d n : Measure ℝ) := by
    intro n
    simp only [blockLaw, ProbabilityMeasure.coe_mk]
    rw [← law_eq, integrable_map_measure hcont.aestronglyMeasurable
      (MvPolynomial.continuous_eval _).aemeasurable]
    refine (Core.integrable_eval (sharpPoly d n ^ (2 * (k + 1)))).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, map_pow, hev.pow_abs]
  have hK : ∀ n, ∫ x, |x| ^ (2 * (k + 1)) ∂(blockLaw d n : Measure ℝ) ≤
      ((2 * k + 1 : ℝ) ^ d) ^ (k + 1) := by
    intro n
    simp only [blockLaw, ProbabilityMeasure.coe_mk]
    rw [← law_eq, integral_map (MvPolynomial.continuous_eval _).aemeasurable
      hcont.aestronglyMeasurable]
    exact sharpPoly_even_moment hd n k
  have hν : Integrable (fun x ↦ |x| ^ (2 * (k + 1))) (stdLaw : Measure ℝ) :=
    (Core.integrable_pow_gaussian (2 * (k + 1))).congr
      (ae_of_all _ fun x ↦ (hev.pow_abs x).symm)
  refine (tendsto_integral_of_moment_bound (tendsto_law hd) hg hgb hp hpm hint hK hν).congr
    fun n ↦ ?_
  simp only [blockLaw, ProbabilityMeasure.coe_mk]
  rw [integral_map (continuous_blockSum d n).aemeasurable hg.aestronglyMeasurable]
  exact (integral_sharpPoly d n hg).symm

/-- Absolute moments of `sharpPoly d n` converge to Gaussian absolute moments. -/
theorem sharpPoly_tendsto_moment {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n ↦ ∫ x, |eval x (sharpPoly d n)| ^ p ∂gaussianMeasure ((n + 1) * d)) atTop
      (𝓝 (∫ z, |z| ^ p ∂gaussianReal 0 1)) :=
  sharpPoly_tendsto_integral hd (g := fun z ↦ |z| ^ p) (C := 1)
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp)
    (fun x ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]; linarith) hp

/-- The squared-excess gaps of `sharpPoly d n` tend to zero at every positive threshold. -/
theorem sharpPoly_tendsto_excess {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ (∫ x, max (|eval x (sharpPoly d n)| - b) 0 ^ 2 ∂gaussianMeasure ((n + 1) * d))
      - ∫ z, max (|z| - b) 0 ^ 2 ∂gaussianReal 0 1) atTop (𝓝 0) := by
  rw [tendsto_sub_nhds_zero_iff]
  refine sharpPoly_tendsto_integral hd (g := fun z ↦ max (|z| - b) 0 ^ 2) (C := 1) (p := 2)
    (by fun_prop) (fun x ↦ ?_) zero_le_two
  rw [abs_of_nonneg (sq_nonneg _), Real.rpow_two]
  have h := pow_le_pow_left₀ (le_max_right (|x| - b) 0)
    (max_le (by linarith) (abs_nonneg x) : max (|x| - b) 0 ≤ |x|) 2
  linarith

/-- **Sharpness at a fixed order.** In every positive order `d` there are normalized
chaos polynomials whose absolute moments, for every finite `p ≥ 1`, converge to those of a
standard Gaussian, and whose squared excesses over every threshold `b > 0` converge to the
Gaussian squared excesses. So the constants of `janson_moments` and
`real_squared_excess` cannot be improved in any order. -/
theorem real_sharp (d : ℕ) (hd : 0 < d) :
    ∃ (N : ℕ → ℕ) (F : (n : ℕ) → MvPolynomial (Fin (N n)) ℝ),
      (∀ n, IsRealChaos d (F n)) ∧
      (∀ n, ∫ x, eval x (F n) ^ 2 ∂gaussianMeasure (N n) = 1) ∧
      (∀ p : ℝ, 1 ≤ p →
        Tendsto (fun n ↦ ∫ x, |eval x (F n)| ^ p ∂gaussianMeasure (N n)) atTop
          (𝓝 (∫ z, |z| ^ p ∂gaussianReal 0 1))) ∧
      (∀ b : ℝ, 0 < b →
        Tendsto (fun n ↦ (∫ x, max (|eval x (F n)| - b) 0 ^ 2 ∂gaussianMeasure (N n)) -
          ∫ z, max (|z| - b) 0 ^ 2 ∂gaussianReal 0 1) atTop (𝓝 0)) :=
  ⟨fun n ↦ (n + 1) * d, sharpPoly d, sharpPoly_chaos d, sharpPoly_second hd,
    fun _ hp ↦ sharpPoly_tendsto_moment hd (by linarith),
    fun _ hb ↦ sharpPoly_tendsto_excess hd hb⟩

/-! ## Complex sharpness at every bidegree -/

section complex_sharpness

open scoped ComplexConjugate

private lemma pderiv_comm_apply {σ : Type*} [DecidableEq σ] (i j : σ) (P : MvPolynomial σ ℝ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  ext m
  simp only [coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_apply, hij, Ne.symm hij, ↓reduceIte, add_zero]
    rw [add_assoc, add_comm (Finsupp.single i 1), ← add_assoc]
    ring

private lemma pderiv_create_eq_zero {M : ℕ} {r a : Fin M} {P : MvPolynomial (Fin M) ℝ}
    (hra : r ≠ a) (hP : pderiv r P = 0) :
    pderiv r (create a P) = 0 := by
  unfold create
  rw [map_sub, pderiv_mul, pderiv_X_of_ne hra.symm, hP, pderiv_comm_apply, hP]
  simp

private lemma pderiv_complexWord_eq_zero {M : ℕ} {r : Fin (M + M)} (w : List (Fin M × Bool))
    (hr : ∀ p ∈ w, r ≠ Fin.castAdd M p.1 ∧ r ≠ Fin.natAdd M p.1) :
    pderiv r (complexWord w).1 = 0 ∧ pderiv r (complexWord w).2 = 0 := by
  induction w with
  | nil => simp [complexWord]
  | cons a t ih =>
    obtain ⟨j, bar⟩ := a
    have hj := hr (j, bar) (List.mem_cons_self ..)
    have ht := ih fun p hp ↦ hr p (List.mem_cons_of_mem _ hp)
    simp only [complexWord, createComplex]
    have h1a := pderiv_create_eq_zero hj.1 ht.1
    have h2b := pderiv_create_eq_zero hj.2 ht.2
    have h2a := pderiv_create_eq_zero hj.1 ht.2
    have h1b := pderiv_create_eq_zero hj.2 ht.1
    constructor
    · rw [pderiv_C_mul, map_sub, pderiv_C_mul, h1a, h2b, mul_zero, sub_zero, mul_zero]
    · rw [pderiv_C_mul, map_add, pderiv_C_mul, h2a, h1b, mul_zero, add_zero, mul_zero]

private lemma fin_castAdd_ne_natAdd {M : ℕ} (i j : Fin M) :
    Fin.castAdd M i ≠ Fin.natAdd M j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma evalPair_complexWord_eq_prod {M : ℕ} (w : List (Fin M × Bool))
    (hw : (w.map Prod.fst).Nodup) (x : Fin (M + M) → ℝ) :
    evalPair (complexWord w) x =
      (w.map fun p ↦
        if p.2 then conj (stdComplexCoord M p.1 x) else stdComplexCoord M p.1 x).prod := by
  induction w with
  | nil =>
    apply Complex.ext <;> simp [complexWord, evalPair]
  | cons a t ih =>
    obtain ⟨i, bar⟩ := a
    rw [List.map_cons, List.nodup_cons] at hw
    have hi_not : ∀ p ∈ t, i ≠ p.1 := fun p hp h ↦
      hw.1 (List.mem_map.mpr ⟨p, hp, h.symm⟩)
    have hcast : ∀ p ∈ t, Fin.castAdd M i ≠ Fin.castAdd M p.1 ∧
        Fin.castAdd M i ≠ Fin.natAdd M p.1 := fun p hp ↦
      ⟨fun h ↦ hi_not p hp (Fin.castAdd_injective M M h), fin_castAdd_ne_natAdd i p.1⟩
    have hnat : ∀ p ∈ t, Fin.natAdd M i ≠ Fin.castAdd M p.1 ∧
        Fin.natAdd M i ≠ Fin.natAdd M p.1 := fun p hp ↦
      ⟨(fin_castAdd_ne_natAdd p.1 i).symm, fun h ↦ hi_not p hp (Fin.natAdd_injective M M h)⟩
    have hpc := pderiv_complexWord_eq_zero t hcast
    have hpn := pderiv_complexWord_eq_zero t hnat
    rw [complexWord, evalPair_createComplex, hpc.1, hpc.2, hpn.1, hpn.2, ih hw.2]
    have hzero : evalPair (0, 0) x = (0 : ℂ) := by apply Complex.ext <;> simp [evalPair]
    rw [hzero, mul_zero, add_zero, zero_div, sub_zero, List.map_cons, List.prod_cons]

private lemma evalPair_zero {M : ℕ} (x : Fin (M + M) → ℝ) :
    evalPair (0 : ComplexPair M) x = 0 := by
  apply Complex.ext <;> simp [evalPair]

private lemma evalPair_add {M : ℕ} (P Q : ComplexPair M) (x : Fin (M + M) → ℝ) :
    evalPair (P + Q) x = evalPair P x + evalPair Q x := by
  apply Complex.ext <;> simp [evalPair]

private lemma evalPair_sum {M : ℕ} {α : Type*} (s : Finset α) (f : α → ComplexPair M)
    (x : Fin (M + M) → ℝ) :
    evalPair (∑ i ∈ s, f i) x = ∑ i ∈ s, evalPair (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPair_zero]
  | insert a t hat ih => rw [Finset.sum_insert hat, evalPair_add, ih, Finset.sum_insert hat]

private lemma evalPair_scalePair {M : ℕ} (z : ℂ) (P : ComplexPair M) (x : Fin (M + M) → ℝ) :
    evalPair (scalePair z P) x = z * evalPair P x := by
  apply Complex.ext <;> simp [evalPair, scalePair]

private def holoIdx (k l n : ℕ) (j : Fin (n + 1)) (r : Fin k) : Fin ((n + 1) * (k + l)) :=
  blockIdx (k + l) n j (Fin.castAdd l r)

private def antiIdx (k l n : ℕ) (j : Fin (n + 1)) (s : Fin l) : Fin ((n + 1) * (k + l)) :=
  blockIdx (k + l) n j (Fin.natAdd k s)

private def sharpComplexCoeff (k l n : ℕ)
    (a : Fin k → Fin ((n + 1) * (k + l))) (b : Fin l → Fin ((n + 1) * (k + l))) : ℂ :=
  ∑ j : Fin (n + 1),
    if a = holoIdx k l n j ∧ b = antiIdx k l n j then (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) else 0

private lemma eval_sharpComplex (k l n : ℕ)
    (x : Fin ((n + 1) * (k + l) + (n + 1) * (k + l)) → ℝ) :
    complexWick (sharpComplexCoeff k l n) x =
      (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * ∑ j : Fin (n + 1),
        (∏ r : Fin k, stdComplexCoord ((n + 1) * (k + l)) (holoIdx k l n j r) x) *
        (∏ s : Fin l, conj (stdComplexCoord ((n + 1) * (k + l)) (antiIdx k l n j s) x)) := by
  unfold complexWick complexWickPolynomial
  simp_rw [evalPair_sum, evalPair_scalePair]
  simp only [sharpComplexCoeff, Finset.sum_mul]
  have hswap : ∀ a : Fin k → Fin ((n + 1) * (k + l)),
      (∑ b : Fin l → Fin ((n + 1) * (k + l)),
        ∑ j : Fin (n + 1),
          (if a = holoIdx k l n j ∧ b = antiIdx k l n j
            then (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) else 0) *
          evalPair (complexWord ((List.ofFn a).map (fun i ↦ (i, false)) ++
            (List.ofFn b).map (fun i ↦ (i, true)))) x) =
      ∑ j : Fin (n + 1), ∑ b : Fin l → Fin ((n + 1) * (k + l)),
        (if a = holoIdx k l n j ∧ b = antiIdx k l n j
          then (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) else 0) *
        evalPair (complexWord ((List.ofFn a).map (fun i ↦ (i, false)) ++
          (List.ofFn b).map (fun i ↦ (i, true)))) x := fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (holoIdx k l n j)]
  · rw [Finset.sum_eq_single (antiIdx k l n j)]
    · simp only [and_self, ↓reduceIte]
      congr 1
      let w := (List.ofFn (holoIdx k l n j)).map (fun i ↦ (i, false)) ++
        (List.ofFn (antiIdx k l n j)).map (fun i ↦ (i, true))
      have hnd : (w.map Prod.fst).Nodup := by
        have hmap : w.map Prod.fst =
            List.ofFn (holoIdx k l n j) ++ List.ofFn (antiIdx k l n j) := by
          simp [w, List.map_append, Function.comp_def]
        rw [hmap, List.nodup_append]
        refine ⟨List.nodup_ofFn.2 fun r₁ r₂ h ↦
            Fin.castAdd_injective k l (Prod.ext_iff.1 (finProdFinEquiv.injective h)).2,
          List.nodup_ofFn.2 fun s₁ s₂ h ↦
            Fin.natAdd_injective l k (Prod.ext_iff.1 (finProdFinEquiv.injective h)).2,
          fun a ha b hb hab ↦ ?_⟩
        rw [List.mem_ofFn] at ha hb
        obtain ⟨r, rfl⟩ := ha
        obtain ⟨s, rfl⟩ := hb
        have heq := (Prod.ext_iff.1 (finProdFinEquiv.injective hab)).2
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      rw [evalPair_complexWord_eq_prod w hnd x]
      dsimp only [w]
      rw [List.map_append, List.prod_append, List.map_map, List.map_map, List.map_ofFn,
        List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
      rfl
    · intro b _ hb
      simp only [hb, and_false, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma rot2_measurePreserving {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (fun v : Fin 2 → ℝ ↦ ![c * v 0 - s * v 1, s * v 0 + c * v 1])
      (Core.stdGaussian 2) (Core.stdGaussian 2) := by
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![c * v 0 - s * v 1, s * v 0 + c * v 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  let finv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![c * v 0 + s * v 1, -s * v 0 + c * v 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  have hnorm (v : EuclideanSpace ℝ (Fin 2)) : ‖f v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [f]
    have h1 : (c * v 0 - s * v 1) ^ 2 + (s * v 0 + c * v 1) ^ 2 =
        (c ^ 2 + s ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [h1, hcs, one_mul]
  obtain ⟨U, hU_apply⟩ :
      ∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ v, U v = f v :=
    ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap f finv
         (by
           ext v i; fin_cases i
           · simp [f, finv]; linear_combination v.ofLp 0 * hcs
           · simp [f, finv]; linear_combination v.ofLp 1 * hcs)
         (by
           ext v i; fin_cases i
           · simp [f, finv]; linear_combination v.ofLp 0 * hcs
           · simp [f, finv]; linear_combination v.ofLp 1 * hcs)
       norm_map' := hnorm }, fun _ ↦ rfl⟩
  have hU_mp : MeasurePreserving U (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨U.continuous.measurable, ?_⟩
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hcf : charFun ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map U) t =
        charFun (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) (U.symm t) := by
      rw [charFun_apply, charFun_apply,
        integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hinner : inner ℝ (U x) t = inner ℝ x (U.symm t) := by
        simpa using U.inner_map_map x (U.symm t)
      rw [hinner]
    rw [hcf, charFun_stdGaussian, charFun_stdGaussian, U.symm.norm_map]
  have he_mp : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (Core.stdGaussian 2) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hinv_mp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) (Core.stdGaussian 2) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin 2 → ℝ) → Fin 2 → ℝ) = id := rfl
    rw [hid, Measure.map_id]
    rfl
  have hcomp := hinv_mp.comp (hU_mp.comp he_mp)
  have hfun : (WithLp.ofLp ∘ U ∘ WithLp.toLp 2) =
      fun v : Fin 2 → ℝ ↦ ![c * v 0 - s * v 1, s * v 0 + c * v 1] := by
    funext v
    simp only [Function.comp_apply, hU_apply]
    ext i; fin_cases i <;> rfl
  rwa [hfun] at hcomp

private def complexBlocks (M : ℕ) (x : Fin (M + M) → ℝ) (i : Fin M) : Fin 2 → ℝ :=
  ![x (Fin.castAdd M i), x (Fin.natAdd M i)]

private def fromComplexBlocks (M : ℕ) (y : Fin M → Fin 2 → ℝ) : Fin (M + M) → ℝ :=
  Fin.append (fun i ↦ y i 0) (fun i ↦ y i 1)

private lemma measurePreserving_complexBlocks (M : ℕ) :
    MeasurePreserving (complexBlocks M) (Core.stdGaussian (M + M))
      (Measure.pi fun _ : Fin M ↦ Core.stdGaussian 2) := by
  have hm : Measurable (complexBlocks M) := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro b
    fin_cases b <;> simp [complexBlocks] <;> exact measurable_pi_apply _
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ ↦ Set.pi Set.univ '' Set.pi Set.univ fun _ ↦ {s : Set ℝ | MeasurableSet s})
    (fun _ ↦ generateFrom_pi) (fun _ ↦ isPiSystem_pi)
    (fun _ ↦ Measure.FiniteSpanningSetsIn.pi fun _ ↦ (gaussianReal 0 1).toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hst using hs
  have hmeas : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi fun i ↦ by
    rw [← hst i]; exact MeasurableSet.univ_pi fun b ↦ ht i b (Set.mem_univ b)
  have hpre : complexBlocks M ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (Fin.append (fun i ↦ t i 0) (fun i ↦ t i 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, ← hst, complexBlocks]
    constructor
    · intro h
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [Fin.append_left]; exact h i 0
      · rw [Fin.append_right]; exact h i 1
    · intro h i b
      fin_cases b
      · have hi := h (Fin.castAdd M i)
        rwa [Fin.append_left] at hi
      · have hi := h (Fin.natAdd M i)
        rwa [Fin.append_right] at hi
  rw [Measure.map_apply hm hmeas, hpre, Core.stdGaussian, Measure.pi_pi]
  simp only [← hst, Measure.pi_pi, Fin.prod_univ_two, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private lemma measurePreserving_fromComplexBlocks (M : ℕ) :
    MeasurePreserving (fromComplexBlocks M)
      (Measure.pi fun _ : Fin M ↦ Core.stdGaussian 2) (Core.stdGaussian (M + M)) := by
  have hm : Measurable (fromComplexBlocks M) := by
    rw [measurable_pi_iff]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [fromComplexBlocks, Fin.append_left]
      exact (measurable_pi_apply 0).comp (measurable_pi_apply i)
    · simp only [fromComplexBlocks, Fin.append_right]
      exact (measurable_pi_apply 1).comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  rw [← (measurePreserving_complexBlocks M).map_eq, Measure.map_map hm
    (measurePreserving_complexBlocks M).measurable]
  have hid : fromComplexBlocks M ∘ complexBlocks M = id := by
    funext x
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · dsimp [Function.comp_def, fromComplexBlocks, complexBlocks]
      rw [Fin.append_left]
    · dsimp [Function.comp_def, fromComplexBlocks, complexBlocks]
      rw [Fin.append_right]
  rw [hid, Measure.map_id]

private def rotSlot (k l n : ℕ) (hd : 0 < k + l) (c s : ℝ)
    (x : Fin ((n + 1) * (k + l) + (n + 1) * (k + l)) → ℝ) :
    Fin ((n + 1) * (k + l) + (n + 1) * (k + l)) → ℝ :=
  let M := (n + 1) * (k + l)
  let s' := if 0 < k then s else -s
  fromComplexBlocks M fun i ↦
    if (finProdFinEquiv.symm i).2 = ⟨0, hd⟩ then
      ![c * complexBlocks M x i 0 - s' * complexBlocks M x i 1,
        s' * complexBlocks M x i 0 + c * complexBlocks M x i 1]
    else complexBlocks M x i

private lemma measurePreserving_rotSlot {k l n : ℕ} (hd : 0 < k + l) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (rotSlot k l n hd c s)
      (Core.stdGaussian ((n + 1) * (k + l) + (n + 1) * (k + l)))
      (Core.stdGaussian ((n + 1) * (k + l) + (n + 1) * (k + l))) := by
  let M := (n + 1) * (k + l)
  let s' := if 0 < k then s else -s
  have hcs' : c ^ 2 + s' ^ 2 = 1 := by
    dsimp [s']; split_ifs <;> simp [hcs]
  have hcoord (i : Fin M) :
      MeasurePreserving
        (fun v : Fin 2 → ℝ ↦
          if (finProdFinEquiv.symm i).2 = ⟨0, hd⟩ then
            ![c * v 0 - s' * v 1, s' * v 0 + c * v 1]
          else v)
        (Core.stdGaussian 2) (Core.stdGaussian 2) := by
    by_cases h : (finProdFinEquiv.symm i).2 = ⟨0, hd⟩
    · simp only [h, ↓reduceIte]
      exact rot2_measurePreserving hcs'
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id _
  have hpi := measurePreserving_pi (fun _ : Fin M ↦ Core.stdGaussian 2)
    (fun _ : Fin M ↦ Core.stdGaussian 2) hcoord
  exact (measurePreserving_fromComplexBlocks M).comp
    (hpi.comp (measurePreserving_complexBlocks M))

private lemma complexWick_rotSlot {k l n : ℕ} (hd : 0 < k + l) {c s : ℝ}
    (x : Fin ((n + 1) * (k + l) + (n + 1) * (k + l)) → ℝ) :
    complexWick (sharpComplexCoeff k l n) (rotSlot k l n hd c s x) =
      (⟨c, s⟩ : ℂ) * complexWick (sharpComplexCoeff k l n) x := by
  let M := (n + 1) * (k + l)
  let s' := if 0 < k then s else -s
  have hcoord (i : Fin M) :
      stdComplexCoord M i (rotSlot k l n hd c s x) =
        if (finProdFinEquiv.symm i).2 = ⟨0, hd⟩ then
          (⟨c, s'⟩ : ℂ) * stdComplexCoord M i x
        else stdComplexCoord M i x := by
    have hre : rotSlot k l n hd c s x (Fin.castAdd M i) =
        if (finProdFinEquiv.symm i).2 = ⟨0, hd⟩ then
          c * x (Fin.castAdd M i) - s' * x (Fin.natAdd M i)
        else x (Fin.castAdd M i) := by
      dsimp only [rotSlot, fromComplexBlocks, M, s']
      rw [Fin.append_left]
      by_cases h : (finProdFinEquiv.symm i).2 = ⟨0, hd⟩
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]; rfl
    have him : rotSlot k l n hd c s x (Fin.natAdd M i) =
        if (finProdFinEquiv.symm i).2 = ⟨0, hd⟩ then
          s' * x (Fin.castAdd M i) + c * x (Fin.natAdd M i)
        else x (Fin.natAdd M i) := by
      dsimp only [rotSlot, fromComplexBlocks, M, s']
      rw [Fin.append_right]
      by_cases h : (finProdFinEquiv.symm i).2 = ⟨0, hd⟩
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]; rfl
    by_cases h : (finProdFinEquiv.symm i).2 = ⟨0, hd⟩
    · simp only [h, ↓reduceIte] at hre him ⊢
      apply Complex.ext
      · change rotSlot k l n hd c s x (Fin.castAdd M i) / √2 =
          c * (x (Fin.castAdd M i) / √2) - s' * (x (Fin.natAdd M i) / √2)
        rw [hre]; ring
      · change rotSlot k l n hd c s x (Fin.natAdd M i) / √2 =
          c * (x (Fin.natAdd M i) / √2) + s' * (x (Fin.castAdd M i) / √2)
        rw [him]; ring
    · simp only [h, ↓reduceIte] at hre him ⊢
      apply Complex.ext
      · change rotSlot k l n hd c s x (Fin.castAdd M i) / √2 = x (Fin.castAdd M i) / √2
        rw [hre]
      · change rotSlot k l n hd c s x (Fin.natAdd M i) / √2 = x (Fin.natAdd M i) / √2
        rw [him]
  rw [eval_sharpComplex, eval_sharpComplex, ← mul_assoc, mul_comm (⟨c, s⟩ : ℂ), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hk : 0 < k
  · have hs' : s' = s := by simp [s', hk]
    have hanti : ∀ s_idx : Fin l,
        conj (stdComplexCoord M (antiIdx k l n j s_idx) (rotSlot k l n hd c s x)) =
          conj (stdComplexCoord M (antiIdx k l n j s_idx) x) := fun s_idx ↦ by
      rw [hcoord]
      have hne : (finProdFinEquiv.symm (antiIdx k l n j s_idx)).2 ≠ ⟨0, hd⟩ := by
        simp only [antiIdx, blockIdx, Equiv.symm_apply_apply]
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at this
        omega
      simp only [hne, ↓reduceIte]
    have hprod_anti :
        (∏ s_idx : Fin l,
          conj (stdComplexCoord M (antiIdx k l n j s_idx) (rotSlot k l n hd c s x))) =
        ∏ s_idx : Fin l, conj (stdComplexCoord M (antiIdx k l n j s_idx) x) :=
      Finset.prod_congr rfl fun s_idx _ ↦ hanti s_idx
    let r0 : Fin k := ⟨0, hk⟩
    have hprod_holo :
        (∏ r : Fin k, stdComplexCoord M (holoIdx k l n j r) (rotSlot k l n hd c s x)) =
        (⟨c, s⟩ : ℂ) * ∏ r : Fin k, stdComplexCoord M (holoIdx k l n j r) x := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0), ← mul_assoc]
      congr 1
      · rw [hcoord]
        have heq : (finProdFinEquiv.symm (holoIdx k l n j r0)).2 = ⟨0, hd⟩ := by
          ext; simp [holoIdx, blockIdx, r0]
        simp only [heq, ↓reduceIte, hs']
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [hcoord]
        have hne : (finProdFinEquiv.symm (holoIdx k l n j r)).2 ≠ ⟨0, hd⟩ := by
          simp only [holoIdx, blockIdx, Equiv.symm_apply_apply]
          intro heq
          have hval := congrArg Fin.val heq
          simp only [Fin.val_castAdd] at hval
          exact (Finset.mem_erase.mp hr).1 (Fin.ext hval)
        simp only [hne, ↓reduceIte]
    rw [hprod_holo, hprod_anti, mul_assoc]
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    have hl : 0 < l := by omega
    have hs' : s' = -s := by simp [s', hk]
    have hprod_holo :
        (∏ r : Fin k, stdComplexCoord M (holoIdx k l n j r) (rotSlot k l n hd c s x)) =
        ∏ r : Fin k, stdComplexCoord M (holoIdx k l n j r) x := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      exact False.elim (by have := r.isLt; omega)
    let s0 : Fin l := ⟨0, hl⟩
    have hprod_anti :
        (∏ s_idx : Fin l,
          conj (stdComplexCoord M (antiIdx k l n j s_idx) (rotSlot k l n hd c s x))) =
        (⟨c, s⟩ : ℂ) * ∏ s_idx : Fin l, conj (stdComplexCoord M (antiIdx k l n j s_idx) x) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0), ← mul_assoc]
      congr 1
      · rw [hcoord]
        have heq : (finProdFinEquiv.symm (antiIdx k l n j s0)).2 = ⟨0, hd⟩ := by
          ext; simp [antiIdx, blockIdx, s0, hk0]
        simp only [heq, ↓reduceIte, hs', map_mul]
        congr 1
        apply Complex.ext <;> simp
      · refine Finset.prod_congr rfl fun s_idx hs_idx ↦ ?_
        rw [hcoord]
        have hne : (finProdFinEquiv.symm (antiIdx k l n j s_idx)).2 ≠ ⟨0, hd⟩ := by
          simp only [antiIdx, blockIdx, Equiv.symm_apply_apply]
          intro heq
          have hval := congrArg Fin.val heq
          simp only [Fin.val_natAdd] at hval
          have hs0 : s_idx.val = s0.val := by simpa [s0, hk0] using hval
          exact (Finset.mem_erase.mp hs_idx).1 (Fin.ext hs0)
        simp only [hne, ↓reduceIte]
    rw [hprod_holo, hprod_anti]
    ring

private lemma sharpComplex_norm_moment_eq {k l n : ℕ} (hd : 0 < k + l) {p : ℝ} (hp : 1 ≤ p) :
    let M := (n + 1) * (k + l)
    let Q := complexWick (sharpComplexCoeff k l n)
    (∫ x, ‖Q x‖ ^ p ∂gaussianMeasure (M + M)) * (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1) =
      Real.Gamma (1 + p / 2) * ∫ x, |√2 * (Q x).re| ^ p ∂gaussianMeasure (M + M) := by
  intro M Q
  let P := complexWickPolynomial (sharpComplexCoeff k l n)
  have hQ_re (x : Fin (M + M) → ℝ) : (Q x).re = eval x P.1 := rfl
  have hQ_norm (x : Fin (M + M) → ℝ) : ‖Q x‖ = √(eval x P.1 ^ 2 + eval x P.2 ^ 2) :=
    norm_evalPair P x
  let F : Fin 2 → MvPolynomial (Fin (M + M)) ℝ := ![P.1, P.2]
  have hjoint : Integrable (fun q : (Fin 2 → ℝ) × (Fin (M + M) → ℝ) ↦
      |q.1 0 * eval q.2 P.1 + q.1 1 * eval q.2 P.2| ^ p)
      ((Core.stdGaussian 2).prod (Core.stdGaussian (M + M))) := by
    have ha_int : Integrable (fun a : Fin 2 → ℝ ↦ (√(∑ i, a i ^ 2)) ^ p) (Core.stdGaussian 2) := by
      simpa only [eval_X] using
        Core.Moments.norm_moment_integrable (n := 2) (m := 2) MvPolynomial.X hp
    have hx_int : Integrable (fun x : Fin (M + M) → ℝ ↦ (√(∑ i, eval x (F i) ^ 2)) ^ p)
        (Core.stdGaussian (M + M)) := Core.Moments.norm_moment_integrable F hp
    have hcont : Continuous (fun q : (Fin 2 → ℝ) × (Fin (M + M) → ℝ) ↦
        |q.1 0 * eval q.2 P.1 + q.1 1 * eval q.2 P.2| ^ p) :=
      (((((continuous_apply 0).comp continuous_fst).mul
        ((MvPolynomial.continuous_eval P.1).comp continuous_snd)).add
        (((continuous_apply 1).comp continuous_fst).mul
        ((MvPolynomial.continuous_eval P.2).comp continuous_snd))).abs).rpow_const
        fun _ ↦ Or.inr (zero_le_one.trans hp)
    refine (ha_int.mul_prod hx_int).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨a, x⟩ ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hp)
    have hcs := Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i ↦ eval x (F i)))
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at hcs
    simpa only [Fin.sum_univ_two, F, Matrix.cons_val_zero, Matrix.cons_val_one] using hcs
  have hrot (a : Fin 2 → ℝ) :
      (∫ x, |a 0 * eval x P.1 + a 1 * eval x P.2| ^ p ∂Core.stdGaussian (M + M)) =
        (√(a 0 ^ 2 + a 1 ^ 2)) ^ p * ∫ x, |eval x P.1| ^ p ∂Core.stdGaussian (M + M) := by
    by_cases ha : a 0 ^ 2 + a 1 ^ 2 = 0
    · have ha0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      simp [ha0, ha1, Real.zero_rpow (by linarith : p ≠ 0)]
    · have ha_pos : 0 < a 0 ^ 2 + a 1 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm ha)
      set r := √(a 0 ^ 2 + a 1 ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr ha_pos
      have hcs : (a 0 / r) ^ 2 + (-a 1 / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt ha_pos.le]
        have : a 0 ^ 2 + (-a 1) ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by ring
        rw [this, div_self ha_pos.ne']
      have hmp := measurePreserving_rotSlot (k := k) (l := l) (n := n) hd hcs
      have hre (x : Fin (M + M) → ℝ) :
          r * (Q (rotSlot k l n hd (a 0 / r) (-a 1 / r) x)).re =
            a 0 * eval x P.1 + a 1 * eval x P.2 := by
        dsimp [Q]
        rw [complexWick_rotSlot]
        change r * ((a 0 / r) * eval x P.1 - (-a 1 / r) * eval x P.2) = _
        have hr0 : r ≠ 0 := hr.ne'
        field_simp
        ring
      have hpt (x : Fin (M + M) → ℝ) :
          |a 0 * eval x P.1 + a 1 * eval x P.2| ^ p =
            r ^ p * |eval (rotSlot k l n hd (a 0 / r) (-a 1 / r) x) P.1| ^ p := by
        rw [← hre x, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _), ← hQ_re]
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      have hcont_re : Continuous (fun x : Fin (M + M) → ℝ ↦ |eval x P.1| ^ p) :=
        ((MvPolynomial.continuous_eval P.1).abs).rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)
      exact hmp.hasLaw.integral_comp (f := fun x ↦ |eval x P.1| ^ p) hcont_re.aestronglyMeasurable
  have hLHS :
      (∫ a, ∫ x, |a 0 * eval x P.1 + a 1 * eval x P.2| ^ p ∂Core.stdGaussian (M + M)
        ∂Core.stdGaussian 2) =
      (∫ x, ‖Q x‖ ^ p ∂gaussianMeasure (M + M)) * (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1) := by
    rw [integral_integral_swap hjoint]
    have hx (x : Fin (M + M) → ℝ) :
        (∫ a, |a 0 * eval x P.1 + a 1 * eval x P.2| ^ p ∂Core.stdGaussian 2) =
          ‖Q x‖ ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1 := by
      have hm := Core.Moments.projection_moment ![eval x P.1, eval x P.2] hp
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hQ_norm] using hm
    simp_rw [hx, integral_mul_const]
    rfl
  have hRHS :
      (∫ a, ∫ x, |a 0 * eval x P.1 + a 1 * eval x P.2| ^ p ∂Core.stdGaussian (M + M)
        ∂Core.stdGaussian 2) =
      Real.Gamma (1 + p / 2) * ∫ x, |√2 * (Q x).re| ^ p ∂gaussianMeasure (M + M) := by
    simp_rw [hrot, integral_mul_const]
    have hgamma : (∫ a, (√(a 0 ^ 2 + a 1 ^ 2)) ^ p ∂Core.stdGaussian 2) =
        (√2) ^ p * Real.Gamma (1 + p / 2) := by
      rw [← integral_norm_stdComplexCoord_rpow (zero_le_one.trans hp), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      dsimp only
      have hnorm : ‖stdComplexCoord 1 0 a‖ = √(a 0 ^ 2 + a 1 ^ 2) / √2 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        change √((a 0 / √2) ^ 2 + (a 1 / √2) ^ 2) = _
        rw [div_pow, div_pow, Real.sq_sqrt zero_le_two, ← add_div, Real.sqrt_div' _ zero_le_two]
      rw [hnorm, ← Real.mul_rpow (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)), mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
    rw [hgamma]
    have hscale : (∫ x, |√2 * (Q x).re| ^ p ∂gaussianMeasure (M + M)) =
        (√2) ^ p * ∫ x, |eval x P.1| ^ p ∂Core.stdGaussian (M + M) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg _), hQ_re]
    rw [hscale]
    ring
  rw [← hLHS, hRHS]

private def complexBlockProd (k l : ℕ) (y : Fin (k + l) → Fin 2 → ℝ) : ℂ :=
  (∏ r : Fin k, (((y (Fin.castAdd l r) 0 / √2 : ℝ) : ℂ) +
      ((y (Fin.castAdd l r) 1 / √2 : ℝ) : ℂ) * Complex.I)) *
  (∏ s : Fin l, conj (((y (Fin.natAdd k s) 0 / √2 : ℝ) : ℂ) +
      ((y (Fin.natAdd k s) 1 / √2 : ℝ) : ℂ) * Complex.I))

private def complexBlockRe (k l : ℕ) (y : Fin (k + l) → Fin 2 → ℝ) : ℝ :=
  √2 * (complexBlockProd k l y).re

private lemma continuous_complexBlockProd (k l : ℕ) : Continuous (complexBlockProd k l) := by
  unfold complexBlockProd
  fun_prop

private lemma continuous_complexBlockRe (k l : ℕ) : Continuous (complexBlockRe k l) :=
  continuous_const.mul (Complex.continuous_re.comp (continuous_complexBlockProd k l))

private abbrev complexBlockMeasure (k l n : ℕ) :
    Measure (Fin (n + 1) → Fin (k + l) → Fin 2 → ℝ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ Core.stdGaussian 2

private def toComplexBlockGrid (k l n : ℕ)
    (x : Fin ((n + 1) * (k + l) + (n + 1) * (k + l)) → ℝ) :
    Fin (n + 1) → Fin (k + l) → Fin 2 → ℝ :=
  fun j m ↦ complexBlocks ((n + 1) * (k + l)) x (blockIdx (k + l) n j m)

private lemma measurePreserving_toComplexBlockGrid (k l n : ℕ) :
    MeasurePreserving (toComplexBlockGrid k l n)
      (Core.stdGaussian ((n + 1) * (k + l) + (n + 1) * (k + l)))
      (complexBlockMeasure k l n) := by
  let M := (n + 1) * (k + l)
  let regroup : (Fin M → Fin 2 → ℝ) → (Fin (n + 1) → Fin (k + l) → Fin 2 → ℝ) :=
    fun y j m ↦ y (blockIdx (k + l) n j m)
  have hm_reg : Measurable regroup := by
    rw [measurable_pi_iff]; intro j
    rw [measurable_pi_iff]; intro m
    exact measurable_pi_apply _
  have hmp_reg : MeasurePreserving regroup
      (Measure.pi fun _ : Fin M ↦ Core.stdGaussian 2) (complexBlockMeasure k l n) := by
    refine ⟨hm_reg, ?_⟩
    symm
    refine Measure.pi_eq_generateFrom
      (C := fun _ ↦ Set.pi Set.univ '' Set.pi Set.univ fun _ ↦
        {s : Set (Fin 2 → ℝ) | MeasurableSet s})
      (fun _ ↦ generateFrom_pi) (fun _ ↦ isPiSystem_pi)
      (fun _ ↦ Measure.FiniteSpanningSetsIn.pi fun _ ↦
        (Core.stdGaussian 2).toFiniteSpanningSetsIn) ?_
    intro s hs
    choose t ht hst using hs
    have hmeas : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi fun j ↦ by
      rw [← hst j]; exact MeasurableSet.univ_pi fun m ↦ ht j m (Set.mem_univ m)
    have hpre : regroup ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ fun i : Fin M ↦
          t (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, ← hst, regroup, blockIdx]
      constructor
      · intro h i
        have := h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
      · intro h j m
        have := h (finProdFinEquiv (j, m))
        rwa [Equiv.symm_apply_apply] at this
    rw [Measure.map_apply hm_reg hmeas, hpre, Measure.pi_pi]
    simp only [← hst, Measure.pi_pi]
    rw [← Fintype.prod_prod_type']
    exact Equiv.prod_comp finProdFinEquiv.symm (fun p ↦ Core.stdGaussian 2 (t p.1 p.2))
  exact hmp_reg.comp (measurePreserving_complexBlocks M)

private lemma stdComplexCoord_eq_add_I {M : ℕ} (x : Fin (M + M) → ℝ) (i : Fin M) :
    stdComplexCoord M i x = ((x (Fin.castAdd M i) / √2 : ℝ) : ℂ) +
      ((x (Fin.natAdd M i) / √2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [stdComplexCoord]

private lemma complexBlockProd_eq {k l n : ℕ}
    (x : Fin ((n + 1) * (k + l) + (n + 1) * (k + l)) → ℝ) (j : Fin (n + 1)) :
    complexBlockProd k l (toComplexBlockGrid k l n x j) =
      (∏ r : Fin k, stdComplexCoord ((n + 1) * (k + l)) (holoIdx k l n j r) x) *
      (∏ s : Fin l, conj (stdComplexCoord ((n + 1) * (k + l)) (antiIdx k l n j s) x)) := by
  simp only [complexBlockProd, toComplexBlockGrid, complexBlocks, holoIdx, antiIdx,
    stdComplexCoord_eq_add_I, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma complexBlockRe_integral_zero {k l : ℕ} (hd : 0 < k + l) :
    ∫ y, complexBlockRe k l y ∂(Measure.pi fun _ : Fin (k + l) ↦ Core.stdGaussian 2) = 0 := by
  let M := (0 + 1) * (k + l)
  have heq (x : Fin (M + M) → ℝ) :
      √2 * (complexWick (sharpComplexCoeff k l 0) x).re =
        complexBlockRe k l (toComplexBlockGrid k l 0 x 0) := by
    rw [eval_sharpComplex, Fin.sum_univ_one, ← complexBlockProd_eq]
    simp [complexBlockRe]
  have hmp1 := (measurePreserving_eval
    (fun _ : Fin 1 ↦ Measure.pi fun _ : Fin (k + l) ↦ Core.stdGaussian 2) 0).comp
    (measurePreserving_toComplexBlockGrid k l 0)
  have hint_eq :
      (∫ y, complexBlockRe k l y ∂(Measure.pi fun _ : Fin (k + l) ↦ Core.stdGaussian 2)) =
      ∫ x, √2 * (complexWick (sharpComplexCoeff k l 0) x).re ∂Core.stdGaussian (M + M) := by
    rw [← hmp1.hasLaw.integral_comp (f := complexBlockRe k l)
      (continuous_complexBlockRe k l).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (heq x).symm)
  rw [hint_eq]
  have hrot := measurePreserving_rotSlot (k := k) (l := l) (n := 0) hd
    (c := -1) (s := 0) (by norm_num)
  have hcont_re : Continuous (fun x : Fin (M + M) → ℝ ↦
      √2 * (complexWick (sharpComplexCoeff k l 0) x).re) :=
    continuous_const.mul (MvPolynomial.continuous_eval _)
  have hneg :
      (∫ x, √2 * (complexWick (sharpComplexCoeff k l 0) x).re ∂Core.stdGaussian (M + M)) =
      -(∫ x, √2 * (complexWick (sharpComplexCoeff k l 0) x).re ∂Core.stdGaussian (M + M)) := by
    conv_lhs =>
      rw [← hrot.hasLaw.integral_comp
        (f := fun x ↦ √2 * (complexWick (sharpComplexCoeff k l 0) x).re)
        hcont_re.aestronglyMeasurable]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [complexWick_rotSlot]
    simp
  linarith

private lemma complexBlockRe_integral_sq {k l : ℕ} (hd : 0 < k + l) :
    ∫ y, complexBlockRe k l y ^ 2 ∂(Measure.pi fun _ : Fin (k + l) ↦ Core.stdGaussian 2) = 1 := by
  let M := (0 + 1) * (k + l)
  let Q0 := complexWick (sharpComplexCoeff k l 0)
  have hnorm_sq : (∫ x, ‖Q0 x‖ ^ 2 ∂Core.stdGaussian (M + M)) = 1 := by
    have hprod_norm (y : Fin (k + l) → Fin 2 → ℝ) :
        ‖complexBlockProd k l y‖ ^ 2 =
          ∏ m : Fin (k + l), ((y m 0) ^ 2 + (y m 1) ^ 2) / 2 := by
      unfold complexBlockProd
      rw [norm_mul, mul_pow, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
      have h1 : (∏ r : Fin k, ‖((y (Fin.castAdd l r) 0 / √2 : ℝ) : ℂ) +
            ((y (Fin.castAdd l r) 1 / √2 : ℝ) : ℂ) * Complex.I‖ ^ 2) =
          ∏ r : Fin k, ((y (Fin.castAdd l r) 0) ^ 2 + (y (Fin.castAdd l r) 1) ^ 2) / 2 := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        rw [← sq, ← sq, div_pow, div_pow, Real.sq_sqrt zero_le_two, add_div]
      have h2 : (∏ s : Fin l, ‖conj (((y (Fin.natAdd k s) 0 / √2 : ℝ) : ℂ) +
            ((y (Fin.natAdd k s) 1 / √2 : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
          ∏ s : Fin l, ((y (Fin.natAdd k s) 0) ^ 2 + (y (Fin.natAdd k s) 1) ^ 2) / 2 := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [Complex.norm_conj, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        rw [← sq, ← sq, div_pow, div_pow, Real.sq_sqrt zero_le_two, add_div]
      rw [h1, h2]
      exact (Fin.prod_univ_add (fun m : Fin (k + l) ↦ ((y m 0) ^ 2 + (y m 1) ^ 2) / 2)).symm
    have hmp1 := (measurePreserving_eval
      (fun _ : Fin 1 ↦ Measure.pi fun _ : Fin (k + l) ↦ Core.stdGaussian 2) 0).comp
      (measurePreserving_toComplexBlockGrid k l 0)
    have heq (x : Fin (M + M) → ℝ) :
        ‖Q0 x‖ ^ 2 = ‖complexBlockProd k l (toComplexBlockGrid k l 0 x 0)‖ ^ 2 := by
      dsimp [Q0]
      rw [eval_sharpComplex, Fin.sum_univ_one, ← complexBlockProd_eq]
      simp
    simp_rw [heq]
    have hcont_n : Continuous (fun y : Fin (k + l) → Fin 2 → ℝ ↦ ‖complexBlockProd k l y‖ ^ 2) :=
      (continuous_complexBlockProd k l).norm.pow 2
    have hpush := hmp1.hasLaw.integral_comp (f := fun y ↦ ‖complexBlockProd k l y‖ ^ 2)
      hcont_n.aestronglyMeasurable
    refine hpush.trans ?_
    simp_rw [hprod_norm]
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin (k + l) ↦ Core.stdGaussian 2)
      (fun _ v ↦ ((v 0) ^ 2 + (v 1) ^ 2) / 2)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    have hg := integral_norm_stdComplexCoord_rpow (p := 2) zero_le_two
    have hg2 : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
      rw [show (1 : ℝ) + 2 / 2 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, mul_one]
    rw [hg2] at hg
    rw [← hg]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [Real.rpow_two, Complex.sq_norm, Complex.normSq_apply]
    change (v 0 ^ 2 + v 1 ^ 2) / 2 =
      (v 0 / √2) * (v 0 / √2) + (v 1 / √2) * (v 1 / √2)
    rw [← sq, ← sq, div_pow, div_pow, Real.sq_sqrt zero_le_two, add_div]
  have h2 := sharpComplex_norm_moment_eq (k := k) (l := l) (n := 0) hd (p := 2) (by norm_num)
  have hnorm2 : (∫ z : ℝ, |z| ^ (2 : ℝ) ∂gaussianReal 0 1) = 1 := by
    simp only [Real.rpow_two, sq_abs, normal_sq]
  have hg2 : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
    rw [show (1 : ℝ) + 2 / 2 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  dsimp only at h2
  rw [hnorm2, hg2, mul_one, one_mul] at h2
  have hmp1 := (measurePreserving_eval
    (fun _ : Fin 1 ↦ Measure.pi fun _ : Fin (k + l) ↦ Core.stdGaussian 2) 0).comp
    (measurePreserving_toComplexBlockGrid k l 0)
  have heq (x : Fin (M + M) → ℝ) :
      complexBlockRe k l (toComplexBlockGrid k l 0 x 0) ^ 2 =
        |√2 * (Q0 x).re| ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq_abs]
    dsimp [Q0]
    rw [eval_sharpComplex, Fin.sum_univ_one, ← complexBlockProd_eq]
    simp [complexBlockRe]
  have hcont_sq : Continuous (fun y : Fin (k + l) → Fin 2 → ℝ ↦ complexBlockRe k l y ^ 2) :=
    (continuous_complexBlockRe k l).pow 2
  rw [← hmp1.hasLaw.integral_comp (f := fun y ↦ complexBlockRe k l y ^ 2)
    hcont_sq.aestronglyMeasurable]
  change (∫ x, complexBlockRe k l (toComplexBlockGrid k l 0 x 0) ^ 2 ∂Core.stdGaussian (M + M)) = 1
  simp_rw [heq]
  rw [show Core.stdGaussian (M + M) = gaussianMeasure (M + M) from rfl, ← h2]
  simpa only [Real.rpow_two, Q0, M, gaussianMeasure, Core.stdGaussian] using hnorm_sq

private lemma sharpComplex_second {k l : ℕ} (hd : 0 < k + l) (n : ℕ) :
    ∫ x, ‖complexWick (sharpComplexCoeff k l n) x‖ ^ 2
      ∂gaussianMeasure ((n + 1) * (k + l) + (n + 1) * (k + l)) = 1 := by
  let M := (n + 1) * (k + l)
  let Q := complexWick (sharpComplexCoeff k l n)
  have h2 := sharpComplex_norm_moment_eq (k := k) (l := l) (n := n) hd (p := 2) (by norm_num)
  have hnorm2 : (∫ z : ℝ, |z| ^ (2 : ℝ) ∂gaussianReal 0 1) = 1 := by
    simp only [Real.rpow_two, sq_abs, normal_sq]
  have hg2 : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
    rw [show (1 : ℝ) + 2 / 2 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  dsimp only at h2
  rw [hnorm2, hg2, mul_one, one_mul] at h2
  have hsum_eq (x : Fin (M + M) → ℝ) :
      √2 * (Q x).re = (√((n : ℝ) + 1))⁻¹ *
        ∑ j : Fin (n + 1), complexBlockRe k l (toComplexBlockGrid k l n x j) := by
    dsimp [Q]
    rw [eval_sharpComplex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← complexBlockProd_eq]
    dsimp only [complexBlockRe]
    ring
  have hsq_eq : (∫ x, |√2 * (Q x).re| ^ (2 : ℝ) ∂gaussianMeasure (M + M)) = 1 := by
    simp_rw [Real.rpow_two, sq_abs, hsum_eq]
    have hcont_sum : Continuous (fun ψ : Fin (n + 1) → Fin (k + l) → Fin 2 → ℝ ↦
        ((√((n : ℝ) + 1))⁻¹ * ∑ j : Fin (n + 1), complexBlockRe k l (ψ j)) ^ 2) :=
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        (continuous_complexBlockRe k l).comp (continuous_apply j))).pow 2
    have hpush := (measurePreserving_toComplexBlockGrid k l n).hasLaw.integral_comp
      (f := fun ψ ↦ ((√((n : ℝ) + 1))⁻¹ * ∑ j : Fin (n + 1), complexBlockRe k l (ψ j)) ^ 2)
      hcont_sum.aestronglyMeasurable
    refine hpush.trans ?_
    let ν := Measure.pi fun _ : Fin (k + l) ↦ Core.stdGaussian 2
    let Y : Fin (n + 1) → (Fin (n + 1) → Fin (k + l) → Fin 2 → ℝ) → ℝ :=
      fun j ψ ↦ complexBlockRe k l (ψ j)
    have hY_cont : Continuous (complexBlockRe k l) := continuous_complexBlockRe k l
    have hind : iIndepFun Y (complexBlockMeasure k l n) :=
      iIndepFun_pi (X := fun _ ↦ complexBlockRe k l) fun _ ↦ hY_cont.aemeasurable
    have hev (j : Fin (n + 1)) := measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) j
    have hmem0 : MemLp (complexBlockRe k l) 2 ν := by
      rw [memLp_two_iff_integrable_sq hY_cont.aestronglyMeasurable]
      have hmp1 := (measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0).comp
        (measurePreserving_toComplexBlockGrid k l 0)
      have hY2_cont : Continuous (fun y : Fin (k + l) → Fin 2 → ℝ ↦ complexBlockRe k l y ^ 2) :=
        hY_cont.pow 2
      rw [← hmp1.map_eq, integrable_map_measure hY2_cont.aestronglyMeasurable
        hmp1.measurable.aemeasurable]
      have he0 : (fun x ↦ complexBlockRe k l (toComplexBlockGrid k l 0 x 0) ^ 2) =
          fun x ↦ 2 * eval x (complexWickPolynomial (sharpComplexCoeff k l 0)).1 ^ 2 := by
        funext x
        have hre0 : complexBlockRe k l (toComplexBlockGrid k l 0 x 0) =
            √2 * eval x (complexWickPolynomial (sharpComplexCoeff k l 0)).1 := by
          have hre := congrArg Complex.re (eval_sharpComplex k l 0 x)
          change eval x (complexWickPolynomial (sharpComplexCoeff k l 0)).1 = _ at hre
          rw [hre, Fin.sum_univ_one, ← complexBlockProd_eq]
          simp [complexBlockRe]
        rw [hre0, mul_pow, Real.sq_sqrt zero_le_two]
      refine ((Core.integrable_eval
        ((complexWickPolynomial (sharpComplexCoeff k l 0)).1 ^ 2)).const_mul 2).congr
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Function.comp_apply, map_pow]
      exact (congrFun he0 x).symm
    have hmem (j : Fin (n + 1)) : MemLp (Y j) 2 (complexBlockMeasure k l n) :=
      hmem0.comp_measurePreserving (hev j)
    have hmean (j : Fin (n + 1)) : ∫ ψ, Y j ψ ∂complexBlockMeasure k l n = 0 :=
      ((hev j).hasLaw.integral_comp (f := complexBlockRe k l)
        hY_cont.aestronglyMeasurable).trans (complexBlockRe_integral_zero hd)
    have hsq (j : Fin (n + 1)) : ∫ ψ, Y j ψ ^ 2 ∂complexBlockMeasure k l n = 1 :=
      ((hev j).hasLaw.integral_comp (f := fun y ↦ complexBlockRe k l y ^ 2)
        (hY_cont.pow 2).aestronglyMeasurable).trans (complexBlockRe_integral_sq hd)
    have hcov (j r : Fin (n + 1)) :
        cov[Y j, Y r; complexBlockMeasure k l n] = if j = r then 1 else 0 := by
      split_ifs with hjr
      · subst hjr
        rw [covariance_self (hmem j).aestronglyMeasurable.aemeasurable, variance_eq_sub (hmem j)]
        simp only [Pi.pow_apply, hsq, hmean]; norm_num
      · exact (hind.indepFun hjr).covariance_eq_zero (hmem j) (hmem r)
    have hvar : Var[fun ψ ↦ ∑ j, Y j ψ; complexBlockMeasure k l n] = (n : ℝ) + 1 := by
      rw [variance_fun_sum hmem]
      simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hsum0 : ∫ ψ, ∑ j, Y j ψ ∂complexBlockMeasure k l n = 0 := by
      rw [integral_finsetSum _ fun j _ ↦ (hmem j).integrable one_le_two]
      simp [hmean]
    have hsum2 : ∫ ψ, (∑ j, Y j ψ) ^ 2 ∂complexBlockMeasure k l n = (n : ℝ) + 1 := by
      rw [← hvar, variance_of_integral_eq_zero
        (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hmem j).aestronglyMeasurable.aemeasurable) hsum0]
    have hc : (√((n : ℝ) + 1))⁻¹ ^ 2 * ((n : ℝ) + 1) = 1 := by
      rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact (congrArg _ hsum2).trans hc
  have h2' : (∫ x, ‖Q x‖ ^ 2 ∂gaussianMeasure (M + M)) = 1 := by
    rw [show (∫ x, ‖Q x‖ ^ 2 ∂gaussianMeasure (M + M)) =
        ∫ x, ‖Q x‖ ^ (2 : ℝ) ∂gaussianMeasure (M + M) by simp only [Real.rpow_two]]
    exact h2.trans hsq_eq
  exact h2'

/-- **Complex sharpness at every bidegree.** For every bidegree `(k, l)` with `k + l ≥ 1`,
normalized sums of independent copies of `Z₁ ⋯ Z_k · conj(Z_{k+1}) ⋯ conj(Z_{k+l})` are
unit-energy complex Wick polynomials of bidegree `(k, l)` whose `Lᵖ` modulus moments converge
to `Γ(1 + p / 2)` for every `p ≥ 1`. -/
theorem complexWick_sharp {k l : ℕ} (hd : 0 < k + l) :
    ∃ (N : ℕ → ℕ) (c : (n : ℕ) → (Fin k → Fin (N n)) → (Fin l → Fin (N n)) → ℂ),
      (∀ n, ∫ x, ‖complexWick (c n) x‖ ^ 2 ∂gaussianMeasure (N n + N n) = 1) ∧
      (∀ p : ℝ, 1 ≤ p →
        Tendsto (fun n ↦ ∫ x, ‖complexWick (c n) x‖ ^ p ∂gaussianMeasure (N n + N n))
          atTop (𝓝 (Real.Gamma (1 + p / 2)))) := by
  refine ⟨fun n ↦ (n + 1) * (k + l), sharpComplexCoeff k l, sharpComplex_second hd, ?_⟩
  intro p hp
  have hK_pos : 0 < ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1 := by
    let _ : (gaussianReal 0 1).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
    have hi : Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal 0 1) :=
      Core.Moments.integrable_abs_rpow_of_nat (zero_le_one.trans hp) measurable_id
        (fun m ↦ Core.integrable_pow_gaussian m)
    exact integral_pos_of_integrable_nonneg_ne_zero (x := 1)
      (continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)) hi
      (fun _ ↦ by positivity) (by simp)
  let ν := Measure.pi fun _ : Fin (k + l) ↦ Core.stdGaussian 2
  let cSum (n : ℕ) (ψ : Fin (n + 1) → Fin (k + l) → Fin 2 → ℝ) : ℝ :=
    (√((n : ℝ) + 1))⁻¹ * ∑ j : Fin (n + 1), complexBlockRe k l (ψ j)
  have hcSum_cont (n : ℕ) : Continuous (cSum n) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_complexBlockRe k l).comp (continuous_apply j))
  let cLaw (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(complexBlockMeasure k l n).map (cSum n),
      ⟨by rw [Measure.map_apply (hcSum_cont n).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  have hY_cont : Continuous (complexBlockRe k l) := continuous_complexBlockRe k l
  have hlaw_tend : Tendsto cLaw atTop (𝓝 stdLaw) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    have hlim := (tendsto_charFun_inv_sqrt_mul_pow hY_cont.aemeasurable
      (complexBlockRe_integral_zero hd)
      (by simpa only [Pi.pow_apply] using complexBlockRe_integral_sq hd)
      t).comp (tendsto_add_atTop_nat 1)
    have hg : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
      rw [charFun_gaussianReal]; congr 1; push_cast; ring
    simp only [cLaw, stdLaw, ProbabilityMeasure.coe_mk, hg]
    refine hlim.congr fun n ↦ ?_
    have hind : iIndepFun (fun (j : Fin (n + 1)) (ψ : Fin (n + 1) → Fin (k + l) → Fin 2 → ℝ) ↦
        complexBlockRe k l (ψ j)) (complexBlockMeasure k l n) :=
      iIndepFun_pi (X := fun _ ↦ complexBlockRe k l) fun _ ↦ hY_cont.aemeasurable
    have hmeas (j : Fin (n + 1)) :
        AEMeasurable (fun ψ : Fin (n + 1) → Fin (k + l) → Fin 2 → ℝ ↦
          complexBlockRe k l (ψ j)) (complexBlockMeasure k l n) :=
      (hY_cont.measurable.comp (measurable_pi_apply j)).aemeasurable
    have hlaw (j : Fin (n + 1)) :
        (complexBlockMeasure k l n).map (fun ψ ↦ complexBlockRe k l (ψ j)) =
          ν.map (complexBlockRe k l) := by
      rw [← (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) j).map_eq,
        Measure.map_map hY_cont.measurable (measurable_pi_apply j)]
      rfl
    simp only [Function.comp_apply, cSum]
    rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun j _ ↦ hmeas j),
      hind.charFun_map_fun_sum_eq_prod hmeas]
    simp only [hlaw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply]
    push_cast; rfl
  have hlaw_eq (n : ℕ) :
      (Core.stdGaussian ((n + 1) * (k + l) + (n + 1) * (k + l))).map
        (fun x ↦ √2 * (complexWick (sharpComplexCoeff k l n) x).re) =
      (complexBlockMeasure k l n).map (cSum n) := by
    rw [← (measurePreserving_toComplexBlockGrid k l n).map_eq,
      Measure.map_map (hcSum_cont n).measurable
        (measurePreserving_toComplexBlockGrid k l n).measurable]
    congr 1
    funext x
    have hstd (i : Fin ((n + 1) * (k + l))) :
        stdComplexCoord ((n + 1) * (k + l)) i x =
          ((x (Fin.castAdd ((n + 1) * (k + l)) i) / √2 : ℝ) : ℂ) +
          ((x (Fin.natAdd ((n + 1) * (k + l)) i) / √2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [stdComplexCoord]
    rw [Function.comp_apply, eval_sharpComplex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [cSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [complexBlockRe, complexBlockProd, toComplexBlockGrid, complexBlocks,
      hstd, holoIdx, antiIdx, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  set m := ⌈p⌉₊
  have hpm : p < ((2 * (m + 1) : ℕ) : ℝ) := by
    have := Nat.le_ceil p; push_cast; linarith
  have hev : Even (2 * (m + 1)) := even_two_mul (m + 1)
  have hcont : Continuous fun x : ℝ ↦ |x| ^ (2 * (m + 1)) := by fun_prop
  have hre_chaos (n : ℕ) : Core.WienerChaos (k + l)
      (MvPolynomial.C (√2) * (complexWickPolynomial (sharpComplexCoeff k l n)).1) := by
    have h1 := (complexWickPolynomial_mem (sharpComplexCoeff k l n)).1
    exact (Core.WienerChaos.mk h1.1 h1.2).const_mul (√2)
  have hre_second (n : ℕ) :
      Core.gaussE ((n + 1) * (k + l) + (n + 1) * (k + l))
        ((MvPolynomial.C (√2) * (complexWickPolynomial (sharpComplexCoeff k l n)).1) ^ 2) = 1 := by
    have h2 := sharpComplex_norm_moment_eq (k := k) (l := l) (n := n) hd (p := 2) (by norm_num)
    have hnorm2 : (∫ z : ℝ, |z| ^ (2 : ℝ) ∂gaussianReal 0 1) = 1 := by
      simp only [Real.rpow_two, sq_abs, normal_sq]
    have hg2 : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
      rw [show (1 : ℝ) + 2 / 2 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, mul_one]
    have hsec : (∫ x, ‖complexWick (sharpComplexCoeff k l n) x‖ ^ (2 : ℝ)
        ∂gaussianMeasure ((n + 1) * (k + l) + (n + 1) * (k + l))) = 1 := by
      simpa only [Real.rpow_two] using sharpComplex_second hd n
    dsimp only at h2
    rw [hnorm2, hg2, mul_one, one_mul, hsec] at h2
    rw [Core.gaussE_apply, show Core.stdGaussian ((n + 1) * (k + l) + (n + 1) * (k + l)) =
        gaussianMeasure ((n + 1) * (k + l) + (n + 1) * (k + l)) from rfl]
    simp only [map_pow, map_mul, eval_C]
    change (∫ x, (√2 * (complexWick (sharpComplexCoeff k l n) x).re) ^ 2
        ∂gaussianMeasure ((n + 1) * (k + l) + (n + 1) * (k + l))) = 1
    simpa only [Real.rpow_two, sq_abs] using h2.symm
  have hre_aem (n : ℕ) :
      AEMeasurable (fun x : Fin ((n + 1) * (k + l) + (n + 1) * (k + l)) → ℝ ↦
        √2 * (complexWick (sharpComplexCoeff k l n) x).re)
        (Core.stdGaussian ((n + 1) * (k + l) + (n + 1) * (k + l))) :=
    (continuous_const.mul (MvPolynomial.continuous_eval
      (complexWickPolynomial (sharpComplexCoeff k l n)).1)).aemeasurable
  have hint : ∀ n, Integrable (fun x ↦ |x| ^ (2 * (m + 1))) (cLaw n : Measure ℝ) := by
    intro n
    simp only [cLaw, ProbabilityMeasure.coe_mk]
    rw [← hlaw_eq n, integrable_map_measure hcont.aestronglyMeasurable (hre_aem n)]
    refine (Core.integrable_eval
      ((MvPolynomial.C (√2) *
        (complexWickPolynomial (sharpComplexCoeff k l n)).1) ^ (2 * (m + 1)))).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, map_pow, map_mul, eval_C, hev.pow_abs]
    rfl
  have hK : ∀ n, ∫ x, |x| ^ (2 * (m + 1)) ∂(cLaw n : Measure ℝ) ≤
      ((2 * m + 1 : ℝ) ^ (k + l)) ^ (m + 1) := by
    intro n
    simp only [cLaw, ProbabilityMeasure.coe_mk]
    rw [← hlaw_eq n, integral_map (hre_aem n) hcont.aestronglyMeasurable]
    have h := (hre_chaos n).even_moment_le m
    rw [hre_second n, mul_one] at h
    refine le_of_eq_of_le ?_ h
    simp only [Core.gaussE_apply, map_pow, map_mul, eval_C]
    congr 1
    funext x
    rw [← pow_mul, hev.pow_abs]
    rfl
  have hν : Integrable (fun x ↦ |x| ^ (2 * (m + 1))) (stdLaw : Measure ℝ) :=
    (Core.integrable_pow_gaussian (2 * (m + 1))).congr
      (ae_of_all _ fun x ↦ (hev.pow_abs x).symm)
  have hre_tend : Tendsto
      (fun n ↦ ∫ x, |√2 * (complexWick (sharpComplexCoeff k l n) x).re| ^ p
        ∂gaussianMeasure ((n + 1) * (k + l) + (n + 1) * (k + l)))
      atTop (𝓝 (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1)) := by
    have ht := tendsto_integral_of_moment_bound hlaw_tend (g := fun z ↦ |z| ^ p)
      (continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp))
      (C := 1) (p := p)
      (fun x ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]; linarith)
      (zero_le_one.trans hp) hpm hint hK hν
    refine ht.congr fun n ↦ ?_
    simp only [cLaw, ProbabilityMeasure.coe_mk]
    rw [← hlaw_eq n, integral_map (hre_aem n)
      (continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)).aestronglyMeasurable]
    rfl
  have hfinal := (tendsto_const_nhds (x := Real.Gamma (1 + p / 2)).mul hre_tend).div_const
    (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1)
  rw [mul_div_cancel_right₀ _ hK_pos.ne'] at hfinal
  refine hfinal.congr fun n ↦ ?_
  have hrel := sharpComplex_norm_moment_eq (k := k) (l := l) (n := n) hd hp
  dsimp only at hrel
  rw [← hrel, mul_div_cancel_right₀ _ hK_pos.ne']

end complex_sharpness

end Chaos
