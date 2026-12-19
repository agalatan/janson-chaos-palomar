module

public import Chaos.Core.MomentPhase
public import Chaos.Core.MomentBoundary
public import Chaos.Core.MomentDensity
public import Chaos.Core.MomentRadial

@[expose] public section

/-!
# Approximating radial tests while preserving the sign of the interior derivative

A Gaussian average of the cutoff derivative is approximated from above by a finite
sum of bumps. The error stays integrable on the half-line, so we can control the
primitives uniformly as well.

Agent-ID: codex-4db8 · #1216
-/

noncomputable section
namespace Chaos.Core.Moments

open ProbabilityTheory MeasureTheory Filter
open scoped Topology

/-- Average after adding an independent squared standard normal. -/
def smooth (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ z, f (s + z ^ 2) ∂gaussianReal 0 1

variable {J f : ℝ → ℝ} {M : ℝ}

lemma int_shift (hf : Continuous f) (hb : ∀ x, |f x| ≤ M) (s : ℝ) :
    Integrable (fun z ↦ f (s + z ^ 2)) (gaussianReal 0 1) :=
  (integrable_const M).mono' (by fun_prop)
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hb _)

lemma smooth_cont (hf : Continuous f) (hb : ∀ x, |f x| ≤ M) : Continuous (smooth f) :=
  continuous_of_dominated (F := fun s z : ℝ ↦ f (s + z ^ 2)) (bound := fun _ ↦ M)
    (fun s ↦ (int_shift hf hb s).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hb _)
    (integrable_const _) (Eventually.of_forall fun z ↦ by fun_prop)

lemma smooth_bound (hb : ∀ x, |f x| ≤ M) (s : ℝ) : |smooth f s| ≤ M := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one, smooth] using
    (norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := fun z ↦ f (s + z ^ 2))
      (C := M) (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hb _))

lemma smooth_deriv (hJ : ∀ x, HasDerivAt J (f x) x) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ M) (hbJ : ∀ x, |J x| ≤ 1) (s : ℝ) :
    HasDerivAt (smooth J) (smooth f s) s := by
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun x ↦ (hJ x).continuousAt
  have hd (z t : ℝ) : HasDerivAt (fun u ↦ J (u + z ^ 2)) (f (t + z ^ 2)) t :=
    HasDerivAt.comp_add_const t (z ^ 2) (hJ _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1) (x₀ := s)
    (F := fun t z : ℝ ↦ J (t + z ^ 2)) (F' := fun t z : ℝ ↦ f (t + z ^ 2))
    (s := Set.univ) (bound := fun _ ↦ M) univ_mem
    (Eventually.of_forall fun t ↦ (int_shift hc hbJ t).aestronglyMeasurable)
    (int_shift hc hbJ s) (int_shift hf hb s).aestronglyMeasurable
    (Eventually.of_forall fun z t _ ↦ by rw [Real.norm_eq_abs]; exact hb _)
    (integrable_const _) (Eventually.of_forall fun z t _ ↦ hd z t)).2

private def bumpPrimitive (e s : ℝ) := 1 - e ^ 2 / (s + e) ^ 2

private lemma bumpPrimitive_deriv {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) :
    HasDerivAt (bumpPrimitive e) (bump e s) s := by
  have h := ((hasDerivAt_const s (e ^ 2)).div (((hasDerivAt_id' s).add_const e).pow 2)
    (show (s + e) ^ 2 ≠ 0 by positivity)).const_sub 1
  refine h.congr_deriv ?_
  unfold bump
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private lemma deriv_compare {g g' : ℝ → ℝ} (hd : ∀ x, 0 ≤ x → HasDerivAt g (g' x) x)
    (hp : ∀ x, 0 ≤ x → 0 ≤ g' x) (s : ℝ) (hs : 0 ≤ s) : g 0 ≤ g s := by
  have h : MonotoneOn g (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (f' := g') (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hp t (interior_subset ht))
  exact h (Set.mem_Ici.mpr le_rfl) hs hs

variable {m : ℕ} {a c : Fin m → ℝ} {ε : ℝ}

lemma kernel_approx (ha : ∀ i, 0 < a i) (he : 0 < ε)
    (hJ : ∀ x, HasDerivAt J (f x) x)
    (h : ∀ s : ℝ, 0 ≤ s → 0 ≤ (∑ i, c i * bump (a i) s) - f s ∧
      (∑ i, c i * bump (a i) s) - f s ≤ ε * bump 1 s)
    (s : ℝ) (hs : 0 ≤ s) :
    |(∑ i, c i * kernel (a i) s) - (J s - 2 * f s - J 0)| ≤ 5 * ε := by
  let R := fun t ↦ (∑ i, c i * bumpPrimitive (a i) t) - J t
  let D := fun t ↦ (∑ i, c i * bump (a i) t) - f t
  have hR (t : ℝ) (ht : 0 ≤ t) : HasDerivAt R (D t) t :=
    (HasDerivAt.fun_sum fun i _ ↦ (bumpPrimitive_deriv (ha i) ht).const_mul (c i)).sub (hJ t)
  have hlo := deriv_compare hR (fun t ht ↦ (h t ht).1) s hs
  have hup := deriv_compare (g := fun t ↦ ε * bumpPrimitive 1 t - R t)
    (g' := fun t ↦ ε * bump 1 t - D t)
    (fun t ht ↦ ((bumpPrimitive_deriv zero_lt_one ht).const_mul ε).sub (hR t ht))
    (fun t ht ↦ sub_nonneg.mpr (h t ht).2) s hs
  have hz (i : Fin m) : bumpPrimitive (a i) 0 = 0 := by
    simp [bumpPrimitive, (ha i).ne']
  have hz₁ : bumpPrimitive 1 0 = 0 := by norm_num [bumpPrimitive]
  have hr₀ : R 0 = -J 0 := by simp [R, hz]
  rw [hr₀] at hlo
  rw [hr₀, hz₁] at hup
  have h₁ : ε * bumpPrimitive 1 s ≤ ε := mul_le_of_le_one_right he.le (by
    unfold bumpPrimitive
    exact sub_le_self _ (by positivity : 0 ≤ (1 : ℝ) ^ 2 / (s + 1) ^ 2))
  have h₂ : ε * bump 1 s ≤ ε * 2 := by
    apply mul_le_mul_of_nonneg_left _ he.le
    unfold bump
    rw [one_pow, mul_one]
    exact div_le_self (by norm_num) (one_le_pow₀ (by linarith))
  have hsum : (∑ i, c i * kernel (a i) s) =
      (∑ i, c i * bumpPrimitive (a i) s) - 2 * ∑ i, c i * bump (a i) s := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold kernel bumpPrimitive bump
    ring
  rw [hsum, abs_le]
  dsimp only [R] at hlo hup
  constructor <;> linarith only [hlo, hup, h₁, h₂, (h s hs).1, (h s hs).2, he]


/-- The extra square in the Gaussian smoothing is removed by a two-coordinate
integration by parts. The term independent of t cancels at equal second moments. -/
theorem approximate_meanKernel (hJ : ∀ x, HasDerivAt J (f x) x) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ M) (hbJ : ∀ x, |J x| ≤ 1)
    {R : ℝ} (hR : ∀ x, R ≤ x → f x = 0) (he : 0 < ε) :
    ∃ (m : ℕ) (c a : Fin m → ℝ), (∀ i, 0 < a i) ∧
      (∀ s : ℝ, 0 ≤ s → smooth f s ≤ ∑ i, c i * bump (a i) s) ∧
      ∀ t : ℝ, |(∑ i, c i * meanKernel (a i) t) - (J (t ^ 2) - smooth J 0)| ≤ 5 * ε := by
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun x ↦ (hJ x).continuousAt
  have hlim : Tendsto (fun s ↦ (s + 1) ^ 3 * smooth f s) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with s hs
    have hz : smooth f s = 0 := integral_eq_zero_of_ae
      (Eventually.of_forall fun z ↦ hR _ (hs.trans (le_add_of_nonneg_right (sq_nonneg z))))
    simp [hz]
  obtain ⟨m, c, a, ha, h⟩ := kernel_majorant (smooth_cont hf hb) hlim he
  refine ⟨m, c, a, ha, fun s hs ↦ ?_, fun t ↦ ?_⟩
  · exact sub_nonneg.mp (h s hs).1
  have heq : J (t ^ 2) - smooth J 0 =
      ∫ y, (smooth J (t ^ 2 + y ^ 2) - 2 * smooth f (t ^ 2 + y ^ 2) - smooth J 0)
          ∂gaussianReal 0 1 := by
    have hu := int_shift (smooth_cont hc hbJ) (smooth_bound hbJ) (t ^ 2)
    have hv := (int_shift (smooth_cont hf hb) (smooth_bound hb) (t ^ 2)).const_mul 2
    rw [integral_sub (hu.sub' hv) (integrable_const _), integral_const, probReal_univ, one_smul,
      ← radial_stein hJ hf hb hbJ (t ^ 2)]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only
    rw [integral_sub (int_shift hc hbJ (t ^ 2 + y ^ 2)) ((int_shift hf hb (t ^ 2 + y ^ 2)).const_mul 2), integral_const_mul]
    rfl
  have hi (i : Fin m) (_ : i ∈ Finset.univ) :=
    (integrable_kernel (ha i) t).const_mul (c i)
  have hu := int_shift (smooth_cont hc hbJ) (smooth_bound hbJ) (t ^ 2)
  have hv := (int_shift (smooth_cont hf hb) (smooth_bound hb) (t ^ 2)).const_mul 2
  rw [heq]
  simp only [meanKernel, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ hi, ← integral_sub (integrable_finsetSum _ hi)
    ((hu.sub' hv).sub' (integrable_const (smooth J 0))), ← Real.norm_eq_abs]
  have hest := kernel_approx (c := c) ha he (smooth_deriv hJ hf hb hbJ) h
  have hl := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun y ↦ (∑ i, c i * kernel (a i) (t ^ 2 + y ^ 2)) -
      (smooth J (t ^ 2 + y ^ 2) - 2 * smooth f (t ^ 2 + y ^ 2) - smooth J 0))
    (C := 5 * ε) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]
      exact hest _ (by positivity))
  rwa [probReal_univ, mul_one] at hl

/-- Two-sided variant of `approximate_meanKernel` recording the weighted upper bound on the bump
combination over `[0, ∞)` as well. -/
theorem approximate_meanKernel_twoSided (hJ : ∀ x, HasDerivAt J (f x) x) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ M) (hbJ : ∀ x, |J x| ≤ 1)
    {R : ℝ} (hR : ∀ x, R ≤ x → f x = 0) (he : 0 < ε) :
    ∃ (m : ℕ) (c a : Fin m → ℝ), (∀ i, 0 < a i) ∧
      (∀ s : ℝ, 0 ≤ s → 0 ≤ (∑ i, c i * bump (a i) s) - smooth f s ∧
        (∑ i, c i * bump (a i) s) - smooth f s ≤ ε * bump 1 s) ∧
      ∀ t : ℝ, |(∑ i, c i * meanKernel (a i) t) - (J (t ^ 2) - smooth J 0)| ≤ 5 * ε := by
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun x ↦ (hJ x).continuousAt
  have hlim : Tendsto (fun s ↦ (s + 1) ^ 3 * smooth f s) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with s hs
    have hz : smooth f s = 0 := integral_eq_zero_of_ae
      (Eventually.of_forall fun z ↦ hR _ (hs.trans (le_add_of_nonneg_right (sq_nonneg z))))
    simp [hz]
  obtain ⟨m, c, a, ha, h⟩ := kernel_majorant (smooth_cont hf hb) hlim he
  refine ⟨m, c, a, ha, h, fun t ↦ ?_⟩
  have heq : J (t ^ 2) - smooth J 0 =
      ∫ y, (smooth J (t ^ 2 + y ^ 2) - 2 * smooth f (t ^ 2 + y ^ 2) - smooth J 0)
          ∂gaussianReal 0 1 := by
    have hu := int_shift (smooth_cont hc hbJ) (smooth_bound hbJ) (t ^ 2)
    have hv := (int_shift (smooth_cont hf hb) (smooth_bound hb) (t ^ 2)).const_mul 2
    rw [integral_sub (hu.sub' hv) (integrable_const _), integral_const, probReal_univ, one_smul,
      ← radial_stein hJ hf hb hbJ (t ^ 2)]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only
    rw [integral_sub (int_shift hc hbJ (t ^ 2 + y ^ 2)) ((int_shift hf hb (t ^ 2 + y ^ 2)).const_mul 2), integral_const_mul]
    rfl
  have hi (i : Fin m) (_ : i ∈ Finset.univ) :=
    (integrable_kernel (ha i) t).const_mul (c i)
  have hu := int_shift (smooth_cont hc hbJ) (smooth_bound hbJ) (t ^ 2)
  have hv := (int_shift (smooth_cont hf hb) (smooth_bound hb) (t ^ 2)).const_mul 2
  rw [heq]
  simp only [meanKernel, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ hi, ← integral_sub (integrable_finsetSum _ hi)
    ((hu.sub' hv).sub' (integrable_const (smooth J 0))), ← Real.norm_eq_abs]
  have hest := kernel_approx (c := c) ha he (smooth_deriv hJ hf hb hbJ) h
  have hl := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun y ↦ (∑ i, c i * kernel (a i) (t ^ 2 + y ^ 2)) -
      (smooth J (t ^ 2 + y ^ 2) - 2 * smooth f (t ^ 2 + y ^ 2) - smooth J 0))
    (C := 5 * ε) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]
      exact hest _ (by positivity))
  rwa [probReal_univ, mul_one] at hl

end Chaos.Core.Moments
