module

public import Chaos.Core.PolarizedFlow
public import Chaos.Core.MomentApproximation
public import Chaos.Core.MomentPrimitive
public import Chaos.Core.MomentTest

@[expose] public section

/-!
# Polarized squared-excess deficit comparison on Wiener chaos

Combining the polarized discrete regularized-phase inequality (`polarized_phase_le`), a 1D
Mehler-resolvent supremum bound for `(2 + x ∂_x - ∂_x²) u = r`, Jensen's inequality along the
1D Gaussian smoothing `smooth`, and 1D integration by parts against `-(|x| - t)²` yields the
sharp polarized squared-excess deficit bound:
for unit-variance `F ∈ ℋ_d` (`d ≥ 1`), `M ∈ ℋ_k` (`1 ≤ k < 2 d`), and any `C²` profile `α` of
polynomial growth with `2 α(x) + x α'(x) - α''(x) = (2 α(0) - α''(0)) + 2 ∫_0^{x²} f(u) du`
(`f` continuous and compactly supported on `[0, R]`):
  `(E[M(X) α(F(X))])² ≤ (d / (2 d - k)) · E[M(X)²] · ∫_{0}^{∞} 2 b f(b²)² (E[(|F|-b)₊²] - E[(|G|-b)₊²]) db`.

Agent-ID: gemini-753f · #1264
-/

noncomputable section
namespace Chaos.Core.Moments

open MeasureTheory MvPolynomial Filter
open ProbabilityTheory hiding stdGaussian
open scoped Topology

/-! ### 1. 1D Mehler-resolvent supremum bound for `2 u + x u' - u''` -/

private def mehlerZ (x s y : ℝ) : ℝ := s * x + √(1 - s ^ 2) * y

private def polyEnv (C : ℝ) (p : ℕ) (x y : ℝ) : ℝ :=
  C * (1 + (2 * x) ^ (2 * p) + (2 * y) ^ (2 * p))

private lemma mehlerZ_pow_le (p : ℕ) (x y : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (mehlerZ x s y) ^ (2 * p) ≤ (2 * x) ^ (2 * p) + (2 * y) ^ (2 * p) := by
  have hs1 : √(1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hs.1, hs.2])
  have hz_abs : |mehlerZ x s y| ≤ |x| + |y| := by
    unfold mehlerZ
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      s * |x| + √(1 - s ^ 2) * |y|
        ≤ 1 * |x| + 1 * |y| := add_le_add
          (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _))
      _ = |x| + |y| := by ring
  have hpow_abs (t : ℝ) : t ^ (2 * p) = |t| ^ (2 * p) := by
    rw [pow_mul, pow_mul, sq_abs]
  have hnonneg (t : ℝ) : 0 ≤ t ^ (2 * p) := by
    rw [hpow_abs]; exact pow_nonneg (abs_nonneg _) _
  rw [hpow_abs (mehlerZ x s y)]
  refine (pow_le_pow_left₀ (abs_nonneg _) hz_abs (2 * p)).trans ?_
  rcases le_total |x| |y| with hxy | hyx
  · have hle : (|x| + |y|) ^ (2 * p) ≤ (2 * y) ^ (2 * p) := by
      rw [hpow_abs (2 * y), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * p)
    exact hle.trans (le_add_of_nonneg_left (hnonneg (2 * x)))
  · have hle : (|x| + |y|) ^ (2 * p) ≤ (2 * x) ^ (2 * p) := by
      rw [hpow_abs (2 * x), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * p)
    exact hle.trans (le_add_of_nonneg_right (hnonneg (2 * y)))

private lemma polyEnv_nonneg {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (x y : ℝ) :
    0 ≤ polyEnv C p x y := by
  have hpos (t : ℝ) : 0 ≤ t ^ (2 * p) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg t) p
  unfold polyEnv
  exact mul_nonneg hC (by linarith [hpos (2 * x), hpos (2 * y)])

private lemma integrable_polyEnv (C : ℝ) (p : ℕ) (x : ℝ) :
    Integrable (polyEnv C p x) (gaussianReal 0 1) := by
  have h1 : Integrable (fun _ : ℝ ↦ C * (1 + (2 * x) ^ (2 * p))) (gaussianReal 0 1) :=
    integrable_const _
  have h2 : Integrable (fun y : ℝ ↦ (C * 2 ^ (2 * p)) * y ^ (2 * p)) (gaussianReal 0 1) :=
    (integrable_pow_gaussian (2 * p)).const_mul _
  refine (h1.add h2).congr (Eventually.of_forall fun y ↦ ?_)
  rw [Pi.add_apply]
  unfold polyEnv
  rw [mul_pow]
  ring

private lemma integrable_abs_mul_polyEnv {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (x : ℝ) :
    Integrable (fun y ↦ |y| * polyEnv C p x y) (gaussianReal 0 1) := by
  let A := C * (1 + (2 * x) ^ (2 * p))
  let B := C * 2 ^ (2 * p)
  have hmaj : Integrable (fun y : ℝ ↦
      A + A * y ^ 2 + B * y ^ (2 * p) + B * y ^ (2 * p + 2)) (gaussianReal 0 1) :=
    (((integrable_const A).add ((integrable_pow_gaussian 2).const_mul A)).add
      ((integrable_pow_gaussian (2 * p)).const_mul B)).add
      ((integrable_pow_gaussian (2 * p + 2)).const_mul B)
  refine hmaj.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · unfold polyEnv
    apply Continuous.aestronglyMeasurable
    fun_prop
  · have hy1 : |y| ≤ 1 + y ^ 2 := by
      nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    have henv0 : 0 ≤ polyEnv C p x y := polyEnv_nonneg hC p x y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg y) henv0)]
    refine (mul_le_mul_of_nonneg_right hy1 henv0).trans_eq ?_
    unfold polyEnv A B
    rw [mul_pow, pow_add]
    ring

/-- Uniform supremum bound for any `C²` function `u` of polynomial growth satisfying
`|2 u(x) + x u'(x) - u''(x)| ≤ B_max` on `ℝ`. -/
theorem mehler_resolvent_le {u u' u'' : ℝ → ℝ} {C B_max : ℝ} {p : ℕ}
    (hu' : ∀ x, HasDerivAt u (u' x) x)
    (hu'' : ∀ x, HasDerivAt u' (u'' x) x)
    (hC : 0 ≤ C)
    (hpoly : ∀ x, |u x| ≤ C * (1 + x ^ (2 * p)) ∧
      |u' x| ≤ C * (1 + x ^ (2 * p)) ∧
      |u'' x| ≤ C * (1 + x ^ (2 * p)))
    (hop : ∀ x, |2 * u x + x * u' x - u'' x| ≤ B_max)
    (x : ℝ) : |u x| ≤ B_max / 2 := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu' t).continuousAt
  have hu'_cont : Continuous u' := continuous_iff_continuousAt.mpr fun t ↦ (hu'' t).continuousAt
  have hu''_eq : u'' = deriv u' := funext fun t ↦ (hu'' t).deriv.symm
  have hu''_meas : Measurable u'' := hu''_eq ▸ measurable_deriv u'
  have hdom_all {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
      |u (mehlerZ x s y)| ≤ polyEnv C p x y ∧
      |u' (mehlerZ x s y)| ≤ polyEnv C p x y ∧
      |u'' (mehlerZ x s y)| ≤ polyEnv C p x y := by
    have hzp := mehlerZ_pow_le p x y hs
    have hle : C * (1 + (mehlerZ x s y) ^ (2 * p)) ≤ polyEnv C p x y := by
      unfold polyEnv
      exact mul_le_mul_of_nonneg_left (by linarith) hC
    obtain ⟨h1, h2, h3⟩ := hpoly (mehlerZ x s y)
    exact ⟨h1.trans hle, h2.trans hle, h3.trans hle⟩
  let I_u : ℝ → ℝ := fun s ↦ ∫ y, u (mehlerZ x s y) ∂gaussianReal 0 1
  let g : ℝ → ℝ := fun s ↦ s ^ 2 * I_u s
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = u x := by
    simp [g, I_u, mehlerZ, probReal_univ]
  have hI_cont : ContinuousOn I_u (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated
      (F := fun (s : Set.Icc (0 : ℝ) 1) (y : ℝ) ↦ u (mehlerZ x s.1 y))
      (bound := polyEnv C p x)
      (fun s ↦ (hu_cont.comp (by unfold mehlerZ; fun_prop)).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact (hdom_all s.2 y).1)
      (integrable_polyEnv C p x)
      (Eventually.of_forall fun y ↦ by
        unfold mehlerZ
        exact hu_cont.comp (by fun_prop))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_pow 2).mul hI_cont
  -- Derivative of `g` on `Set.Ioo 0 1`:
  let g' : ℝ → ℝ := fun s ↦
    s * ∫ y, (2 * u (mehlerZ x s y) + mehlerZ x s y * u' (mehlerZ x s y) -
      u'' (mehlerZ x s y)) ∂gaussianReal 0 1
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    rintro s ⟨hs0, hs1⟩
    let δ := min (s / 2) ((1 - s) / 2)
    have hδ : 0 < δ := lt_min (half_pos hs0) (half_pos (sub_pos.mpr hs1))
    have hδ_lo : 0 < s - δ := by linarith [(min_le_left _ _ : δ ≤ s / 2)]
    have hδ_hi : s + δ < 1 := by linarith [(min_le_right _ _ : δ ≤ (1 - s) / 2)]
    have hrad_pos : 0 < 1 - (s + δ) ^ 2 := by nlinarith
    let K := 1 / √(1 - (s + δ) ^ 2)
    have hK0 : 0 ≤ K := by positivity
    have hnhds : Set.Icc (s - δ) (s + δ) ∈ 𝓝 s :=
      Icc_mem_nhds (by linarith) (by linarith)
    have ht_sub {t : ℝ} (ht : t ∈ Set.Icc (s - δ) (s + δ)) : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_rad {t : ℝ} (ht : t ∈ Set.Icc (s - δ) (s + δ)) :
        1 - (s + δ) ^ 2 ≤ 1 - t ^ 2 := by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      nlinarith [ht.2]
    have hpt_deriv (y t : ℝ) (ht : t ∈ Set.Icc (s - δ) (s + δ)) :
        HasDerivAt (fun r ↦ u (mehlerZ x r y))
          (u' (mehlerZ x t y) * (x - t / √(1 - t ^ 2) * y)) t := by
      have h1t : 0 < 1 - t ^ 2 := lt_of_lt_of_le hrad_pos (ht_rad ht)
      have hsq : HasDerivAt (fun r : ℝ ↦ √(1 - r ^ 2)) (-t / √(1 - t ^ 2)) t := by
        refine (((hasDerivAt_pow 2 t).const_sub 1).sqrt h1t.ne').congr_deriv ?_
        field_simp [h1t.ne', (Real.sqrt_pos.mpr h1t).ne']
        ring
      have hz : HasDerivAt (fun r ↦ mehlerZ x r y) (x - t / √(1 - t ^ 2) * y) t := by
        unfold mehlerZ
        refine (((hasDerivAt_id' t).mul_const x).add (hsq.mul_const y)).congr_deriv ?_
        simp only [one_mul]
        ring
      exact (hu' (mehlerZ x t y)).comp t hz
    let bnd : ℝ → ℝ := fun y ↦ |x| * polyEnv C p x y + K * (|y| * polyEnv C p x y)
    have hbnd_int : Integrable bnd (gaussianReal 0 1) :=
      ((integrable_polyEnv C p x).const_mul |x|).add
        ((integrable_abs_mul_polyEnv hC p x).const_mul K)
    have hpt_le (y t : ℝ) (ht : t ∈ Set.Icc (s - δ) (s + δ)) :
        ‖u' (mehlerZ x t y) * (x - t / √(1 - t ^ 2) * y)‖ ≤ bnd y := by
      have htI := ht_sub ht
      have h1t : 0 < 1 - t ^ 2 := lt_of_lt_of_le hrad_pos (ht_rad ht)
      have hratio : |t / √(1 - t ^ 2)| ≤ K := by
        rw [abs_div, abs_of_nonneg htI.1, abs_of_pos (Real.sqrt_pos.mpr h1t)]
        calc
          t / √(1 - t ^ 2) ≤ 1 / √(1 - t ^ 2) :=
            div_le_div_of_nonneg_right htI.2 (Real.sqrt_nonneg _)
          _ ≤ 1 / √(1 - (s + δ) ^ 2) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrad_pos) (Real.sqrt_le_sqrt (ht_rad ht))
      rw [Real.norm_eq_abs, abs_mul]
      have hfac : |x - t / √(1 - t ^ 2) * y| ≤ |x| + K * |y| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio (abs_nonneg y))
      calc
        |u' (mehlerZ x t y)| * |x - t / √(1 - t ^ 2) * y|
          ≤ polyEnv C p x y * (|x| + K * |y|) :=
            mul_le_mul (hdom_all htI y).2.1 hfac (abs_nonneg _) (polyEnv_nonneg hC p x y)
        _ = bnd y := by unfold bnd; ring
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
    have hs_nhd : s ∈ Set.Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    have hI_int (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        Integrable (fun y ↦ u (mehlerZ x t y)) (gaussianReal 0 1) :=
      (integrable_polyEnv C p x).mono'
        (hu_cont.comp (by unfold mehlerZ; fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact (hdom_all ht y).1)
    have hI_deriv : HasDerivAt I_u
        (∫ y, u' (mehlerZ x s y) * (x - s / √(1 - s ^ 2) * y) ∂gaussianReal 0 1) s :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1) (x₀ := s)
        (F := fun t y ↦ u (mehlerZ x t y))
        (F' := fun t y ↦ u' (mehlerZ x t y) * (x - t / √(1 - t ^ 2) * y))
        (s := Set.Icc (s - δ) (s + δ)) (bound := bnd) hnhds
        (Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · exact (hI_int t ht).aestronglyMeasurable
          · exact (hu_cont.comp (by unfold mehlerZ; fun_prop)).aestronglyMeasurable)
        (hI_int s hsI)
        ((hu'_cont.comp (by unfold mehlerZ; fun_prop)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall hpt_le)
        hbnd_int
        (Eventually.of_forall hpt_deriv)).2
    -- Apply `stein_scalar` to `y ↦ u' (mehlerZ x s y)`:
    have h1s : 0 < 1 - s ^ 2 := by nlinarith
    have hsqrt_ne : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1s).ne'
    have hint_u : Integrable (fun y ↦ u (mehlerZ x s y)) (gaussianReal 0 1) := hI_int s hsI
    have hint_u' : Integrable (fun y ↦ u' (mehlerZ x s y)) (gaussianReal 0 1) :=
      (integrable_polyEnv C p x).mono'
        (hu'_cont.comp (by unfold mehlerZ; fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact (hdom_all hsI y).2.1)
    have hint_yu' : Integrable (fun y ↦ y * u' (mehlerZ x s y)) (gaussianReal 0 1) :=
      (integrable_abs_mul_polyEnv hC p x).mono'
        (continuous_id'.mul (hu'_cont.comp (by unfold mehlerZ; fun_prop))).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hdom_all hsI y).2.1 (abs_nonneg y))
    have hint_u'' : Integrable (fun y ↦ u'' (mehlerZ x s y)) (gaussianReal 0 1) :=
      (integrable_polyEnv C p x).mono'
        (hu''_meas.comp (by unfold mehlerZ; fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact (hdom_all hsI y).2.2)
    have hstein : (∫ y, y * u' (mehlerZ x s y) ∂gaussianReal 0 1) =
        √(1 - s ^ 2) * ∫ y, u'' (mehlerZ x s y) ∂gaussianReal 0 1 := by
      have hs_raw := stein_scalar
        (f := fun y ↦ u' (mehlerZ x s y))
        (f' := fun y ↦ √(1 - s ^ 2) * u'' (mehlerZ x s y))
        (fun y ↦ by
          have hz_y : HasDerivAt (mehlerZ x s) (√(1 - s ^ 2)) y := by
            unfold mehlerZ
            simpa only [mul_one, zero_add] using
              ((hasDerivAt_id' y).const_mul (√(1 - s ^ 2))).const_add (s * x)
          refine ((hu'' (mehlerZ x s y)).comp y hz_y).congr_deriv (mul_comm _ _))
        hint_u' (hint_u''.const_mul _) hint_yu'
      rwa [integral_const_mul] at hs_raw
    -- Combine product rule on `g(t) = t² I_u(t)` with `hstein`:
    refine ((hasDerivAt_pow 2 s).mul hI_deriv).congr_deriv ?_
    have hsplit1 : (∫ y, u' (mehlerZ x s y) * (x - s / √(1 - s ^ 2) * y) ∂gaussianReal 0 1) =
        x * (∫ y, u' (mehlerZ x s y) ∂gaussianReal 0 1) -
          s * (∫ y, u'' (mehlerZ x s y) ∂gaussianReal 0 1) := by
      have heq_fn : (fun y ↦ u' (mehlerZ x s y) * (x - s / √(1 - s ^ 2) * y)) =
          fun y ↦ x * u' (mehlerZ x s y) - (s / √(1 - s ^ 2)) * (y * u' (mehlerZ x s y)) := by
        ext y; ring
      rw [heq_fn, integral_sub (hint_u'.const_mul x) (hint_yu'.const_mul _),
        integral_const_mul, integral_const_mul, hstein]
      field_simp [hsqrt_ne]
    have hsplit2 : g' s =
        2 * s * I_u s + s ^ 2 * x * (∫ y, u' (mehlerZ x s y) ∂gaussianReal 0 1) -
          s ^ 3 * (∫ y, u'' (mehlerZ x s y) ∂gaussianReal 0 1) := by
      unfold g'
      have hzeq : (fun y ↦ mehlerZ x s y * u' (mehlerZ x s y)) =
          fun y ↦ (s * x) * u' (mehlerZ x s y) + √(1 - s ^ 2) * (y * u' (mehlerZ x s y)) := by
        ext y; unfold mehlerZ; ring
      have hint_zu' : Integrable (fun y ↦ mehlerZ x s y * u' (mehlerZ x s y)) (gaussianReal 0 1) := by
        rw [hzeq]
        exact (hint_u'.const_mul _).add (hint_yu'.const_mul _)
      have hint_sum : Integrable (fun y ↦ 2 * u (mehlerZ x s y) +
          mehlerZ x s y * u' (mehlerZ x s y)) (gaussianReal 0 1) :=
        (hint_u.const_mul 2).add hint_zu'
      rw [integral_sub hint_sum hint_u'',
        integral_add (hint_u.const_mul 2) hint_zu', integral_const_mul]
      have hzu'_int : (∫ y, mehlerZ x s y * u' (mehlerZ x s y) ∂gaussianReal 0 1) =
          (s * x) * (∫ y, u' (mehlerZ x s y) ∂gaussianReal 0 1) +
            (1 - s ^ 2) * (∫ y, u'' (mehlerZ x s y) ∂gaussianReal 0 1) := by
        rw [hzeq, integral_add (hint_u'.const_mul _) (hint_yu'.const_mul _),
          integral_const_mul, integral_const_mul, hstein, ← mul_assoc, Real.mul_self_sqrt h1s.le]
      rw [hzu'_int]
      dsimp only [I_u]
      ring
    rw [hsplit1, hsplit2]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, I_u]
    ring
  have hg'_abs : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |g' s| ≤ s * B_max := by
    intro s hs
    unfold g'
    rw [abs_mul, abs_of_pos hs.1]
    refine mul_le_mul_of_nonneg_left ?_ hs.1.le
    have hl := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun y ↦ 2 * u (mehlerZ x s y) + mehlerZ x s y * u' (mehlerZ x s y) -
        u'' (mehlerZ x s y))
      (C := B_max) (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hop _)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hl
  -- Monotonicity of `(B_max / 2) * t ^ 2 ± g t` on `[0, 1]`:
  have hbound_sgn (sgn : ℝ) (hsgn : |sgn| = 1) : sgn * u x ≤ B_max / 2 := by
    let Φ : ℝ → ℝ := fun t ↦ (B_max / 2) * t ^ 2 - sgn * g t
    let Φ' : ℝ → ℝ := fun t ↦ t * B_max - sgn * g' t
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
      ((continuousOn_pow 2).const_mul (B_max / 2)).sub (hg_cont.const_mul sgn)
    have hΦ_der : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
      intro t ht
      refine (((hasDerivAt_pow 2 t).const_mul (B_max / 2)).sub
        ((hg_deriv t ht).const_mul sgn)).congr_deriv ?_
      simp only [Φ', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hmono : MonotoneOn Φ (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hΦ_cont (f' := Φ')
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hΦ_der t ht).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hle : sgn * g' t ≤ t * B_max := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, hsgn, one_mul]
            exact hg'_abs t ht
          dsimp only [Φ']
          linarith)
    have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    dsimp only [Φ] at h01
    rw [hg0, hg1] at h01
    linarith
  rcases le_total 0 (u x) with hux | hux
  · rw [abs_of_nonneg hux]
    simpa using hbound_sgn 1 (by simp)
  · rw [abs_of_nonpos hux]
    simpa using hbound_sgn (-1) (by simp)

/-! ### 2. Compactly-supported extension to `(-∞, 0)` and 1D squared-excess IBP -/

private def extTest (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then f s else f 0 * max (1 + s) 0

private lemma continuous_extTest {f : ℝ → ℝ} (hf : Continuous f) : Continuous (extTest f) := by
  unfold extTest
  refine Continuous.if_le hf (continuous_const.mul ((continuous_const.add continuous_id').max continuous_const))
    continuous_const continuous_id' fun s hs ↦ ?_
  subst hs
  simp

private lemma extTest_of_nonneg (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) : extTest f s = f s := by
  simp [extTest, hs]

private lemma extTest_eq_zero_of_le (f : ℝ → ℝ) {s : ℝ} (hs : s ≤ -1) : extTest f s = 0 := by
  simp [extTest, (by linarith : ¬(0 ≤ s)), max_eq_right (by linarith : 1 + s ≤ 0)]

private lemma extTest_eq_zero_of_ge {f : ℝ → ℝ} {R : ℝ} (hR₀ : 0 < R)
    (hR : ∀ s, R ≤ s → f s = 0) {s : ℝ} (hs : R ≤ s) : extTest f s = 0 := by
  simp [extTest, hR₀.le.trans hs, hR s hs]

private lemma exists_extTest_bounds {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hR₀ : 0 < R)
    (hR : ∀ s, R ≤ s → f s = 0) :
    ∃ M_f : ℝ, 0 ≤ M_f ∧ (∀ s, |extTest f s| ≤ M_f) ∧
      ∀ s, |∫ u in 0..s, extTest f u| ≤ (R + 1) * M_f := by
  have hc := continuous_extTest hf
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -1) (b := R)).exists_bound_of_continuousOn hc.continuousOn
  let M_f := max M₀ 0
  have hMf0 : 0 ≤ M_f := le_max_right _ _
  have hb_f (s : ℝ) : |extTest f s| ≤ M_f := by
    by_cases h1 : s < -1
    · rw [extTest_eq_zero_of_le f h1.le, abs_zero]; exact hMf0
    · by_cases h2 : R < s
      · rw [extTest_eq_zero_of_ge hR₀ hR h2.le, abs_zero]; exact hMf0
      · have hmem := hM₀ s ⟨not_lt.mp h1, not_lt.mp h2⟩
        rw [Real.norm_eq_abs] at hmem
        exact hmem.trans (le_max_left _ _)
  refine ⟨M_f, hMf0, hb_f, fun s ↦ ?_⟩
  rcases le_total 0 s with hs0 | hs0
  · rcases le_total s R with hsR | hRs
    · have hl := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
        (f := extTest f) (C := M_f) (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hb_f u)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0] at hl
      exact hl.trans (by nlinarith)
    · have htail : (∫ u in R..s, extTest f u) = 0 := by
        rw [intervalIntegral.integral_of_le hRs]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
          extTest_eq_zero_of_ge hR₀ hR hu.1.le
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 R) (hc.intervalIntegrable R s), htail, add_zero]
      have hl := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
        (f := extTest f) (C := M_f) (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hb_f u)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hR₀] at hl
      exact hl.trans (by nlinarith)
  · rcases le_total (-1) s with hs1 | hs1
    · have hl := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
        (f := extTest f) (C := M_f) (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hb_f u)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonpos hs0] at hl
      exact hl.trans (by nlinarith)
    · have htail : (∫ u in (-1)..s, extTest f u) = 0 := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs1]
        have hz : (∫ u in Set.Ioc s (-1), extTest f u) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun u (hu : u ∈ Set.Ioc s (-1)) ↦
            extTest_eq_zero_of_le f hu.2
        rw [hz, neg_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (-1)) (hc.intervalIntegrable (-1) s), htail, add_zero]
      have hl := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := -1)
        (f := extTest f) (C := M_f) (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hb_f u)
      rw [Real.norm_eq_abs, sub_zero, show |(-1 : ℝ)| = 1 by norm_num] at hl
      exact hl.trans (by nlinarith)

private lemma smooth_sq_le {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hb : ∀ s, |g s| ≤ M)
    (s : ℝ) : (smooth g s) ^ 2 ≤ smooth (fun u ↦ g u ^ 2) s := by
  let m := smooth g s
  have hi1 : Integrable (fun z ↦ g (s + z ^ 2)) (gaussianReal 0 1) := int_shift hg hb s
  have hb2 : ∀ u, |g u ^ 2| ≤ M ^ 2 := fun u ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb u) 2
  have hi2 : Integrable (fun z ↦ g (s + z ^ 2) ^ 2) (gaussianReal 0 1) :=
    int_shift (hg.pow 2) hb2 s
  have hnonneg : 0 ≤ ∫ z, (g (s + z ^ 2) - m) ^ 2 ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (∫ z, (g (s + z ^ 2) - m) ^ 2 ∂gaussianReal 0 1) =
      smooth (fun u ↦ g u ^ 2) s - m ^ 2 := by
    have hfn : (fun z ↦ (g (s + z ^ 2) - m) ^ 2) =
        fun z ↦ (g (s + z ^ 2) ^ 2 - (2 * m) * g (s + z ^ 2)) + m ^ 2 := by
      ext z; ring
    rw [hfn, integral_add (hi2.sub' (hi1.const_mul _)) (integrable_const _),
      integral_sub hi2 (hi1.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change smooth (fun u ↦ g u ^ 2) s - 2 * m * m + m ^ 2 = _
    ring
  linarith

/-- One-dimensional integration-by-parts identity converting `2 ∫_0^|x| (|x|-t) (∫_0^{t²} g)`
into the threshold integral `∫_{0..√R} 2 b g(b²) max(|x|-b, 0)² db` (and over `(0, ∞)`). -/
private lemma primitive_ibp_excess {g : ℝ → ℝ} (hg : Continuous g) {R : ℝ} (hR₀ : 0 < R)
    (hR : ∀ s, R ≤ s → g s = 0) (x : ℝ) :
    2 * (∫ t in 0..|x|, (|x| - t) * (∫ w in 0..(t ^ 2), g w)) =
      ∫ b in Set.Ioc 0 (√R), 2 * b * g (b ^ 2) * max (|x| - b) 0 ^ 2 := by
  let r := |x|
  have hr : 0 ≤ r := abs_nonneg x
  let J₂ : ℝ → ℝ := fun s ↦ ∫ w in 0..s, g w
  have hJ₂_der (s : ℝ) : HasDerivAt J₂ (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hJ₂_cont : Continuous J₂ := continuous_iff_continuousAt.mpr fun s ↦ (hJ₂_der s).continuousAt
  have hv_der (t : ℝ) : HasDerivAt (fun t ↦ J₂ (t ^ 2)) (g (t ^ 2) * (2 * t)) t := by
    refine ((hJ₂_der (t ^ 2)).comp t (hasDerivAt_pow 2 t)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hu_der (t : ℝ) : HasDerivAt (fun t ↦ -((r - t) ^ 2)) (2 * (r - t)) t := by
    refine (((hasDerivAt_id' t).const_sub r).pow 2).neg.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := r)
    (u := fun t ↦ -((r - t) ^ 2)) (u' := fun t ↦ 2 * (r - t))
    (v := fun t ↦ J₂ (t ^ 2)) (v' := fun t ↦ g (t ^ 2) * (2 * t))
    (fun t _ ↦ hu_der t) (fun t _ ↦ hv_der t)
    ((continuous_const.mul (continuous_const.sub continuous_id')).intervalIntegrable _ _)
    (((hg.comp (continuous_pow 2)).mul (continuous_const.mul continuous_id')).intervalIntegrable _ _)
  have hJ₂0 : J₂ 0 = 0 := by simp [J₂]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), hJ₂0, mul_zero, zero_mul, neg_zero,
    sub_zero] at hibp
  have heq1 : 2 * (∫ t in 0..r, (r - t) * J₂ (t ^ 2)) =
      ∫ b in 0..r, 2 * b * g (b ^ 2) * (r - b) ^ 2 := by
    have hneg : (∫ t in 0..r, (2 * (r - t)) * J₂ (t ^ 2)) =
        ∫ b in 0..r, -(-((r - b) ^ 2) * (g (b ^ 2) * (2 * b))) := by
      rw [intervalIntegral.integral_neg]
      linarith [hibp]
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_congr fun t _ ↦ show 2 * ((r - t) * J₂ (t ^ 2)) =
      (2 * (r - t)) * J₂ (t ^ 2) by ring).trans (hneg.trans ?_)
    exact intervalIntegral.integral_congr fun b _ ↦ by ring
  let H : ℝ → ℝ := fun b ↦ 2 * b * g (b ^ 2) * max (r - b) 0 ^ 2
  have hH_cont : Continuous H := by unfold H; fun_prop
  have heq2 : (∫ b in 0..r, 2 * b * g (b ^ 2) * (r - b) ^ 2) = ∫ b in 0..r, H b := by
    rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr]
    refine setIntegral_congr_fun measurableSet_Ioc fun b hb ↦ ?_
    unfold H
    rw [max_eq_left (sub_nonneg.mpr hb.2)]
  let K := max r (√R)
  have hrK : r ≤ K := le_max_left _ _
  have hRK : √R ≤ K := le_max_right _ _
  have htail_r : (∫ b in r..K, H b) = 0 := by
    rw [intervalIntegral.integral_of_le hrK]
    exact setIntegral_eq_zero_of_forall_eq_zero fun b hb ↦ by
      unfold H
      rw [max_eq_right (sub_nonpos.mpr hb.1.le), zero_pow (by decide : 2 ≠ 0), mul_zero]
  have htail_R : (∫ b in (√R)..K, H b) = 0 := by
    rw [intervalIntegral.integral_of_le hRK]
    exact setIntegral_eq_zero_of_forall_eq_zero fun b hb ↦ by
      unfold H
      have hb2 : R ≤ b ^ 2 := by
        rw [← Real.sq_sqrt hR₀.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg R) hb.1.le 2
      rw [hR _ hb2, mul_zero, zero_mul]
  have heq3 : (∫ b in 0..r, H b) = ∫ b in 0..(√R), H b := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (μ := volume) 0 r)
      (hH_cont.intervalIntegrable (μ := volume) r K)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (μ := volume) 0 (√R))
      (hH_cont.intervalIntegrable (μ := volume) (√R) K)
    rw [htail_r, add_zero] at h1
    rw [htail_R, add_zero] at h2
    exact h1.trans h2.symm
  rw [show |x| = r from rfl, heq1, heq2, heq3,
    intervalIntegral.integral_of_le (Real.sqrt_nonneg R)]

private lemma excess_expectation_swap {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) {R : ℝ} (hR₀ : 0 < R) (hR : ∀ s, R ≤ s → g s = 0) :
    (∫ x, (2 * ∫ t in 0..|eval x F|, (|eval x F| - t) * (∫ w in 0..(t ^ 2), g w))
        ∂stdGaussian n) -
      (∫ y, (2 * ∫ t in 0..|y|, (|y| - t) * (∫ w in 0..(t ^ 2), g w)) ∂gaussianReal 0 1) =
    ∫ b in Set.Ioi 0, 2 * b * g (b ^ 2) *
      ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
        (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1)) := by
  let μb := volume.restrict (Set.Ioc 0 (√R))
  have : IsFiniteMeasure μb := ⟨by simp [μb, Real.volume_Ioc]⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := √R)).exists_bound_of_continuousOn
    (Continuous.continuousOn (by fun_prop : Continuous fun b : ℝ ↦ 2 * b * g (b ^ 2)))
  let M_g := max M₀ 0
  have hMg : ∀ b ∈ Set.Ioc 0 (√R), |2 * b * g (b ^ 2)| ≤ M_g := fun b hb ↦ by
    have hm := hM₀ b ⟨hb.1.le, hb.2⟩
    rw [Real.norm_eq_abs] at hm
    exact hm.trans (le_max_left _ _)
  have hmax_sq {b z : ℝ} (hb : 0 ≤ b) : max (|z| - b) 0 ^ 2 ≤ z ^ 2 := by
    have h1 : max (|z| - b) 0 ≤ |z| := max_le (sub_le_self _ hb) (abs_nonneg z)
    refine (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans_eq (sq_abs z)
  -- Swap integral on `stdGaussian n`:
  have hprod_F : Integrable (fun p : (Fin n → ℝ) × ℝ ↦
      2 * p.2 * g (p.2 ^ 2) * max (|eval p.1 F| - p.2) 0 ^ 2) ((stdGaussian n).prod μb) := by
    have hX2 : Integrable (fun x ↦ eval x F ^ 2) (stdGaussian n) :=
      (integrable_eval (F ^ 2)).congr (Eventually.of_forall fun x ↦ map_pow _ F 2)
    have hmaj := hX2.mul_prod (integrable_const (μ := μb) M_g)
    have hae_p : ∀ᵐ p ∂((stdGaussian n).prod μb), p.2 ∈ Set.Ioc 0 (√R) :=
      (Measure.quasiMeasurePreserving_snd (μ := stdGaussian n) (ν := μb)).ae
        (ae_restrict_mem measurableSet_Ioc)
    refine hmaj.mono' ?_ (hae_p.mono fun p hp ↦ ?_)
    · have hf_c := MvPolynomial.continuous_eval F
      apply Continuous.aestronglyMeasurable
      fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (max (|eval p.1 F| - p.2) (0 : ℝ))),
        mul_comm (eval p.1 F ^ 2) M_g]
      exact mul_le_mul (hMg p.2 hp) (hmax_sq hp.1.le) (sq_nonneg _) (le_max_right _ _)
  -- Swap integral on `gaussianReal 0 1`:
  have hprod_G : Integrable (fun p : ℝ × ℝ ↦
      2 * p.2 * g (p.2 ^ 2) * max (|p.1| - p.2) 0 ^ 2) ((gaussianReal 0 1).prod μb) := by
    have hmaj := normal_sq_integrable.mul_prod (integrable_const (μ := μb) M_g)
    have hae_p : ∀ᵐ p ∂((gaussianReal 0 1).prod μb), p.2 ∈ Set.Ioc 0 (√R) :=
      (Measure.quasiMeasurePreserving_snd (μ := gaussianReal 0 1) (ν := μb)).ae
        (ae_restrict_mem measurableSet_Ioc)
    refine hmaj.mono' ?_ (hae_p.mono fun p hp ↦ ?_)
    · apply Continuous.aestronglyMeasurable
      fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (max (|p.1| - p.2) (0 : ℝ))),
        mul_comm (p.1 ^ 2) M_g]
      exact mul_le_mul (hMg p.2 hp) (hmax_sq hp.1.le) (sq_nonneg _) (le_max_right _ _)
  simp_rw [primitive_ibp_excess hg hR₀ hR]
  change (∫ x, ∫ b, 2 * b * g (b ^ 2) * max (|eval x F| - b) 0 ^ 2 ∂μb ∂stdGaussian n) -
      (∫ y, ∫ b, 2 * b * g (b ^ 2) * max (|y| - b) 0 ^ 2 ∂μb ∂gaussianReal 0 1) = _
  have hswap_F : (∫ x, ∫ b, 2 * b * g (b ^ 2) * max (|eval x F| - b) 0 ^ 2 ∂μb ∂stdGaussian n) =
      ∫ b, ∫ x, 2 * b * g (b ^ 2) * max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n ∂μb :=
    integral_integral_swap hprod_F
  have hswap_G : (∫ y, ∫ b, 2 * b * g (b ^ 2) * max (|y| - b) 0 ^ 2 ∂μb ∂gaussianReal 0 1) =
      ∫ b, ∫ y, 2 * b * g (b ^ 2) * max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1 ∂μb :=
    integral_integral_swap hprod_G
  rw [hswap_F, hswap_G]
  have hint_bF : Integrable (fun b ↦ ∫ x, 2 * b * g (b ^ 2) * max (|eval x F| - b) 0 ^ 2
      ∂stdGaussian n) μb := hprod_F.swap.integral_prod_left
  have hint_bG : Integrable (fun b ↦ ∫ y, 2 * b * g (b ^ 2) * max (|y| - b) 0 ^ 2
      ∂gaussianReal 0 1) μb := hprod_G.swap.integral_prod_left
  rw [← integral_sub hint_bF hint_bG]
  have hpull : (∫ b, ((∫ x, 2 * b * g (b ^ 2) * max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
      (∫ y, 2 * b * g (b ^ 2) * max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1)) ∂μb) =
      ∫ b in Set.Ioc 0 (√R), 2 * b * g (b ^ 2) *
        ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
          (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1)) := by
    refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
    dsimp only
    rw [integral_const_mul, integral_const_mul, ← mul_sub]
  rw [hpull]
  -- Extend `Set.Ioc 0 √R` to `Set.Ioi 0 = Set.Ioc 0 √R ∪ Set.Ioi √R`:
  let Ψ : ℝ → ℝ := fun b ↦ 2 * b * g (b ^ 2) *
    ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
      (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1))
  have hΨ_Ioc : IntegrableOn Ψ (Set.Ioc 0 (√R)) volume := by
    refine (hint_bF.sub hint_bG).congr (Eventually.of_forall fun b ↦ ?_)
    rw [Pi.sub_apply]
    dsimp only [Ψ]
    rw [integral_const_mul, integral_const_mul, ← mul_sub]
  have hΨ_zero : ∀ b ∈ Set.Ioi (√R), Ψ b = 0 := fun b hb ↦ by
    dsimp only [Ψ]
    have hb2 : R ≤ b ^ 2 := by
      rw [← Real.sq_sqrt hR₀.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg R) hb.le 2
    rw [hR _ hb2, mul_zero, zero_mul]
  have hΨ_Ioi : IntegrableOn Ψ (Set.Ioi (√R)) volume := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi (√R))).congr_fun
      (fun b hb ↦ (hΨ_zero b hb).symm) measurableSet_Ioi
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (√R) ∪ Set.Ioi (√R) :=
    (Set.Ioc_union_Ioi_eq_Ioi (Real.sqrt_nonneg R)).symm
  change (∫ b in Set.Ioc 0 (√R), Ψ b) = ∫ b in Set.Ioi 0, Ψ b
  rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hΨ_Ioc hΨ_Ioi,
    setIntegral_eq_zero_of_forall_eq_zero hΨ_zero, add_zero]

/-! ### 3. Main Polarized Squared-Excess Deficit Theorem -/

private lemma sq_add_le_eta {η : ℝ} (hη : 0 < η) (A E : ℝ) :
    (A + E) ^ 2 ≤ (1 + η) * A ^ 2 + (1 + 1 / η) * E ^ 2 := by
  have hsq : 0 ≤ (√η * A - (1 / √η) * E) ^ 2 := sq_nonneg _
  have hlsq : √η ^ 2 = η := Real.sq_sqrt hη.le
  have hlne : √η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  have hexp : (√η * A - (1 / √η) * E) ^ 2 =
      η * A ^ 2 - 2 * A * E + (1 / η) * E ^ 2 := by
    calc
      (√η * A - (1 / √η) * E) ^ 2
        = √η ^ 2 * A ^ 2 - 2 * (√η * (1 / √η)) * A * E + (1 / √η ^ 2) * E ^ 2 := by ring
      _ = _ := by rw [hlsq, mul_one_div_cancel hlne]; ring
  rw [hexp] at hsq
  linarith

set_option maxHeartbeats 600000 in
/-- Polarized squared-excess deficit theorem on Wiener chaos:
for unit-variance `F ∈ ℋ_d` (`d ≥ 1`), `M ∈ ℋ_k` (`1 ≤ k < 2 d`), and any `C²` profile `α`
of polynomial growth with `2 α(x) + x α'(x) - α''(x) = (2 α(0) - α''(0)) + 2 ∫_0^{x²} f(u) du`
(`f` continuous and vanishing on `[R, ∞)` for some `R > 0`),
`(E[M(X) α(F(X))])² ≤ (d / (2 d - k)) · E[M(X)²] · ∫_{0}^{∞} 2 b f(b²)² D_F(b) db`. -/
theorem polarized_excess_le {n d k p_α : ℕ} {F M : MvPolynomial (Fin n) ℝ}
    (hF : WienerChaos d F) (hd : 0 < d) (hv : gaussE n (F ^ 2) = 1)
    (hM : WienerChaos k M) (hk₀ : 0 < k) (hk : k < 2 * d)
    {α α' α'' f : ℝ → ℝ} {C_α R : ℝ}
    (hα' : ∀ x, HasDerivAt α (α' x) x)
    (hα'' : ∀ x, HasDerivAt α' (α'' x) x)
    (hCα : 0 ≤ C_α)
    (hpoly : ∀ x, |α x| ≤ C_α * (1 + x ^ (2 * p_α)) ∧
      |α' x| ≤ C_α * (1 + x ^ (2 * p_α)) ∧
      |α'' x| ≤ C_α * (1 + x ^ (2 * p_α)))
    (hf : Continuous f) (hR₀ : 0 < R) (hR : ∀ s, R ≤ s → f s = 0)
    (hop : ∀ x, 2 * α x + x * α' x - α'' x =
      (2 * α 0 - α'' 0) + 2 * ∫ u in 0..(x ^ 2), f u) :
    (∫ x, eval x M * α (eval x F) ∂stdGaussian n) ^ 2 ≤
      ((d : ℝ) / (2 * (d : ℝ) - (k : ℝ))) * (∫ x, eval x M ^ 2 ∂stdGaussian n) *
        ∫ b in Set.Ioi 0, 2 * b * f (b ^ 2) ^ 2 *
          ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
            (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1)) := by
  have h2dk : 0 < 2 * (d : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < 2 * d := by exact_mod_cast hk
    linarith
  have hX2 : Integrable (fun x ↦ eval x F ^ 2) (stdGaussian n) :=
    (integrable_eval (F ^ 2)).congr (Eventually.of_forall fun x ↦ map_pow _ F 2)
  have hv' : (∫ x, eval x F ^ 2 ∂stdGaussian n) = 1 := by
    simpa only [gaussE_apply, map_pow] using hv
  have hM_zero : (∫ x, eval x M ∂stdGaussian n) = 0 := by
    have he := (gaussE_isGaussianExpectation n).ouL_eq_zero M
    rw [hM.eig, map_neg, neg_eq_zero, gaussE_apply] at he
    simp only [map_mul, map_natCast, integral_const_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hk₀.ne')
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun t ↦ (hα' t).continuousAt
  have hMα_int : Integrable (fun x ↦ eval x M * α (eval x F)) (stdGaussian n) :=
    PolyBoundC1.integrable ⟨hα', hCα, fun x ↦ (hpoly x).1, fun x ↦ (hpoly x).2.1⟩ M F
  -- Prepare extended `f₁`, `J₁` and `f₂ = f₁²`, `J₂`:
  let f₁ := extTest f
  have hf₁_cont : Continuous f₁ := continuous_extTest hf
  have hf₁_R : ∀ s, R ≤ s → f₁ s = 0 := fun _ hs ↦ extTest_eq_zero_of_ge hR₀ hR hs
  obtain ⟨M₁, hM₁0, hb_f₁, hb_J₁⟩ := exists_extTest_bounds hf hR₀ hR
  let J₁ : ℝ → ℝ := fun s ↦ ∫ u in 0..s, f₁ u
  have hJ₁_der (s : ℝ) : HasDerivAt J₁ (f₁ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf₁_cont.intervalIntegrable _ _)
      hf₁_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf₁_cont.continuousAt
  let S₁ := (R + 1) * M₁ + 1
  have hS₁ : 0 < S₁ := by positivity
  let f₂ := extTest (fun u ↦ f u ^ 2)
  have hf_sq_cont : Continuous (fun u ↦ f u ^ 2) := hf.pow 2
  have hf_sq_R : ∀ s, R ≤ s → f s ^ 2 = 0 := fun s hs ↦ by simp [hR s hs]
  have hf₂_cont : Continuous f₂ := continuous_extTest hf_sq_cont
  have hf₂_R : ∀ s, R ≤ s → f₂ s = 0 := fun _ hs ↦ extTest_eq_zero_of_ge hR₀ hf_sq_R hs
  obtain ⟨M₂, _, hb_f₂, hb_J₂⟩ := exists_extTest_bounds hf_sq_cont hR₀ hf_sq_R
  let J₂ : ℝ → ℝ := fun s ↦ ∫ u in 0..s, f₂ u
  have hJ₂_der (s : ℝ) : HasDerivAt J₂ (f₂ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf₂_cont.intervalIntegrable _ _)
      hf₂_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf₂_cont.continuousAt
  have hJ₂_cont : Continuous J₂ := continuous_iff_continuousAt.mpr fun s ↦ (hJ₂_der s).continuousAt
  let S₂ := (R + 1) * M₂ + 1
  have hS₂ : 0 < S₂ := by positivity
  have hJ₁_nonneg (s : ℝ) (hs : 0 ≤ s) : J₁ s = ∫ u in 0..s, f u := by
    dsimp only [J₁, f₁]
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ extTest_of_nonneg f hu.1.le
  have hJ₂_nonneg (s : ℝ) (hs : 0 ≤ s) : J₂ s = ∫ u in 0..s, f u ^ 2 := by
    dsimp only [J₂, f₂]
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
      extTest_of_nonneg (fun w ↦ f w ^ 2) hu.1.le
  have hsmooth_sq (s : ℝ) (hs : 0 ≤ s) : (smooth f₁ s) ^ 2 ≤ smooth f₂ s := by
    refine (smooth_sq_le hf₁_cont hb_f₁ s).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hsz : 0 ≤ s + z ^ 2 := by positivity
    dsimp only [f₁, f₂]
    rw [extTest_of_nonneg f hsz, extTest_of_nonneg (fun w ↦ f w ^ 2) hsz]
  let I_α := ∫ x, eval x M * α (eval x F) ∂stdGaussian n
  let U := (∫ x, eval x M ^ 2 ∂stdGaussian n) / (2 * (d : ℝ) - (k : ℝ))
  have hU0 : 0 ≤ U := div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) h2dk.le
  let M_L1 := ∫ x, |eval x M| ∂stdGaussian n
  let I_exc := ∫ b in Set.Ioi 0, 2 * b * f (b ^ 2) ^ 2 *
    ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) -
      (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1))
  have htarget_eq : ((d : ℝ) / (2 * (d : ℝ) - (k : ℝ))) *
      (∫ x, eval x M ^ 2 ∂stdGaussian n) * I_exc = (d : ℝ) * U * I_exc := by
    unfold U; ring
  change I_α ^ 2 ≤ _
  rw [htarget_eq]
  -- Step 1: For fixed `η > 0` and `δ > 0`, bound `I_α ^ 2`:
  have hstep_η : ∀ η : ℝ, 0 < η → I_α ^ 2 ≤ (1 + η) ^ 2 * ((d : ℝ) * U * I_exc) := by
    intro η hη
    have hstep_δ : ∀ δ : ℝ, 0 < δ →
        I_α ^ 2 ≤ (1 + η) * (U * ((1 + 1 / η) * 2 * δ ^ 2 * phaseRegularized d F 1 +
          (1 + η) * (d : ℝ) * I_exc)) + (1 + 1 / η) * (5 * δ * M_L1) ^ 2 := by
      intro δ hδ
      -- Approximate `J₁ / S₁`, `f₁ / S₁` with tolerance `δ / S₁`:
      have hJ₁_sc : ∀ s, HasDerivAt (fun t ↦ J₁ t / S₁) (f₁ s / S₁) s :=
        fun s ↦ (hJ₁_der s).div_const S₁
      have hf₁_sc_b : ∀ s, |f₁ s / S₁| ≤ M₁ / S₁ := fun s ↦ by
        rw [abs_div, abs_of_pos hS₁]
        exact div_le_div_of_nonneg_right (hb_f₁ s) hS₁.le
      have hJ₁_sc_b : ∀ s, |J₁ s / S₁| ≤ 1 := fun s ↦ by
        rw [abs_div, abs_of_pos hS₁]
        exact div_le_one_of_le₀ ((hb_J₁ s).trans (by linarith)) hS₁.le
      have hf₁_sc_R : ∀ s, R ≤ s → f₁ s / S₁ = 0 := fun s hs ↦ by simp [hf₁_R s hs]
      obtain ⟨m₁, c₀, a, ha, hc₀_bump, hc₀_mk⟩ :=
        approximate_meanKernel_twoSided hJ₁_sc (hf₁_cont.div_const S₁) hf₁_sc_b hJ₁_sc_b
          hf₁_sc_R (div_pos hδ hS₁)
      let c : Fin m₁ → ℝ := fun i ↦ S₁ * c₀ i
      have hc_bump : ∀ s : ℝ, 0 ≤ s →
          |(∑ i, c i * bump (a i) s) - smooth f₁ s| ≤ δ * bump 1 s := by
        intro s hs
        have hsm : smooth (fun t ↦ f₁ t / S₁) s = smooth f₁ s / S₁ := by
          unfold smooth; exact integral_div S₁ _
        have h0 := hc₀_bump s hs
        rw [hsm] at h0
        have heq_s : (∑ i, c i * bump (a i) s) - smooth f₁ s =
            S₁ * ((∑ i, c₀ i * bump (a i) s) - smooth f₁ s / S₁) := by
          dsimp only [c]
          rw [mul_sub, Finset.mul_sum, mul_div_cancel₀ _ hS₁.ne']
          refine congrArg (· - smooth f₁ s) (Finset.sum_congr rfl fun i _ ↦ by ring)
        rw [heq_s, abs_mul, abs_of_pos hS₁, abs_of_nonneg h0.1]
        have hmul := mul_le_mul_of_nonneg_left h0.2 hS₁.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hS₁.ne'] at hmul
      have hc_mk : ∀ t : ℝ,
          |(∑ i, c i * meanKernel (a i) t) - (J₁ (t ^ 2) - smooth J₁ 0)| ≤ 5 * δ := by
        intro t
        have hsm0 : smooth (fun u ↦ J₁ u / S₁) 0 = smooth J₁ 0 / S₁ := by
          unfold smooth; exact integral_div S₁ _
        have ht0 := hc₀_mk t
        rw [hsm0] at ht0
        have heq_t : (∑ i, c i * meanKernel (a i) t) - (J₁ (t ^ 2) - smooth J₁ 0) =
            S₁ * ((∑ i, c₀ i * meanKernel (a i) t) - (J₁ (t ^ 2) / S₁ - smooth J₁ 0 / S₁)) := by
          dsimp only [c]
          rw [mul_sub, mul_sub, Finset.mul_sum, mul_div_cancel₀ _ hS₁.ne',
            mul_div_cancel₀ _ hS₁.ne']
          refine congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ by ring)
        rw [heq_t, abs_mul, abs_of_pos hS₁]
        have hmul := mul_le_mul_of_nonneg_left ht0 hS₁.le
        have h5 : S₁ * (5 * (δ / S₁)) = 5 * δ := by field_simp [hS₁.ne']
        rwa [h5] at hmul
      -- Apply `mehler_resolvent_le` to `u(x) = (∑ c_i phi_{a_i}(x)) - (α(x) - C_const)`:
      let C_const := α 0 - α'' 0 / 2 + smooth J₁ 0
      let u : ℝ → ℝ := fun x ↦ (∑ i, c i * phi (a i) x) - (α x - C_const)
      let u' : ℝ → ℝ := fun x ↦ (∑ i, c i * slope (a i) x) - α' x
      let u'' : ℝ → ℝ := fun x ↦
        (∑ i, c i * ∫ y, second (a i) x y ∂gaussianReal 0 1) - α'' x
      have hu' (x : ℝ) : HasDerivAt u (u' x) x :=
        (HasDerivAt.fun_sum fun i _ ↦ (diff_phi (ha i) x).const_mul (c i)).sub
          ((hα' x).sub_const C_const)
      have hu'' (x : ℝ) : HasDerivAt u' (u'' x) x :=
        (HasDerivAt.fun_sum fun i _ ↦ (diff_slope (ha i) x).const_mul (c i)).sub (hα'' x)
      let K_sum := ∑ i, |c i| * (1 + 2 * (1 + 1 / a i) * 2 + 10 * (1 / a i) * 2)
      have hK_sum0 : 0 ≤ K_sum := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (abs_nonneg _) (by have := ha i; positivity)
      let C_tot := K_sum + C_α + |C_const|
      have hC_tot0 : 0 ≤ C_tot := by positivity
      have hu_poly (x : ℝ) : |u x| ≤ C_tot * (1 + x ^ (2 * p_α)) ∧
          |u' x| ≤ C_tot * (1 + x ^ (2 * p_α)) ∧
          |u'' x| ≤ C_tot * (1 + x ^ (2 * p_α)) := by
        have h1x : 1 ≤ 1 + x ^ (2 * p_α) :=
          le_add_of_nonneg_right (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) p_α)
        have hsum0 : |∑ i, c i * phi (a i) x| ≤ K_sum := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_phi_le_one (ha i) x).trans ?_) (abs_nonneg _)
          have := ha i; linarith [show 0 ≤ 2 * (1 + 1 / a i) * 2 + 10 * (1 / a i) * 2 by positivity]
        have hsum1 : |∑ i, c i * slope (a i) x| ≤ K_sum := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_slope_le (ha i) x).trans ?_) (abs_nonneg _)
          have := ha i; linarith [show 0 ≤ 10 * (1 / a i) * 2 by positivity]
        have hsum2 : |∑ i, c i * ∫ y, second (a i) x y ∂gaussianReal 0 1| ≤ K_sum := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_deriv_slope_le (ha i) x).trans ?_) (abs_nonneg _)
          have := ha i; linarith [show 0 ≤ 1 + 2 * (1 + 1 / a i) * 2 by positivity]
        obtain ⟨hp0, hp1, hp2⟩ := hpoly x
        refine ⟨?_, ?_, ?_⟩
        · have hsub : |u x| ≤ |∑ i, c i * phi (a i) x| + (|α x| + |C_const|) :=
            (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
          calc
            |u x| ≤ K_sum + (C_α * (1 + x ^ (2 * p_α)) + |C_const|) :=
              hsub.trans (add_le_add hsum0 (add_le_add hp0 le_rfl))
            _ ≤ K_sum * (1 + x ^ (2 * p_α)) + C_α * (1 + x ^ (2 * p_α)) +
                |C_const| * (1 + x ^ (2 * p_α)) := by
              nlinarith [abs_nonneg C_const]
            _ = C_tot * (1 + x ^ (2 * p_α)) := by unfold C_tot; ring
        · calc
            |u' x| ≤ |∑ i, c i * slope (a i) x| + |α' x| := abs_sub _ _
            _ ≤ K_sum + C_α * (1 + x ^ (2 * p_α)) := add_le_add hsum1 hp1
            _ ≤ C_tot * (1 + x ^ (2 * p_α)) := by unfold C_tot; nlinarith [abs_nonneg C_const]
        · calc
            |u'' x| ≤ |∑ i, c i * ∫ y, second (a i) x y ∂gaussianReal 0 1| + |α'' x| := abs_sub _ _
            _ ≤ K_sum + C_α * (1 + x ^ (2 * p_α)) := add_le_add hsum2 hp2
            _ ≤ C_tot * (1 + x ^ (2 * p_α)) := by unfold C_tot; nlinarith [abs_nonneg C_const]
      have hu_op (x : ℝ) : |2 * u x + x * u' x - u'' x| ≤ 10 * δ := by
        have hphi_op : 2 * (∑ i, c i * phi (a i) x) + x * (∑ i, c i * slope (a i) x) -
            (∑ i, c i * ∫ y, second (a i) x y ∂gaussianReal 0 1) =
            2 * ∑ i, c i * meanKernel (a i) x := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          linear_combination c i * cancel (ha i) x
        have hα_op : 2 * (α x - C_const) + x * α' x - α'' x =
            2 * (J₁ (x ^ 2) - smooth J₁ 0) := by
          have h1 : 2 * (α x - C_const) + x * α' x - α'' x =
              (2 * α x + x * α' x - α'' x) - 2 * C_const := by ring
          rw [h1, hop x, ← hJ₁_nonneg (x ^ 2) (sq_nonneg x)]
          unfold C_const
          ring
        have hdiff : 2 * u x + x * u' x - u'' x =
            2 * ((∑ i, c i * meanKernel (a i) x) - (J₁ (x ^ 2) - smooth J₁ 0)) := by
          dsimp only [u, u', u'']
          linarith [hphi_op, hα_op]
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hc_mk x]
      have hu_sup (x : ℝ) : |u x| ≤ 5 * δ := by
        have h := mehler_resolvent_le hu' hu'' hC_tot0 hu_poly hu_op x
        linarith
      -- Relate `I_α` to `I_approx`:
      let I_approx := ∫ x, eval x M * (∑ i, c i * phi (a i) (eval x F)) ∂stdGaussian n
      have hMphi_int : Integrable (fun x ↦ eval x M * (∑ i, c i * phi (a i) (eval x F)))
          (stdGaussian n) := by
        refine ((integrable_eval M).abs.mul_const K_sum).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
        · have hm_c := MvPolynomial.continuous_eval M
          have hf_c := MvPolynomial.continuous_eval F
          have hsum_c : Continuous (fun t ↦ ∑ i, c i * phi (a i) t) :=
            continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_phi (ha i))
          exact (hm_c.mul (hsum_c.comp hf_c)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_phi_le_one (ha i) _).trans ?_) (abs_nonneg _)
          have := ha i; linarith [show 0 ≤ 2 * (1 + 1 / a i) * 2 + 10 * (1 / a i) * 2 by positivity]
      have hI_diff : |I_approx - I_α| ≤ 5 * δ * M_L1 := by
        have hMC_zero : (∫ x, eval x M * C_const ∂stdGaussian n) = 0 := by
          rw [integral_mul_const, hM_zero, zero_mul]
        have hα_shift : I_α = ∫ x, eval x M * (α (eval x F) - C_const) ∂stdGaussian n := by
          unfold I_α
          have hfn : (fun x ↦ eval x M * (α (eval x F) - C_const)) =
              fun x ↦ eval x M * α (eval x F) - eval x M * C_const := by
            ext x; ring
          rw [hfn, integral_sub hMα_int ((integrable_eval M).mul_const C_const),
            hMC_zero, sub_zero]
        have hsub_eq : I_approx - I_α = ∫ x, eval x M * u (eval x F) ∂stdGaussian n := by
          rw [hα_shift]
          unfold I_approx
          have hMαC_int : Integrable (fun x ↦ eval x M * (α (eval x F) - C_const)) (stdGaussian n) :=
            (hMα_int.sub' ((integrable_eval M).mul_const C_const)).congr
              (Eventually.of_forall fun x ↦ by ring)
          rw [← integral_sub hMphi_int hMαC_int]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [u]; ring)
        rw [hsub_eq]
        have hl : ‖∫ x, eval x M * u (eval x F) ∂stdGaussian n‖ ≤
            ∫ x, |eval x M| * (5 * δ) ∂stdGaussian n := by
          refine norm_integral_le_of_norm_le ((integrable_eval M).abs.mul_const (5 * δ))
            (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hu_sup _) (abs_nonneg _)
        rw [Real.norm_eq_abs, integral_mul_const] at hl
        exact hl.trans_eq (by unfold M_L1; ring)
      have hIα_sq : I_α ^ 2 ≤ (1 + η) * I_approx ^ 2 + (1 + 1 / η) * (5 * δ * M_L1) ^ 2 := by
        rw [show I_α = I_approx + (I_α - I_approx) by ring]
        refine (sq_add_le_eta hη I_approx (I_α - I_approx)).trans (add_le_add le_rfl ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sq_abs (I_α - I_approx), abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) hI_diff 2
      -- Step 2: Bound `I_approx ^ 2` for every `ε > 0` and pass `ε → 0⁺`:
      have hstep_ε : ∀ ε : ℝ, 0 < ε →
          I_approx ^ 2 ≤ U * ((1 + 1 / η) * 2 * δ ^ 2 * phaseRegularized d F 1 +
            (1 + η) * (d : ℝ) * (I_exc + 20 * ε)) := by
        intro ε hε
        have hJ₂_sc : ∀ s, HasDerivAt (fun t ↦ J₂ t / S₂) (f₂ s / S₂) s :=
          fun s ↦ (hJ₂_der s).div_const S₂
        have hf₂_sc_b : ∀ s, |f₂ s / S₂| ≤ M₂ / S₂ := fun s ↦ by
          rw [abs_div, abs_of_pos hS₂]
          exact div_le_div_of_nonneg_right (hb_f₂ s) hS₂.le
        have hJ₂_sc_b : ∀ s, |J₂ s / S₂| ≤ 1 := fun s ↦ by
          rw [abs_div, abs_of_pos hS₂]
          exact div_le_one_of_le₀ ((hb_J₂ s).trans (by linarith)) hS₂.le
        have hf₂_sc_R : ∀ s, R ≤ s → f₂ s / S₂ = 0 := fun s hs ↦ by simp [hf₂_R s hs]
        obtain ⟨m₂, b_raw, e₀, he₀, hb_raw_bump, hb_raw_mk⟩ :=
          approximate_meanKernel hJ₂_sc (hf₂_cont.div_const S₂) hf₂_sc_b hJ₂_sc_b
            hf₂_sc_R (div_pos hε hS₂)
        let b₀ : Fin m₂ → ℝ := fun j ↦ S₂ * b_raw j
        have hb₀_bump : ∀ s : ℝ, 0 ≤ s → smooth f₂ s ≤ ∑ j, b₀ j * bump (e₀ j) s := by
          intro s hs
          have hsm : smooth (fun t ↦ f₂ t / S₂) s = smooth f₂ s / S₂ := by
            unfold smooth; exact integral_div S₂ _
          have h0 := hb_raw_bump s hs
          rw [hsm] at h0
          have hmul := mul_le_mul_of_nonneg_left h0 hS₂.le
          rw [mul_div_cancel₀ _ hS₂.ne', Finset.mul_sum] at hmul
          exact hmul.trans_eq (Finset.sum_congr rfl fun j _ ↦ by dsimp only [b₀]; ring)
        have hb₀_mk : ∀ t : ℝ,
            |(∑ j, b₀ j * meanKernel (e₀ j) t) - (J₂ (t ^ 2) - smooth J₂ 0)| ≤ 5 * ε := by
          intro t
          have hsm0 : smooth (fun u ↦ J₂ u / S₂) 0 = smooth J₂ 0 / S₂ := by
            unfold smooth; exact integral_div S₂ _
          have ht0 := hb_raw_mk t
          rw [hsm0] at ht0
          have heq_t : (∑ j, b₀ j * meanKernel (e₀ j) t) - (J₂ (t ^ 2) - smooth J₂ 0) =
              S₂ * ((∑ j, b_raw j * meanKernel (e₀ j) t) - (J₂ (t ^ 2) / S₂ - smooth J₂ 0 / S₂)) := by
            dsimp only [b₀]
            rw [mul_sub, mul_sub, Finset.mul_sum, mul_div_cancel₀ _ hS₂.ne',
              mul_div_cancel₀ _ hS₂.ne']
            refine congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ by ring)
          rw [heq_t, abs_mul, abs_of_pos hS₂]
          have hmul := mul_le_mul_of_nonneg_left ht0 hS₂.le
          have h5 : S₂ * (5 * (ε / S₂)) = 5 * ε := by field_simp [hS₂.ne']
          rwa [h5] at hmul
        -- Combine into `m₂ + 1` bumps majorizing `(∑ c_i bump(a_i, s)) ^ 2`:
        let b_ext : Fin (m₂ + 1) → ℝ :=
          Fin.cons ((1 + 1 / η) * 2 * δ ^ 2) (fun j ↦ (1 + η) * b₀ j)
        let e_ext : Fin (m₂ + 1) → ℝ := Fin.cons 1 e₀
        have he_ext : ∀ j, 0 < e_ext j := fun j ↦ Fin.cases one_pos he₀ j
        have hmaj : ∀ s : ℝ, 0 ≤ s →
            (∑ i, c i * bump (a i) s) ^ 2 ≤ ∑ j, b_ext j * bump (e_ext j) s := by
          intro s hs
          have hsplit : ∑ i, c i * bump (a i) s =
              smooth f₁ s + ((∑ i, c i * bump (a i) s) - smooth f₁ s) := by ring
          rw [hsplit]
          have h1 := sq_add_le_eta hη (smooth f₁ s) ((∑ i, c i * bump (a i) s) - smooth f₁ s)
          have hA : (smooth f₁ s) ^ 2 ≤ ∑ j, b₀ j * bump (e₀ j) s :=
            (hsmooth_sq s hs).trans (hb₀_bump s hs)
          have hbmp1_le : bump 1 s ≤ 2 := by
            unfold bump
            rw [one_pow, mul_one]
            exact div_le_self (by norm_num) (one_le_pow₀ (by linarith))
          have hbmp1_0 : 0 ≤ bump 1 s := by unfold bump; positivity
          have hE : ((∑ i, c i * bump (a i) s) - smooth f₁ s) ^ 2 ≤ 2 * δ ^ 2 * bump 1 s := by
            rw [← sq_abs ((∑ i, c i * bump (a i) s) - smooth f₁ s)]
            calc
              |(∑ i, c i * bump (a i) s) - smooth f₁ s| ^ 2
                ≤ (δ * bump 1 s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hc_bump s hs) 2
              _ = δ ^ 2 * bump 1 s * bump 1 s := by ring
              _ ≤ δ ^ 2 * bump 1 s * 2 :=
                  mul_le_mul_of_nonneg_left hbmp1_le (mul_nonneg (sq_nonneg δ) hbmp1_0)
              _ = 2 * δ ^ 2 * bump 1 s := by ring
          rw [Fin.sum_univ_succ]
          simp only [b_ext, e_ext, Fin.cons_zero, Fin.cons_succ]
          have hsum_eta : ∑ j, (1 + η) * b₀ j * bump (e₀ j) s =
              (1 + η) * ∑ j, b₀ j * bump (e₀ j) s := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum_eta]
          have hA' : (1 + η) * (smooth f₁ s) ^ 2 ≤ (1 + η) * ∑ j, b₀ j * bump (e₀ j) s :=
            mul_le_mul_of_nonneg_left hA (by positivity)
          have hE' : (1 + 1 / η) * ((∑ i, c i * bump (a i) s) - smooth f₁ s) ^ 2 ≤
              (1 + 1 / η) * 2 * δ ^ 2 * bump 1 s := by
            calc
              (1 + 1 / η) * ((∑ i, c i * bump (a i) s) - smooth f₁ s) ^ 2
                ≤ (1 + 1 / η) * (2 * δ ^ 2 * bump 1 s) :=
                  mul_le_mul_of_nonneg_left hE (by positivity)
              _ = (1 + 1 / η) * 2 * δ ^ 2 * bump 1 s := by ring
          linarith
        have hph := polarized_phase_le hF hd hM hk c a ha b_ext e_ext he_ext hmaj
        change I_approx ^ 2 ≤ U * ∑ j, b_ext j * phaseRegularized d F (e_ext j) at hph
        rw [Fin.sum_univ_succ] at hph
        simp only [b_ext, e_ext, Fin.cons_zero, Fin.cons_succ] at hph
        have hph_pull : ∑ j, (1 + η) * b₀ j * phaseRegularized d F (e₀ j) =
            (1 + η) * ∑ j, b₀ j * phaseRegularized d F (e₀ j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hph_pull] at hph
        -- Bound `∑ j, b₀ j * phaseRegularized d F (e₀ j)` via `B_sum_approx`:
        let L₀ := ∑ j, b₀ j * B (e₀ j) 0
        let C₂ := smooth J₂ 0
        let obs : ℝ → ℝ := fun x ↦ (∑ j, b₀ j * B (e₀ j) x) - L₀ + C₂ * x ^ 2
        have hi_F (j : Fin m₂) (_ : j ∈ Finset.univ) := (phase_eq_B hF (he₀ j)).1.const_mul (b₀ j)
        have hi_G (j : Fin m₂) (_ : j ∈ Finset.univ) := (normal_B (he₀ j)).1.const_mul (b₀ j)
        have hobs_F : Integrable (fun x ↦ obs (eval x F)) (stdGaussian n) :=
          ((integrable_finsetSum _ hi_F).sub' (integrable_const L₀)).add (hX2.const_mul C₂)
        have hobs_G : Integrable obs (gaussianReal 0 1) :=
          ((integrable_finsetSum _ hi_G).sub' (integrable_const L₀)).add
            (normal_sq_integrable.const_mul C₂)
        have hobs_diff : ∑ j, b₀ j * phaseRegularized d F (e₀ j) =
            (d : ℝ) * ((∫ x, obs (eval x F) ∂stdGaussian n) -
              (∫ y, obs y ∂gaussianReal 0 1)) := by
          have hexp_F : (∫ x, obs (eval x F) ∂stdGaussian n) =
              (∑ j, b₀ j * ∫ x, B (e₀ j) (eval x F) ∂stdGaussian n) - L₀ + C₂ := by
            dsimp only [obs]
            rw [integral_add ((integrable_finsetSum _ hi_F).sub' (integrable_const L₀))
              (hX2.const_mul C₂),
              integral_sub (integrable_finsetSum _ hi_F) (integrable_const L₀),
              integral_finsetSum _ hi_F]
            simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hv', mul_one]
          have hexp_G : (∫ y, obs y ∂gaussianReal 0 1) = -L₀ + C₂ := by
            dsimp only [obs]
            rw [integral_add ((integrable_finsetSum _ hi_G).sub' (integrable_const L₀))
              (normal_sq_integrable.const_mul C₂),
              integral_sub (integrable_finsetSum _ hi_G) (integrable_const L₀),
              integral_finsetSum _ hi_G]
            simp only [integral_const_mul, integral_const, probReal_univ, one_smul,
              normal_second, mul_one, fun j ↦ (normal_B (he₀ j)).2, mul_zero,
              Finset.sum_const_zero, zero_sub]
          rw [hexp_F, hexp_G]
          have hsub : (∑ j, b₀ j * ∫ x, B (e₀ j) (eval x F) ∂stdGaussian n) - L₀ + C₂ - (-L₀ + C₂) =
              ∑ j, b₀ j * ∫ x, B (e₀ j) (eval x F) ∂stdGaussian n := by ring
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(phase_eq_B hF (he₀ j)).2]
          ring
        have herr (x : ℝ) :
            |obs x - 2 * (∫ t in 0..|x|, (|x| - t) * (∫ w in 0..(t ^ 2), f w ^ 2))| ≤
              10 * ε * x ^ 2 := by
          have happrox := B_sum_approx he₀ hJ₂_cont hε hb₀_mk x
          have hJ₂_eq : (∫ t in 0..|x|, (|x| - t) * J₂ (t ^ 2)) =
              ∫ t in 0..|x|, (|x| - t) * (∫ w in 0..(t ^ 2), f w ^ 2) :=
            intervalIntegral.integral_congr fun t _ ↦ by
              rw [hJ₂_nonneg (t ^ 2) (sq_nonneg t)]
          rwa [hJ₂_eq] at happrox
        let T_prim : ℝ → ℝ := fun x ↦
          2 * ∫ t in 0..|x|, (|x| - t) * (∫ w in 0..(t ^ 2), f w ^ 2)
        have hT_cont : Continuous T_prim := by
          let K₁ : ℝ → ℝ := fun r ↦ ∫ t in 0..r, J₂ (t ^ 2)
          let K₂ : ℝ → ℝ := fun r ↦ ∫ t in 0..r, t * J₂ (t ^ 2)
          have hg1 : Continuous (fun t : ℝ ↦ J₂ (t ^ 2)) := hJ₂_cont.comp (continuous_pow 2)
          have hg2 : Continuous (fun t : ℝ ↦ t * J₂ (t ^ 2)) := continuous_id'.mul hg1
          have hK₁ : Continuous K₁ := continuous_iff_continuousAt.mpr fun r ↦
            (intervalIntegral.integral_hasDerivAt_right (hg1.intervalIntegrable _ _)
              hg1.stronglyMeasurable.stronglyMeasurableAtFilter hg1.continuousAt).continuousAt
          have hK₂ : Continuous K₂ := continuous_iff_continuousAt.mpr fun r ↦
            (intervalIntegral.integral_hasDerivAt_right (hg2.intervalIntegrable _ _)
              hg2.stronglyMeasurable.stronglyMeasurableAtFilter hg2.continuousAt).continuousAt
          have heq : T_prim = fun x ↦ 2 * (|x| * K₁ |x| - K₂ |x|) := by
            ext x
            have h1 : (∫ t in 0..|x|, (|x| - t) * (∫ w in 0..(t ^ 2), f w ^ 2)) =
                ∫ t in 0..|x|, (|x| * J₂ (t ^ 2) - t * J₂ (t ^ 2)) :=
              intervalIntegral.integral_congr fun t _ ↦ by
                rw [hJ₂_nonneg (t ^ 2) (sq_nonneg t)]; ring
            dsimp only [T_prim, K₁, K₂]
            rw [h1, intervalIntegral.integral_sub
              ((hg1.const_mul |x|).intervalIntegrable _ _) (hg2.intervalIntegrable _ _),
              intervalIntegral.integral_const_mul]
          rw [heq]
          fun_prop
        have hT_le (y : ℝ) : ‖T_prim y‖ ≤ 2 * (R + 1) * M₂ * y ^ 2 := by
          rw [Real.norm_eq_abs]
          have heq : T_prim y = 2 * ∫ t in 0..|y|, (|y| - t) * J₂ (t ^ 2) :=
            congrArg (2 * ·) (intervalIntegral.integral_congr fun t _ ↦
              (congrArg ((|y| - t) * ·) (hJ₂_nonneg (t ^ 2) (sq_nonneg t))).symm)
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hl := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := |y|)
            (f := fun t ↦ (|y| - t) * J₂ (t ^ 2)) (C := |y| * ((R + 1) * M₂))
            (fun t ht ↦ by
              rw [Set.uIoc_of_le (abs_nonneg _)] at ht
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
              exact mul_le_mul (sub_le_self _ ht.1.le) (hb_J₂ _) (abs_nonneg _)
                (abs_nonneg _))
          rw [Real.norm_eq_abs, sub_zero, abs_abs] at hl
          refine (mul_le_mul_of_nonneg_left hl zero_le_two).trans_eq ?_
          rw [← sq_abs y]; ring
        have hTF_int : Integrable (fun x ↦ T_prim (eval x F)) (stdGaussian n) :=
          (hX2.const_mul (2 * (R + 1) * M₂)).mono'
            (hT_cont.comp (MvPolynomial.continuous_eval F)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ hT_le (eval x F))
        have hTG_int : Integrable T_prim (gaussianReal 0 1) :=
          (normal_sq_integrable.const_mul (2 * (R + 1) * M₂)).mono'
            hT_cont.aestronglyMeasurable (Eventually.of_forall hT_le)
        have hle_F : (∫ x, obs (eval x F) ∂stdGaussian n) ≤
            (∫ x, T_prim (eval x F) ∂stdGaussian n) + 10 * ε := by
          have hTF_eps : Integrable (fun x ↦ T_prim (eval x F) + 10 * ε * eval x F ^ 2)
              (stdGaussian n) := hTF_int.add (hX2.const_mul (10 * ε))
          have h1 := integral_mono hobs_F hTF_eps fun x ↦ by
            have hx := (abs_le.mp (herr (eval x F))).2
            change obs (eval x F) ≤ T_prim (eval x F) + 10 * ε * eval x F ^ 2
            dsimp only [T_prim]
            linarith
          rwa [integral_add hTF_int (hX2.const_mul (10 * ε)), integral_const_mul (10 * ε),
            hv', mul_one] at h1
        have hle_G : (∫ y, T_prim y ∂gaussianReal 0 1) - 10 * ε ≤
            ∫ y, obs y ∂gaussianReal 0 1 := by
          have hTG_eps : Integrable (fun y ↦ T_prim y - 10 * ε * y ^ 2) (gaussianReal 0 1) :=
            hTG_int.sub' (normal_sq_integrable.const_mul (10 * ε))
          have h1 := integral_mono hTG_eps hobs_G fun y ↦ by
            have hy := (abs_le.mp (herr y)).1
            change T_prim y - 10 * ε * y ^ 2 ≤ obs y
            dsimp only [T_prim]
            linarith
          rwa [integral_sub hTG_int (normal_sq_integrable.const_mul (10 * ε)),
            integral_const_mul (10 * ε), normal_second, mul_one] at h1
        have hswap := excess_expectation_swap F hf_sq_cont hR₀ hf_sq_R
        change (∫ x, T_prim (eval x F) ∂stdGaussian n) - (∫ y, T_prim y ∂gaussianReal 0 1) = I_exc
          at hswap
        have hph_le : ∑ j, b₀ j * phaseRegularized d F (e₀ j) ≤ (d : ℝ) * (I_exc + 20 * ε) := by
          rw [hobs_diff]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          linarith [hle_F, hle_G, hswap]
        refine hph.trans (mul_le_mul_of_nonneg_left ?_ hU0)
        have hph_le' : (1 + η) * ∑ j, b₀ j * phaseRegularized d F (e₀ j) ≤
            (1 + η) * ((d : ℝ) * (I_exc + 20 * ε)) :=
          mul_le_mul_of_nonneg_left hph_le (by positivity)
        linarith
      -- Pass `ε → 0⁺`:
      have hI_approx_le : I_approx ^ 2 ≤
          U * ((1 + 1 / η) * 2 * δ ^ 2 * phaseRegularized d F 1 +
            (1 + η) * (d : ℝ) * I_exc) := by
        have hlim_ε : Tendsto (fun ε : ℝ ↦
            U * ((1 + 1 / η) * 2 * δ ^ 2 * phaseRegularized d F 1 +
              (1 + η) * (d : ℝ) * (I_exc + 20 * ε)))
            (𝓝[>] 0)
            (𝓝 (U * ((1 + 1 / η) * 2 * δ ^ 2 * phaseRegularized d F 1 +
              (1 + η) * (d : ℝ) * I_exc))) := by
          have hc : Continuous (fun ε : ℝ ↦
              U * ((1 + 1 / η) * 2 * δ ^ 2 * phaseRegularized d F 1 +
                (1 + η) * (d : ℝ) * (I_exc + 20 * ε))) := by fun_prop
          simpa only [mul_zero, add_zero] using
            hc.continuousAt (x := 0).tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim_ε ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact hstep_ε ε hε
      refine hIα_sq.trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_of_nonneg_left hI_approx_le (by positivity)
    -- Pass `δ → 0⁺`:
    have hlim_δ : Tendsto (fun δ : ℝ ↦
        (1 + η) * (U * ((1 + 1 / η) * 2 * δ ^ 2 * phaseRegularized d F 1 +
          (1 + η) * (d : ℝ) * I_exc)) + (1 + 1 / η) * (5 * δ * M_L1) ^ 2)
        (𝓝[>] 0)
        (𝓝 ((1 + η) ^ 2 * ((d : ℝ) * U * I_exc))) := by
      have hc : Continuous (fun δ : ℝ ↦
          (1 + η) * (U * ((1 + 1 / η) * 2 * δ ^ 2 * phaseRegularized d F 1 +
            (1 + η) * (d : ℝ) * I_exc)) + (1 + 1 / η) * (5 * δ * M_L1) ^ 2) := by fun_prop
      have h0_eq : (1 + η) * (U * ((1 + 1 / η) * 2 * (0 : ℝ) ^ 2 * phaseRegularized d F 1 +
          (1 + η) * (d : ℝ) * I_exc)) + (1 + 1 / η) * (5 * (0 : ℝ) * M_L1) ^ 2 =
          (1 + η) ^ 2 * ((d : ℝ) * U * I_exc) := by ring
      have ht := hc.continuousAt (x := 0).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h0_eq] at ht
    refine ge_of_tendsto hlim_δ ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hstep_δ δ hδ
  -- Pass `η → 0⁺`:
  have hlim_η : Tendsto (fun η : ℝ ↦ (1 + η) ^ 2 * ((d : ℝ) * U * I_exc))
      (𝓝[>] 0) (𝓝 ((d : ℝ) * U * I_exc)) := by
    have hc : Continuous (fun η : ℝ ↦ (1 + η) ^ 2 * ((d : ℝ) * U * I_exc)) := by fun_prop
    have h0_eq : (1 + (0 : ℝ)) ^ 2 * ((d : ℝ) * U * I_exc) = (d : ℝ) * U * I_exc := by ring
    have ht := hc.continuousAt (x := 0).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0_eq] at ht
  refine ge_of_tendsto hlim_η ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact hstep_η η hη

/-- Deriving the `C²` integral identity `2 α + x α' - α'' = (2 α(0) - α''(0)) + 2 ∫_0^{x²} f`
from the `C³` differential-inverse equation `3 α'(x) + x α''(x) - α'''(x) = 4 x f(x²)`. -/
theorem polarized_op_of_deriv3 {α α' α'' α''' f : ℝ → ℝ}
    (hα' : ∀ x, HasDerivAt α (α' x) x)
    (hα'' : ∀ x, HasDerivAt α' (α'' x) x)
    (hα''' : ∀ x, HasDerivAt α'' (α''' x) x)
    (hf : Continuous f)
    (h3 : ∀ x, 3 * α' x + x * α'' x - α''' x = 4 * x * f (x ^ 2))
    (x : ℝ) :
    2 * α x + x * α' x - α'' x = (2 * α 0 - α'' 0) + 2 * ∫ u in 0..(x ^ 2), f u := by
  let W : ℝ → ℝ := fun t ↦ (2 * α t + t * α' t - α'' t) - 2 * ∫ u in 0..(t ^ 2), f u
  have hJ_der (s : ℝ) : HasDerivAt (fun r ↦ ∫ u in 0..r, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hW_der (t : ℝ) : HasDerivAt W 0 t := by
    have h1 : HasDerivAt (fun r ↦ 2 * α r + r * α' r - α'' r)
        (3 * α' t + t * α'' t - α''' t) t := by
      refine ((((hα' t).const_mul 2).add ((hasDerivAt_id' t).mul (hα'' t))).sub
        (hα''' t)).congr_deriv ?_
      simp only [one_mul]
      ring
    have h2 : HasDerivAt (fun r ↦ 2 * ∫ u in 0..(r ^ 2), f u) (4 * t * f (t ^ 2)) t := by
      refine (((hJ_der (t ^ 2)).comp t (hasDerivAt_pow 2 t)).const_mul 2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    refine (h1.sub h2).congr_deriv ?_
    linarith [h3 t]
  have hW_const : W x = W 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hW_der t).differentiableAt)
      (fun t ↦ (hW_der t).deriv) x 0
  dsimp only [W] at hW_const
  simp only [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
    intervalIntegral.integral_same, mul_zero, sub_zero] at hW_const
  linarith

end Chaos.Core.Moments
