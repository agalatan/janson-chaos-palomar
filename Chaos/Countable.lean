module

public import Chaos.Core.CountableStrict
public import Chaos.IsotropicMoments
public import Chaos.VectorIsotropic

@[expose] public section

/-!
# Scalar, vector, and complex Gaussian comparisons on the closed countable Wiener chaos

For a sequence `X : ℕ → Ω → ℝ` of independent standard real Gaussian variables on a probability
space `(Ω, μ)` (encoded by `MeasurePreserving` finite prefixes), `Core.countableWienerChaos X hX d`
is the closed linear subspace of `L²(μ)` spanned by all multivariate Hermite products of total
degree `d` (`countableChaosSubmodule`).

This module states the scalar, vector and complex comparisons on the closed chaos `ℋ_d` of
countably many inputs, as in Theorems 1.1, 1.2 and 5.1 of the paper: the inequalities,
strictness for every nonzero element in every order `d ≥ 2`, and the equality cases.

Agent-ID: gemini-fc45 · #1430
-/

open MeasureTheory MvPolynomial Matrix Filter
open ProbabilityTheory hiding stdGaussian
open scoped Real Topology

noncomputable section
namespace Chaos

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The order-`d` closed Wiener chaos on countably many standard Gaussian inputs, packaged as a
closed `ℝ`-submodule of `L²(μ)` whose carrier is `Core.countableWienerChaos X hX d`. -/
abbrev countableChaosSubmodule (X : ℕ → Ω → ℝ)
    (hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (Core.stdGaussian n))
    (d : ℕ) : Submodule ℝ (Lp ℝ 2 μ) :=
  Core.countableChaosSubmodule X hX d

section scalar_countable

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (Core.stdGaussian n)}
  {d : ℕ} {p b : ℝ} {f : Lp ℝ 2 μ}

/-- Sharp `L¹` Gaussian comparison and complete equality criterion on the closed countable
Wiener chaos `ℋ_d` (Theorem 1.1). -/
theorem real_l1_countable (hd : 0 < d) (hf : f ∈ Core.countableWienerChaos X hX d) :
    (∫ ω, |f ω| ∂μ) ≤ √(2 / Real.pi) * ‖f‖ ∧
      ((∫ ω, |f ω| ∂μ) = √(2 / Real.pi) * ‖f‖ ↔ d = 1 ∨ f = 0) :=
  ⟨Core.janson_countable hd hf, Core.janson_countable_eq_iff hd hf⟩

/-- Strict `L¹` Gaussian comparison for every nonzero element of `ℋ_d` when `d ≥ 2`. -/
theorem real_l1_lt_countable (hd : 1 < d) (hf : f ∈ Core.countableWienerChaos X hX d)
    (hne : f ≠ 0) :
    (∫ ω, |f ω| ∂μ) < √(2 / Real.pi) * ‖f‖ :=
  Core.janson_countable_strict hd hf hne

/-- Squared-excess comparison at every positive threshold on `ℋ_d` (Theorem 1.2(i)). -/
theorem real_squared_excess_countable (hd : 0 < d) (hf : f ∈ Core.countableWienerChaos X hX d)
    (hb : 0 < b) :
    (∫ y : ℝ, max (‖f‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ :=
  Core.squared_excess_countable hd hf hb

/-- Strict squared-excess comparison at every positive threshold on `ℋ_d` for `d ≥ 2` and
`f ≠ 0` (Theorem 1.2(iii)). -/
theorem real_squared_excess_strict_countable (hd : 1 < d)
    (hf : f ∈ Core.countableWienerChaos X hX d) (hne : f ≠ 0) (hb : 0 < b) :
    (∫ y : ℝ, max (‖f‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) <
      ∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ :=
  Core.squared_excess_countable_strict hd hf hne hb

/-- Complete equality criterion for squared excesses at a positive threshold on `ℋ_d`. -/
theorem real_squared_excess_eq_iff_countable (hd : 0 < d)
    (hf : f ∈ Core.countableWienerChaos X hX d) (hb : 0 < b) :
    (∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ) =
      (∫ y : ℝ, max (‖f‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) ↔ d = 1 ∨ f = 0 :=
  Core.squared_excess_countable_eq_iff hd hf hb

/-- Combined moment comparison `(p - 2) (E|f|^p - ‖f‖₂^p E|G|^p) ≥ 0` on `ℋ_d`. -/
theorem real_moment_compare_countable (hd : 0 < d) (hf : f ∈ Core.countableWienerChaos X hX d)
    (hp : 1 ≤ p) :
    0 ≤ (p - 2) * ((∫ ω, |f ω| ^ p ∂μ) -
      ‖f‖ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) :=
  Core.moment_compare_countable hd hf hp

/-- Strict all-`Lᵖ` (`p ≥ 1`, `p ≠ 2`) Gaussian moment comparison on `ℋ_d` for `d ≥ 2` and
`f ≠ 0`. -/
theorem real_moment_compare_strict_countable (hd : 1 < d)
    (hf : f ∈ Core.countableWienerChaos X hX d) (hp : 1 ≤ p) (hp₂ : p ≠ 2) (hne : f ≠ 0) :
    0 < (p - 2) * ((∫ ω, |f ω| ^ p ∂μ) -
      ‖f‖ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) :=
  Core.moment_compare_countable_strict hd hf hp hp₂ hne

/-- Sharp real Gaussian moment comparisons and complete equality characterization on the closed
countable Wiener chaos `ℋ_d`, matching `janson_moments` without any finite-input restriction
(Theorem 1.2(ii), (iii)). -/
theorem janson_moments_countable (hd : 0 < d) (hf : f ∈ Core.countableWienerChaos X hX d)
    (hp : 1 ≤ p) :
    let M := ∫ ω, |f ω| ^ p ∂μ
    let G := ‖f‖ ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
    (p ≤ 2 → M ≤ G) ∧ (2 ≤ p → G ≤ M) ∧ (M = G ↔ p = 2 ∨ d = 1 ∨ f = 0) := by
  dsimp only
  have hc := Core.moment_compare_countable hd hf hp
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_, Core.moment_compare_countable_eq_iff hd hf hp⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_of_eq ((Core.moment_compare_countable_eq_iff hd hf hp).mpr (Or.inl rfl))
    · exact sub_nonpos.mp (nonpos_of_mul_nonneg_right hc (sub_lt_zero.mpr hlt))
  · rcases eq_or_lt_of_le hge with h2 | hgt
    · exact le_of_eq ((Core.moment_compare_countable_eq_iff hd hf hp).mpr (Or.inl h2.symm)).symm
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc (sub_pos.mpr hgt))

end scalar_countable

section vector_countable

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (Core.stdGaussian n)}
  {m d : ℕ} {p : ℝ}

private lemma coeFn_finset_sum_smul (U : Fin m → Lp ℝ 2 μ) (a : Fin m → ℝ) :
    ((∑ i : Fin m, a i • U i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ i : Fin m, a i * U i ω := by
  suffices ∀ s : Finset (Fin m),
      ((∑ i ∈ s, a i • U i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, a i * U i ω from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω _
    simp
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]
    filter_upwards [Lp.coeFn_add (a i • U i) (∑ j ∈ t, a j • U j),
      Lp.coeFn_smul (a i) (U i), ih] with ω hadd hsm ht
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, ht, Finset.sum_insert hit]

omit [IsProbabilityMeasure μ] in
private lemma integrable_mul_Lp (u v : Lp ℝ 2 μ) :
    Integrable (fun ω ↦ u ω * v ω) μ := by
  have hu : Integrable (fun ω ↦ u ω ^ 2) μ := (Lp.memLp u).integrable_sq
  have hv : Integrable (fun ω ↦ v ω ^ 2) μ := (Lp.memLp v).integrable_sq
  refine ((hu.add hv).const_mul (1 / 2)).mono'
    (((Lp.stronglyMeasurable u).measurable.mul (Lp.stronglyMeasurable v).measurable)
      |>.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp [Pi.add_apply]
  have h1 := sq_nonneg (u ω - v ω)
  have h2 := sq_nonneg (u ω + v ω)
  rw [abs_le]
  constructor <;> linarith

/-- Projection variance identity for a vector of `L²(μ)` variables. -/
theorem projection_variance_countable_eq (U : Fin m → Lp ℝ 2 μ) (a : Fin m → ℝ) :
    ‖∑ i : Fin m, a i • U i‖ ^ 2 =
      a ⬝ᵥ (Matrix.of fun i j ↦ ∫ ω, U i ω * U j ω ∂μ) *ᵥ a := by
  rw [Core.l2_norm_sq]
  have hae : (fun ω ↦ ((∑ i : Fin m, a i • U i : Lp ℝ 2 μ) ω) ^ 2) =ᵐ[μ]
      fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, (a i * a j) * (U i ω * U j ω) := by
    filter_upwards [coeFn_finset_sum_smul U a] with ω hω
    rw [hω, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [integral_congr_ae hae, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_mul_Lp (U i) (U j)).const_mul _]
  simp_rw [fun i ↦ integral_finsetSum Finset.univ fun j _ ↦
    (integrable_mul_Lp (U i) (U j)).const_mul (a i * a j), integral_const_mul]
  simp only [dotProduct, mulVec, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The covariance matrix of any finite vector of `L²(μ)` variables is positive semidefinite. -/
theorem covariance_countable_posSemidef (U : Fin m → Lp ℝ 2 μ) :
    (Matrix.of fun i j ↦ ∫ ω, U i ω * U j ω ∂μ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.ext fun i j ↦ by simp [mul_comm]) fun a ↦ ?_
  rw [star_trivial, ← projection_variance_countable_eq]
  exact sq_nonneg _

private lemma norm_moment_countable_integrable {U : Fin m → Lp ℝ 2 μ}
    (hU : ∀ i, U i ∈ Core.countableWienerChaos X hX d) (hp : 1 ≤ p) :
    Integrable (fun ω ↦ (√(∑ i : Fin m, U i ω ^ 2)) ^ p) μ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hi (i : Fin m) : Integrable (fun ω ↦ |U i ω| ^ p) μ :=
    Core.integrable_abs_rpow_countable (hU i) hp0
  have hsum_int : Integrable (fun ω ↦ ((m : ℝ) ^ p) * ∑ i : Fin m, |U i ω| ^ p) μ :=
    (integrable_finsetSum _ fun i _ ↦ hi i).const_mul _
  have hmeas : Measurable (fun ω ↦ (√(∑ i : Fin m, U i ω ^ 2)) ^ p) := by
    have hm_sum : Measurable (fun ω ↦ ∑ i : Fin m, U i ω ^ 2) :=
      Finset.measurable_sum _ fun i _ ↦ (Lp.stronglyMeasurable (U i)).measurable.pow_const 2
    exact (Real.continuous_sqrt.measurable.comp hm_sum).pow_const p
  refine hsum_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hm0 : m = 0
  · subst hm0
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |U i ω|) hne
  have hsq_le : ∑ i : Fin m, U i ω ^ 2 ≤ ((m : ℝ) * |U i_max ω|) ^ 2 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)), U i ω ^ 2 ≤ |U i_max ω| ^ 2 := fun i _ ↦ by
      rw [← sq_abs (U i ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmax i (Finset.mem_univ i)) 2
    calc ∑ i : Fin m, U i ω ^ 2 ≤ ∑ _i : Fin m, |U i_max ω| ^ 2 := Finset.sum_le_sum hterm
      _ = (m : ℝ) * |U i_max ω| ^ 2 := by simp
      _ ≤ ((m : ℝ) * |U i_max ω|) ^ 2 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
          nlinarith [sq_nonneg |U i_max ω|]
  have hsqrt_le : √(∑ i : Fin m, U i ω ^ 2) ≤ (m : ℝ) * |U i_max ω| := by
    have hs := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity)] at hs
  have hrpow_le : (√(∑ i : Fin m, U i ω ^ 2)) ^ p ≤ ((m : ℝ) * |U i_max ω|) ^ p :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le hp0
  rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hrpow_le
  have hsingle : |U i_max ω| ^ p ≤ ∑ i : Fin m, |U i ω| ^ p :=
    Finset.single_le_sum (f := fun i ↦ |U i ω| ^ p)
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i_max)
  exact hrpow_le.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))

private lemma quadForm_integrable_gaussian (C : Matrix (Fin m) (Fin m) ℝ)
    (hC_nn : ∀ a : Fin m → ℝ, 0 ≤ a ⬝ᵥ C *ᵥ a) (hp : 1 ≤ p) :
    Integrable (fun a : Fin m → ℝ ↦ (√(a ⬝ᵥ C *ᵥ a)) ^ p) (Core.stdGaussian m) := by
  let P : MvPolynomial (Fin m) ℝ := ∑ i, ∑ j, C i j • (MvPolynomial.X i * MvPolynomial.X j)
  have hev (a : Fin m → ℝ) : eval a P = a ⬝ᵥ C *ᵥ a := by
    simp only [P, map_sum, MvPolynomial.smul_eval, map_mul, eval_X,
      dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnn (a : Fin m → ℝ) : 0 ≤ eval a P := hev a ▸ hC_nn a
  have hn (k : ℕ) : Integrable (fun a ↦ eval a P ^ k) (Core.stdGaussian m) := by
    simpa only [map_pow] using Core.integrable_eval (P ^ k)
  refine (Core.Moments.integrable_abs_rpow_of_nat (p := 1 / 2 * p) (by linarith)
    (MvPolynomial.continuous_eval P).measurable hn).congr (Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [abs_of_nonneg (hnn a), Real.rpow_mul (hnn a), Real.sqrt_eq_rpow, hev]

private lemma normal_moment_pos' (hp : 1 ≤ p) :
    0 < ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1 := by
  let _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hi : Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal 0 1) :=
    Core.Moments.integrable_abs_rpow_of_nat (zero_le_one.trans hp) measurable_id
      (fun k ↦ Core.integrable_pow_gaussian k)
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1)
    (continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)) hi
    (fun _ ↦ by positivity) (by simp)

/-- **Gaussian covariance comparison for vectors on `ℋ_d`** (Theorem 5.1, first inequality,
including unconditional strictness for `d ≥ 2`). -/
theorem vector_moment_compare_countable {U : Fin m → Lp ℝ 2 μ} (hd : 0 < d)
    (hU : ∀ i, U i ∈ Core.countableWienerChaos X hX d) (hp : 1 ≤ p) :
    let C := Matrix.of fun i j ↦ ∫ ω, U i ω * U j ω ∂μ
    let gap := (p - 2) * ((∫ ω, (√(∑ i, U i ω ^ 2)) ^ p ∂μ) -
      ∫ a, (√(a ⬝ᵥ C *ᵥ a)) ^ p ∂gaussianMeasure m)
    0 ≤ gap ∧ (1 < d → p ≠ 2 → (∃ i, U i ≠ 0) → 0 < gap) := by
  intro C gap
  have hC := covariance_countable_posSemidef U
  let K := ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
  have hK : 0 < K := normal_moment_pos' hp
  let L : (Fin m → ℝ) → Lp ℝ 2 μ := fun a ↦ ∑ i : Fin m, a i • U i
  have hL_mem (a : Fin m → ℝ) : L a ∈ Core.countableWienerChaos X hX d :=
    Core.countableWienerChaos_sum_mem Finset.univ fun i _ ↦
      Core.countableWienerChaos_smul_mem (a i) (hU i)
  have hL_norm (a : Fin m → ℝ) : ‖L a‖ = √(a ⬝ᵥ C *ᵥ a) := by
    have hsq : ‖L a‖ ^ 2 = a ⬝ᵥ C *ᵥ a := projection_variance_countable_eq U a
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let T : (Fin m → ℝ) → Ω → ℝ := fun a ω ↦ |∑ i : Fin m, a i * U i ω| ^ p
  have hL_int (a : Fin m → ℝ) : (∫ ω, |L a ω| ^ p ∂μ) = ∫ ω, T a ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_finset_sum_smul U a] with ω hω
    dsimp [T, L] at hω ⊢
    rw [hω]
  let D : (Fin m → ℝ) → ℝ := fun a ↦
    (p - 2) * ((∫ ω, T a ω ∂μ) - (√(a ⬝ᵥ C *ᵥ a)) ^ p * K)
  have hD_eq (a : Fin m → ℝ) :
      D a = (p - 2) * ((∫ ω, |L a ω| ^ p ∂μ) - ‖L a‖ ^ p * K) := by
    dsimp [D, K]
    rw [hL_int, hL_norm]
  have hD_nn : ∀ a, 0 ≤ D a := fun a ↦ by
    rw [hD_eq]
    exact Core.moment_compare_countable hd (hL_mem a) hp
  have hT_joint : Integrable (Function.uncurry T) ((Core.stdGaussian m).prod μ) := by
    have ha_int : Integrable (fun a : Fin m → ℝ ↦ (√(∑ i, a i ^ 2)) ^ p) (Core.stdGaussian m) := by
      simpa only [eval_X] using
        Core.Moments.norm_moment_integrable (n := m) (m := m) MvPolynomial.X hp
    have hU_int := norm_moment_countable_integrable hU hp
    have hmeas : Measurable (Function.uncurry T) := by
      have hsum : Measurable (fun q : (Fin m → ℝ) × Ω ↦ ∑ i : Fin m, q.1 i * U i q.2) :=
        Finset.measurable_sum _ fun i _ ↦
          ((measurable_pi_apply i).comp measurable_fst).mul
            ((Lp.stronglyMeasurable (U i)).measurable.comp measurable_snd)
      exact (continuous_abs.measurable.comp hsum).pow_const p
    refine (ha_int.mul_prod hU_int).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ⟨a, ω⟩ ↦ ?_)
    dsimp [Function.uncurry, T]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hp)
    have hcs := Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i ↦ U i ω))
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at hcs
  have hl_int : Integrable (fun a ↦ ∫ ω, T a ω ∂μ) (Core.stdGaussian m) :=
    hT_joint.integral_prod_left
  have hr_int := (quadForm_integrable_gaussian C
    (fun a ↦ by rw [← projection_variance_countable_eq]; exact sq_nonneg _) hp).mul_const K
  have hD_int : Integrable D (Core.stdGaussian m) := (hl_int.sub hr_int).const_mul (p - 2)
  have hid : (∫ a, D a ∂Core.stdGaussian m) = gap * K := by
    have ht (ω : Ω) : (∫ a, T a ω ∂Core.stdGaussian m) = (√(∑ i, U i ω ^ 2)) ^ p * K :=
      Core.Moments.projection_moment (fun i ↦ U i ω) hp
    dsimp [D]
    rw [integral_const_mul, integral_sub hl_int hr_int, integral_integral_swap hT_joint]
    simp_rw [ht]
    rw [integral_mul_const, integral_mul_const]
    dsimp [gap, gaussianMeasure, Core.stdGaussian]
    ring
  refine ⟨?_, fun hd₂ hp₂ ⟨i₀, hi₀⟩ ↦ ?_⟩
  · rw [← mul_nonneg_iff_of_pos_right hK, ← hid]
    exact integral_nonneg hD_nn
  · rw [← mul_pos_iff_of_pos_right hK, ← hid, integral_pos_iff_support_of_nonneg hD_nn hD_int]
    have hcont_q : Continuous (fun a : Fin m → ℝ ↦ a ⬝ᵥ C *ᵥ a) := by
      have he (a : Fin m → ℝ) : a ⬝ᵥ C *ᵥ a = ∑ i, ∑ j, a i * (C i j * a j) := by
        simp [dotProduct, mulVec, Finset.mul_sum]
      simp_rw [he]
      fun_prop
    have hopen_pos : 0 < Core.stdGaussian m {a | 0 < a ⬝ᵥ C *ᵥ a} := by
      let e₀ : Fin m → ℝ := Pi.single i₀ 1
      refine (isOpen_lt continuous_const hcont_q).measure_pos _ ⟨e₀, ?_⟩
      change 0 < e₀ ⬝ᵥ C *ᵥ e₀
      rw [← projection_variance_countable_eq]
      have hsingle : (∑ i : Fin m, e₀ i • U i) = U i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [e₀]
        · intro j _ hji; simp [e₀, Pi.single_eq_of_ne hji]
        · simp
      rw [hsingle]
      exact pow_pos (norm_pos_iff.mpr hi₀) 2
    refine lt_of_lt_of_le hopen_pos (measure_mono fun a ha ↦ ?_)
    have hLa_ne : L a ≠ 0 := by
      intro h0
      change 0 < a ⬝ᵥ C *ᵥ a at ha
      rw [← projection_variance_countable_eq, show (∑ i, a i • U i) = L a from rfl, h0,
        norm_zero, zero_pow two_ne_zero] at ha
      exact lt_irrefl 0 ha
    rw [Function.mem_support, hD_eq]
    exact (Core.moment_compare_countable_strict hd₂ (hL_mem a) hp hp₂ hLa_ne).ne'

/-- **Both inequalities of Theorem 5.1 on `ℋ_d`**, combined: a vector of elements of `ℋ_d`
with covariance `C` against the isotropic Gaussian of the same trace. The gap is nonnegative.
For `p ≠ 2` it is positive if `d ≥ 2` and some component is nonzero, or if `C` is not
scalar. -/
theorem vector_moment_trace_countable {U : Fin m → Lp ℝ 2 μ} (hm : 0 < m) (hd : 0 < d)
    (hU : ∀ i, U i ∈ Core.countableWienerChaos X hX d) (hp : 1 ≤ p) :
    let C := Matrix.of fun i j ↦ ∫ ω, U i ω * U j ω ∂μ
    let gap := (p - 2) * ((∫ ω, (√(∑ i, U i ω ^ 2)) ^ p ∂μ) -
      (√(C.trace / m)) ^ p * ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂gaussianMeasure m)
    0 ≤ gap ∧ (1 < d → p ≠ 2 → (∃ i, U i ≠ 0) → 0 < gap) ∧
      (p ≠ 2 → C ≠ (C.trace / m) • 1 → 0 < gap) := by
  intro C gap
  have h₁ := vector_moment_compare_countable hd hU hp
  have h₂ := gaussian_moment_trace hm (covariance_countable_posSemidef U) hp
  set X_val := ∫ ω, (√(∑ i, U i ω ^ 2)) ^ p ∂μ
  set Y_val := ∫ a, (√(a ⬝ᵥ C *ᵥ a)) ^ p ∂gaussianMeasure m
  set Z_val := (√(C.trace / m)) ^ p * ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂gaussianMeasure m
  have hsplit : gap = (p - 2) * (X_val - Y_val) + (p - 2) * (Y_val - Z_val) := by
    dsimp [gap, X_val, Y_val, Z_val]
    ring
  refine ⟨?_, fun hd' hp' hn ↦ ?_, fun hp' hC ↦ ?_⟩
  · rw [hsplit]
    exact add_nonneg h₁.1 h₂.1
  · rw [hsplit]
    exact add_pos_of_pos_of_nonneg (h₁.2 hd' hp' hn) h₂.1
  · have hne : (p - 2) * (Y_val - Z_val) ≠ 0 := fun h ↦ (h₂.2.mp h).elim hp' hC
    rw [hsplit]
    exact add_pos_of_nonneg_of_pos h₁.1 (lt_of_le_of_ne h₂.1 (Ne.symm hne))

/-- Isotropic vector comparison on `ℋ_d` written directly in terms of the total `L²` energy
`∑ i, ‖U i‖²`. -/
theorem vector_moment_isotropic_countable {U : Fin m → Lp ℝ 2 μ} (hm : 0 < m) (hd : 0 < d)
    (hU : ∀ i, U i ∈ Core.countableWienerChaos X hX d) (hp : 1 ≤ p) :
    let gap := (p - 2) * ((∫ ω, (√(∑ i, U i ω ^ 2)) ^ p ∂μ) -
      (√((∑ i, ‖U i‖ ^ 2) / m)) ^ p * ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂gaussianMeasure m)
    0 ≤ gap ∧ (1 < d → p ≠ 2 → (∃ i, U i ≠ 0) → 0 < gap) := by
  have h := vector_moment_trace_countable hm hd hU hp
  have htr : (Matrix.of fun i j ↦ ∫ ω, U i ω * U j ω ∂μ).trace = ∑ i, ‖U i‖ ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.of_apply, ← sq, Core.l2_norm_sq]
  dsimp only at h ⊢
  rw [htr] at h
  exact ⟨h.1, h.2.1⟩

end vector_countable

section complex_countable

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (Core.stdGaussian n)}
  {d : ℕ} {p : ℝ} {f g : Lp ℝ 2 μ}

/-- Two-component complex chaos moment comparison on `ℋ_d`, including unconditional strictness
for `d ≥ 2`. -/
theorem pair_moment_compare_countable (hd : 0 < d)
    (hf : f ∈ Core.countableWienerChaos X hX d) (hg : g ∈ Core.countableWienerChaos X hX d)
    (hp : 1 ≤ p) :
    let energy := ‖f‖ ^ 2 + ‖g‖ ^ 2
    let gap := (p - 2) * ((∫ ω, (√(f ω ^ 2 + g ω ^ 2)) ^ p ∂μ) -
      (√energy) ^ p * ∫ z, ‖stdComplexCoord 1 0 z‖ ^ p ∂gaussianMeasure 2)
    0 ≤ gap ∧ (1 < d → p ≠ 2 → 0 < energy → 0 < gap) := by
  have hU (i : Fin 2) : (![f, g] i) ∈ Core.countableWienerChaos X hX d := by
    fin_cases i
    · exact hf
    · exact hg
  have h := vector_moment_isotropic_countable (by decide : 0 < 2) hd hU hp
  have href : (√((‖f‖ ^ 2 + ‖g‖ ^ 2) / 2)) ^ p *
      (∫ z, (√(z 0 ^ 2 + z 1 ^ 2)) ^ p ∂gaussianMeasure 2) =
      (√(‖f‖ ^ 2 + ‖g‖ ^ 2)) ^ p * ∫ z, ‖stdComplexCoord 1 0 z‖ ^ p ∂gaussianMeasure 2 := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hnorm (w : Fin 2 → ℝ) : ‖stdComplexCoord 1 0 w‖ = √(w 0 ^ 2 + w 1 ^ 2) / √2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      change √((w 0 / √2) ^ 2 + (w 1 / √2) ^ 2) = _
      rw [div_pow, div_pow, Real.sq_sqrt zero_le_two, ← add_div, Real.sqrt_div' _ zero_le_two]
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      ← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), hnorm,
      Real.sqrt_div' _ zero_le_two, div_mul_eq_mul_div, mul_div_assoc]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
    href] at h
  refine ⟨h.1, fun hd' hp' he ↦ h.2 hd' hp' ?_⟩
  by_contra! hz
  simp [show f = 0 from hz 0, show g = 0 from hz 1] at he

/-- Two-component complex chaos moment comparison on `ℋ_d` written explicitly with Euler's
Gamma function `Γ(1 + p / 2)` (Section 5 of the paper). -/
theorem pair_moment_compare_countable_gamma (hd : 0 < d)
    (hf : f ∈ Core.countableWienerChaos X hX d) (hg : g ∈ Core.countableWienerChaos X hX d)
    (hp : 1 ≤ p) :
    let energy := ‖f‖ ^ 2 + ‖g‖ ^ 2
    let gap := (p - 2) * ((∫ ω, (√(f ω ^ 2 + g ω ^ 2)) ^ p ∂μ) -
      (√energy) ^ p * Real.Gamma (1 + p / 2))
    0 ≤ gap ∧ (1 < d → p ≠ 2 → 0 < energy → 0 < gap) := by
  have h := pair_moment_compare_countable hd hf hg hp
  simpa only [integral_norm_stdComplexCoord_rpow (zero_le_one.trans hp)] using h

/-- Sharp complex modulus `L¹` comparison `E|f + i g| ≤ (√π / 2) √(‖f‖² + ‖g‖²)` on `ℋ_d`,
with strict inequality for every nonzero pair when `d ≥ 2`. -/
theorem pair_l1_countable (hd : 0 < d)
    (hf : f ∈ Core.countableWienerChaos X hX d) (hg : g ∈ Core.countableWienerChaos X hX d) :
    (∫ ω, √(f ω ^ 2 + g ω ^ 2) ∂μ) ≤ √Real.pi / 2 * √(‖f‖ ^ 2 + ‖g‖ ^ 2) ∧
      (1 < d → 0 < ‖f‖ ^ 2 + ‖g‖ ^ 2 →
        (∫ ω, √(f ω ^ 2 + g ω ^ 2) ∂μ) < √Real.pi / 2 * √(‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
  have h := pair_moment_compare_countable_gamma (p := 1) hd hf hg le_rfl
  have hgamma : Real.Gamma (1 + (1 : ℝ) / 2) = √Real.pi / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  simp only [Real.rpow_one, hgamma, show ((1 : ℝ) - 2) = -1 by norm_num, neg_one_mul,
    neg_nonneg, sub_nonpos, neg_pos, sub_neg] at h
  rw [mul_comm (√(‖f‖ ^ 2 + ‖g‖ ^ 2))] at h
  exact ⟨h.1, fun hd' he ↦ h.2 hd' (by norm_num) he⟩

end complex_countable

end Chaos
