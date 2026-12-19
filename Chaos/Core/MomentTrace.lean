module

public import Chaos.Core.MomentIsotropic

@[expose] public section

/-!
# Trace comparison for Gaussian vectors with given covariance

For a positive semidefinite matrix `C`, the quadratic form `a ⬝ᵥ C *ᵥ a` at a standard
Gaussian vector `a` has the law of `|C^{1/2} a|²`. Averaging the form over coordinate
sign changes and cyclic shifts gives `(tr C / m) |a|²`, so Jensen's inequality for
`t ↦ t^{p/2}` compares the moment with the isotropic covariance of the same trace.
The power is strictly concave for `p < 2` and strictly convex for `p > 2`. Equality
forces the form to agree with its average everywhere, which happens only for scalar `C`.

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory ProbabilityTheory Matrix Filter

namespace Chaos.Core.Moments

noncomputable section

variable {m : ℕ} {p : ℝ}

/-- The quadratic form of a matrix, written coordinatewise. -/
lemma quadForm_eq (C : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) :
    a ⬝ᵥ C *ᵥ a = ∑ i, ∑ j, a i * a j * C i j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma quadForm_continuous (C : Matrix (Fin m) (Fin m) ℝ) :
    Continuous fun a : Fin m → ℝ ↦ a ⬝ᵥ C *ᵥ a := by
  simp_rw [quadForm_eq]
  fun_prop

private lemma quadForm_nonneg {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.PosSemidef)
    (a : Fin m → ℝ) : 0 ≤ a ⬝ᵥ C *ᵥ a := by
  simpa using hC.dotProduct_mulVec_nonneg a

private lemma quadForm_le (C : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) :
    a ⬝ᵥ C *ᵥ a ≤ (∑ i, ∑ j, |C i j|) * ∑ k, a k ^ 2 := by
  set S := ∑ k, a k ^ 2
  have hs (i : Fin m) : a i ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun k ↦ a k ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [quadForm_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hij : |a i * a j| ≤ S := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a i| - |a j|), sq_abs (a i), sq_abs (a j), hs i, hs j]
  calc a i * a j * C i j ≤ |a i * a j * C i j| := le_abs_self _
    _ = |a i * a j| * |C i j| := abs_mul _ _
    _ ≤ S * |C i j| := mul_le_mul_of_nonneg_right hij (abs_nonneg _)
    _ = |C i j| * S := mul_comm _ _

private lemma sqrt_rpow_continuous {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) (hp : 1 ≤ p) :
    Continuous fun a ↦ (√(f a)) ^ p :=
  (Real.continuous_sqrt.comp hf).rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)

theorem quadForm_integrable (C : Matrix (Fin m) (Fin m) ℝ) (hp : 1 ≤ p) :
    Integrable (fun a ↦ (√(a ⬝ᵥ C *ᵥ a)) ^ p) (stdGaussian m) := by
  set K := ∑ i, ∑ j, |C i j|
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hρ : Integrable (fun a : Fin m → ℝ ↦ (√(∑ i, a i ^ 2)) ^ p) (stdGaussian m) := by
    simpa only [MvPolynomial.eval_X] using
      norm_moment_integrable (n := m) (m := m) (fun i ↦ MvPolynomial.X i) hp
  refine (hρ.const_mul ((√K) ^ p)).mono'
    (sqrt_rpow_continuous (quadForm_continuous C) hp).aestronglyMeasurable
    (Eventually.of_forall fun a ↦ ?_)
  have h0 := zero_le_one.trans hp
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← Real.sqrt_mul hK]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (quadForm_le C a)) h0

private lemma average_quadForm [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) :
    (Fintype.card (Choices m) : ℝ)⁻¹ * (∑ w : Choices m, signedShift w a ⬝ᵥ C *ᵥ signedShift w a) =
      (C.trace / m) * ∑ i, a i ^ 2 := by
  let N := (Fintype.card (Fin m → Bool) : ℝ)
  have hi (i : Fin m) :
      (∑ w : Choices m, ∑ j, signedShift w a i * signedShift w a j * C i j) =
        (N * ∑ k, a k ^ 2) * C i i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, signed_pair]
    rw [Finset.sum_eq_single i]
    · simp [N]
    · exact fun j _ hj ↦ by simp [Ne.symm hj]
    · simp
  simp_rw [quadForm_eq]
  rw [Finset.sum_comm]
  simp_rw [hi]
  rw [← Finset.mul_sum]
  have hc : (Fintype.card (Choices m) : ℝ) = m * N := by
    unfold Choices N
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hN : 0 < N := by unfold N; positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [hc, Matrix.trace]
  simp only [Matrix.diag]
  field_simp

private lemma sqrt_rpow_eq (x : ℝ) (hx : 0 ≤ x) : (√x) ^ p = x ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  ring_nf

/-- Jensen's inequality for `t ↦ t^{p/2}` over a finite uniform average, with its strict
form when the values are not all equal and `p ≠ 2`. -/
private lemma sqrt_jensen_strict {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (hv : ∀ i, 0 ≤ v i) (hp : 1 ≤ p) :
    0 ≤ (p - 2) * (((Fintype.card α : ℝ)⁻¹ * ∑ i, (√(v i)) ^ p) -
      (√((Fintype.card α : ℝ)⁻¹ * ∑ i, v i)) ^ p) ∧
    (p ≠ 2 → (∃ i j, v i ≠ v j) →
      0 < (p - 2) * (((Fintype.card α : ℝ)⁻¹ * ∑ i, (√(v i)) ^ p) -
        (√((Fintype.card α : ℝ)⁻¹ * ∑ i, v i)) ^ p)) := by
  let w := fun _ : α ↦ (Fintype.card α : ℝ)⁻¹
  have hw (i) (_ : i ∈ Finset.univ) : 0 < w i := by unfold w; positivity
  have hw' (i) (_ : i ∈ Finset.univ) : 0 ≤ w i := (hw i (Finset.mem_univ i)).le
  have hsum : ∑ i, w i = 1 := by
    have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [w, hc]
  have hm (i) (_ : i ∈ Finset.univ) : v i ∈ Set.Ici 0 := hv i
  rw [sqrt_rpow_eq _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hv i))]
  simp_rw [fun i ↦ sqrt_rpow_eq (p := p) (v i) (hv i)]
  have hsm : ∀ f : α → ℝ, ∑ i, w i • f i = (Fintype.card α : ℝ)⁻¹ * ∑ i, f i := fun f ↦ by
    simp only [w, smul_eq_mul, ← Finset.mul_sum]
  refine ⟨?_, fun hp₂ ⟨j, k, hjk⟩ ↦ ?_⟩
  · rcases le_total p 2 with h | h
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr ?_)
      simpa only [hsm] using
        (Real.concaveOn_rpow (p := p / 2) (by linarith) (by linarith)).le_map_sum hw' hsum hm
    · refine mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ?_)
      simpa only [hsm] using (convexOn_rpow (p := p / 2) (by linarith)).map_sum_le hw' hsum hm
  have hne : ∃ j ∈ Finset.univ, ∃ k ∈ Finset.univ, v j ≠ v k :=
    ⟨j, Finset.mem_univ _, k, Finset.mem_univ _, hjk⟩
  rcases lt_or_gt_of_ne hp₂ with h | h
  · refine mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr ?_)
    simpa only [hsm] using
      (Real.strictConcaveOn_rpow (p := p / 2) (by linarith) (by linarith)).lt_map_sum
        hw hsum hm hne
  · refine mul_pos (sub_pos.mpr h) (sub_pos.mpr ?_)
    simpa only [hsm] using (strictConvexOn_rpow (p := p / 2) (by linarith)).map_sum_lt
      hw hsum hm hne

/-- A quadratic form equal to `c |a|²` everywhere has matrix `c • 1`. -/
private lemma eq_smul_one_of_quadForm {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsHermitian)
    (c : ℝ) (h : ∀ a : Fin m → ℝ, a ⬝ᵥ C *ᵥ a = c * ∑ i, a i ^ 2) : C = c • 1 := by
  have hsymm (i j : Fin m) : C j i = C i j := by simpa using hC.apply i j
  have hd (i : Fin m) : C i i = c := by
    have hi := h (Pi.single i 1)
    simp only [single_dotProduct, mulVec_single, one_mul, MulOpposite.op_one, one_smul] at hi
    simpa [Pi.single_apply] using hi
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hd]
  · have h2 := h (Pi.single i 1 + Pi.single j 1)
    have hs : ∑ k, (Pi.single i 1 + Pi.single j 1 : Fin m → ℝ) k ^ 2 = 2 := by
      simp [Pi.single_apply, add_sq, Finset.sum_add_distrib, Ne.symm hij]
      norm_num
    have he (k l : Fin m) : Pi.single k 1 ⬝ᵥ C *ᵥ Pi.single l 1 = C k l := by simp
    simp only [add_dotProduct, mulVec_add, dotProduct_add, he, hs, hd, hsymm j i] at h2
    simp [hij]
    linarith [hsymm i j]

/-- With the trace fixed, a scalar covariance maximizes the Gaussian vector moment below
order two and minimizes it above order two. For `p ≠ 2` the comparison is an equality
only for a scalar covariance. -/
theorem trace_moment (hm : 0 < m) {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.PosSemidef)
    (hp : 1 ≤ p) :
    let gap := (p - 2) * ((∫ a, (√(a ⬝ᵥ C *ᵥ a)) ^ p ∂stdGaussian m) -
      (√(C.trace / m)) ^ p * ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂stdGaussian m)
    0 ≤ gap ∧ (gap = 0 ↔ p = 2 ∨ C = (C.trace / m) • 1) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let q := fun a : Fin m → ℝ ↦ a ⬝ᵥ C *ᵥ a
  let φ := fun a ↦ (√(q a)) ^ p
  let ψ := fun a ↦ (Fintype.card (Choices m) : ℝ)⁻¹ * ∑ w : Choices m, φ (signedShift w a)
  let c := C.trace / (m : ℝ)
  let ρ := fun a : Fin m → ℝ ↦ (√(∑ i, a i ^ 2)) ^ p
  let g := fun a ↦ (p - 2) * (ψ a - (√c) ^ p * ρ a)
  have hc : 0 ≤ c := div_nonneg hC.trace_nonneg (by positivity)
  have hφ : Integrable φ (stdGaussian m) := quadForm_integrable C hp
  have hψ : Integrable ψ (stdGaussian m) ∧ (∫ a, ψ a ∂stdGaussian m) =
      ∫ a, φ a ∂stdGaussian m := shifted_integral φ hφ
  have hρ : Integrable ρ (stdGaussian m) := by
    simpa only [MvPolynomial.eval_X, ρ] using
      norm_moment_integrable (n := m) (m := m) (fun i ↦ MvPolynomial.X i) hp
  have hjensen (a : Fin m → ℝ) := sqrt_jensen_strict
    (fun w : Choices m ↦ q (signedShift w a)) (fun _ ↦ quadForm_nonneg hC _) hp
  have hrw (a : Fin m → ℝ) : (√((Fintype.card (Choices m) : ℝ)⁻¹ *
      ∑ w : Choices m, q (signedShift w a))) ^ p = (√c) ^ p * ρ a := by
    rw [average_quadForm, Real.sqrt_mul hc, Real.mul_rpow (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)]
  have hpt (a : Fin m → ℝ) : 0 ≤ g a := by
    have h := (hjensen a).1
    rw [hrw] at h
    exact h
  have hgI : Integrable g (stdGaussian m) := (hψ.1.sub (hρ.const_mul _)).const_mul _
  have hint : (∫ a, g a ∂stdGaussian m) = (p - 2) * ((∫ a, φ a ∂stdGaussian m) -
      (√c) ^ p * ∫ a, ρ a ∂stdGaussian m) := by
    simp only [g]
    rw [integral_const_mul, integral_sub hψ.1 (hρ.const_mul _), hψ.2, integral_const_mul]
  intro gap
  change 0 ≤ (p - 2) * ((∫ a, φ a ∂stdGaussian m) - (√c) ^ p * ∫ a, ρ a ∂stdGaussian m) ∧
    ((p - 2) * ((∫ a, φ a ∂stdGaussian m) - (√c) ^ p * ∫ a, ρ a ∂stdGaussian m) = 0 ↔
      p = 2 ∨ C = c • 1)
  refine ⟨by rw [← hint]; exact integral_nonneg hpt, ⟨fun h0 ↦ ?_, ?_⟩⟩
  · by_cases hp₂ : p = 2
    · exact Or.inl hp₂
    right
    rw [← hint] at h0
    have hg0 : g =ᵐ[stdGaussian m] 0 := (integral_eq_zero_iff_of_nonneg hpt hgI).mp h0
    have hgc : Continuous g := by
      have hq := quadForm_continuous C
      have hs (w : Choices m) : Continuous (signedShift w) := by
        unfold signedShift
        fun_prop
      have hφc : Continuous φ := sqrt_rpow_continuous hq hp
      have hρc : Continuous ρ := sqrt_rpow_continuous (by fun_prop) hp
      have hψc : Continuous ψ :=
        continuous_const.mul (continuous_finsetSum _ fun w _ ↦ hφc.comp (hs w))
      exact continuous_const.mul (hψc.sub (continuous_const.mul hρc))
    have hg : g = 0 := (hgc.ae_eq_iff_eq (stdGaussian m) continuous_zero).mp hg0
    refine eq_smul_one_of_quadForm hC.1 c fun a ↦ ?_
    by_contra hne
    have hvar : ∃ i j : Choices m, q (signedShift i a) ≠ q (signedShift j a) := by
      by_contra! hall
      apply hne
      have havg := average_quadForm C a
      have hconst : ∀ w : Choices m, q (signedShift w a) = q a := fun w ↦ by
        rw [hall w (0, fun _ ↦ false), signedShift_zero]
      simp only [q] at hconst
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at havg
      have hcard : (Fintype.card (Choices m) : ℝ) ≠ 0 := by positivity
      rw [inv_mul_cancel_left₀ hcard] at havg
      exact havg
    have h := (hjensen a).2 hp₂ hvar
    rw [hrw] at h
    exact h.ne' (congrFun hg a)
  · rintro (h | h)
    · simp [h]
    · have hq (b : Fin m → ℝ) : φ b = (√c) ^ p * ρ b := by
        have hb : q b = c * ∑ i, b i ^ 2 := by
          simp only [q]
          rw [h]
          simp [dotProduct, mulVec, Matrix.one_apply, Finset.mul_sum, sq, c]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp only [φ, ρ]
        rw [hb, Real.sqrt_mul hc, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
      simp_rw [hq]
      rw [integral_const_mul, sub_self, mul_zero]
