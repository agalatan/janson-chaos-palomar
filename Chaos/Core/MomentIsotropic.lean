module

public import Chaos.Core.MomentVector

@[expose] public section

/-!
# Isotropic comparison of projection moments

Average the variance form over coordinate sign changes and cyclic shifts.
The signs cancel every mixed term, and the shifts put the average diagonal
entry in each position. The power with exponent `p / 2` changes from concave
to convex at `p = 2`, which accounts for the direction of the comparison.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Fin.CommRing

namespace Chaos.Core.Moments

noncomputable section

variable {m n : ℕ}

abbrev Choices (m : ℕ) := Fin m × (Fin m → Bool)

private def sign (b : Bool) : ℝ := if b then -1 else 1

def signedShift (w : Choices m) (a : Fin m → ℝ) (i : Fin m) :=
  sign (w.2 i) * a (i + w.1)

/-- No shift and no sign change leaves the direction unchanged. -/
lemma signedShift_zero [NeZero m] (a : Fin m → ℝ) : signedShift (0, fun _ ↦ false) a = a := by
  funext i
  simp [signedShift, sign]

lemma signedShift_preserving [NeZero m] (w : Choices m) :
    MeasurePreserving (signedShift w) (stdGaussian m) (stdGaussian m) := by
  have hs (i : Fin m) : MeasurePreserving (fun x : ℝ ↦ sign (w.2 i) * x)
      (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    cases h : w.2 i
    · simp [sign]
    · simpa [sign] using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
  have hπ := measurePreserving_pi (fun _ : Fin m ↦ gaussianReal 0 1)
    (fun _ : Fin m ↦ gaussianReal 0 1) hs
  have hr := (measurePreserving_piCongrLeft (fun _ : Fin m ↦ gaussianReal 0 1)
    (Equiv.addRight w.1)).symm _
  exact hπ.comp hr

private lemma sign_orthogonality (i j : Fin m) :
    (∑ σ : Fin m → Bool, sign (σ i) * sign (σ j)) =
      if i = j then (Fintype.card (Fin m → Bool) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    have h (σ : Fin m → Bool) : sign (σ i) * sign (σ i) = 1 := by
      cases hσ : σ i <;> simp [sign]
    simp [h]
  · simp only [hij, ↓reduceIte]
    let e : Equiv.Perm (Fin m → Bool) :=
      Equiv.piCongrRight fun k ↦ if k = i then Equiv.boolNot else Equiv.refl Bool
    let f := fun σ : Fin m → Bool ↦ sign (σ i) * sign (σ j)
    have hflip (σ : Fin m → Bool) : f (e σ) = -f σ := by
      have hi : e σ i = !(σ i) := by simp [e, Pi.map]
      have hj : e σ j = σ j := by simp [e, Pi.map, Ne.symm hij]
      unfold f
      rw [hi, hj]
      cases hσ : σ i <;> cases hτ : σ j <;> simp [sign]
    have h := Equiv.sum_comp e f
    simp_rw [hflip, Finset.sum_neg_distrib] at h
    change ∑ σ, f σ = 0
    linarith

lemma signed_pair [NeZero m] (a : Fin m → ℝ) (i j : Fin m) :
    (∑ w : Choices m, signedShift w a i * signedShift w a j) =
      if i = j then (Fintype.card (Fin m → Bool) : ℝ) * ∑ k, a k ^ 2 else 0 := by
  have he (k : Fin m) (σ : Fin m → Bool) :
      signedShift (k, σ) a i * signedShift (k, σ) a j =
        sign (σ i) * sign (σ j) * (a (i + k) * a (j + k)) := by
    simp only [signedShift]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [he, ← Finset.sum_mul, sign_orthogonality i j]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, ← sq, ← Finset.mul_sum]
    exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.addLeft i) (fun k ↦ a k ^ 2))
  · simp [hij]

private lemma sqrt_jensen {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (hv : ∀ i, 0 ≤ v i) {p : ℝ} (hp : 1 ≤ p) :
    0 ≤ (p - 2) * (((Fintype.card α : ℝ)⁻¹ * ∑ i, (√(v i)) ^ p) -
      (√((Fintype.card α : ℝ)⁻¹ * ∑ i, v i)) ^ p) := by
  let w := fun _ : α ↦ (Fintype.card α : ℝ)⁻¹
  have hw (i) (_ : i ∈ Finset.univ) : 0 ≤ w i := by unfold w; positivity
  have hsum : ∑ i, w i = 1 := by
    have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [w, hc]
  have hm (i) (_ : i ∈ Finset.univ) : v i ∈ Set.Ici 0 := hv i
  have he (x : ℝ) (hx : 0 ≤ x) : (√x) ^ p = x ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    ring_nf
  rw [he _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hv i))]
  simp_rw [fun i ↦ he (v i) (hv i)]
  rcases le_total p 2 with h | h
  · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
    apply sub_nonpos.mpr
    simpa only [w, smul_eq_mul, ← Finset.mul_sum] using
      (Real.concaveOn_rpow (p := p / 2) (by linarith) (by linarith)).le_map_sum hw hsum hm
  · apply mul_nonneg (sub_nonneg.mpr h)
    apply sub_nonneg.mpr
    simpa only [w, smul_eq_mul, ← Finset.mul_sum] using
      (convexOn_rpow (p := p / 2) (by linarith)).map_sum_le hw hsum hm

lemma shifted_integral [NeZero m] (φ : (Fin m → ℝ) → ℝ)
    (hi : Integrable φ (stdGaussian m)) :
    let ψ := fun a ↦ (Fintype.card (Choices m) : ℝ)⁻¹ * ∑ w : Choices m, φ (signedShift w a)
    Integrable ψ (stdGaussian m) ∧ (∫ a, ψ a ∂stdGaussian m) = ∫ a, φ a ∂stdGaussian m := by
  have hw (w : Choices m) : Integrable (fun a ↦ φ (signedShift w a)) (stdGaussian m) :=
    (signedShift_preserving w).integrable_comp_of_integrable hi
  have he (w : Choices m) : (∫ a, φ (signedShift w a) ∂stdGaussian m) =
      ∫ a, φ a ∂stdGaussian m := by
    have h := signedShift_preserving w
    have hmeas : AEStronglyMeasurable φ ((stdGaussian m).map (signedShift w)) :=
      h.map_eq.symm ▸ hi.aestronglyMeasurable
    rw [← integral_map h.measurable.aemeasurable hmeas, h.map_eq]
  have hw' := fun w (_ : w ∈ Finset.univ) ↦ hw w
  refine ⟨(integrable_finsetSum _ hw').const_mul _, ?_⟩
  dsimp only
  rw [integral_const_mul, integral_finsetSum _ hw']
  simp_rw [he]
  have hc : (Fintype.card (Choices m) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

private lemma average_variance [NeZero m] (F : Fin m → MvPolynomial (Fin n) ℝ)
    (a : Fin m → ℝ) :
    (Fintype.card (Choices m) : ℝ)⁻¹ * (∑ w : Choices m, varianceForm F (signedShift w a)) =
      ((∑ i, gaussE n (F i ^ 2)) / m) * ∑ i, a i ^ 2 := by
  let N := (Fintype.card (Fin m → Bool) : ℝ)
  have hi (i : Fin m) :
      (∑ w : Choices m, ∑ j, signedShift w a i * signedShift w a j * gaussE n (F i * F j)) =
        (N * ∑ k, a k ^ 2) * gaussE n (F i ^ 2) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, signed_pair]
    rw [Finset.sum_eq_single i]
    · simp [sq, N]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [varianceForm_eq_sum]
  rw [Finset.sum_comm]
  simp_rw [hi]
  rw [← Finset.mul_sum]
  have hc : (Fintype.card (Choices m) : ℝ) = m * N := by
    unfold Choices N
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hN : 0 < N := by unfold N; positivity
  rw [hc]
  field_simp

/-- With trace fixed, isotropic covariance maximizes the Gaussian projection
moment below order two and minimizes it above order two. -/
theorem isotropic_moment (hm : 0 < m) (F : Fin m → MvPolynomial (Fin n) ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    0 ≤ (p - 2) * ((∫ a, (√(varianceForm F a)) ^ p ∂stdGaussian m) -
      (√((∑ i, gaussE n (F i ^ 2)) / m)) ^ p *
        ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂stdGaussian m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let φ := fun a ↦ (√(varianceForm F a)) ^ p
  let ψ := fun a ↦ (Fintype.card (Choices m) : ℝ)⁻¹ * ∑ w : Choices m, φ (signedShift w a)
  let c := (∑ i, gaussE n (F i ^ 2)) / (m : ℝ)
  let ρ := fun a : Fin m → ℝ ↦ (√(∑ i, a i ^ 2)) ^ p
  have hc : 0 ≤ c := by
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by positivity)
    rw [sq]
    exact gaussE_mul_self_nonneg _
  have hψ : Integrable ψ (stdGaussian m) ∧ (∫ a, ψ a ∂stdGaussian m) =
      ∫ a, φ a ∂stdGaussian m := shifted_integral φ (varianceForm_integrable F hp)
  have hρ : Integrable ρ (stdGaussian m) := by
    simpa only [eval_X, ρ] using norm_moment_integrable (n := m) (m := m) (fun i ↦ X i) hp
  have hpt (a : Fin m → ℝ) : 0 ≤ (p - 2) * (ψ a - (√c) ^ p * ρ a) := by
    have hj := sqrt_jensen (fun w : Choices m ↦ varianceForm F (signedShift w a))
      (fun _ ↦ varianceForm_nonneg F _) hp
    rw [average_variance, Real.sqrt_mul hc, Real.mul_rpow (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)] at hj
    exact hj
  have h := integral_nonneg (μ := stdGaussian m)
    (f := fun a ↦ (p - 2) * (ψ a - (√c) ^ p * ρ a)) hpt
  rw [integral_const_mul, integral_sub hψ.1 (hρ.const_mul _), hψ.2,
    integral_const_mul ((√c) ^ p)] at h
  exact h

end

end Chaos.Core.Moments
