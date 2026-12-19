module

public import Mathlib

@[expose] public section

/-!
# Degree-generic Gaussian measure, Ornstein–Uhlenbeck algebra, and Wiener chaos core

1. **Polynomial Ornstein–Uhlenbeck calculus** on `MvPolynomial ι ℝ`: the generator
   `ouL P = ∑ i, (∂ᵢ² P - xᵢ ∂ᵢ P)`, carré du champ `gam P Q = ∑ i, ∂ᵢ P · ∂ᵢ Q`, Leibniz and
   commutation rules (`ouL_mul`, `ouL_pderiv`), and abstract Gaussian expectations
   (`IsGaussianExpectation`).
2. **Degree-generic homogeneous Wiener chaos (`WienerChaos k F`)**:
   `F.totalDegree ≤ k ∧ ouL F = -((k : MvPolynomial ι ℝ) * F)`, linear closure, coordinate
   differentiation `WienerChaos (k + 1) F → WienerChaos k (pderiv j F)`, and automatic recovery
   of the degree bound from the generator eigenvalue equation (`WienerChaos.of_ouL`).
3. **Standard Gaussian measure and Stein integration by parts** on `Fin d → ℝ`:
   `stdGaussian d`, `gaussE d`, `stein_scalar`, `stein_coordinate`, polynomial integrability,
   strict positivity of `gaussE` on nonzero squares (`gaussE_sq_pos`), and Dirichlet energy
   expectation (`WienerChaos.gamma_mean`).
-/

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped NNReal

namespace Chaos.Core

noncomputable section

/-! ### Section 1: Partial derivatives and polynomial Ornstein–Uhlenbeck generator -/

section derivations

/-- An additive map commutes with multiplication by a numeral. -/
private lemma ofNat_mul_apply {R S F : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [FunLike F R S] [AddMonoidHomClass F R S] (f : F) (n : ℕ) [n.AtLeastTwo] (x : R) :
    f ((OfNat.ofNat n : R) * x) = (OfNat.ofNat n : S) * f x := by
  change f ((n : R) * x) = (n : S) * f x
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

variable {ι : Type*}

/-- Partial derivatives commute on `MvPolynomial ι ℝ`. -/
private lemma pderiv_pderiv_comm (i j : ι) (P : MvPolynomial ι ℝ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, pderiv_monomial, pderiv_monomial, pderiv_monomial]
    by_cases h : i = j
    · subst h; rfl
    · rw [tsub_right_comm]
      congr 1
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, h, Ne.symm h, ↓reduceIte,
        tsub_zero]
      ring
  | add p q hp hq => simp only [map_add, hp, hq]

lemma C_mul_apply (E : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (c : ℝ) (P : MvPolynomial ι ℝ) :
    E (C c * P) = c * E P := by
  rw [C_mul', map_smul, smul_eq_mul]

/-- Differentiating lowers `totalDegree` by at least `1` (or yields `0`). -/
private lemma totalDegree_pderiv_le (i : ι) (P : MvPolynomial ι ℝ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  change (pderiv i P).support.sup (fun s ↦ s.sum fun _ e ↦ e) ≤ P.totalDegree - 1
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hmem : s + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, zero_mul])
  have hle : (s + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

/-- A polynomial of `totalDegree = 0` is a constant `C (constantCoeff P)`. -/
lemma eq_C_of_totalDegree_eq_zero {P : MvPolynomial ι ℝ} (h : P.totalDegree = 0) :
    P = C (constantCoeff P) :=
  MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h

end derivations

section ou_algebra

variable {ι : Type*} [Fintype ι]

/-- The **Ornstein–Uhlenbeck generator** `L = ∑ᵢ (∂ᵢ² − xᵢ ∂ᵢ)`. -/
def ouL : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ where
  toFun P := ∑ i, (pderiv i (pderiv i P) - X i * pderiv i P)
  map_add' P Q := by
    simp only [map_add, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c P := by
    simp only [Derivation.map_smul, RingHom.id_apply, Finset.smul_sum, smul_sub, mul_smul_comm]

lemma ouL_apply (P : MvPolynomial ι ℝ) :
    ouL P = ∑ i, (pderiv i (pderiv i P) - X i * pderiv i P) := rfl

lemma ouL_C (c : ℝ) : ouL (C c : MvPolynomial ι ℝ) = 0 := by
  simp [ouL_apply]

private lemma ouL_C_mul (c : ℝ) (P : MvPolynomial ι ℝ) : ouL (C c * P) = C c * ouL P := by
  rw [C_mul', C_mul', map_smul]

/-- The **carré du champ** `Γ(P, Q) = ∑ᵢ ∂ᵢP · ∂ᵢQ`. -/
def gam (P Q : MvPolynomial ι ℝ) : MvPolynomial ι ℝ := ∑ i, pderiv i P * pderiv i Q

private lemma gam_comm (P Q : MvPolynomial ι ℝ) : gam P Q = gam Q P :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma gam_mul_left (P R Z : MvPolynomial ι ℝ) : gam (P * R) Z = P * gam R Z + R * gam P Z := by
  simp only [gam, pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Leibniz rule for the Ornstein–Uhlenbeck generator. -/
lemma ouL_mul (P Q : MvPolynomial ι ℝ) :
    ouL (P * Q) = P * ouL Q + Q * ouL P + 2 * gam P Q := by
  simp only [ouL_apply, gam, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [pderiv_mul, map_add]
  ring

/-- The commutation `L ∂ⱼ = ∂ⱼ L + ∂ⱼ`. -/
lemma ouL_pderiv [DecidableEq ι] (j : ι) (P : MvPolynomial ι ℝ) :
    ouL (pderiv j P) = pderiv j (ouL P) + pderiv j P := by
  have hs : ∑ i, Pi.single (M := fun _ ↦ MvPolynomial ι ℝ) j 1 i * pderiv i P
      = pderiv j P := by
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [ouL_apply, ouL_apply, map_sum]
  conv_rhs => rw [← hs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, pderiv_mul, pderiv_X, pderiv_pderiv_comm i j P,
    pderiv_pderiv_comm i j (pderiv i P)]
  ring

/-! ### Section 2: Degree-generic Wiener chaos `WienerChaos k` -/

/-- **Degree-`k` homogeneous real Wiener chaos**: polynomials of total degree `≤ k` that are
eigenfunctions of `ouL` with eigenvalue `-k`. -/
structure WienerChaos (k : ℕ) (F : MvPolynomial ι ℝ) : Prop where
  deg : F.totalDegree ≤ k
  eig : ouL F = -((k : MvPolynomial ι ℝ) * F)

lemma WienerChaos.zero (k : ℕ) : WienerChaos k (0 : MvPolynomial ι ℝ) where
  deg := by simp
  eig := by simp

lemma WienerChaos.add {k : ℕ} {a b : MvPolynomial ι ℝ}
    (ha : WienerChaos k a) (hb : WienerChaos k b) : WienerChaos k (a + b) where
  deg := (MvPolynomial.totalDegree_add a b).trans (max_le ha.deg hb.deg)
  eig := by rw [map_add, ha.eig, hb.eig]; ring

lemma WienerChaos.sub {k : ℕ} {a b : MvPolynomial ι ℝ}
    (ha : WienerChaos k a) (hb : WienerChaos k b) : WienerChaos k (a - b) where
  deg := (MvPolynomial.totalDegree_sub a b).trans (max_le ha.deg hb.deg)
  eig := by rw [map_sub, ha.eig, hb.eig]; ring

lemma WienerChaos.neg {k : ℕ} {a : MvPolynomial ι ℝ} (ha : WienerChaos k a) :
    WienerChaos k (-a) where
  deg := by simpa using ha.deg
  eig := by rw [map_neg, ha.eig]; ring

lemma WienerChaos.const_mul {k : ℕ} {P : MvPolynomial ι ℝ} (hP : WienerChaos k P) (c : ℝ) :
    WienerChaos k (C c * P) where
  deg := (MvPolynomial.totalDegree_mul (C c) P).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.deg)
  eig := by rw [ouL_C_mul, hP.eig]; ring

lemma WienerChaos.finset_sum {κ : Type*} {k : ℕ} (s : Finset κ) {P : κ → MvPolynomial ι ℝ}
    (hP : ∀ j ∈ s, WienerChaos k (P j)) : WienerChaos k (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WienerChaos.zero k
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hP j (Finset.mem_insert_self j s)).add
      (ih fun j' hj' ↦ hP j' (Finset.mem_insert_of_mem hj'))

lemma WienerChaos.pderiv [DecidableEq ι] {k : ℕ} {F : MvPolynomial ι ℝ}
    (hF : WienerChaos (k + 1) F) (j : ι) : WienerChaos k (MvPolynomial.pderiv j F) where
  deg := (totalDegree_pderiv_le j F).trans (by have := hF.deg; omega)
  eig := by
    rw [ouL_pderiv, hF.eig, map_neg]
    have hcm : MvPolynomial.pderiv j (((k + 1 : ℕ) : MvPolynomial ι ℝ) * F) =
        ((k + 1 : ℕ) : MvPolynomial ι ℝ) * MvPolynomial.pderiv j F := by
      rw [show ((k + 1 : ℕ) : MvPolynomial ι ℝ) = C ((k + 1 : ℕ) : ℝ) by simp, pderiv_C_mul]
    rw [hcm]
    push_cast
    ring

/-- Action of `ouL` on a monomial `monomial s a`. -/
private lemma ouL_monomial (s : ι →₀ ℕ) (a : ℝ) :
    ouL (monomial s a) =
      (∑ i : ι, pderiv i (pderiv i (monomial s a))) -
        ((s.sum fun _ e ↦ e : ℕ) : MvPolynomial ι ℝ) * monomial s a := by
  classical
  rw [ouL_apply, Finset.sum_sub_distrib]
  congr 1
  have h1 (i : ι) : X i * pderiv i (monomial s a) = C (s i : ℝ) * monomial s a := by
    rw [pderiv_monomial]
    by_cases hi : s i = 0
    · simp [hi]
    · rw [X, monomial_mul_monomial, C_mul_monomial, one_mul, mul_comm (s i : ℝ) a]
      refine congrArg (fun m ↦ monomial m (a * (s i : ℝ))) ?_
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp only [↓reduceIte]; omega
      · simp only [hji, ↓reduceIte, zero_add, tsub_zero]
  simp_rw [h1, ← Finset.sum_mul]
  congr 1
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp only [Nat.cast_sum, map_natCast]

/-- `MvPolynomial.coeff t (pderiv i (pderiv i (monomial s a))) = 0` whenever
`s.sum (fun _ e ↦ e) ≤ t.sum (fun _ e ↦ e)`. -/
private lemma coeff_pderiv_pderiv_monomial_zero (i : ι) (s t : ι →₀ ℕ) (a : ℝ)
    (hle : s.sum (fun _ e ↦ e) ≤ t.sum (fun _ e ↦ e)) :
    (pderiv i (pderiv i (monomial s a))).coeff t = 0 := by
  classical
  rw [pderiv_monomial, pderiv_monomial, coeff_monomial]
  split_ifs with h
  · by_cases hs : 2 ≤ s i
    · exfalso
      have hsum : (s - Finsupp.single i 1 - Finsupp.single i 1).sum (fun _ e ↦ e) + 2 =
          s.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ x ∈ Finset.univ.erase i,
            ((s - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ)) : ι →₀ ℕ) x =
            ∑ x ∈ Finset.univ.erase i, s x := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i ≠ j := Ne.symm (Finset.mem_erase.1 hj).1
          simp [Finsupp.tsub_apply, hne]
        rw [hrest]
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      rw [h] at hsum
      omega
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rcases (show s i = 0 ∨ s i = 1 by omega) with h0 | h0 <;> simp [h0]
  · rfl

/-- If `ouL P = -(k * P)` and `P ≠ 0`, then `P.totalDegree = k`. -/
lemma totalDegree_eq_of_ouL_eig {k : ℕ} {P : MvPolynomial ι ℝ}
    (heig : ouL P = -((k : MvPolynomial ι ℝ) * P)) (hP : P ≠ 0) :
    P.totalDegree = k := by
  classical
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.2 hP
  obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_max_image P.support (fun s ↦ s.sum fun _ e ↦ e) hne
  set dt : ℕ := t.sum fun _ e ↦ e
  have ht_deg : dt = P.totalDegree :=
    le_antisymm (MvPolynomial.le_totalDegree ht_mem) (Finset.sup_le ht_max)
  have hcoeff := congrArg (fun Q : MvPolynomial ι ℝ ↦ Q.coeff t) heig
  have hL : (ouL P).coeff t = -(dt : ℝ) * P.coeff t := by
    conv_lhs => rw [P.as_sum, map_sum]
    simp_rw [ouL_monomial, coeff_sum, coeff_sub, coeff_sum]
    have hlap : ∀ s ∈ P.support,
        ∑ i : ι, (pderiv i (pderiv i (monomial s (P.coeff s)))).coeff t = 0 := fun s hs ↦
      Finset.sum_eq_zero fun i _ ↦ coeff_pderiv_pderiv_monomial_zero i s t (P.coeff s) (ht_max s hs)
    have hdiag : ∑ s ∈ P.support,
        (∑ i : ι, (pderiv i (pderiv i (monomial s (P.coeff s)))).coeff t -
          (((s.sum fun _ e ↦ e : ℕ) : MvPolynomial ι ℝ) * monomial s (P.coeff s)).coeff t) =
        -((dt : ℝ) * P.coeff t) := by
      rw [Finset.sum_eq_single t]
      · rw [hlap t ht_mem, zero_sub]
        change -(C (dt : ℝ) * monomial t (P.coeff t)).coeff t = -((dt : ℝ) * P.coeff t)
        rw [C_mul_monomial, coeff_monomial]
        simp
      · intro s hs hst
        rw [hlap s hs, zero_sub]
        set ds : ℕ := s.sum fun _ e ↦ e
        have hnat : ((ds : ℕ) : MvPolynomial ι ℝ) = C (ds : ℝ) := by rw [map_natCast]
        rw [hnat, C_mul_monomial, coeff_monomial]
        simp [hst]
      · exact fun h ↦ absurd ht_mem h
    simpa [neg_mul] using hdiag
  have hR : (-((k : MvPolynomial ι ℝ) * P)).coeff t = -(k : ℝ) * P.coeff t := by
    rw [show ((k : MvPolynomial ι ℝ)) = C (k : ℝ) by simp, coeff_neg, coeff_C_mul]
    ring
  rw [hL, hR] at hcoeff
  have hcast : (dt : ℝ) = (k : ℝ) := by
    have : (-(dt : ℝ) - -(k : ℝ)) * P.coeff t = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h2
    · linarith
    · exact absurd h2 (MvPolynomial.mem_support_iff.1 ht_mem)
  exact ht_deg.symm.trans (Nat.cast_injective hcast)

/-- The Ornstein–Uhlenbeck eigenvalue equation alone implies the degree bound. -/
lemma WienerChaos.of_ouL {k : ℕ} {P : MvPolynomial ι ℝ}
    (heig : ouL P = -((k : MvPolynomial ι ℝ) * P)) : WienerChaos k P := by
  by_cases h0 : P = 0
  · exact h0 ▸ WienerChaos.zero k
  · exact ⟨(totalDegree_eq_of_ouL_eig heig h0).le, heig⟩

/-! ### Section 3: Abstract Gaussian expectation on polynomials -/

/-- A **Gaussian expectation** on polynomials: a normalized linear functional satisfying
`E[xᵢ P] = E[∂ᵢ P]`. -/
structure IsGaussianExpectation (E : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) : Prop where
  one : E 1 = 1
  ibp : ∀ (i : ι) (P : MvPolynomial ι ℝ), E (X i * P) = E (pderiv i P)

omit [Fintype ι] in
lemma IsGaussianExpectation.const {E : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}
    (hE : IsGaussianExpectation E) (c : ℝ) : E (C c) = c := by
  rw [← mul_one (C c), C_mul_apply, hE.one, mul_one]

lemma IsGaussianExpectation.ouL_eq_zero {E : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}
    (hE : IsGaussianExpectation E) (P : MvPolynomial ι ℝ) : E (ouL P) = 0 := by
  rw [ouL_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_sub, hE.ibp, sub_self]

lemma IsGaussianExpectation.ibp_ouL {E : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}
    (hE : IsGaussianExpectation E) (P Q : MvPolynomial ι ℝ) :
    E (P * ouL Q) = -E (gam P Q) := by
  have h1 : E (ouL (P * Q)) = 0 := hE.ouL_eq_zero (P * Q)
  have h2 : E (P * ouL Q) = E (Q * ouL P) := by
    have hsub : ∀ (A B : MvPolynomial ι ℝ) (i : ι),
        E (A * (pderiv i (pderiv i B) - X i * pderiv i B)) = -E (pderiv i A * pderiv i B) := by
      intro A B i
      have hmul : X i * (A * pderiv i B) = A * (X i * pderiv i B) := by ring
      have hibp := hE.ibp i (A * pderiv i B)
      rw [hmul, pderiv_mul, map_add] at hibp
      rw [mul_sub, map_sub, hibp]
      ring
    have hP : E (P * ouL Q) = -E (gam P Q) := by
      rw [ouL_apply, Finset.mul_sum, map_sum, gam, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsub P Q i
    have hQ : E (Q * ouL P) = -E (gam Q P) := by
      rw [ouL_apply, Finset.mul_sum, map_sum, gam, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsub Q P i
    rw [hP, hQ, gam_comm]
  rw [ouL_mul, map_add, map_add, ofNat_mul_apply] at h1
  linarith

lemma IsGaussianExpectation.ortho_eigen {E : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}
    (hE : IsGaussianExpectation E) {a b : ℝ} {P Q : MvPolynomial ι ℝ}
    (hab : a ≠ b) (hP : ouL P = C a * P) (hQ : ouL Q = C b * Q) : E (P * Q) = 0 := by
  have h1 : E (P * ouL Q) = b * E (P * Q) := by
    rw [hQ, show P * (C b * Q) = C b * (P * Q) by ring, C_mul_apply]
  have h2 : E (Q * ouL P) = a * E (P * Q) := by
    rw [hP, show Q * (C a * P) = C a * (P * Q) by ring, C_mul_apply]
  have h3 : E (P * ouL Q) = E (Q * ouL P) := by
    rw [hE.ibp_ouL, hE.ibp_ouL, gam_comm]
  have h4 : (a - b) * E (P * Q) = 0 := by linarith
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hab)

end ou_algebra

/-! ### Section 4: Standard Gaussian measure on `Fin d → ℝ` and Stein IBP -/

/-- The standard Gaussian measure on `Fin d → ℝ`. -/
def stdGaussian (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (stdGaussian d) := by
  unfold stdGaussian; infer_instance

instance (d : ℕ) : Measure.IsOpenPosMeasure (stdGaussian d) := by
  let _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  unfold stdGaussian
  infer_instance

lemma integrable_pow_gaussian (k : ℕ) : Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 1) := by
  have h : Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

lemma integrable_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x ↦ MvPolynomial.eval x p) (stdGaussian d) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    have h : Integrable (fun x : Fin d → ℝ ↦ ∏ j, x j ^ s j) (stdGaussian d) :=
      Integrable.fintype_prod (f := fun j (t : ℝ) ↦ t ^ s j) fun _ ↦ integrable_pow_gaussian _
    refine (h.const_mul a).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

lemma integrable_of_abs_le_eval {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : AEStronglyMeasurable F (stdGaussian d)) (p : MvPolynomial (Fin d) ℝ)
    (h : ∀ x, |F x| ≤ MvPolynomial.eval x p) : Integrable F (stdGaussian d) :=
  (integrable_eval p).mono' hF (Filter.Eventually.of_forall h)

lemma memLp_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    MemLp (fun x ↦ MvPolynomial.eval x p) 2 (stdGaussian d) := by
  rw [memLp_two_iff_integrable_sq (MvPolynomial.continuous_eval p).aestronglyMeasurable]
  exact (integrable_eval (p * p)).congr (Filter.Eventually.of_forall fun x ↦ by
    simp only [map_mul]; ring)

theorem stein_scalar {f f' : ℝ → ℝ} (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hf : Integrable f (gaussianReal 0 1)) (hf' : Integrable f' (gaussianReal 0 1))
    (hxf : Integrable (fun t ↦ t * f t) (gaussianReal 0 1)) :
    ∫ t, t * f t ∂(gaussianReal 0 1) = ∫ t, f' t ∂(gaussianReal 0 1) := by
  have hpdf (t : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
    have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-t) t := by
      have h := ((hasDerivAt_pow 2 t).neg).div_const 2
      have e : -(((2 : ℕ) : ℝ) * t ^ (2 - 1)) / 2 = -t := by norm_num; ring
      rwa [e] at h
    convert hd.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
    · simp [gaussianPDFReal_def]
    · simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]; ring
  have hiff : ∀ g : ℝ → ℝ, Integrable g (gaussianReal 0 1) ↔
      Integrable (fun t ↦ gaussianPDFReal 0 1 t * g t) := fun g ↦ by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun x ↦ gaussianPDF_lt_top (μ := 0) (v := 1) (x := x))]
    simp only [toReal_gaussianPDF, mul_comm]
  have hneg : Integrable (fun t ↦ (-t * gaussianPDFReal 0 1 t) * f t) := by
    convert ((hiff (fun t ↦ t * f t)).mp hxf).neg using 1
    ext t; simp only [Pi.neg_apply]; ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gaussianPDFReal 0 1) (u' := fun t ↦ -t * gaussianPDFReal 0 1 t)
    (v := f) (v' := f')
    (fun t _ ↦ hpdf t) (fun t _ ↦ hderiv t) ((hiff f').mp hf') hneg ((hiff f).mp hf)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
      integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  calc
    (∫ t, gaussianPDFReal 0 1 t * (t * f t)) =
        -(∫ t, (-t * gaussianPDFReal 0 1 t) * f t) := by
      rw [← integral_neg]; congr 1; ext t; ring
    _ = ∫ t, gaussianPDFReal 0 1 t * f' t := h.symm

theorem stein_coordinate {d : ℕ} (j : Fin d) (F D : (Fin d → ℝ) → ℝ)
    (hF : Integrable F (stdGaussian d)) (hD : Integrable D (stdGaussian d))
    (hxF : Integrable (fun x ↦ x j * F x) (stdGaussian d))
    (hderiv : ∀ x, HasDerivAt (fun t ↦ F (Function.update x j t)) (D x) (x j)) :
    ∫ x, D x ∂(stdGaussian d) = ∫ x, x j * F x ∂(stdGaussian d) := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) j).symm
        ((gaussianReal 0 1).prod (stdGaussian n)) (stdGaussian (n + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ ↦ gaussianReal 0 1) j).symm _
    have key : ∀ G : (Fin (n + 1) → ℝ) → ℝ, Integrable G (stdGaussian (n + 1)) →
        Integrable (fun z : ℝ × (Fin n → ℝ) ↦ G (Fin.insertNth j z.1 z.2))
          ((gaussianReal 0 1).prod (stdGaussian n)) ∧
        ∫ x, G x ∂(stdGaussian (n + 1))
          = ∫ y, ∫ t, G (Fin.insertNth j t y) ∂(gaussianReal 0 1) ∂(stdGaussian n) := by
      intro G hG
      have hi : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ G (Fin.insertNth j z.1 z.2))
          ((gaussianReal 0 1).prod (stdGaussian n)) :=
        (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hG
      refine ⟨hi, ?_⟩
      rw [← integral_prod_symm _ hi]
      exact (hmp.integral_comp'
        (f := (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) j).symm) G).symm
    obtain ⟨hFi, -⟩ := key F hF
    obtain ⟨hDi, hDe⟩ := key D hD
    obtain ⟨hxFi, hxFe⟩ := key (fun x ↦ x j * F x) hxF
    rw [hDe, hxFe]
    refine integral_congr_ae ?_
    filter_upwards [hFi.prod_left_ae, hDi.prod_left_ae, hxFi.prod_left_ae] with y h1 h2 h3
    simp only [Fin.insertNth_apply_same] at h3 ⊢
    refine (stein_scalar (fun t ↦ ?_) h1 h2 h3).symm
    simpa only [Fin.update_insertNth, Fin.insertNth_apply_same] using hderiv (Fin.insertNth j t y)

lemma hasDerivAt_eval_update {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d)
    (t : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (Function.update x j s) p)
      (MvPolynomial.eval (Function.update x j t) (MvPolynomial.pderiv j p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun s ↦ Function.update x j s i) (if i = j then 1 else 0) t := by
      by_cases hij : i = j
      · subst hij; simpa using hasDerivAt_id' t
      · simpa [Function.update_of_ne hij, hij] using hasDerivAt_const t (x i)
    have e : MvPolynomial.eval (Function.update x j t)
          (MvPolynomial.pderiv j (p * MvPolynomial.X i))
        = MvPolynomial.eval (Function.update x j t) (MvPolynomial.pderiv j p)
            * Function.update x j t i
          + MvPolynomial.eval (Function.update x j t) p * (if i = j then 1 else 0) := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      simp only [map_add, smul_eq_mul, map_mul, MvPolynomial.eval_X, Pi.single_apply]
      split_ifs
      · simp only [map_one]; ring
      · simp only [map_zero]; ring
    rw [e]
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul hX

/-- The expectation of a polynomial under the standard Gaussian measure. -/
def gaussE (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun P := ∫ x, MvPolynomial.eval x P ∂(stdGaussian d)
  map_add' P Q := by
    simp only [map_add]
    exact integral_add (integrable_eval P) (integrable_eval Q)
  map_smul' c P := by
    simp only [MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

lemma gaussE_apply {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    gaussE d P = ∫ x, MvPolynomial.eval x P ∂(stdGaussian d) := rfl

theorem gaussE_isGaussianExpectation (d : ℕ) : IsGaussianExpectation (gaussE d) where
  one := by simp [gaussE_apply]
  ibp i P := by
    rw [gaussE_apply, gaussE_apply]
    have h := stein_coordinate i (fun x ↦ MvPolynomial.eval x P)
      (fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv i P)) (integrable_eval P)
      (integrable_eval _)
      ((integrable_eval (MvPolynomial.X i * P)).congr (Filter.Eventually.of_forall fun x ↦ by
        simp only [map_mul, MvPolynomial.eval_X]))
      fun x ↦ by
        have h := hasDerivAt_eval_update P x i (x i)
        rwa [Function.update_eq_self] at h
    rw [h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [map_mul, MvPolynomial.eval_X])

lemma gaussE_mul_self_nonneg {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : 0 ≤ gaussE d (P * P) := by
  rw [gaussE_apply]
  exact integral_nonneg fun x ↦ by simp only [map_mul]; exact mul_self_nonneg _

/-- The standard Gaussian sees every nonzero polynomial. -/
theorem gaussE_sq_pos {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (h : F ≠ 0) :
    0 < gaussE n (F ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, eval x F ≠ 0 := by
    by_contra! hz
    exact h (MvPolynomial.funext fun x ↦ by rw [hz, map_zero])
  rw [gaussE_apply]
  apply integral_pos_of_integrable_nonneg_ne_zero (MvPolynomial.continuous_eval _)
    (integrable_eval _) (fun y ↦ by rw [map_pow]; positivity) (x := x)
  rw [map_pow]
  exact pow_ne_zero _ hx

/-- The expected squared gradient of a normalized chaos polynomial is its chaos degree. -/
theorem WienerChaos.gamma_mean {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (hF : WienerChaos d F) (hV : gaussE n (F ^ 2) = 1) :
    gaussE n (gam F F) = (d : ℝ) := by
  have h := (gaussE_isGaussianExpectation n).ibp_ouL F F
  rw [hF.eig, show F * -((d : MvPolynomial (Fin n) ℝ) * F) =
      -(C (d : ℝ) * F ^ 2) by simp only [map_natCast]; ring, map_neg, C_mul_apply] at h
  rw [(neg_inj.mp h).symm, hV, mul_one]

end

end Chaos.Core
