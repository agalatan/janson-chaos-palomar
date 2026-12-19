module

public import Chaos.Statement
public import Chaos.Core.Gaussian

@[expose] public section

/-!
# Gaussian creation operators and real and complex Wick products

Agent-ID: codex-4db8 · #1203
-/

open MvPolynomial

namespace Chaos.Core

variable {n k : ℕ} {P : MvPolynomial (Fin n) ℝ}

/-- The empty product belongs to chaos of order zero. -/
theorem WienerChaos.one : WienerChaos 0 (1 : MvPolynomial (Fin n) ℝ) where
  deg := by simp
  eig := by
    rw [← map_one (C : ℝ →+* MvPolynomial (Fin n) ℝ), ouL_C]
    simp

/-- Multiplication by a coordinate minus differentiation raises the order by one. -/
theorem WienerChaos.create (hP : WienerChaos k P) (i : Fin n) :
    WienerChaos (k + 1) (X i * P - MvPolynomial.pderiv i P) := by
  have hx : ouL (X i : MvPolynomial (Fin n) ℝ) = -X i := by
    rw [ouL_apply, Finset.sum_eq_single i]
    · rw [pderiv_X_self, MvPolynomial.pderiv_one, mul_one, zero_sub]
    · intro j _ hji
      rw [pderiv_X_of_ne hji.symm, map_zero, mul_zero, sub_zero]
    · simp
  have hg : gam (X i) P = MvPolynomial.pderiv i P := by
    rw [gam, Finset.sum_eq_single i]
    · rw [pderiv_X_self, one_mul]
    · intro j _ hji
      rw [pderiv_X_of_ne hji.symm, zero_mul]
    · simp
  have he : ouL P = -(C (k : ℝ) * P) := by rw [map_natCast, hP.eig]
  have h : ouL (X i * P - MvPolynomial.pderiv i P) =
      -(((k + 1 : ℕ) : MvPolynomial (Fin n) ℝ) * (X i * P - MvPolynomial.pderiv i P)) := by
    rw [map_sub, ouL_mul, ouL_pderiv, hx, hg, he, map_neg, pderiv_C_mul,
      map_natCast, Nat.cast_succ]
    ring
  by_cases hz : X i * P - MvPolynomial.pderiv i P = 0
  · rw [hz]
    exact WienerChaos.zero _
  exact ⟨(totalDegree_eq_of_ouL_eig h hz).le, h⟩

end Chaos.Core

namespace Chaos

variable {n k p q : ℕ}

private theorem wickWord_mem (l : List (Fin n)) :
    Core.WienerChaos l.length (wickWord l) := by
  induction l with
  | nil => exact Core.WienerChaos.one
  | cons i l ih => exact ih.create i

/-- An arbitrary real tensor gives a chaos of its own order. -/
theorem wickPolynomial_mem (T : (Fin k → Fin n) → ℝ) :
    IsRealChaos k (wickPolynomial T) := by
  have h : Core.WienerChaos k (wickPolynomial T) := by
    unfold wickPolynomial
    apply Core.WienerChaos.finset_sum
    intro a _
    simpa only [List.length_ofFn] using (wickWord_mem (List.ofFn a)).const_mul (T a)
  exact ⟨h.deg, h.eig⟩

private def InPair (k : ℕ) (P : ComplexPair n) : Prop :=
  Core.WienerChaos k P.1 ∧ Core.WienerChaos k P.2

private theorem complexWord_mem (l : List (Fin n × Bool)) :
    InPair l.length (complexWord l) := by
  induction l with
  | nil => exact ⟨Core.WienerChaos.one, Core.WienerChaos.zero _⟩
  | cons a l ih =>
    obtain ⟨i, bar⟩ := a
    simp only [InPair, complexWord, createComplex, List.length_cons]
    exact ⟨((ih.1.create _).sub ((ih.2.create _).const_mul _)).const_mul _,
      ((ih.2.create _).add ((ih.1.create _).const_mul _)).const_mul _⟩

private theorem InPair.scale {P : ComplexPair n} (h : InPair k P) (z : ℂ) :
    InPair k (scalePair z P) :=
  ⟨(h.1.const_mul _).sub (h.2.const_mul _), (h.2.const_mul _).add (h.1.const_mul _)⟩

private theorem InPair.sum {α : Type*} (s : Finset α) {P : α → ComplexPair n}
    (h : ∀ i, InPair k (P i)) : InPair k (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨Core.WienerChaos.zero _, Core.WienerChaos.zero _⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨(h i).1.add ih.1, (h i).2.add ih.2⟩

/-- Both components of a complex Wick sum have the total order p + q. -/
theorem complexWickPolynomial_mem (c : (Fin p → Fin n) → (Fin q → Fin n) → ℂ) :
    IsRealChaos (p + q) (complexWickPolynomial c).1 ∧
      IsRealChaos (p + q) (complexWickPolynomial c).2 := by
  have h : InPair (p + q) (complexWickPolynomial c) := by
    unfold complexWickPolynomial
    apply InPair.sum
    intro a
    apply InPair.sum
    intro b
    apply InPair.scale
    simpa only [List.length_append, List.length_map, List.length_ofFn] using
      complexWord_mem ((List.ofFn a).map (fun i ↦ (i, false)) ++
        (List.ofFn b).map (fun i ↦ (i, true)))
  exact ⟨⟨h.1.deg, h.1.eig⟩, ⟨h.2.deg, h.2.eig⟩⟩

end Chaos

open scoped ComplexConjugate

namespace Chaos

variable {n : ℕ}

/-- The complex creation step multiplies by the chosen Gaussian coordinate and subtracts
the corresponding linear combination of the two real partial derivatives. -/
theorem evalPair_createComplex (i : Fin n) (bar : Bool) (P : ComplexPair n)
    (x : Fin (n + n) → ℝ) :
    evalPair (createComplex i bar P) x =
      (if bar then conj (stdComplexCoord n i x) else stdComplexCoord n i x) * evalPair P x -
        (evalPair (pderiv (Fin.castAdd n i) P.1, pderiv (Fin.castAdd n i) P.2) x +
          (if bar then -Complex.I else Complex.I) *
            evalPair (pderiv (Fin.natAdd n i) P.1, pderiv (Fin.natAdd n i) P.2) x) /
          ((√2 : ℝ) : ℂ) := by
  cases bar <;> apply Complex.ext <;>
    simp [evalPair, createComplex, create, stdComplexCoord] <;> ring

/-- The modulus of the evaluated pair is the Euclidean length of its two components. -/
theorem norm_evalPair (P : ComplexPair n) (x : Fin (n + n) → ℝ) :
    ‖evalPair P x‖ = √(eval x P.1 ^ 2 + eval x P.2 ^ 2) :=
  Complex.norm_eq_sqrt_sq_add_sq (evalPair P x)

/-- Squaring the modulus adds the squares of the two real components. -/
theorem norm_evalPair_sq (P : ComplexPair n) (x : Fin (n + n) → ℝ) :
    ‖evalPair P x‖ ^ 2 = eval x P.1 ^ 2 + eval x P.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rfl

end Chaos
