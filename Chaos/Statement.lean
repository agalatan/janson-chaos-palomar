module

public import Mathlib

@[expose] public section

/-!
# Definitions for the moment comparisons on Gaussian chaos

Fix n independent standard real Gaussian coordinates. Their Ornstein–Uhlenbeck
generator is the Laplacian minus the radial derivative. A real polynomial is in
the homogeneous Wiener chaos of order k if it has degree at most k and generator
eigenvalue −k (`IsRealChaos`). The degree bound follows from the eigenvalue
equation (`Chaos.isRealChaos_iff_ornsteinUhlenbeck`).

This file contains definitions only and imports only Mathlib. The statements are
in the companion files:

* `Chaos.Moments`: for every real p ≥ 1 the p-th absolute moment of a chaos of
  positive order is at most that of the centered Gaussian with the same second
  moment when p ≤ 2 and at least that moment when p ≥ 2, with equality exactly
  for p = 2, in order one, or for the zero polynomial (`janson_moments`); and the
  comparison of squared excesses at every positive threshold.
* `Chaos.MainResult`: the case p = 1, with the constant √(2/π) for one real
  component and √π/2 for two components of the same positive order.

The Wick presentations below give explicit elements of the chaos: the Wick
polynomial of an arbitrary real tensor, and the complex Wick polynomial of any
bidegree.

Agent-ID: codex-4db8 · #1203
-/

open MeasureTheory ProbabilityTheory MvPolynomial

noncomputable section
namespace Chaos

/-- The joint law of n independent standard normal variables. -/
def gaussianMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

variable {n : ℕ}

/-- The Ornstein–Uhlenbeck generator Δ − x · ∇ on real polynomials. -/
def ornsteinUhlenbeck (F : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, (pderiv i (pderiv i F) - X i * pderiv i F)

/-- Real homogeneous Wiener chaos of order k. The zero polynomial belongs to every order. -/
def IsRealChaos (k : ℕ) (F : MvPolynomial (Fin n) ℝ) : Prop :=
  F.totalDegree ≤ k ∧ ornsteinUhlenbeck F = -((k : MvPolynomial (Fin n) ℝ) * F)

variable {k p q : ℕ}

/-! ## Wick presentations

Multiplication by a coordinate followed by subtraction of the corresponding
derivative is the Gaussian creation operator. Repeated indices are allowed.
The two coefficient arrays below need no symmetry assumption.
-/

/-- Append one real Gaussian to a Wick product. -/
def create (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :=
  X i * P - pderiv i P

/-- The order of the list is the order of the Wick product. -/
def wickWord : List (Fin n) → MvPolynomial (Fin n) ℝ
  | [] => 1
  | i :: is => create i (wickWord is)

/-- Real multiple Wiener integral of a tensor, in polynomial form. -/
def wickPolynomial (T : (Fin k → Fin n) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ a, C (T a) * wickWord (List.ofFn a)

/-- The Wick polynomial of a real tensor as a function of the Gaussian coordinates. -/
def realWick (T : (Fin k → Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  eval x (wickPolynomial T)

/-- A standard complex Gaussian uses two independent standard real coordinates. -/
def stdComplexCoord (n : ℕ) (i : Fin n) (x : Fin (n + n) → ℝ) : ℂ :=
  ⟨x (Fin.castAdd n i) / √2, x (Fin.natAdd n i) / √2⟩

/-- Real and imaginary polynomials on the same realification. -/
abbrev ComplexPair (n : ℕ) := MvPolynomial (Fin (n+n)) ℝ × MvPolynomial (Fin (n+n)) ℝ

/-- The complex value of a pair of real polynomials: real part first, imaginary part second. -/
def evalPair (P : ComplexPair n) (x : Fin (n+n) → ℝ) : ℂ :=
  ⟨eval x P.1, eval x P.2⟩

/-- For a standard coordinate Z, apply (createₓ + i createᵧ)/√2.
For its conjugate, change the sign of the imaginary term. -/
def createComplex (i : Fin n) (bar : Bool) (P : ComplexPair n) : ComplexPair n :=
  let a := Fin.castAdd n i
  let b := Fin.natAdd n i
  let s : ℝ := if bar then -1 else 1
  (C (√2)⁻¹ * (create a P.1 - C s * create b P.2),
   C (√2)⁻¹ * (create a P.2 + C s * create b P.1))

/-- The complex Wick product of a list of coordinates, each plain (`false`) or
conjugated (`true`). The length of the list is the total order. -/
def complexWord : List (Fin n × Bool) → ComplexPair n
  | [] => (1, 0)
  | (i, bar) :: is => createComplex i bar (complexWord is)

/-- Multiply a polynomial pair by a complex scalar. -/
def scalePair (z : ℂ) (P : ComplexPair n) : ComplexPair n :=
  (C z.re * P.1 - C z.im * P.2, C z.re * P.2 + C z.im * P.1)

/-- The first p slots use Z and the last q slots use its conjugate. -/
def complexWickPolynomial (c : (Fin p → Fin n) → (Fin q → Fin n) → ℂ) : ComplexPair n :=
  ∑ a, ∑ b, scalePair (c a b) (complexWord
    ((List.ofFn a).map (fun i ↦ (i, false)) ++ (List.ofFn b).map (fun i ↦ (i, true))))

/-- The complex Wick polynomial of bidegree (p, q) as a complex-valued function of the
2n real Gaussian coordinates. -/
def complexWick (c : (Fin p → Fin n) → (Fin q → Fin n) → ℂ) (x : Fin (n+n) → ℝ) : ℂ :=
  evalPair (complexWickPolynomial c) x

end Chaos
