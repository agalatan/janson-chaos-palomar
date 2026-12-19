module

public import Mathlib
public import Chaos.Countable
public import Chaos.Sharpness

@[expose] public section

/-!
# Sharp moment comparisons for real Gaussian chaoses

Fix a positive integer `d`. Among order-`d` chaoses of unit second moment, the
standard Gaussian gives the supremum of the absolute moments for `1 ≤ p < 2`
and the infimum for `p > 2` when the number of inputs may vary.
In orders two and above, neither extremum is attained.

We state the bounds first for polynomials in finitely many independent standard
Gaussian variables. One sequence of polynomials in each order witnesses sharpness
for every finite real p ≥ 1 and every positive excess threshold. We then give
the comparisons and equality cases on the L² closure for any countable sequence
of independent standard Gaussians.

These are the scalar results of Alin Galatan, *Sharp moment comparisons for
Gaussian chaoses* (https://doi.org/10.5281/zenodo.25365616).
-/

open Filter MeasureTheory MvPolynomial ProbabilityTheory
open scoped Topology

noncomputable section
namespace Janson

/-- The probability law of `n` independent standard real Gaussian variables. -/
def productLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

variable {n d : ℕ} {P : MvPolynomial (Fin n) ℝ} {p b : ℝ}

/-- The homogeneous Wiener chaos of order `d` is the eigenspace of the
Ornstein–Uhlenbeck operator `Δ − x · ∇` for the eigenvalue `−d`. -/
def InChaos (d : ℕ) (P : MvPolynomial (Fin n) ℝ) : Prop :=
  (∑ i, (pderiv i (pderiv i P) - X i * pderiv i P)) = -((d : MvPolynomial (Fin n) ℝ) * P)

/-- Compare the absolute moment of `P` with that of a centered Gaussian of the same
second moment. Equality holds only at the second moment, in order one or for zero. -/
theorem moments (hd : 0 < d) (hP : InChaos d P) (hp : 1 ≤ p) :
    let σ := √(∫ x, eval x P ^ 2 ∂productLaw n)
    let M := ∫ x, |eval x P| ^ p ∂productLaw n
    let G := σ ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
    Integrable (fun x ↦ |eval x P| ^ p) (productLaw n) ∧
      (p ≤ 2 → M ≤ G) ∧ (2 ≤ p → G ≤ M) ∧ (M = G ↔ p = 2 ∨ d = 1 ∨ P = 0) := by
  refine ⟨?_, Chaos.janson_moments_of_ornsteinUhlenbeck (F := P) hd hP hp⟩
  refine Chaos.Core.Moments.integrable_abs_rpow_of_nat (μ := Chaos.Core.stdGaussian n)
    (X := fun x ↦ eval x P) (le_trans zero_le_one hp)
    (MvPolynomial.continuous_eval P).measurable ?_
  intro k
  simpa only [map_pow] using Chaos.Core.integrable_eval (P ^ k)

/-- The sharp constant at the first absolute moment is `√(2 / π)`. -/
theorem firstMoment (hd : 0 < d) (hP : InChaos d P) :
    let M := ∫ x, |eval x P| ∂productLaw n
    let G := √(2 / Real.pi) * √(∫ x, eval x P ^ 2 ∂productLaw n)
    M ≤ G ∧ (M = G ↔ d = 1 ∨ P = 0) := by
  exact Chaos.janson (F := P) hd hP

/-- At each positive threshold, the expected squared excess of `|P|` dominates
that of the matching absolute Gaussian. Nonzero higher chaoses give a strict gap. -/
theorem squaredExcess (hd : 0 < d) (hP : InChaos d P) (hb : 0 < b) :
    let σ := √(∫ x, eval x P ^ 2 ∂productLaw n)
    let M := ∫ x, max (|eval x P| - b) 0 ^ 2 ∂productLaw n
    let G := ∫ z : ℝ, max (σ * |z| - b) 0 ^ 2 ∂gaussianReal 0 1
    G ≤ M ∧ (1 < d → P ≠ 0 → G < M) := by
  have h : Chaos.IsRealChaos d P := Chaos.isRealChaos_iff_ornsteinUhlenbeck.mpr hP
  exact ⟨Chaos.real_squared_excess hd h hb, fun hd' hn ↦
    Chaos.real_squared_excess_strict hd' h hn hb⟩

/-- For each fixed order, a single sequence of polynomials of unit second moment
approaches every Gaussian absolute moment and every Gaussian squared excess. -/
theorem sharpness (d : ℕ) (hd : 0 < d) :
    ∃ (N : ℕ → ℕ) (F : (j : ℕ) → MvPolynomial (Fin (N j)) ℝ),
      (∀ j, InChaos d (F j)) ∧
      (∀ j, ∫ x, eval x (F j) ^ 2 ∂productLaw (N j) = 1) ∧
      (∀ p : ℝ, 1 ≤ p →
        Tendsto (fun j ↦ ∫ x, |eval x (F j)| ^ p ∂productLaw (N j)) atTop
          (𝓝 (∫ z, |z| ^ p ∂gaussianReal 0 1))) ∧
      (∀ b : ℝ, 0 < b →
        Tendsto (fun j ↦ (∫ x, max (|eval x (F j)| - b) 0 ^ 2 ∂productLaw (N j)) -
          ∫ z, max (|z| - b) 0 ^ 2 ∂gaussianReal 0 1) atTop (𝓝 0)) := by
  obtain ⟨N, F, hF, h₂, hp, hb⟩ := Chaos.real_sharp d hd
  exact ⟨N, F, fun j ↦ (hF j).2, h₂, hp, hb⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : ℕ → Ω → ℝ} {f : Lp ℝ 2 μ}

/-- The L² closure of the order-`d` eigenpolynomials evaluated on finite prefixes of `Y`.
The law hypothesis in the following theorems requires each prefix to have law `productLaw n`. -/
def closedChaos (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (d : ℕ) : Set (Lp ℝ 2 μ) :=
  closure {g : Lp ℝ 2 μ | ∃ n : ℕ, ∃ P : MvPolynomial (Fin n) ℝ, InChaos d P ∧
    (fun ω ↦ eval (fun i : Fin n ↦ Y i.val ω) P) =ᵐ[μ] g}

/-- Each polynomial in the defining set represents a finite Hermite chaos element.
Pull it back along the corresponding prefix and take the L² closure. -/
private theorem mem_countable
    (hY : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ Y i.val ω) μ (productLaw n))
    (hf : f ∈ closedChaos μ Y d) : f ∈ Chaos.Core.countableWienerChaos Y hY d := by
  unfold closedChaos at hf
  unfold Chaos.Core.countableWienerChaos
  refine closure_mono ?_ hf
  rintro g ⟨n, Q, hQ, hrep⟩
  have h : Chaos.Core.WienerChaos d Q := Chaos.Core.WienerChaos.of_ouL hQ
  let u := (Chaos.Core.memLp_eval Q).toLp (fun x ↦ eval x Q)
  refine ⟨n, u, h.toLp_mem_wienerChaos, Lp.ext ?_⟩
  have he := (hY n).quasiMeasurePreserving.ae_eq_comp
    (MemLp.coeFn_toLp (Chaos.Core.memLp_eval Q))
  exact ((Lp.coeFn_compMeasurePreserving u (hY n)).trans he).trans hrep

variable [IsProbabilityMeasure μ]

/-- The moment comparisons and all equality cases hold on the entire closed chaos. -/
theorem closedMoments
    (hY : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ Y i.val ω) μ (productLaw n))
    (hd : 0 < d) (hf : f ∈ closedChaos μ Y d) (hp : 1 ≤ p) :
    let M := ∫ ω, |f ω| ^ p ∂μ
    let G := ‖f‖ ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
    Integrable (fun ω ↦ |f ω| ^ p) μ ∧
      (p ≤ 2 → M ≤ G) ∧ (2 ≤ p → G ≤ M) ∧ (M = G ↔ p = 2 ∨ d = 1 ∨ f = 0) := by
  have h := mem_countable hY hf
  exact ⟨Chaos.Core.integrable_abs_rpow_countable h (le_trans zero_le_one hp),
    Chaos.janson_moments_countable hd h hp⟩

/-- The first absolute moment bound and its equality cases on the closed chaos. -/
theorem closedFirstMoment
    (hY : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ Y i.val ω) μ (productLaw n))
    (hd : 0 < d) (hf : f ∈ closedChaos μ Y d) :
    (∫ ω, |f ω| ∂μ) ≤ √(2 / Real.pi) * ‖f‖ ∧
      ((∫ ω, |f ω| ∂μ) = √(2 / Real.pi) * ‖f‖ ↔ d = 1 ∨ f = 0) := by
  exact Chaos.real_l1_countable hd (mem_countable hY hf)

/-- On the closed chaos, equality in the squared excess comparison at even one
positive threshold characterizes elements in order one or the zero element. -/
theorem closedSquaredExcess
    (hY : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ Y i.val ω) μ (productLaw n))
    (hd : 0 < d) (hf : f ∈ closedChaos μ Y d) (hb : 0 < b) :
    let M := ∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ
    let G := ∫ z : ℝ, max (‖f‖ * |z| - b) 0 ^ 2 ∂gaussianReal 0 1
    G ≤ M ∧ (M = G ↔ d = 1 ∨ f = 0) := by
  have h := mem_countable hY hf
  exact ⟨Chaos.real_squared_excess_countable hd h hb,
    Chaos.real_squared_excess_eq_iff_countable hd h hb⟩

end Janson
end
