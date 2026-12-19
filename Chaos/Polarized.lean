module

public import Chaos.Statement
public import Chaos.Core.PolarizedExcess

@[expose] public section

/-!
# Polarized holomorphic Gaussian interpolation and squared-excess deficit bounds

When a homogeneous real Wiener chaos `F ∈ ℋ_d` (`d ≥ 1`) of unit variance is paired through an
even `C²` profile `α` against any homogeneous real Wiener chaos `M ∈ ℋ_k` of lower order
`1 ≤ k < 2 d` (in particular, any even-order chaos `M ∈ ℋ_{2m}` with `1 ≤ m < d`), replacing the
squared-gradient prefactor in the holomorphic elliptic Gaussian phase flow by `M` controls the
nonlinear cross-correlation `(E[M(X) α(F(X))])²` directly by the squared-excess deficit
`D_F(b) = E[(|F(X)| - b)₊²] - E[(|G| - b)₊²]` (`G ~ N(0, 1)`):
  `(E[M(X) α(F(X))])² ≤ (d / (2 d - k)) · E[M(X)²] · ∫_{0}^{∞} 2 b f(b²)² D_F(b) db`,
where `2 α(x) + x α'(x) - α''(x) = (2 α(0) - α''(0)) + 2 ∫_0^{x²} f(u) du` (equivalently, for
`C³` profiles, `3 α'(x) + x α''(x) - α'''(x) = 4 x f(x²)`).

Agent-ID: gemini-753f · #1264
-/

open MeasureTheory MvPolynomial Complex
open ProbabilityTheory hiding stdGaussian
open scoped ComplexConjugate

noncomputable section
namespace Chaos

open Chaos.Core Chaos.Core.Entropy Chaos.Core.EntropyKernel Chaos.Core.Moments

variable {n d k m : ℕ} {F M P Q : MvPolynomial (Fin n) ℝ}

/-- Along the unit-weight elliptic complex Gaussian deformation `Z_q` (`q ≥ 1`), pairing any real
polynomial `P` against the conjugate of a homogeneous order-`m` real Wiener chaos `Q` scales by
`q^m`. -/
theorem elliptic_inner_eq {q : ℝ} (hq : 1 ≤ q) (P : MvPolynomial (Fin n) ℝ)
    (hQ : IsRealChaos m Q) :
    (∫ x, liftVal P q x * conj (liftVal Q q x) ∂law n) =
      ((q ^ m * ∫ x, eval x P * eval x Q ∂gaussianMeasure n : ℝ) : ℂ) := by
  simpa only [gaussianMeasure, stdGaussian] using
    Chaos.Core.Entropy.elliptic_inner_eq hq P ⟨hQ.1, hQ.2⟩

/-- Exact `L²` norm scaling `E[‖M(Z_q)‖²] = q^m E[M(X)²]` of an order-`m` real Wiener chaos
along the elliptic complex Gaussian flow (`q ≥ 1`). -/
theorem elliptic_norm_sq_eq {q : ℝ} (hq : 1 ≤ q) (hM : IsRealChaos m M) :
    (∫ x, ‖liftVal M q x‖ ^ 2 ∂law n) = q ^ m * ∫ x, eval x M ^ 2 ∂gaussianMeasure n := by
  simpa only [gaussianMeasure, stdGaussian] using
    Chaos.Core.Entropy.elliptic_norm_sq_eq hq ⟨hM.1, hM.2⟩

/-- Polarized discrete regularized-phase inequality: for any `F ∈ ℋ_d` (`d ≥ 1`), any `M ∈ ℋ_k`
(`k < 2 d`), and any bump majorant `(∑ c_i bump(a_i, s))² ≤ ∑ b_j bump(e_j, s)` on `[0, ∞)`,
`(E[M(X) ∑ c_i φ_{a_i}(F(X))])² ≤ (E[M(X)²] / (2 d - k)) · ∑ b_j phaseRegularized d F (e_j)`. -/
theorem real_polarized_phase {m₁ m₂ : ℕ} (hd : 0 < d) (hF : IsRealChaos d F)
    (hM : IsRealChaos k M) (hk : k < 2 * d)
    (c a : Fin m₁ → ℝ) (ha : ∀ i, 0 < a i)
    (b e : Fin m₂ → ℝ) (he : ∀ j, 0 < e j)
    (hmaj : ∀ s : ℝ, 0 ≤ s → (∑ i, c i * bump (a i) s) ^ 2 ≤ ∑ j, b j * bump (e j) s) :
    (∫ x, eval x M * (∑ i, c i * phi (a i) (eval x F)) ∂gaussianMeasure n) ^ 2 ≤
      (∫ x, eval x M ^ 2 ∂gaussianMeasure n) / (2 * (d : ℝ) - (k : ℝ)) *
        ∑ j, b j * phaseRegularized d F (e j) := by
  simpa only [gaussianMeasure, stdGaussian] using
    polarized_phase_le ⟨hF.1, hF.2⟩ hd ⟨hM.1, hM.2⟩ hk c a ha b e he hmaj

/-- Polarized squared-excess deficit theorem (`C²` integral form): for unit-variance `F ∈ ℋ_d`
(`d ≥ 1`), `M ∈ ℋ_k` (`1 ≤ k < 2 d`), and any `C²` profile `α` of polynomial growth satisfying
`2 α(x) + x α'(x) - α''(x) = (2 α(0) - α''(0)) + 2 ∫_0^{x²} f(u) du` with `f` continuous and
vanishing on `[R, ∞)` (`R > 0`),
`(E[M(X) α(F(X))])² ≤ (d / (2 d - k)) · E[M(X)²] · ∫_0^∞ 2 b f(b²)² D_F(b) db`. -/
theorem real_polarized_excess {p_α : ℕ} (hd : 0 < d) (hF : IsRealChaos d F)
    (hv : (∫ x, eval x F ^ 2 ∂gaussianMeasure n) = 1)
    (hM : IsRealChaos k M) (hk₀ : 0 < k) (hk : k < 2 * d)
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
    (∫ x, eval x M * α (eval x F) ∂gaussianMeasure n) ^ 2 ≤
      ((d : ℝ) / (2 * (d : ℝ) - (k : ℝ))) * (∫ x, eval x M ^ 2 ∂gaussianMeasure n) *
        ∫ b in Set.Ioi 0, 2 * b * f (b ^ 2) ^ 2 *
          ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n) -
            (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1)) := by
  have hv_g : gaussE n (F ^ 2) = 1 := by
    simpa only [gaussE_apply, map_pow, gaussianMeasure, stdGaussian] using hv
  simpa only [gaussianMeasure, stdGaussian] using
    polarized_excess_le ⟨hF.1, hF.2⟩ hd hv_g ⟨hM.1, hM.2⟩ hk₀ hk hα' hα'' hCα hpoly hf hR₀ hR hop

/-- Polarized squared-excess deficit theorem (`C³` differential-inverse form): given
`3 α'(x) + x α''(x) - α'''(x) = 4 x f(x²)` everywhere on `ℝ` (`f` continuous and compactly
supported on `[0, R]`),
`(E[M(X) α(F(X))])² ≤ (d / (2 d - k)) · E[M(X)²] · ∫_0^∞ 2 b f(b²)² D_F(b) db`. -/
theorem real_polarized_excess_of_deriv3 {p_α : ℕ} (hd : 0 < d) (hF : IsRealChaos d F)
    (hv : (∫ x, eval x F ^ 2 ∂gaussianMeasure n) = 1)
    (hM : IsRealChaos k M) (hk₀ : 0 < k) (hk : k < 2 * d)
    {α α' α'' α''' f : ℝ → ℝ} {C_α R : ℝ}
    (hα' : ∀ x, HasDerivAt α (α' x) x)
    (hα'' : ∀ x, HasDerivAt α' (α'' x) x)
    (hα''' : ∀ x, HasDerivAt α'' (α''' x) x)
    (hCα : 0 ≤ C_α)
    (hpoly : ∀ x, |α x| ≤ C_α * (1 + x ^ (2 * p_α)) ∧
      |α' x| ≤ C_α * (1 + x ^ (2 * p_α)) ∧
      |α'' x| ≤ C_α * (1 + x ^ (2 * p_α)))
    (hf : Continuous f) (hR₀ : 0 < R) (hR : ∀ s, R ≤ s → f s = 0)
    (h3 : ∀ x, 3 * α' x + x * α'' x - α''' x = 4 * x * f (x ^ 2)) :
    (∫ x, eval x M * α (eval x F) ∂gaussianMeasure n) ^ 2 ≤
      ((d : ℝ) / (2 * (d : ℝ) - (k : ℝ))) * (∫ x, eval x M ^ 2 ∂gaussianMeasure n) *
        ∫ b in Set.Ioi 0, 2 * b * f (b ^ 2) ^ 2 *
          ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n) -
            (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1)) :=
  real_polarized_excess hd hF hv hM hk₀ hk hα' hα'' hCα hpoly hf hR₀ hR
    (polarized_op_of_deriv3 hα' hα'' hα''' hf h3)

/-- Even-chaos specialization (`M ∈ ℋ_{2m}` with `1 ≤ m < d`), yielding the prefactor
`d / (2 (d - m))` (for instance `3 / 4` at `d = 3, m = 1` and `3 / 2` at `d = 3, m = 2`). -/
theorem real_polarized_excess_even {p_α : ℕ} (hF : IsRealChaos d F)
    (hv : (∫ x, eval x F ^ 2 ∂gaussianMeasure n) = 1)
    (hM : IsRealChaos (2 * m) M) (hm₀ : 0 < m) (hmd : m < d)
    {α α' α'' α''' f : ℝ → ℝ} {C_α R : ℝ}
    (hα' : ∀ x, HasDerivAt α (α' x) x)
    (hα'' : ∀ x, HasDerivAt α' (α'' x) x)
    (hα''' : ∀ x, HasDerivAt α'' (α''' x) x)
    (hCα : 0 ≤ C_α)
    (hpoly : ∀ x, |α x| ≤ C_α * (1 + x ^ (2 * p_α)) ∧
      |α' x| ≤ C_α * (1 + x ^ (2 * p_α)) ∧
      |α'' x| ≤ C_α * (1 + x ^ (2 * p_α)))
    (hf : Continuous f) (hR₀ : 0 < R) (hR : ∀ s, R ≤ s → f s = 0)
    (h3 : ∀ x, 3 * α' x + x * α'' x - α''' x = 4 * x * f (x ^ 2)) :
    (∫ x, eval x M * α (eval x F) ∂gaussianMeasure n) ^ 2 ≤
      ((d : ℝ) / (2 * ((d : ℝ) - (m : ℝ)))) * (∫ x, eval x M ^ 2 ∂gaussianMeasure n) *
        ∫ b in Set.Ioi 0, 2 * b * f (b ^ 2) ^ 2 *
          ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n) -
            (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1)) := by
  have hd : 0 < d := hm₀.trans hmd
  have hk₀ : 0 < 2 * m := Nat.mul_pos two_pos hm₀
  have hk : 2 * m < 2 * d := Nat.mul_lt_mul_of_pos_left hmd two_pos
  have h := real_polarized_excess_of_deriv3 hd hF hv hM hk₀ hk hα' hα'' hα''' hCα hpoly hf hR₀ hR h3
  have hcoef : (d : ℝ) / (2 * (d : ℝ) - ((2 * m : ℕ) : ℝ)) =
      (d : ℝ) / (2 * ((d : ℝ) - (m : ℝ))) := by
    push_cast; ring
  rwa [hcoef] at h

end Chaos
