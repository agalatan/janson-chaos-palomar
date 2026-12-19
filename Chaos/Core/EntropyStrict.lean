module

public import Chaos.Core.EntropyMass

@[expose] public section

/-!
# Strict real comparison in every higher Wiener chaos

A lower bound for the mass on the fixed scale interval from two to three
gives a lower bound for the phase at the real endpoint. Uniformity in the
regularization parameter preserves a positive gap in the absolute moment.

Agent-ID: codex-4db8 · #1203
-/

open Filter MeasureTheory MvPolynomial
open scoped Topology

namespace Chaos.Core

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}

namespace Entropy.Flow

/-- A fixed amount of mass on a unit interval gives a gap at the real boundary. -/
theorem slope_gap (f : Flow n) {c : ℝ} (hc : 0 < c)
    (hm : ∀ q ∈ Set.Icc (2 : ℝ) 3,
      c ≤ ∫ x, EntropyKernel.mass (f.h q x) (f.a q x) (f.reg q) ∂law n) :
    c / 3 ^ (f.d + 1) ≤ f.slope 1 := by
  let M := fun q ↦ ∫ x, EntropyKernel.mass (f.h q x) (f.a q x) (f.reg q) ∂law n
  have h12 : (1 : ℝ) < 2 := by norm_num
  have h23 : (2 : ℝ) < 3 := by norm_num
  have hcont : ContinuousOn f.slope (Set.Icc 2 3) := fun _ hq ↦
    (f.hasDerivAt_slope (h12.trans_le hq.1)).continuousAt.continuousWithinAt
  obtain ⟨q, hq, he⟩ := exists_hasDerivAt_eq_slope f.slope (fun t ↦ -M t / t ^ (f.d + 1))
    h23 hcont (fun _ ht ↦ f.hasDerivAt_slope (h12.trans ht.1))
  have hq0 : 0 < q := zero_lt_one.trans (h12.trans hq.1)
  have hlo : c / 3 ^ (f.d + 1) ≤ M q / q ^ (f.d + 1) := by
    refine (div_le_div_of_nonneg_left hc.le (pow_pos hq0 _)
      (pow_le_pow_left₀ hq0.le hq.2.le _)).trans ?_
    exact div_le_div_of_nonneg_right (hm q ⟨hq.1.le, hq.2.le⟩) (pow_pos hq0 _).le
  rw [show (3 : ℝ) - 2 = 1 by norm_num, div_one, neg_div] at he
  have h2 : c / 3 ^ (f.d + 1) ≤ f.slope 2 := by
    linarith only [he, hlo, f.slope_nonneg (h12.trans h23)]
  refine h2.trans ?_
  conv_rhs => rw [slope, one_pow, div_one]
  refine ge_of_tendsto f.tendsto_boundary ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h12)]
    with t ht ht'
  exact f.antitone_slope ht h12 (le_of_lt ht')

end Entropy.Flow

/-- Strict first-moment comparison for variance-one real chaos of order at least two. -/
theorem WienerChaos.l1_lt_unit (hF : WienerChaos d F) (hd : 1 < d)
    (hv : gaussE n (F ^ 2) = 1) : (∫ x, |eval x F| ∂stdGaussian n) < √(2 / Real.pi) := by
  obtain ⟨c, hc, hm⟩ := Entropy.uniform_mass hF hd hv
  have hd0 : 0 < d := by omega
  have hε : 0 < (1 : ℝ) / 3 ^ d := by positivity
  have hgap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c / 3 ^ (d + 1) ≤ phaseRegularized d F ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)]
      with ε he he'
    have hp : 0 < ε := he
    rw [← Entropy.fresh_boundary hF hd0 hp]
    exact (Entropy.freshFlow hF hd0 hp).slope_gap hc (hm ε hp (le_of_lt he'))
  have hpos := (div_pos hc (by positivity : 0 < (3 : ℝ) ^ (d + 1))).trans_le
    (ge_of_tendsto (hF.tendsto_phaseRegularized hv) hgap)
  have hh := pos_of_mul_pos_right hpos (by positivity : 0 ≤ 2 * (d : ℝ))
  exact (div_lt_one (by positivity : 0 < √(2 / Real.pi))).mp (sub_pos.mp hh)

/-- Strict sharp Gaussian first-moment comparison for every nonzero higher chaos. -/
theorem WienerChaos.l1_lt (hF : WienerChaos d F) (hd : 1 < d)
    (hv : 0 < gaussE n (F ^ 2)) :
    (∫ x, |eval x F| ∂stdGaussian n) < √(2 / Real.pi) * √(gaussE n (F ^ 2)) := by
  obtain ⟨h₂, h₁⟩ := normalized_moments F hv
  have hu := (hF.const_mul _).l1_lt_unit hd h₂
  rw [h₁] at hu
  exact (div_lt_iff₀ (Real.sqrt_pos.mpr hv)).mp hu

end Chaos.Core
