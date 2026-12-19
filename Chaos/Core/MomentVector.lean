module

public import Chaos.Core.MomentPowers
public import Chaos.Core.Gaussian

@[expose] public section

/-!
# Integrability and nondegeneracy of Gaussian projections

The covariance quadratic form is itself a polynomial in the projection
coefficients. Cauchy–Schwarz gives an integrable product bound before
the two Gaussian expectations are interchanged.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory ProbabilityTheory MvPolynomial Filter

namespace Chaos.Core.Moments

noncomputable section

variable {m n : ℕ}

/-- The scalar polynomial determined by a direction in the output space. -/
def linearCombination (F : Fin m → MvPolynomial (Fin n) ℝ) (a : Fin m → ℝ) :=
  ∑ i, C (a i) * F i

/-- The second moment of the projection, equal to its variance for centered inputs. -/
def varianceForm (F : Fin m → MvPolynomial (Fin n) ℝ) (a : Fin m → ℝ) : ℝ :=
  gaussE n ((linearCombination F a) ^ 2)

private def covariancePoly (F : Fin m → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ i, ∑ j, X i * X j * C (gaussE n (F i * F j))

private lemma eval_covariancePoly (F : Fin m → MvPolynomial (Fin n) ℝ) (a : Fin m → ℝ) :
    eval a (covariancePoly F) = varianceForm F a := by
  simp only [covariancePoly, varianceForm, linearCombination, sq, Finset.sum_mul,
    Finset.mul_sum, map_sum, map_mul, eval_X, eval_C]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show C (a j) * F j * (C (a i) * F i) = C (a i * a j) * (F i * F j) by
    rw [map_mul]
    ring, C_mul_apply]

lemma varianceForm_eq_sum (F : Fin m → MvPolynomial (Fin n) ℝ) (a : Fin m → ℝ) :
    varianceForm F a = ∑ i, ∑ j, a i * a j * gaussE n (F i * F j) := by
  rw [← eval_covariancePoly]
  simp only [covariancePoly, map_sum, map_mul, eval_X, eval_C]

lemma varianceForm_nonneg (F : Fin m → MvPolynomial (Fin n) ℝ) (a : Fin m → ℝ) :
    0 ≤ varianceForm F a := by
  rw [varianceForm, sq]
  exact gaussE_mul_self_nonneg _

lemma continuous_varianceForm (F : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (varianceForm F) := by
  rw [← funext (eval_covariancePoly F)]
  exact MvPolynomial.continuous_eval _

private lemma sqrt_poly_integrable (P : MvPolynomial (Fin n) ℝ) (hP : ∀ x, 0 ≤ eval x P)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x ↦ (√(eval x P)) ^ p) (stdGaussian n) := by
  have hn (k : ℕ) : Integrable (fun x ↦ eval x P ^ k) (stdGaussian n) := by
    simpa only [map_pow] using integrable_eval (P ^ k)
  have hi := integrable_abs_rpow_of_nat (p := 1 / 2 * p) (by linarith)
    (MvPolynomial.continuous_eval P).measurable hn
  refine hi.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [abs_of_nonneg (hP x), Real.rpow_mul (hP x), Real.sqrt_eq_rpow]

theorem varianceForm_integrable (F : Fin m → MvPolynomial (Fin n) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun a ↦ (√(varianceForm F a)) ^ p) (stdGaussian m) := by
  simpa only [eval_covariancePoly] using sqrt_poly_integrable (covariancePoly F)
    (fun a ↦ by rw [eval_covariancePoly]; exact varianceForm_nonneg F a) hp

/-- A nonzero component gives an open set of directions with positive variance. -/
theorem varianceForm_support (F : Fin m → MvPolynomial (Fin n) ℝ) (hn : ∃ i, F i ≠ 0) :
    0 < stdGaussian m {a | 0 < varianceForm F a} := by
  obtain ⟨i, hi⟩ := hn
  refine (isOpen_lt continuous_const (continuous_varianceForm F)).measure_pos _ ⟨Pi.single i 1, ?_⟩
  have he : linearCombination F (Pi.single i 1) = F i := by
    rw [linearCombination, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  change 0 < varianceForm F (Pi.single i 1)
  rw [varianceForm, he]
  exact gaussE_sq_pos hi

theorem norm_moment_integrable (F : Fin m → MvPolynomial (Fin n) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x ↦ (√(∑ i, eval x (F i) ^ 2)) ^ p) (stdGaussian n) := by
  have h (x : Fin n → ℝ) : eval x (∑ i, F i ^ 2) = ∑ i, eval x (F i) ^ 2 := by
    simp only [map_sum, map_pow]
  simp_rw [← h]
  refine sqrt_poly_integrable _ (fun x ↦ ?_) hp
  rw [h]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Joint integrability holds also for degenerate covariance and empty output. -/
theorem projected_integrable (F : Fin m → MvPolynomial (Fin n) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun z : (Fin m → ℝ) × (Fin n → ℝ) ↦ |∑ i, z.1 i * eval z.2 (F i)| ^ p)
      ((stdGaussian m).prod (stdGaussian n)) := by
  have ha : Integrable (fun a : Fin m → ℝ ↦ (√(∑ i, a i ^ 2)) ^ p) (stdGaussian m) := by
    simpa only [eval_X] using norm_moment_integrable (n := m) (m := m) X hp
  have hF (i : Fin m) : Continuous (fun x ↦ eval x (F i)) := MvPolynomial.continuous_eval _
  refine (ha.mul_prod (norm_moment_integrable F hp)).mono' ?_ (Eventually.of_forall ?_)
  · apply Measurable.aestronglyMeasurable
    have hm (i : Fin m) : Measurable (fun z : (Fin m → ℝ) × (Fin n → ℝ) ↦ eval z.2 (F i)) :=
      ((hF i).comp continuous_snd).measurable
    fun_prop
  rintro ⟨a, x⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  apply Real.rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hp)
  have h := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
    (fun i ↦ eval x (F i)))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at h
  exact h

end

end Chaos.Core.Moments
