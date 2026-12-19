module

public import Chaos.Core.MomentPhase
public import Chaos.Core.EntropyStrict

@[expose] public section

/-!
# Strict comparison at a fixed positive threshold

The narrow bump at scale ε has height 2/ε, while its tail outside a fixed
interval is at most O(ε²) times the unit bump. A positive lower bound on
that interval therefore captures a fixed fraction of the first-moment gap.

Agent-ID: codex-4db8 · #1216
-/

noncomputable section
namespace Chaos.Core.Moments

open MeasureTheory MvPolynomial Filter
open scoped Topology

private lemma bump_near {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) :
    e / 2 * bump e s ≤ 1 := by
  unfold bump
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  convert pow_le_pow_left₀ he.le (le_add_of_nonneg_left hs : e ≤ s + e) 3 using 1 <;> ring

private lemma bump_far {e r s : ℝ} (he : 0 < e) (hr : 0 < r) (hs : r ≤ s) :
    bump e s ≤ e ^ 2 * ((r + 1) / r) ^ 3 * bump 1 s := by
  have hs' := hr.trans_le hs
  have h : (s + 1) / (s + e) ≤ (r + 1) / r := by
    rw [div_le_div_iff₀ (by positivity) hr]
    nlinarith
  have hp := pow_le_pow_left₀ (by positivity) h 3
  rw [div_pow] at hp
  unfold bump
  rw [one_pow, mul_one]
  calc
    _ = e ^ 2 * ((s + 1) ^ 3 / (s + e) ^ 3) * (2 / (s + 1) ^ 3) := by
      field_simp
    _ ≤ _ := by gcongr

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}

/-- The bound is uniform over all approximants above the same positive shell. -/
theorem phase_floor (hF : WienerChaos d F) (hd : 0 < d) (hv : gaussE n (F ^ 2) = 1)
    {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    ∃ η : ℝ, 0 ≤ η ∧ (1 < d → 0 < η) ∧ ∀ {m : ℕ} (c a : Fin m → ℝ),
      (∀ i, 0 < a i) → (∀ s : ℝ, 0 ≤ s → 0 ≤ ∑ i, c i * bump (a i) s) →
      (∀ s : ℝ, 0 ≤ s → s ≤ r → L ≤ ∑ i, c i * bump (a i) s) →
      (d : ℝ) * η ≤ ∑ i, c i * phaseRegularized d F (a i) := by
  by_cases hd₂ : 1 < d
  case neg =>
    refine ⟨0, le_rfl, (fun h ↦ False.elim (hd₂ h)), ?_⟩
    intro m c a ha hs _
    rw [mul_zero]
    exact phase_sum_nonneg hF hd c a ha hs
  let K := ((r + 1) / r) ^ 3
  let P := phaseRegularized d F
  have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ^ 2 * K * P 1 < P e := by
    have hz : Tendsto (fun e : ℝ ↦ e ^ 2 * K * P 1) (𝓝[>] 0) (𝓝 0) := by
      have hx : Tendsto (fun e : ℝ ↦ e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((hx.pow 2).mul_const K).mul_const (P 1)
    apply hz.eventually_lt (hF.tendsto_phaseRegularized hv)
    have hgap := (div_lt_one (by positivity : 0 < √(2 / Real.pi))).mpr (hF.l1_lt_unit hd₂ hv)
    exact mul_pos (by positivity) (sub_pos.mpr hgap)
  have he0' : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he0, hep⟩ := (he0'.and he).exists
  have he' : 0 < e := he0
  let k := L * (e / 2)
  let t := e ^ 2 * K
  have hk : 0 < k := by unfold k; positivity
  have ht : 0 ≤ t := by unfold t K; positivity
  have H : 0 < k * (P e - t * P 1) / d := div_pos (mul_pos hk (sub_pos.mpr hep)) (by positivity)
  refine ⟨_, H.le, fun _ ↦ H, ?_⟩
  intro m c a ha hs hl
  have hj : ∀ s : ℝ, 0 ≤ s → 0 ≤ -k * bump e s + (k * t * bump 1 s +
      ∑ i, c i * bump (a i) s) := by
    intro s h0
    rcases le_total s r with h | h
    · have h₁ : k * bump e s ≤ L := by
        rw [show k = L * (e / 2) from rfl, mul_assoc]
        exact mul_le_of_le_one_right hL.le (bump_near he' h0)
      have h₂ : 0 ≤ k * t * bump 1 s := by unfold bump; positivity
      linarith only [h₁, h₂, hl s h0 h]
    · have h₁ := mul_le_mul_of_nonneg_left (bump_far he' hr h) hk.le
      change k * bump e s ≤ k * (t * bump 1 s) at h₁
      linarith only [h₁, hs s h0]
  have hh := phase_sum_nonneg hF hd (m := m+2) (Fin.cons (-k) (Fin.cons (k*t) c))
    (Fin.cons e (Fin.cons 1 a)) (fun i ↦ Fin.cases he' (Fin.cases one_pos ha) i)
    (fun s h0 ↦ by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact hj s h0)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hh
  simp only [Fin.cons_zero, Fin.cons_succ] at hh
  rw [mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]
  unfold P
  linarith only [hh]

end Chaos.Core.Moments
