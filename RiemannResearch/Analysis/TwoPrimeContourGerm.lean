import RiemannResearch.Analysis.TwoPrimeContourProfile
import RiemannResearch.Analysis.TwoPrimeContourArea
import RiemannResearch.Analysis.TwoPrimeContour
import RiemannResearch.Analysis.TwoPrimeMesh
import RiemannResearch.RH.WeilExplicitFormula.Defs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The local sign of the level-six contour after dilation

Source: user-provided rescaling argument. The two horizontal weights have
a common factor of h on the critical line. Keeping these weights gives a
different profile there. The analytic unit cancels from the limiting sign.
-/

noncomputable section
open Filter Zeta23 Zeta23.ThmE
open scoped Topology
namespace RiemannResearch.Analysis.TwoPrimeContour
open TwoPrimeMesh

private def horizontalWeight (s : ℂ) (u h : ℝ) : ℝ :=
  if s.re = 1 / 2 then u else s.re - 1 / 2 + h * u

private theorem weight_cont (s : ℂ) (u : ℝ) : ContinuousAt (horizontalWeight s u) 0 := by
  by_cases he : s.re = 1 / 2 <;> unfold horizontalWeight <;> simp only [he, if_true, if_false] <;>
    fun_prop

private theorem weight_eq (s w : ℂ) (k h : ℝ) :
    (s + h • w).re - 1 / 2 + k * h =
      (if s.re = 1 / 2 then h else 1) * horizontalWeight s (w.re + k) h := by
  rw [Complex.add_re, Complex.smul_re, smul_eq_mul]
  unfold horizontalWeight
  split <;> rename_i he
  · rw [he]
    ring
  · ring

private theorem dilate_tendsto (s w : ℂ) :
    Tendsto (fun h : ℝ => s + h • w) (𝓝 0) (𝓝 s) := by
  have hc : ContinuousAt (fun h : ℝ => s + h • w) 0 := by fun_prop
  simpa using hc.tendsto

private theorem membership_germ {s : ℂ} {R b : ℝ}
    (hl : 1 / 2 ≤ s.re) (hu : s.re < b) (hr : ‖s‖ < R) (w : ℂ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (s + h • w ∈ box R b ↔ (s.re = 1 / 2 → 0 ≤ w.re)) := by
  have ht := (dilate_tendsto s w).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have ht' := (Complex.continuous_re.tendsto s).comp ht
  have hleft : ∀ᶠ h : ℝ in 𝓝[>] 0, (1 / 2 ≤ (s + h • w).re ↔ (s.re = 1 / 2 → 0 ≤ w.re)) := by
    rcases hl.eq_or_lt with he | he
    · filter_upwards [self_mem_nhdsWithin] with h hp
      change 0 < h at hp
      rw [Complex.add_re, Complex.smul_re, smul_eq_mul, ← he]
      simp only [le_add_iff_nonneg_right, true_implies]
      exact mul_nonneg_iff_of_pos_left hp
    · filter_upwards [ht'.eventually (lt_mem_nhds he)] with h hp
      exact iff_of_true (le_of_lt hp) (fun ha => (he.ne' ha).elim)
  filter_upwards [hleft, ht.norm.eventually (gt_mem_nhds hr),
    ht'.eventually (gt_mem_nhds hu)] with h ha hd he
  exact ⟨fun hz => ha.mp hz.2.1, fun hz => ⟨le_of_lt hd, ha.mpr hz, le_of_lt he⟩⟩

private theorem germ_shift {s : ℂ} {m : ℕ} {g : ℂ → ℂ}
    (he : ∀ᶠ z in 𝓝 s, F z = (z - s) ^ m • g z) (w : ℂ) (k : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖F (s + h • w + ((k * h : ℝ) : ℂ))‖ ^ 2 =
      (h ^ 2) ^ m * ((‖w + (k : ℂ)‖ ^ 2) ^ m * ‖g (s + h • (w + k))‖ ^ 2) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((dilate_tendsto s (w + k)).eventually he),
    self_mem_nhdsWithin] with h he' hp
  change 0 < h at hp
  have hshift : s + h • w + ((k * h : ℝ) : ℂ) = s + h • (w + k) := by
    rw [Complex.ofReal_mul, smul_add, Complex.real_smul, Complex.real_smul]
    ring
  rw [hshift, he', add_sub_cancel_left, smul_eq_mul, norm_mul, mul_pow, norm_pow,
    norm_smul, Real.norm_of_nonneg hp.le, ← pow_mul, Nat.mul_comm m 2, pow_mul,
    mul_pow, mul_pow, mul_assoc]

private def germForm (s w : ℂ) (g : ℂ → ℂ) (h : ℝ) : ℝ :=
  4 * (horizontalWeight s (w.re + 3) h) ^ 2 *
    ((‖w + 2‖ ^ 2) ^ zeroMult s * ‖g (s + h • (w + 2))‖ ^ 2) -
  3 * (horizontalWeight s (w.re + 2) h) ^ 2 *
    ((‖w + 3‖ ^ 2) ^ zeroMult s * ‖g (s + h • (w + 3))‖ ^ 2)

private theorem form_cont {s : ℂ} (w : ℂ) {g : ℂ → ℂ} (hg : ContinuousAt g s) :
    ContinuousAt (germForm s w g) 0 := by
  have hc (u : ℂ) : ContinuousAt (fun h : ℝ => ‖g (s + h • u)‖ ^ 2) 0 := by
    have hh : ContinuousAt g (s + (0 : ℝ) • u) := by simpa using hg
    exact (hh.comp (f := fun h : ℝ => s + h • u) (by fun_prop)).norm.pow 2
  exact ((continuousAt_const.mul ((weight_cont s (w.re + 3)).pow 2)).mul
      (continuousAt_const.mul (hc (w + 2)))).sub
    ((continuousAt_const.mul ((weight_cont s (w.re + 2)).pow 2)).mul
      (continuousAt_const.mul (hc (w + 3))))

private theorem form_zero {s : ℂ} (w : ℂ) {g : ℂ → ℂ} (hn : g s ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ germForm s w g 0 = c * areaProfile (s.re = 1 / 2) (zeroMult s) w := by
  unfold germForm horizontalWeight areaProfile
  by_cases he : s.re = 1 / 2
  · refine ⟨‖g s‖ ^ 2, by positivity, ?_⟩
    simp only [if_pos he, zero_smul, add_zero]
    ring
  · have hp : 0 < (s.re - 1 / 2)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    refine ⟨(s.re - 1 / 2)^2 * ‖g s‖ ^ 2, by positivity, ?_⟩
    simp only [if_neg he, zero_smul, zero_mul, add_zero]
    ring

/-- In a box with zero-free outer edges, the sign along each fixed rescaled
direction stabilizes except possibly on the equality set of the profile. -/
theorem germ_negative_iff {s : ℂ} {R b : ℝ} (hb : b < 1)
    (hl : 1 / 2 ≤ s.re) (hu : s.re < b) (hr : ‖s‖ < R) (w : ℂ)
    (hne : areaProfile (s.re = 1 / 2) (zeroMult s) w ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (s + h • w ∈ negativeSet R b h ↔
      (s.re = 1 / 2 → 0 ≤ w.re) ∧ areaProfile (s.re = 1 / 2) (zeroMult s) w < 0) := by
  obtain ⟨ha, ho⟩ := orders (s := s) (by linarith) (hu.trans hb)
  obtain ⟨g, hg, hn, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  have hc := form_cont w hg.continuousAt
  obtain ⟨c, hp, h0⟩ := form_zero w hn
  have hsig : ∀ᶠ h : ℝ in 𝓝 0, germForm s w g h < 0 ↔
      areaProfile (s.re = 1 / 2) (zeroMult s) w < 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hneg : germForm s w g 0 < 0 := h0.trans_lt (mul_neg_of_pos_of_neg hp h)
      exact (hc.eventually (gt_mem_nhds hneg)).mono fun _ hh => iff_of_true hh h
    · have hpos : 0 < germForm s w g 0 := h0.symm ▸ mul_pos hp h
      exact (hc.eventually (lt_mem_nhds hpos)).mono fun _ hh =>
        iff_of_false (not_lt.mpr (le_of_lt hh)) h.not_gt
  have he2 := germ_shift he w 2
  have he3 := germ_shift he w 3
  simp only [Complex.ofReal_ofNat] at he2 he3
  filter_upwards [mem_nhdsWithin_of_mem_nhds hsig, membership_germ hl hu hr w,
      he2, he3, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < (1 - b) / 6 by linarith))]
    with h hs hm h2 h3 hh hsmall
  change 0 < h at hh
  change h < (1 - b) / 6 at hsmall
  change (s + h • w ∈ box R b ∧ stripContrast (s + h • w) h < 0) ↔ _
  rw [← hm, ← hs]
  apply and_congr_right
  intro hz
  have hz' := hz.2.2
  have hd : 0 < (if s.re = 1 / 2 then h else 1) ^ 2 * (h ^ 2) ^ zeroMult s := by
    split <;> positivity
  have heq : stripContrast (s + h • w) h =
      ((if s.re = 1 / 2 then h else 1) ^ 2 * (h ^ 2) ^ zeroMult s) * germForm s w g h := by
    rw [stripContrast, strip_cauchy hz.2.1 (hz'.trans_lt hb) (by positivity) (by linarith),
        strip_cauchy hz.2.1 (hz'.trans_lt hb) (by positivity) (by linarith),
        h2, h3, weight_eq, weight_eq, germForm]
    ring
  rw [heq]
  exact ⟨fun hneg => lt_of_not_ge fun hn => hneg.not_ge (mul_nonneg hd.le hn),
    mul_neg_of_pos_of_neg hd⟩

run_cmd do
  for ax in (← Lean.collectAxioms ``germ_negative_iff) do
    unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
      throwError "Unexpected transitive axiom: {ax}"

end RiemannResearch.Analysis.TwoPrimeContour
