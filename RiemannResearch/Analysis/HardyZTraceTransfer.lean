import RiemannResearch.Analysis.HardyZClusterTrace
import RiemannResearch.Analysis.HardyZDiskTest

/-!
# Finite comparison between a clustered trace and actual Hardy cells

Keep the signed trace, scatter, exterior, unassigned singleton count and
cell conditions visible. Supplying the zeta window and its uniform estimates
is a separate analytic argument in the accompanying note.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

open Matrix RHLinalg Zeta23.ZeroSide.RankTraceMult
/-- Right limits implement the half-open convention even if a sample
is itself a zero. The magnitudes are still sampled at the exact nodes. -/
theorem right_sign {a : ℝ} (ha : 1 ≤ a) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, GoodHeight (a + h) ∧ criticalSign (a + h) = criticalSign a := by
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ρ ∈ cutoff (a + 1), a < ρ.im → h < ρ.im - a := by
    apply (cutoff (a + 1)).eventually_all.mpr
    intro ρ _
    by_cases hx : a < ρ.im
    · filter_upwards [(eventually_lt_nhds (sub_pos.mpr hx)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))] with h hh _
      exact hh
    · exact Eventually.of_forall fun _ h => False.elim (hx h)
  filter_upwards [he, (eventually_lt_nhds zero_lt_one).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
    self_mem_nhdsWithin] with h hh hu hp
  change 0 < h at hp
  have hl (ρ : ℂ) (hz : IsNontrivialZero ρ) (h₀ : 0 < ρ.im) (ht : ρ.im ≤ a + h) :
      ρ.im ≤ a := by
    by_contra! hx
    have hi := hh ρ (mem_cutoff.mpr ⟨hz, h₀, by linarith⟩) hx
    linarith
  constructor
  · intro ρ hz hm
    have := hl ρ hz (by linarith) hm.le
    linarith
  · have hc : cutoff (a + h) = cutoff a := by
      ext ρ
      rw [mem_cutoff, mem_cutoff]
      exact ⟨fun ⟨hz, h₀, ht⟩ => ⟨hz, h₀, hl ρ hz h₀ ht⟩,
        fun ⟨hz, h₀, ht⟩ => ⟨hz, h₀, by linarith⟩⟩
    rw [sign_eq, sign_eq, reversals, reversals, hc]

theorem pulse_right {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (1 - hardyZ (a + h) / |hardyZ (a + h)| * (hardyZ (b + h) / |hardyZ (b + h)|)) / 2 =
        pulse a b := by
  filter_upwards [right_sign ha, right_sign (ha.trans hab.le), self_mem_nhdsWithin]
    with h h₁ h₂ hp
  change 0 < h at hp
  rw [hardyZ_joint (by linarith : 1 ≤ a + h) (by linarith : a + h < b + h) h₁.1 h₂.1,
    h₁.2, h₂.2, pulse]

def rawHits (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, raw.hit (x i) (x (i + 1))

theorem rawHits_le (x : ℕ → ℝ) (m : ℕ) (hx : ∀ i < m, x i < x (i + 1)) :
    rawHits x m ≤ (simpleCriticalCount (x m) : ℝ) - simpleCriticalCount (x 0) := by
  unfold rawHits
  rw [← Finset.sum_range_sub (fun i => (simpleCriticalCount (x i) : ℝ))]
  exact Finset.sum_le_sum fun i hi => raw.hit_le (hx i (Finset.mem_range.mp hi)).le


def diskCell (a b : ℝ) : Prop :=
  pulse a b = 1 ∧ 0 < ‖raw.F a‖ + ‖raw.F b‖ ∧
  ∀ t ∈ Icc a b, ∀ z : ℂ, dist z (sline t) ≤ 12 * (b - a) →
    z ≠ 1 ∧ ‖riemannZeta z‖ ≤ 64 * (‖raw.F a‖ + ‖raw.F b‖)

theorem disk_count (x : ℕ → ℝ) (m : ℕ) (hx : ∀ i < m, x i < x (i + 1))
    (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hc : ∀ i ∈ s, diskCell (x i) (x (i + 1))) : (s.card : ℝ) ≤ rawHits x m := by
  have he : (s.card : ℝ) = ∑ i ∈ s, raw.hit (x i) (x (i + 1)) := by
    rw [show (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) by simp]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hp, hu, hd⟩ := hc i hi
    exact (raw_hit_disk (hx i (Finset.mem_range.mp (hs hi))) hp hu
      (fun t ht z hz => (hd t ht z hz).1) (fun t ht z hz => (hd t ht z hz).2)).symm
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => raw.hit_nonneg _ _)

variable {𝕜 : Type*} [RCLike 𝕜] {n ι : Type*} [Fintype n] [DecidableEq n]
  [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]

theorem trace_floor (x : ℕ → ℝ) (m : ℕ) (hx : ∀ i < m, x i < x (i + 1))
    (μ : ι → n → 𝕜) (e : Sigma J → n → 𝕜)
    (he : ∀ i a, ∑ j : J i, e ⟨i, j⟩ a = 0)
    (hm : ∀ i, 1 ≤ Fintype.card (J i))
    (hs : ∀ i, Fintype.card (J i) = 1 → xsq μ i ≤ 1)
    {Q : Matrix n n 𝕜} (hQ : Q.IsHermitian) {b : ℕ} (hb : posIndex hQ ≤ b)
    {N : ℝ} (hN : (∑ i, (Fintype.card (J i) : ℝ)) + 2 * b ≤ N)
    (s : Finset ℕ) (hg : s ⊆ Finset.range m)
    (hc : ∀ i ∈ s, diskCell (x i) (x (i + 1))) {U : ℝ}
    (hu : (∑ i, if Fintype.card (J i) = 1 then (1 : ℝ) else 0) ≤ (s.card : ℝ) + U) :
    4 * rtrace (Pmat (fun _ => 1) (clusterRows μ e) + Q) -
      frobSq (Pmat (fun _ => 1) (clusterRows μ e) + Q) - 2 * N -
      4 * (∑ j, xsq e j) - U ≤ rawHits x m := by
  linarith only [cluster_trace μ e he hm hs hQ hb hN, disk_count x m hx s hg hc, hu]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.pulse_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pulse_right

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.rawHits_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rawHits_le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.disk_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms disk_count

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.trace_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_floor

end RiemannResearch.Analysis.CriticalSignDetector
