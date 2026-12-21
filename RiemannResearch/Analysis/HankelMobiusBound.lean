import RiemannResearch.Analysis.HankelMobiusEnergy
import RiemannResearch.Analysis.HankelMobiusProfile
import RiemannResearch.Analysis.HankelMobiusDiagonal
import RiemannResearch.Analysis.HankelDistinctCount
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded signed energy and simplicity

Source: user-provided question. The uniform profile is needed to apply
the contour analysis. The equivalence requires no uniformity in height.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology
namespace RiemannResearch.Analysis.HankelWindow.MobiusGrid
open ActualZeroOrdinate

theorem regular_above (A : ℝ) : ∃ H : ℝ, A < H ∧ Regular H := by
  classical
  let b := max A 0 + 1
  have hb : max A 0 < b := lt_add_one _
  obtain ⟨H,⟨h1,h2⟩,h3⟩ := (Set.Ioo_infinite hb).exists_notMem_finset
    ((cutoff b).image Complex.im)
  refine ⟨H,lt_of_le_of_lt (le_max_left _ _) h1,lt_of_le_of_lt (le_max_right _ _) h1,?_⟩
  intro z hz
  obtain ⟨ha,hp,ht⟩ := mem_cutoff.mp hz
  exact ht.lt_of_ne (fun he => h3 (Finset.mem_image.mpr
    ⟨z,mem_cutoff.mpr ⟨ha,hp,ht.trans h2.le⟩,he⟩))

theorem exponent_zero_iff (H : ℝ) :
    exponent H = 0 ↔ ∀ z ∈ cutoff H, zeroMult z = 1 := by
  unfold exponent maxOrder
  constructor
  · intro h z hz
    have hlo := multiplicity_pos hz
    have hhi := Finset.le_sup (f := zeroMult) hz
    omega
  · intro h
    have he : (cutoff H).sup zeroMult ≤ 1 :=
      Finset.sup_le fun z hz => (h z hz).le
    omega

theorem off_limit_simple {H : ℝ} (hH : Regular H) (hp : UniformProfile H)
    (hs : ∀ z ∈ cutoff H, zeroMult z = 1) :
    Tendsto (off H) atTop (𝓝 (leading H - H * diagonalConstant)) := by
  have hj := energy_limit hH hp
  simp only [(exponent_zero_iff H).mpr hs, pow_zero, div_one] at hj
  have h : Tendsto (fun k : ℕ => (k : ℝ) * diag k) atTop (𝓝 diagonalConstant) := sharp_diagonal
  refine (hj.sub (h.const_mul H)).congr' (Eventually.of_forall fun k => ?_)
  rw [energy_exact]
  ring

theorem off_limit_multiple {H : ℝ} (hH : Regular H) (hp : UniformProfile H)
    (he : exponent H ≠ 0) :
    Tendsto (fun k : ℕ => off H k / (k : ℝ) ^ exponent H) atTop (𝓝 (leading H)) := by
  have hpow : Tendsto (fun k : ℕ => (k : ℝ) ^ (exponent H - 1)) atTop atTop := by
    have hh : exponent H - 1 ≠ 0 := by unfold exponent at *; omega
    exact (tendsto_pow_atTop hh).comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun k : ℕ => H * (k * diag k) / (k : ℝ) ^ exponent H)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ => H * 3 / (k : ℝ) ^ (exponent H - 1))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpow
    apply squeeze_zero' _ _ hlim
    · filter_upwards with k
      have hd : 0 ≤ diag k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := hH.1
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have ha : (k : ℝ)^exponent H = (k : ℝ)^(exponent H - 1) * k := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero he)]
      rw [ha, mul_comm (k : ℝ) (diag k), ← mul_assoc, mul_div_mul_right _ _ hk'.ne']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (diag_bound hk) hH.1.le)
        (by positivity)
  have hj := (energy_limit hH hp).sub hzero
  rw [sub_zero] at hj
  refine hj.congr' (Eventually.of_forall fun k => ?_)
  rw [energy_exact, add_div, add_sub_cancel_left]

/-- Even a single multiple zero gives an eventual positive quartic lower bound. -/
theorem off_quartic {H : ℝ} (hH : Regular H) (hp : UniformProfile H)
    (he : exponent H ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * (k : ℝ)^4 ≤ off H k := by
  have hne : (cutoff H).Nonempty := by
    by_contra hn
    apply he
    rw [exponent_zero_iff]
    exact fun z hz => (hn ⟨z,hz⟩).elim
  have hc := half_pos (leading_pos hne)
  refine ⟨_,hc,?_⟩
  filter_upwards [(off_limit_multiple hH hp he).eventually
    (Ioi_mem_nhds (half_lt_self (leading_pos hne))), eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h0 : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one h1
  have hh : 4 ≤ exponent H := by unfold exponent at *; omega
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hh) hc.le).trans
    ((lt_div_iff₀ (pow_pos h0 _)).mp hk).le

theorem off_diverges {H : ℝ} (hH : Regular H) (hp : UniformProfile H)
    (he : exponent H ≠ 0) : Tendsto (off H) atTop atTop := by
  obtain ⟨c,hc,h⟩ := off_quartic hH hp he
  have ht : Tendsto (fun k : ℕ => (k : ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' atTop h (ht.const_mul_atTop hc)

theorem bounded_iff {H : ℝ} (hH : Regular H) (hp : UniformProfile H) :
    BddAbove (Set.range fun k => |off H k|) ↔ ∀ z ∈ cutoff H, zeroMult z = 1 := by
  constructor
  · rintro ⟨B,hB⟩
    rw [← exponent_zero_iff]
    by_contra he
    obtain ⟨k,hk⟩ := ((off_diverges hH hp he).eventually (eventually_gt_atTop B)).exists
    exact (not_lt_of_ge ((le_abs_self _).trans (hB (Set.mem_range_self k)))) hk
  · intro hs
    exact (off_limit_simple hH hp hs).abs.bddAbove_range

/-- The inputs are fixed-height statements only. -/
theorem simple_iff_bounded (rh : RiemannHypothesis)
    (hp : ∀ H, Regular H → UniformProfile H) :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔
      ∀ A : ℝ, ∃ H : ℝ, A < H ∧ Regular H ∧ BddAbove (Set.range fun k => |off H k|) := by
  constructor
  · intro hs A
    obtain ⟨H,hA,hH⟩ := regular_above A
    exact ⟨H,hA,hH,(bounded_iff hH (hp H hH)).mpr
      fun z hz => hs z (mem_cutoff.mp hz).1⟩
  · intro h
    apply (simple_iff_saturated rh).mpr
    intro A
    obtain ⟨H,hA,hH,hb⟩ := h A
    exact ⟨H,hA.le,hH.1.le,(saturated_iff rh hH.1.le).mpr
      ((bounded_iff hH (hp H hH)).mp hb)⟩

/-- A one-sided criterion. The omitted part may have either sign. -/
def QuarticSaving (F : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ᶠ k : ℕ in atTop, F k ≤ c * (k : ℝ)^4

theorem quartic_iff {H : ℝ} (hH : Regular H) (hp : UniformProfile H)
    (F : ℕ → ℝ) (herr : Tendsto (fun k => (F k - off H k) / (k : ℝ) ^ 4) atTop (𝓝 0)) :
    QuarticSaving F ↔ ∀ z ∈ cutoff H, zeroMult z = 1 := by
  constructor
  · intro hs
    rw [← exponent_zero_iff]
    by_contra he
    obtain ⟨c,hc,hlo⟩ := off_quartic hH hp he
    have hq := herr.eventually (Ioi_mem_nhds (neg_lt_zero.mpr (half_pos hc)))
    obtain ⟨k,hk,hl,hg,hk0⟩ :=
      ((hs _ (half_pos hc)).and_eventually
        (hlo.and (hq.and (eventually_gt_atTop (0 : ℕ))))).exists
    have h4 : 0 < (k : ℝ)^4 := by positivity
    have hr := (lt_div_iff₀ h4).mp hg
    linarith
  · intro hs c hc
    have ht : Tendsto (fun k : ℕ => (k : ℝ)^4) atTop atTop :=
      (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hv := (off_limit_simple hH hp hs).div_atTop ht
    have hf : Tendsto (fun k : ℕ => F k / (k : ℝ)^4) atTop (𝓝 0) := by
      simpa only [sub_div, sub_add_cancel, zero_add] using herr.add hv
    apply Eventually.frequently
    filter_upwards [hf.eventually (Iio_mem_nhds hc), eventually_gt_atTop (0 : ℕ)]
      with k hlt hk
    exact ((div_lt_iff₀ (show 0 < (k : ℝ)^4 by positivity)).mp hlt).le

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.simple_iff_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_bounded

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.quartic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartic_iff

end RiemannResearch.Analysis.HankelWindow.MobiusGrid
