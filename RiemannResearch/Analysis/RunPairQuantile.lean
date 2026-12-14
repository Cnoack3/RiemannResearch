import RiemannResearch.Analysis.RunPairProfile
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Algebra.Order.Floor.Ring
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunRiseSaving
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Recovering the displacement edge from two prime-only quantiles

Use only the final M slopes of the band and ask for at least half of them
to pass, allowing separate progressions. The infimum need not be a pass.
A difference at scales M and 2M cancels the unknown displacement. Its
normalized limit identifies the lowest intercept on an attained positive
edge. With no rightmost zero it diverges, by concavity alone after the
divergence of the excess has been established.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- A prime-only test. At least half the slopes in the final M positions of
the quadratic band must pass. Each may choose its own progression. -/
def pairQuorum (M : ℕ) (u : ℝ) : Prop :=
  0 ≤ u ∧ M ≤ 2 * (Finset.Ioc (M ^ 2 - M) (M ^ 2) ∩ expBandPairs u M).card

/-- Infimum of nonnegative allowances meeting the terminal quorum.
No zero or parameter of the zero strip occurs in this definition. -/
def pairQuantile (M : ℕ) : ℝ := sInf {u : ℝ | pairQuorum M u}

theorem pairQuorum_of_rate {M : ℕ} (hM : 4 ≤ M) {u : ℝ} (hu : pairRate (M ^ 2) ≤ u) :
    pairQuorum M u := by
  have h₂ : 2 * M ≤ M ^ 2 := by nlinarith
  have hp := (pairRate_nonneg (show 4 ≤ M ^ 2 by omega)).trans hu
  refine ⟨hp, ?_⟩
  have hi : Finset.Ioc (M ^ 2 - M) (M ^ 2) ⊆ expBandPairs u M := by
    intro i hi
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hi
    exact pairCore_subset hM hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by omega, hr⟩, (pairRate_mono (by omega) hr).trans hu⟩)
  rw [Finset.inter_eq_left.mpr hi, Nat.card_Ioc]
  omega

theorem pairQuantile_bounds :
    ∀ᶠ M : ℕ in atTop, pairRate (M ^ 2 - M) ≤ pairQuantile M ∧
      pairQuantile M ≤ pairRate (M ^ 2) := by
  classical
  filter_upwards [eventually_ge_atTop (4 : ℕ), pairMissBand_zero.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)] with M hM herr
  have h₂ : 2 * M ≤ M ^ 2 := by nlinarith
  have hmem : pairRate (M ^ 2) ∈ {u : ℝ | pairQuorum M u} := pairQuorum_of_rate hM le_rfl
  have hb : ∀ u ∈ {u : ℝ | pairQuorum M u}, pairRate (M ^ 2 - M) ≤ u := by
    intro u hu
    obtain ⟨h₀, hq⟩ := hu
    by_contra! hh
    have hsub : Finset.Ioc (M ^ 2 - M) (M ^ 2) ∩ expBandPairs u M ⊆ pairMissBand M := by
      intro i hi
      obtain ⟨hl, hw⟩ := Finset.mem_inter.mp hi
      obtain ⟨hi, k, hk⟩ := Finset.mem_filter.mp hw
      have hm := (Finset.mem_Ioc.mp hl).1
      by_contra hn
      exact hh.not_ge ((pairRate_mono (by omega) hm.le).trans
        ((pairRate_iff_off_exceptions hM hi hn k h₀).mp hk))
    have hle := hq.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    have hp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hle' : (M : ℝ) ≤ 2 * ((pairMissBand M).card : ℝ) := by exact_mod_cast hle
    linarith only [hle', (div_lt_iff₀ hp).mp herr]
  exact ⟨le_csInf ⟨_, hmem⟩ hb, csInf_le ⟨_, hb⟩ hmem⟩

theorem pairQuantile_limit : Tendsto pairQuantile atTop (𝓝 maximalDisplacement) := by
  have ht : Tendsto (fun M : ℕ => M ^ 2 - M) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n + 2)] with M hM
    have : 2 * M ≤ M ^ 2 := by nlinarith
    omega
  have hs : Tendsto (fun M : ℕ => M ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ M ^ 2) tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (pairRate_limit.comp ht)
    (pairRate_limit.comp hs) (pairQuantile_bounds.mono fun _ h => h.1)
    (pairQuantile_bounds.mono fun _ h => h.2)

/-- The relative loss in the reconstructed second-order saving is at most
1 / (M - 1), without assuming that the edge is attained. -/
theorem pairQuantile_excess_bounds :
    ∀ᶠ M : ℕ in atTop,
      riseExcess (M ^ 2) ≤ (maximalDisplacement - pairQuantile M) * (M : ℝ) ^ 2 ∧
      (maximalDisplacement - pairQuantile M) * ((M : ℝ) ^ 2 - M) ≤ riseExcess (M ^ 2) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), pairQuantile_bounds] with M hM h
  have h₂ : 2 * M ≤ M ^ 2 := by nlinarith
  have h4 : 4 ≤ M ^ 2 - M := by omega
  constructor
  · rw [← pairRate_excess (by omega : 4 ≤ M ^ 2), Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left h.2 _) (sq_nonneg _)
  · refine le_trans ?_ (riseExcess_mono h4 (Nat.sub_le _ _))
    rw [← pairRate_excess h4, Nat.cast_sub (by omega : M ≤ M ^ 2), Nat.cast_pow]
    have hp : (M : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast (by omega : M ≤ M ^ 2)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left h.1 _) (sub_nonneg.mpr hp)

/-- A two-scale prime-only observable. Taking the difference removes D. -/
def pairSecant (M : ℕ) : ℝ :=
  4 / 3 * (M : ℝ) ^ 2 * (pairQuantile (2 * M) - pairQuantile M)

private theorem double_atTop : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
  tendsto_atTop_mono (fun M => by omega : ∀ M : ℕ, M ≤ 2 * M) tendsto_id

private theorem quantified_gap {q : ℝ} (hs : ∀ᶠ j : ℕ in atTop, riseExcess j = q) :
    Tendsto (fun M : ℕ => (maximalDisplacement - pairQuantile M) * (M : ℝ) ^ 2)
      atTop (𝓝 q) := by
  have ht : Tendsto (fun M : ℕ => M ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ M ^ 2) tendsto_id
  have hlim : Tendsto (fun M : ℕ => (1 : ℝ) - 1 / M) atTop (𝓝 1) := by
    have h₀ : Tendsto (fun M : ℕ => (1 : ℝ) / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using h₀.const_sub 1
  have hu : Tendsto (fun M : ℕ => q / (1 - 1 / (M : ℝ))) atTop (𝓝 q) := by
    have h := (show Tendsto (fun _ : ℕ => q) atTop (𝓝 q) from tendsto_const_nhds).div
      hlim one_ne_zero
    rw [div_one] at h
    exact h
  have hh := pairQuantile_excess_bounds.and (ht.eventually hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hh] with M h using h.2.symm.trans_le h.1.1
  · filter_upwards [hh, eventually_ge_atTop (2 : ℕ)] with M h hM
    have hp : 1 < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    have hm : 0 < (M : ℝ) := by linarith
    have hd : 0 < 1 - 1 / (M : ℝ) :=
      sub_pos.mpr ((div_lt_iff₀ hm).mpr (by linarith))
    rw [le_div_iff₀ hd]
    have he : (M : ℝ) ^ 2 * (1 - 1 / (M : ℝ)) = (M : ℝ) ^ 2 - M := by
      field_simp
    rw [mul_assoc, he]
    exact h.1.2.trans_eq h.2

theorem pairSecant_of_stable {q : ℝ} (hs : ∀ᶠ j : ℕ in atTop, riseExcess j = q) :
    Tendsto pairSecant atTop (𝓝 q) := by
  have h := quantified_gap hs
  have ht := (h.sub ((h.comp double_atTop).div_const 4)).const_mul (4 / 3)
  rw [show 4 / 3 * (q - q / 4) = q by ring] at ht
  refine ht.congr' (Eventually.of_forall fun M => ?_)
  change 4 / 3 * ((maximalDisplacement - pairQuantile M) * (M : ℝ) ^ 2 -
    (maximalDisplacement - pairQuantile (2 * M)) * ((↑(2 * M) : ℝ) ^ 2) / 4) = pairSecant M
  unfold pairSecant
  push_cast
  ring

/-- An attained positive edge gives the exact smallest intercept. -/
theorem pairSecant_of_edge (hd : 0 < maximalDisplacement) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) (he : z.re - 1 / 2 = maximalDisplacement) :
    ∃ w ∈ cutoff (|riseIntercept z| + 4), w.re - 1 / 2 = maximalDisplacement ∧
      (∀ U : ℝ, ∀ y ∈ cutoff U, y.re - 1 / 2 = maximalDisplacement →
        riseIntercept w ≤ riseIntercept y) ∧ Tendsto pairSecant atTop (𝓝 (riseIntercept w)) := by
  obtain ⟨w, hw, h₁, h₂, hs⟩ := riseExcess_stabilizes hd hz he
  exact ⟨w, hw, h₁, h₂, pairSecant_of_stable hs⟩

/-- A support at j gives a lower bound for a secant in terms of the
excess at any fixed earlier index. No rate of divergence is required. -/
private theorem secant_support {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) :
    riseExcess i ≤ (maximalDisplacement - pairRate j) * i +
      2 * (j : ℝ) * (pairRate (2 * j) - pairRate j) := by
  have h₂ : 4 ≤ 2 * j := by omega
  obtain ⟨p, q, _, hq, he, h⟩ := riseSaving_support hj
  have h₁ := h i hi
  have h₃ := h (2 * j) h₂
  have he₁ := pairRate_excess hj
  have he₂ := pairRate_excess h₂
  unfold riseExcess at he₁ he₂ ⊢
  push_cast at h₃ he₂
  have hp : p ≤ 1 / 2 - pairRate j := by
    apply le_of_mul_le_mul_right _ (show 0 < (j : ℝ) by exact_mod_cast (by omega : 0 < j))
    linarith only [he₁, he, hq]
  have hq' : q ≤ 2 * (j : ℝ) * (pairRate (2 * j) - pairRate j) := by
    linarith only [he, he₁, he₂, h₃]
  linarith only [h₁, hq', mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) i)]

/-- Without a rightmost zero the normalized difference tends to infinity.
The infima on the prime side are never assumed attained. -/
theorem pairSecant_atTop (hd : 0 < maximalDisplacement)
    (hn : ∀ T : ℝ, ∀ z ∈ cutoff T, z.re - 1 / 2 ≠ maximalDisplacement) :
    Tendsto pairSecant atTop atTop := by
  have ht : Tendsto (fun M : ℕ => M ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ M ^ 2) tendsto_id
  refine tendsto_atTop.2 fun A => ?_
  obtain ⟨i, hi, hE⟩ := ((eventually_ge_atTop (4 : ℕ)).and
    ((riseExcess_atTop hd hn).eventually (eventually_ge_atTop (3 / 2 * A + 1)))).exists
  have hsmall := (((pairRate_limit.comp ht).const_sub maximalDisplacement).mul_const (i : ℝ))
  rw [sub_self, zero_mul] at hsmall
  filter_upwards [eventually_ge_atTop (4 : ℕ), pairQuantile_bounds,
    double_atTop.eventually pairQuantile_bounds, hsmall.eventually_lt_const zero_lt_one]
    with M hM h h' hs
  have h₄ : 4 ≤ M ^ 2 := by nlinarith
  have hh : 2 * M ^ 2 ≤ (2 * M) ^ 2 - 2 * M := by
    have : 2 * M ^ 2 + 2 * M ≤ (2 * M) ^ 2 := by nlinarith
    omega
  have hle := (pairRate_mono (by omega : 4 ≤ 2 * M ^ 2) hh).trans h'.1
  have hh' := mul_le_mul_of_nonneg_left (sub_le_sub hle h.2) (sq_nonneg (M : ℝ))
  have hb := secant_support hi h₄
  change (maximalDisplacement - pairRate (M ^ 2)) * (i : ℝ) < 1 at hs
  rw [Nat.cast_pow] at hb
  change riseExcess i ≥ 3 / 2 * A + 1 at hE
  change (M : ℝ) ^ 2 * (pairRate (2 * M ^ 2) - pairRate (M ^ 2)) ≤
    (M : ℝ) ^ 2 * (pairQuantile (2 * M) - pairQuantile M) at hh'
  unfold pairSecant
  linarith only [hh', hb, hs, hE]

theorem pairSecant_of_RH (h : RiemannHypothesis) :
    ∀ᶠ M : ℕ in atTop, pairSecant M = 0 := by
  have he := maximalDisplacement_eq_zero_iff_RH.mpr h
  have hz : ∀ᶠ M : ℕ in atTop, pairQuantile M = 0 := by
    filter_upwards [eventually_ge_atTop (4 : ℕ), pairQuantile_bounds] with M hM hq
    have h₂ : 2 * M ≤ M ^ 2 := by nlinarith
    have h₄ : 4 ≤ M ^ 2 := by omega
    refine le_antisymm (hq.2.trans ((pairRate_le_iff h₄ le_rfl).mpr ?_))
      ((pairRate_nonneg (by omega : 4 ≤ M ^ 2 - M)).trans hq.1)
    intro z hz
    exact (rate_lt h₄ hz).le.trans
      (((le_abs_self _).trans (displacement_le_maximal hz)).trans_eq he)
  filter_upwards [hz, double_atTop.eventually hz] with M h₁ h₂
  simp [pairSecant, h₁, show pairQuantile (2 * M) = 0 from h₂]

private theorem edge_floor (hd : 0 < maximalDisplacement) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) (he : z.re - 1 / 2 = maximalDisplacement) :
    1012174 / 10000 < riseIntercept z := by
  obtain ⟨j, hj, hm, hp⟩ := ((eventually_ge_atTop (4 : ℕ)).and
    (fixed_mode_above hz (hd.trans_eq he.symm))).exists
  have h := (lt_max_iff.mp (rate_lt_clipped hj hm)).resolve_left hp.not_gt
  have hj' : 0 < j := by omega
  rw [lt_sub_comm, div_lt_iff₀ (by positivity : 0 < (j : ℝ))] at h
  have h' := savingLine_centered z j
  rw [he, sub_self, zero_mul, zero_add, savingLine_eq z hj'] at h'
  linarith only [h, h']

/-- The strip width no longer occurs in the test. The cofinal inequality
on the prime-only secants is the remaining arithmetic obligation. -/
theorem pairSecant_iff_RH :
    (∃ᶠ M : ℕ in atTop, pairSecant M ≤ 1012174 / 10000) ↔ RiemannHypothesis := by
  constructor
  · intro hf
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    by_cases he : ∃ T : ℝ, ∃ z ∈ cutoff T, z.re - 1 / 2 = maximalDisplacement
    · obtain ⟨T, z, hz, he⟩ := he
      obtain ⟨w, hw, hw', _, ht⟩ := pairSecant_of_edge hd hz he
      obtain ⟨M, hM, hlt⟩ := (hf.and_eventually
        (ht.eventually_const_lt (edge_floor hd hw hw'))).exists
      exact hlt.not_ge hM
    · have ht := pairSecant_atTop hd (fun T z hz hz' => he ⟨T, z, hz, hz'⟩)
      obtain ⟨M, hM, hlt⟩ := (hf.and_eventually
        (ht.eventually (eventually_gt_atTop (1012174 / 10000)))).exists
      exact hlt.not_ge hM
  · intro h
    apply Eventually.frequently
    filter_upwards [pairSecant_of_RH h] with M hM
    rw [hM]
    norm_num

theorem pairQuorum_of_RH (h : RiemannHypothesis) {M : ℕ} (hM : 4 ≤ M)
    {u : ℝ} (hu : 0 ≤ u) : pairQuorum M u := by
  have h₂ : 4 ≤ M ^ 2 := by nlinarith
  apply pairQuorum_of_rate hM
  apply (pairRate_le_iff h₂ hu).mpr
  intro z hz
  have he := maximalDisplacement_eq_zero_iff_RH.mpr h
  have hh := (rate_lt h₂ hz).trans_le ((le_abs_self _).trans (displacement_le_maximal hz))
  exact (hh.trans_eq he).le.trans hu

/-- A formulation involving only passes at two scales, with no infima or
zero parameters in the arithmetic statement. The permitted increase
is three quarters of the certified intercept floor divided by M². -/
theorem pairQuorum_step_iff_RH :
    (∃ᶠ M : ℕ in atTop, ∀ u : ℝ, pairQuorum M u →
      pairQuorum (2 * M) (u + (1518261 / 20000) / (M : ℝ) ^ 2)) ↔ RiemannHypothesis := by
  constructor
  · intro hf
    apply pairSecant_iff_RH.mp
    refine (hf.and_eventually (eventually_ge_atTop (4 : ℕ))).mono ?_
    rintro M ⟨h, hM⟩
    have hp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let d : ℝ := (1518261 / 20000) / (M : ℝ) ^ 2
    have hle : pairQuantile (2 * M) - d ≤ pairQuantile M := by
      refine le_csInf ⟨pairRate (M ^ 2), pairQuorum_of_rate hM le_rfl⟩ ?_
      intro u hu
      have h₁ : pairQuantile (2 * M) ≤ u + d :=
        csInf_le (show BddBelow {v : ℝ | pairQuorum (2 * M) v} from
          ⟨0, fun _ hv => hv.1⟩) (h u hu)
      linarith only [h₁]
    have hdiff : pairQuantile (2 * M) - pairQuantile M ≤ d := by linarith only [hle]
    unfold pairSecant
    refine (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 4 / 3 * (M : ℝ) ^ 2)).trans ?_
    unfold d
    field_simp
    norm_num
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with M hM
    intro u hu
    have hu' := hu.1
    exact pairQuorum_of_RH h (by omega) (by positivity)

/-- A larger allowance preserves the same witnesses on a progression. -/
theorem expRiseWindows.mono {v L : ℕ} {u w : ℝ} (h : expRiseWindows v L u)
    (huw : u ≤ w) : expRiseWindows v L w := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun A => ?_⟩
  obtain ⟨a, ha, hs⟩ := h A
  refine ⟨a, ha, fun k hk => ?_⟩
  let n := runIndex v (a + k)
  have hn : 0 ≤ runCenter n := (Nat.cast_nonneg _).trans (le_runCenter _)
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left huw hn)) hC.le
  exact ⟨(hs k hk).1.trans he, (hs k hk).2.trans he⟩

theorem pairQuorum.mono {M : ℕ} {u w : ℝ} (h : pairQuorum M u) (huw : u ≤ w) :
    pairQuorum M w := by
  classical
  refine ⟨h.1.trans huw, h.2.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))⟩
  intro j hj
  obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hj
  obtain ⟨hi, k, hk⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_inter.mpr ⟨hl, Finset.mem_filter.mpr ⟨hi, k, hk.mono huw⟩⟩

private theorem pairQuorum_half {M : ℕ} (hM : 4 ≤ M) : pairQuorum M (1 / 2) := by
  have h₄ : 4 ≤ M ^ 2 := by nlinarith
  apply pairQuorum_of_rate hM
  apply (pairRate_le_iff h₄ (by norm_num)).mpr
  intro z hz
  linarith only [rate_lt h₄ hz, (mem_cutoff.mp hz).1.2.2]

/-- Only a finite grid of rational exponents is required at each M. Both
scales use the same grid. The tests at each level still have unbounded
starting positions. -/
theorem pairQuorum_grid_iff_RH :
    (∃ᶠ M : ℕ in atTop, ∀ n : ℕ, n ≤ ⌈(M : ℝ) ^ 2 / 150⌉₊ →
      pairQuorum M (n * (75 / (M : ℝ) ^ 2)) →
      pairQuorum (2 * M) (n * (75 / (M : ℝ) ^ 2))) ↔ RiemannHypothesis := by
  constructor
  · intro hf
    apply pairQuorum_step_iff_RH.mp
    refine (hf.and_eventually (eventually_ge_atTop (4 : ℕ))).mono ?_
    rintro M ⟨h, hM⟩ u hu
    have hp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let d := 75 / (M : ℝ) ^ 2
    have hd : 0 < d := by unfold d; positivity
    have hle : d ≤ (1518261 / 20000) / (M : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    rcases le_or_gt (1 / 2) u with hh | hh
    · exact (pairQuorum_half (by omega : 4 ≤ 2 * M)).mono
        (hh.trans (le_add_of_nonneg_right (hd.le.trans hle)))
    let n := ⌈u / d⌉₊
    have hn : n ≤ ⌈(M : ℝ) ^ 2 / 150⌉₊ := by
      apply Nat.ceil_mono
      rw [div_le_iff₀ hd]
      have he : (M : ℝ) ^ 2 / 150 * d = 1 / 2 := by
        unfold d
        rw [div_mul_div_comm, mul_comm (150 : ℝ)]
        rw [mul_div_mul_left _ _ (by positivity : (M : ℝ) ^ 2 ≠ 0)]
        norm_num
      exact hh.le.trans_eq he.symm
    have h₁ : u ≤ (n : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
    have h₂ : (n : ℝ) < u / d + 1 := Nat.ceil_lt_add_one (div_nonneg hu.1 hd.le)
    have h₃ := mul_lt_mul_of_pos_right h₂ hd
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at h₃
    exact (h n hn (hu.mono h₁)).mono (h₃.le.trans (add_le_add_right hle _))
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with M hM
    intro n _ _
    exact pairQuorum_of_RH h (by omega) (by positivity)

private theorem quantile_le_of_quorum {N : ℕ} {u : ℝ} (h : pairQuorum N u) :
    pairQuantile N ≤ u :=
  csInf_le (show BddBelow {v : ℝ | pairQuorum N v} from ⟨0, fun _ hv => hv.1⟩) h

/-- Uniform transfer with any fixed positive slack, between all sufficiently
late scales. The reverse implication holds with zero slack. -/
theorem pairQuorum_transfer {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, M < N → ∀ u : ℝ,
      (pairQuorum N u → pairQuorum M u) ∧
      (pairQuorum M u → pairQuorum N (u + ε)) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp pairQuantile_bounds
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop (4 : ℕ),
    pairQuantile_limit.eventually_const_lt (sub_lt_self maximalDisplacement hε)]
    with M hl hM hq
  intro N hn u
  have h₄ : 4 ≤ M ^ 2 := by nlinarith
  have hMN : M ^ 2 ≤ N ^ 2 - N := by
    have : M ^ 2 + N ≤ N ^ 2 := by nlinarith
    omega
  constructor
  · intro h
    exact pairQuorum_of_rate hM ((pairRate_mono h₄ hMN).trans
      ((hL N (hl.trans hn.le)).1.trans (quantile_le_of_quorum h)))
  · intro h
    have hle := quantile_le_of_quorum h
    have hu := h.1
    have hN : 4 ≤ N ^ 2 := by omega
    apply pairQuorum_of_rate (by omega)
    apply (pairRate_le_iff hN (by positivity)).mpr
    intro z hz
    have hd := (rate_lt hN hz).trans_le ((le_abs_self _).trans (displacement_le_maximal hz))
    linarith only [hd, hle, hq]

open scoped Classical in
/-- First passing index on the grid with spacing d. The default branch
is irrelevant for positive spacings and scales at least four. -/
def pairGridFirst (N : ℕ) (d : ℝ) : ℕ :=
  if h : ∃ n : ℕ, pairQuorum N ((n : ℝ) * d) then Nat.find h else 0

/-- The search stops by the first level at least 1/2. The rounding error
is one-sided, including the case of an unattained threshold. -/
theorem pairGridFirst_spec {N : ℕ} (hN : 4 ≤ N) {d : ℝ} (hd : 0 < d) :
    pairQuorum N ((pairGridFirst N d : ℝ) * d) ∧
    (∀ n : ℕ, pairQuorum N ((n : ℝ) * d) → pairGridFirst N d ≤ n) ∧
    pairGridFirst N d ≤ ⌈(1 / 2 : ℝ) / d⌉₊ ∧
    (pairGridFirst N d : ℝ) * d - pairQuantile N ∈ Set.Icc 0 d := by
  classical
  let k := ⌈(1 / 2 : ℝ) / d⌉₊
  have hk : pairQuorum N ((k : ℝ) * d) :=
    (pairQuorum_half hN).mono ((div_le_iff₀ hd).mp (Nat.le_ceil _))
  have hp : ∃ n : ℕ, pairQuorum N ((n : ℝ) * d) := ⟨k, hk⟩
  have hs : pairQuorum N ((pairGridFirst N d : ℝ) * d) := by
    rw [pairGridFirst, dif_pos hp]
    exact Nat.find_spec hp
  have hmin (n : ℕ) (h : pairQuorum N ((n : ℝ) * d)) : pairGridFirst N d ≤ n := by
    rw [pairGridFirst, dif_pos hp]
    exact Nat.find_min' hp h
  refine ⟨hs, hmin, hmin k hk, sub_nonneg.mpr (quantile_le_of_quorum hs), ?_⟩
  rw [sub_le_comm]
  refine le_csInf ⟨_, hk⟩ ?_
  intro u hu
  have h : pairQuorum N u := hu
  let n := ⌈u / d⌉₊
  have hn : u ≤ (n : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have h₁ : (pairGridFirst N d : ℝ) ≤ n := Nat.cast_le.mpr (hmin n (h.mono hn))
  have h₂ : (n : ℝ) < u / d + 1 := Nat.ceil_lt_add_one (div_nonneg h.1 hd.le)
  have h₃ := mul_lt_mul_of_pos_right (h₁.trans_lt h₂) hd
  rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at h₃
  linarith only [h₃]

/-- Refinement R uses the same spacing at the two scales. The subtraction
takes place in the reals to preserve the signed difference. -/
def pairGridSecant (M R : ℕ) : ℝ :=
  let d := 75 / ((M : ℝ) ^ 2 * R)
  100 / (R : ℝ) * ((pairGridFirst (2 * M) d : ℝ) - pairGridFirst M d)

/-- Two one-sided errors in the same interval give a single mesh width. -/
theorem pairGridSecant_error {M R : ℕ} (hM : 4 ≤ M) (hR : 0 < R) :
    |pairGridSecant M R - pairSecant M| ≤ 100 / (R : ℝ) := by
  have hp : 0 < M := by omega
  let d := 75 / ((M : ℝ) ^ 2 * R)
  have hd : 0 < d := by unfold d; positivity
  have h₁ := (pairGridFirst_spec hM hd).2.2.2
  have h₂ := (pairGridFirst_spec (by omega : 4 ≤ 2 * M) hd).2.2.2
  let c := 4 / 3 * (M : ℝ) ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * d = 100 / (R : ℝ) := by
    unfold c d
    field_simp
    <;> ring
  change |100 / (R : ℝ) * ((pairGridFirst (2 * M) d : ℝ) - pairGridFirst M d) -
    c * (pairQuantile (2 * M) - pairQuantile M)| ≤ 100 / (R : ℝ)
  rw [← he, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- A grid of spacing 75/M³ recovers the full normalized secant up to o(1). -/
theorem pairGridSecant_limit :
    Tendsto (fun M : ℕ => pairGridSecant M M - pairSecant M) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ => (100 : ℝ) / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ht.neg
  rw [neg_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with M hM
    exact (abs_le.mp (pairGridSecant_error hM (by omega : 0 < M))).1
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with M hM
    exact (abs_le.mp (pairGridSecant_error hM (by omega : 0 < M))).2

#print axioms pairQuorum_transfer
#print axioms pairGridFirst_spec
#print axioms pairGridSecant_error
#print axioms pairGridSecant_limit
#print axioms pairQuantile_bounds
#print axioms pairQuantile_limit
#print axioms pairQuantile_excess_bounds
#print axioms pairSecant_of_edge
#print axioms pairSecant_atTop
#print axioms pairSecant_iff_RH
#print axioms pairQuorum_step_iff_RH
#print axioms pairQuorum_grid_iff_RH

end RiemannResearch.Analysis.PrimeRuns
