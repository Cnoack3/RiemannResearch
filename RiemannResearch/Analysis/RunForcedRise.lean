/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunEdgeZeroFree
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunTrough
import RiemannResearch.Analysis.RunPrimeCriterion
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSparseStrip
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Simultaneous rises from exceptional prime readings

At an exceptional source every future offset outside the divisibility
class lands in the controlled band. This allows arbitrary choices of
offset, without bounding their sizes or requiring distinct destinations.
The exponential threshold uses the source center throughout.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def forcedRise (e D : ℕ) (b : ℝ) (n : ℕ) : Prop :=
  3 + e < runSlope n ∧ ∀ h : ℕ, ¬ D ∣ h →
    Real.exp (runCenter n * b) < sampled runReading (n+h) - sampled runReading n

def possibleRise (e D : ℕ) (b : ℝ) (n : ℕ) : Prop :=
  3 + e < runSlope n ∧ ∃ h : ℕ, ¬ D ∣ h ∧
    Real.exp (runCenter n * b) < sampled runReading (n+h) - sampled runReading n

variable {e D : ℕ}

/-- A single starting index works for all admissible offsets. -/
theorem future_lag_band (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 3 + e < runSlope n → ∀ h : ℕ, ¬ D ∣ h →
      |sampled runReading (n+h) - 1/2| < δ := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (prime_band_through_618 hδ)
  filter_upwards [eventually_ge_atTop A] with n hn hs h hh
  apply hA (n+h) (by omega)
  by_contra! hbad
  have ha : D ∣ n := by
    rw [hD]
    exact largeSlope_dvd hs
  have hb : D ∣ n+h := by
    rw [hD]
    exact largeSlope_dvd (e := e) (by omega)
  have ht := Nat.dvd_sub hb ha
  rw [show n+h-n = h by omega] at ht
  exact hh ht

theorem forcedRise_of_low (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1)) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, sampled runReading n < -Real.exp (runCenter n * b) →
      forcedRise e D b n := by
  filter_upwards [prime_band_through_618 (by norm_num : (0:ℝ) < 1/4),
    future_lag_band he hD (by norm_num : (0:ℝ) < 1/4)] with n hb hf hn
  have hs : 3 + e < runSlope n := by
    by_contra! h
    have hl := (abs_lt.mp (hb (by omega))).1
    linarith only [hl, hn, Real.exp_pos (runCenter n * b)]
  refine ⟨hs, ?_⟩
  intro h hh
  have hl := (abs_lt.mp (hf hs h hh)).1
  linarith only [hl, hn]

theorem forcedRise_gaps (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    BoundedGaps (forcedRise e D b) :=
  (both_prime_gaps hb hd).1.eventually_mono (forcedRise_of_low he hD b)

theorem possibleRise_long (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {b : ℝ} (hb : 0 ≤ b) (hd : maximalDisplacement ≤ b) :
    LongRuns (fun n => ¬ possibleRise e D b n) := by
  have hl : LongRuns (fun n => -(1/4:ℝ) * Real.exp (runCenter n * b) ≤
      sampled runReading n) := by
    apply longRuns_fixed (p := fun j t => -(1/4:ℝ) * Real.exp (t*b) ≤ runReading j t)
    intro j hj
    have hz := runTrace_small hj hd
    filter_upwards [hz.eventually_const_lt (by norm_num : -(1/4:ℝ) < 0),
      (prime_comparison j hj).eventually_const_lt (by norm_num : (0:ℝ) < 1/2)] with t ht hc
    rw [Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)] at ht
    linarith only [ht, hc]
  obtain ⟨A,hA⟩ := eventually_atTop.mp (future_lag_band he hD (by norm_num : (0:ℝ) < 1/4))
  intro L
  obtain ⟨a,ha,hw⟩ := hl.after A L
  refine ⟨a, ?_⟩
  intro n hn hu hp
  obtain ⟨hs,h,hh,hj⟩ := hp
  have ht := (abs_lt.mp (hA n (ha.trans hn) hs h hh)).2
  have h1 : 1 ≤ Real.exp (runCenter n * b) :=
    Real.one_le_exp_iff.mpr (mul_nonneg ((Nat.cast_nonneg n).trans (le_runCenter n)) hb)
  linarith only [ht, h1, hj, hw n hn hu]

/-- Any test between simultaneous and existential rises detects the same strip. -/
theorem lag_test_iff_strip (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {b : ℝ} (hb : 0 ≤ b) {P : ℕ → Prop}
    (lo : ∀ n, forcedRise e D b n → P n) (hi : ∀ n, P n → possibleRise e D b n) :
    SparseIntervals P ↔ maximalDisplacement ≤ b := by
  unfold SparseIntervals
  rw [← longRuns_iff_sparse_intervals]
  constructor
  · intro h
    by_contra! hd
    exact gaps_not_long ((forcedRise_gaps he hD hb hd).eventually_mono
      (Eventually.of_forall lo)) h
  · intro hd L
    obtain ⟨a,ha⟩ := possibleRise_long he hD hb hd L
    exact ⟨a, fun n hl hu hp => ha n hl hu (hi n hp)⟩

theorem forcedRise_iff_strip (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    (hlarge : 1 < D) {b : ℝ} (hb : 0 ≤ b) :
    SparseIntervals (forcedRise e D b) ↔ maximalDisplacement ≤ b := by
  apply lag_test_iff_strip he hD hb
  · exact fun _ h => h
  · intro n h
    have h1 : ¬ D ∣ 1 := fun hd => (not_le.mpr hlarge) (Nat.le_of_dvd (by decide : 0 < 1) hd)
    exact ⟨h.1, 1, h1, h.2 1 h1⟩

theorem chosenLag_iff_strip (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {b : ℝ} (hb : 0 ≤ b) (τ : ℕ → ℕ) (hτ : ∀ n, 3 + e < runSlope n → ¬ D ∣ τ n) :
    SparseIntervals (fun n => 3 + e < runSlope n ∧
      Real.exp (runCenter n * b) < sampled runReading (n + τ n) - sampled runReading n) ↔
      maximalDisplacement ≤ b := by
  apply lag_test_iff_strip he hD hb
  · intro n h
    exact ⟨h.1, h.2 (τ n) (hτ n h.1)⟩
  · intro n h
    exact ⟨h.1, τ n, hτ n h.1, h.2⟩

theorem forcedRise_iff_RH (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1)) (hlarge : 1 < D) :
    SparseIntervals (forcedRise e D 0) ↔ RiemannHypothesis := by
  rw [forcedRise_iff_strip he hD hlarge le_rfl, ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

/-- A source at or below the limiting level of the destinations minus the threshold. -/
def deepSource (b : ℝ) (n : ℕ) : Prop :=
  sampled runReading n ≤ 1/2 - Real.exp (runCenter n * b)

/-- No lower cutoff on n. Send admissible offsets to infinity with the source fixed. -/
theorem forcedRise_source_le (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    (hlarge : 1 < D) {b : ℝ} {n : ℕ} (hf : forcedRise e D b n) : deepSource b n := by
  unfold deepSource
  by_contra! hn
  have hp : 0 < sampled runReading n + Real.exp (runCenter n * b) - 1/2 := by
    linarith only [hn]
  obtain ⟨A,hA⟩ := eventually_atTop.mp (prime_band_through_618 hp)
  let h := D * A + 1
  have hh : ¬ D ∣ h := by
    intro hd
    have ht := Nat.dvd_sub hd (dvd_mul_right D A)
    rw [show h - D * A = 1 by unfold h; omega] at ht
    exact (not_le.mpr hlarge) (Nat.le_of_dvd (by decide : 0 < 1) ht)
  have hs : runSlope (n+h) ≤ 618 := by
    by_contra! hbad
    have ha : D ∣ n := by rw [hD]; exact largeSlope_dvd hf.1
    have hb : D ∣ n+h := by
      rw [hD]
      exact largeSlope_dvd (e := e) (by omega)
    have ht := Nat.dvd_sub hb ha
    rw [show n+h-n = h by omega] at ht
    exact hh ht
  have hA' : A ≤ D * A := by
    simpa only [one_mul] using Nat.mul_le_mul_right A (show 1 ≤ D by omega)
  have ht := (abs_lt.mp (hA (n+h) (by unfold h; omega) hs)).2
  linarith only [ht, hf.2 h hh]

/-- A mode at the threshold still leaves room for errors at both destinations. -/
theorem forcedRise_gaps_of_mode (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    (hlarge : 1 < D) {j : ℕ} (hj : 3 + e < j) {b : ℝ} (hb : 0 ≤ b)
    {z : ℂ} (hz : z ∈ modes j) (hr : b ≤ rate j z) :
    ∃ B : Finset ℕ, B.card ≤ j ∧ ∀ v ∉ B, 0 < v → 4 + (v + 1).factorization 2 = j →
      BoundedGaps (fun r => forcedRise e D b (runIndex v r)) := by
  have hj' : 4 ≤ j := by omega
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image (modes j) (rate j) ⟨z,hz⟩
  let d := rate j u
  have hd : b ≤ d := hr.trans (hm z hz)
  have hne : (leaders j d).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨B,hB,hg⟩ := leading_troughs hj' hne
  refine ⟨B,hB.trans (leading_test_budget hj' (hb.trans hd)),fun v hnot hv hs => ?_⟩
  apply (hg v hnot).eventually_mono
  have hl := rise_leaders hv hs (hb.trans hd) hm
  have hf := (runIndex_tendsto v).eventually
    (future_lag_band he hD (by norm_num : (0:ℝ) < 1/12))
  filter_upwards [hl.eventually_const_lt (by norm_num : -(1/24:ℝ) < 0), hf] with r h₁ hband hwave
  let n := runIndex v r
  let t := runCenter n
  have hlow : -(1/24) < Real.exp (-(t*d)) * riseAt v r + leadingWave j d t := h₁
  have ht : 0 ≤ t := (Nat.cast_nonneg _).trans (le_runCenter _)
  have hsmall : Real.exp (-(t*d)) * Real.exp (t*b) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_left hd ht]
  have hbig : 5/4 * Real.exp (t*b) < riseAt v r := by
    apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-(t*d))).le
    change leadingWave j d t < -(4 / 3) at hwave
    rw [mul_left_comm (Real.exp (-(t*d))) (5/4:ℝ)]
    linarith only [hlow,hsmall,hwave]
  have hsn : 3 + e < runSlope n := by rw [show n = runIndex v r from rfl, runSlope_on, hs]; exact hj
  refine ⟨hsn, ?_⟩
  intro h hh
  have h1 : ¬ D ∣ 1 := fun hdiv => (not_le.mpr hlarge) (Nat.le_of_dvd (by decide : 0 < 1) hdiv)
  have ha := (abs_lt.mp (hband hsn 1 h1)).2
  have hc := (abs_lt.mp (hband hsn h hh)).1
  have hpos : 1 ≤ Real.exp (t*b) := Real.one_le_exp_iff.mpr (mul_nonneg ht hb)
  change 5/4 * Real.exp (t*b) < sampled runReading (n+1) - sampled runReading n at hbig
  change Real.exp (t*b) < sampled runReading (n+h) - sampled runReading n
  linarith only [ha,hc,hbig,hpos]

/-- Choose any more than j successful valuations, separately at each slope.
The avoiding intervals may also vary independently. -/
def manySparse (j : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ V : Finset ℕ, j < V.card ∧ ∀ v ∈ V, 0 < v ∧ 4 + (v + 1).factorization 2 = j ∧
    SparseIntervals (fun r => P (runIndex v r))

theorem manySparse_iff_rates (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    (hlarge : 1 < D) {j : ℕ} (hj : 3 + e < j) {b : ℝ} (hb : 0 ≤ b)
    {P : ℕ → Prop} (lo : ∀ n, forcedRise e D b n → P n) (hi : ∀ n, P n → deepSource b n) :
    manySparse j P ↔ ∀ z ∈ modes j, rate j z < b := by
  constructor
  · rintro ⟨V,hV,hv⟩ z hz
    by_contra! hr
    obtain ⟨B,hB,hg⟩ := forcedRise_gaps_of_mode he hD hlarge hj hb hz hr
    have hsub : V ⊆ B := by
      intro v hmem
      by_contra hn
      obtain ⟨hpos,hs,ht⟩ := hv v hmem
      exact gaps_not_long ((hg v hn hpos hs).eventually_mono
        (Eventually.of_forall fun r => lo (runIndex v r))) (longRuns_iff_sparse_intervals.mpr ht)
    exact hV.not_ge ((Finset.card_le_card hsub).trans hB)
  · intro hm
    refine ⟨(Finset.range (j+1)).image (testValuation j), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (testValuation_strictMono j).injective, Finset.card_range]
      omega
    intro v hmem
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hv,hs⟩ := testValuation_spec (show 4 ≤ j by omega) k
    refine ⟨hv,hs,longRuns_iff_sparse_intervals.mp ?_⟩
    let w := testValuation j k
    have hf := (runIndex_tendsto w).eventually
      (future_lag_band he hD (by norm_num : (0:ℝ) < 1/4))
    obtain ⟨A,hA⟩ := eventually_atTop.mp
      (((rise_small_of_rates hv hs hb hm).eventually_lt_const
        (by norm_num : (0:ℝ) < 1/2)).and hf)
    intro L
    refine ⟨A, ?_⟩
    intro r hR _ hp
    obtain ⟨hsmall,hband⟩ := hA r hR
    rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)] at hsmall
    let n := runIndex w r
    have hsn : 3 + e < runSlope n := by
      rw [show n = runIndex w r from rfl, runSlope_on, show 4 + (w+1).factorization 2 = j from hs]
      exact hj
    have h1 : ¬ D ∣ 1 := fun hd => (not_le.mpr hlarge) (Nat.le_of_dvd (by decide : 0 < 1) hd)
    have ha := (abs_lt.mp (hband hsn 1 h1)).1
    have hl := hi n hp
    unfold deepSource at hl
    have hpos : 1 ≤ Real.exp (runCenter n * b) :=
      Real.one_le_exp_iff.mpr (mul_nonneg ((Nat.cast_nonneg n).trans (le_runCenter n)) hb)
    change sampled runReading (n+1) - sampled runReading n < 1/2 * Real.exp (runCenter n * b) at hsmall
    linarith only [ha,hl,hpos,hsmall]

theorem manySparse_iff_strip (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    (hlarge : 1 < D) {b : ℝ} (hb : 0 ≤ b) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 b)) (hlo : ∀ᶠ j in atTop, b ≤ β j)
    {P : ℕ → ℕ → Prop} (lo : ∀ j n, forcedRise e D (β j) n → P j n)
    (hi : ∀ j n, P j n → deepSource (β j) n) :
    (∃ᶠ j : ℕ in atTop, manySparse j (P j)) ↔ maximalDisplacement ≤ b := by
  rw [← sparse_rises_iff_strip hb hβ hlo]
  have hh : ∀ᶠ j : ℕ in atTop, manySparse j (P j) ↔ SparseRises j (β j) := by
    filter_upwards [eventually_ge_atTop (4+e), hlo] with j hj hl
    rw [manySparse_iff_rates he hD hlarge (j := j) (by omega) (hb.trans hl) (lo j) (hi j),
      sparse_rises_iff_rates (j := j) (by omega) (hb.trans hl)]
  exact ⟨fun h => (h.and_eventually hh).mono fun _ hx => hx.2.mp hx.1,
    fun h => (h.and_eventually hh).mono fun _ hx => hx.2.mpr hx.1⟩

theorem sparse_half_sources_iff_RH :
    (∃ᶠ j : ℕ in atTop, manySparse j (fun n => sampled runReading n ≤ -(1/2:ℝ))) ↔
      RiemannHypothesis := by
  have he : (1:ℕ) ≤ 615 := by decide
  have hD : (2:ℕ) = 2 ^ (2 ^ (1:ℕ) - 1) := by decide
  have hl : (1:ℕ) < 2 := by decide
  have h := manySparse_iff_strip he hD hl (b := 0) le_rfl
    (β := fun _ => 0) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    (P := fun _ => deepSource 0) (fun _ _ => forcedRise_source_le he hD hl) (fun _ _ h => h)
  have hzero : deepSource 0 = fun n => sampled runReading n ≤ -(1/2:ℝ) := by
    funext n
    unfold deepSource
    rw [mul_zero, Real.exp_zero, show (1:ℝ)/2 - 1 = -(1/2:ℝ) by norm_num]
  rw [hzero] at h
  rw [← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun hs => le_antisymm (h.mp hs) maximalDisplacement_nonneg, fun hs => h.mpr hs.le⟩

#print axioms forcedRise_source_le
#print axioms forcedRise_gaps_of_mode
#print axioms manySparse_iff_rates
#print axioms manySparse_iff_strip
#print axioms sparse_half_sources_iff_RH

#print axioms forcedRise_gaps
#print axioms possibleRise_long
#print axioms chosenLag_iff_strip
#print axioms forcedRise_iff_RH

end RiemannResearch.Analysis.PrimeRuns
