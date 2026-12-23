import RiemannResearch.Analysis.ShiftedGramCancellation
import RiemannResearch.Analysis.ShiftedGramLeakage
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.MellinContourMask
import RiemannResearch.Analysis.MellinMaskDiagonal
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.MarkedHalfMass
import RiemannResearch.Analysis.FMZNearestPrimePower
import RiemannResearch.Analysis.FMZPrimeBlocks
import RiemannResearch.Analysis.CommonOrdinateGram
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shift-two signed traces at the linear Mellin height

Source: user-provided harmonic row argument. A residue restriction keeps
every matched site. The raw and capped signed sums have different error
budgets. Neither estimate supplies a positive lower bound for the sum.
-/

noncomputable section
open Zeta23 Finset Filter
namespace RiemannResearch.Analysis.ShiftedGramContour
open ActualZeroOrdinate MarkedHalfMass ShiftedGramLeakage ShiftedGramCancellation
open FMZPrimeBlocks MellinContourMask OneOrdinate

/-- All tests are inclusive at the upper edge. Modulus one keeps the whole band. -/
def cols (X w p : ℕ) : Finset ℕ :=
  (Ioc (X+1) (2*X+2)).filter fun b =>
    b.Prime ∧ freq (p + 2) b ≤ 1/8 ∧ b % w = (p + 2) % w

private theorem odd_mod {n : ℕ} (hn : n.Prime) (h : 2 < n) : n % 2 = 1 := by
  by_contra hh
  have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hn.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega

/-- The unrestricted ordinary-prime row already has spacing two. -/
theorem prime_cols {X p : ℕ} (hx : 2 ≤ X) (hp : p ∈ P X) :
    cols X 1 p = cols X 2 p := by
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  have hl := (mem_Ioc.mp hi).1
  have hpo := odd_mod hpr (by omega)
  ext b
  simp only [cols,mem_filter,Nat.mod_one]
  constructor
  · rintro ⟨hb,hbpr,hf,_⟩
    have hbl := (mem_Ioc.mp hb).1
    have hbo := odd_mod hbpr (by omega)
    exact ⟨hb,hbpr,hf,by omega⟩
  · rintro ⟨hb,hbpr,hf,_⟩
    exact ⟨hb,hbpr,hf,True.intro⟩

def total (X w : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ P X, ∑ b ∈ cols X w p, f (freq (p + 2) b)

/-- Parity improves the cost without changing any entry of the sum. -/
theorem prime_total {X : ℕ} (hx : 2 ≤ X) (f : ℝ → ℝ) :
    total X 1 f = total X 2 f := by
  unfold total
  refine sum_congr rfl fun p hp => ?_
  rw [prime_cols hx hp]

def rest (X w : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ P X, ∑ b ∈ (cols X w p).erase (p + 2), f (freq (p + 2) b)

/-- Only the equal integer site is removed. -/
theorem total_split (X w : ℕ) (f : ℝ → ℝ) :
    total X w f = ((shiftSet X 2).card : ℝ) * f 0 + rest X w f := by
  have he : (P X).filter (fun p => p+2 ∈ cols X w p) = shiftSet X 2 := by
    apply filter_congr
    intro p hp
    have hl := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hd : freq (p + 2) (p + 2) = 0 := by simp [freq]
    have h₁ : X+1 < p+2 := by omega
    have h₂ : p+2 ≤ 2*X+2 := by omega
    norm_num [cols,hd,h₁,h₂]
  have hm : ((shiftSet X 2).card : ℝ) * f 0 =
      ∑ p ∈ P X, if p+2 ∈ cols X w p then f 0 else 0 := by
    rw [← sum_filter, he, sum_const, nsmul_eq_mul]
  rw [total,hm,rest,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : p+2 ∈ cols X w p
  · have hd : freq (p + 2) (p + 2) = 0 := by simp [freq]
    rw [if_pos h, ← hd]
    exact (sum_erase_add _ (fun b => f (freq (p + 2) b)) h).symm.trans (add_comm _ _)
  · rw [if_neg h, zero_add, erase_eq_of_notMem h]

def raw (T u : ℝ) := off T u + (Ncount 0 T : ℝ)
def unitMass (T : ℝ) := 2 * (Ncount 0 T : ℝ)^2 - Ncount 0 T

private theorem wave_zero (T : ℝ) : waveRe T 0 = (Ncount 0 T : ℝ) := by
  rw [trace_copies]
  simp only [mul_zero, Real.cos_zero, sum_const, card_univ, card_copies,
    nsmul_eq_mul, mul_one]

theorem raw_zero (T : ℝ) : raw T 0 = unitMass T := by
  rw [raw, eq_sub_of_add_eq (signed_split T 0), mul_zero, wave_zero, unitMass]

def budget (C D T : ℝ) (X w : ℕ) :=
  ∑ p ∈ P X, rowCost C D T (2*X+2) w ((cols X w p).erase (p + 2)).card

private theorem col_bounds (X w p : ℕ) {b : ℕ} (hb : b ∈ cols X w p) :
    0 < b ∧ (b : ℝ) ≤ 2*X+2 ∧ freq (p + 2) b ≤ 1/8 := by
  obtain ⟨h,hpr,hf,_⟩ := mem_filter.mp hb
  exact ⟨hpr.pos,by exact_mod_cast (mem_Ioc.mp h).2,hf⟩

private theorem row_upper {X p : ℕ} (hp : p ∈ P X) :
    ((p+2 : ℕ) : ℝ) ≤ 2*X+2 := by
  have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
  exact_mod_cast (show p+2 ≤ 2*X+2 by omega)

theorem raw_error (rh : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T : ℝ, 9 ≤ T → ∀ X w : ℕ, 0 < w →
      |total X w (raw T) - ((shiftSet X 2).card : ℝ) * unitMass T| ≤
        budget C D T X w := by
  obtain ⟨C,D,hC,hD,h⟩ := row_cancellation_spaced rh
  refine ⟨C,D,hC,hD,?_⟩
  intro T ht X w hw
  rw [total_split,raw_zero,add_sub_cancel_left]
  unfold rest budget
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact h T _ ht (p + 2) (cols X w p) w hw (fun b hb => (mem_filter.mp hb).2.2.2)
    (by omega) (row_upper hp) (fun b hb => col_bounds X w p hb)

private theorem linear_data (rh : RiemannHypothesis) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      9 ≤ K*((X : ℝ) + 1) ∧ 0 < Ncount 0 (K*((X : ℝ) + 1)) ∧
      ∀ A : ℝ, 0 < A → cutoff A = ∅ → Resolves A (K*((X : ℝ) + 1)) ((X : ℝ) + 1) := by
  obtain ⟨K,hK,hh⟩ := linear_height rh
  have ht : Tendsto (fun X : ℕ => (X:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun X : ℕ => (X:ℝ)) (g := fun X => (X:ℝ) + 1)
      (fun X => by change (X : ℝ) ≤ (X : ℝ) + 1; linarith) tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun X : ℕ => K*((X:ℝ) + 1)) atTop atTop :=
    ht.const_mul_atTop (by linarith : 0 < K)
  refine ⟨K,hK,?_⟩
  filter_upwards [ht.eventually hh, hk.eventually (eventually_ge_atTop 9),
    hk.eventually ActualZeroOrdinate.eventually_count_pos] with X h hT hn
  exact ⟨hT,hn,h⟩

/-- A signed test involving all ordered pairs of distinct zero labels.
Use the same height for every modulus and every admissible lower cutoff. -/
theorem linear_error (rh : RiemannHypothesis) :
    ∃ C D K : ℝ, 0 < C ∧ 0 < D ∧ 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : ℝ, 0 < A → cutoff A = ∅ → ∀ w : ℕ, 0 < w →
      let T := K * ((X : ℝ) + 1)
      |total X w (raw T) - dyadicRead A T X * unitMass T| ≤ budget C D T X w := by
  obtain ⟨K,hK,hdata⟩ := linear_data rh
  obtain ⟨C,D,hC,hD,h⟩ := raw_error rh
  refine ⟨C,D,K,hC,hD,hK,?_⟩
  filter_upwards [hdata] with X hx
  intro A ha hb w hw T
  rw [dyadic_exact (hx.2.2 A ha hb)]
  exact h T hx.1 X w hw

/-- The half-unit test needs a strict error bound. Its sign is an
independent hypothesis, even if the error is arbitrarily small. -/
theorem half_unit {X : ℕ} {v M B : ℝ}
    (he : |v - ((shiftSet X 2).card : ℝ) * M| ≤ B) (hb : B < M / 2) :
    M / 2 < v ↔ 0 < (shiftSet X 2).card := by
  have hm : 0 < M := by linarith [abs_nonneg (v - ((shiftSet X 2).card : ℝ) * M)]
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor
  · intro h
    by_contra! h0
    have hz : (shiftSet X 2).card = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hu
    linarith
  · intro h
    have hc : (1 : ℝ) ≤ (shiftSet X 2).card := by
      exact_mod_cast (show 1 ≤ (shiftSet X 2).card from h)
    linarith [mul_le_mul_of_nonneg_right hc hm.le]

/-- Subtract a capped energy on every pair, without an equality test. -/
def capped (T u : ℝ) :=
  raw T u - 2 * min (waveRe T u ^ 2) ((Ncount 0 T : ℝ)^2 / 4)

def cappedMass (T : ℝ) := 3 * (Ncount 0 T : ℝ)^2 / 2 - Ncount 0 T

theorem capped_zero (T : ℝ) : capped T 0 = cappedMass T := by
  rw [capped,raw_zero,wave_zero,min_eq_right (by linarith [sq_nonneg (Ncount 0 T : ℝ)]),
    unitMass,cappedMass]
  ring

private theorem even_wave (T u : ℝ) : waveRe T |u| = waveRe T u := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,trace_copies,trace_copies]
    simp only [mul_neg,Real.cos_neg]

private theorem capped_off (rh : RiemannHypothesis) {A T : ℝ} {X w p b : ℕ}
    (ha : 0 < A) (hb : cutoff A = ∅) (hn : 0 < Ncount 0 T)
    (hr : Resolves A T ((X : ℝ) + 1)) (hp : p ∈ P X)
    (h : b ∈ (cols X w p).erase (p + 2)) :
    capped T (freq (p + 2) b) = -waveRe T (2 * freq (p + 2) b) := by
  have hw : window ((X : ℝ) + 1) = Ioc (X+1) (2*X+2) := by
    have h₁ : (X:ℝ) + 1 = ((X+1:ℕ):ℝ) := by push_cast; rfl
    have h₂ : 2*((X : ℝ) + 1) = ((2*X+2:ℕ):ℝ) := by push_cast; ring
    unfold window
    rw [h₂,h₁,Nat.floor_natCast,Nat.floor_natCast]
  obtain ⟨hne,hm⟩ := mem_erase.mp h
  have hp' : p+2 ∈ window ((X : ℝ) + 1) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    rw [hw,mem_Ioc]
    omega
  have hb' : b ∈ window ((X : ℝ) + 1) := by
    rw [hw]
    exact (mem_filter.mp hm).1
  have hhalf := (hr _ hp' _ hb').2 hne.symm
  rw [reading_eq_entry rh ha hb,OneOrdinate.Common.entry] at hhalf
  have hN : (0 : ℝ) < Ncount 0 T := by positivity
  have hv : |waveRe T (freq (p + 2) b)| ≤ 1/2 * (Ncount 0 T : ℝ) := by
    rw [freq,even_wave]
    rw [abs_div,abs_of_pos hN] at hhalf
    exact (div_le_iff₀ hN).mp hhalf
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hsq
  rw [capped,min_eq_left (by linarith only [hsq]),raw,
    eq_sub_of_add_eq (signed_split T (freq (p + 2) b))]
  ring

/-- The full-band signed remainder contains only doubled frequencies. -/
theorem capped_split (rh : RiemannHypothesis) {A T : ℝ} {X : ℕ} (w : ℕ)
    (ha : 0 < A) (hb : cutoff A = ∅) (hn : 0 < Ncount 0 T)
    (hr : Resolves A T ((X : ℝ) + 1)) :
    total X w (capped T) = dyadicRead A T X * cappedMass T -
      rest X w (fun u => waveRe T (2*u)) := by
  rw [total_split,capped_zero,dyadic_exact hr,sub_eq_add_neg]
  congr 1
  unfold rest
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun b h => capped_off rh ha hb hn hr hp h

def traceBudget (D T : ℝ) (X w : ℕ) :=
  ∑ p ∈ P X,
    let m := ((cols X w p).erase (p + 2)).card
    (m : ℝ) * (D * Real.log (T+3)^2 + 2) +
      D * Real.log (T+3) * (2*X+2) / w * H m

theorem linear_capped_error (rh : RiemannHypothesis) :
    ∃ D K : ℝ, 0 < D ∧ 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : ℝ, 0 < A → cutoff A = ∅ → ∀ w : ℕ, 0 < w →
      let T := K * ((X : ℝ) + 1)
      |total X w (capped T) - dyadicRead A T X * cappedMass T| ≤ traceBudget D T X w := by
  obtain ⟨K,hK,hdata⟩ := linear_data rh
  obtain ⟨D,hD,h⟩ := doubled_trace rh
  refine ⟨D,K,hD,hK,?_⟩
  filter_upwards [hdata] with X hx
  intro A ha hb w hw T
  rw [capped_split rh w ha hb hx.2.1 (hx.2.2 A ha hb), sub_right_comm, sub_self,
    zero_sub, abs_neg]
  unfold rest traceBudget
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact h T _ hx.1 (p + 2) (cols X w p) w hw (fun b hb' => (mem_filter.mp hb').2.2.2)
    (by omega) (row_upper hp) (fun b hb' => col_bounds X w p hb')

/-- Bound the actual finite harmonic sum, including m = 0. -/
private theorem harmonic_log (m : ℕ) : H m ≤ 1 + Real.log ((m : ℝ)+1) := by
  have hs (n : ℕ) : H (n+1) ≤ 1 + Real.log ((n : ℝ)+1) := by
    induction n with
    | zero => norm_num [H]
    | succ n ih =>
      rw [H,sum_range_succ]
      unfold H at ih
      push_cast
      have hp : (0 : ℝ) < (n : ℝ)+1 := by positivity
      have hg := GeneralFrequencyFMZ.sub_le_mul_log_sub hp
        (show (n : ℝ)+1 ≤ (n : ℝ)+1+1 by linarith)
      have hd : 1 / ((n : ℝ)+1+1) ≤ Real.log ((n : ℝ)+1+1) - Real.log ((n : ℝ)+1) := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith only [hg]
      linarith only [hd,ih]
  cases m with
  | zero => norm_num [H]
  | succ n =>
    push_cast
    refine (hs n).trans ?_
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))

private theorem few_rows (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) < ε*X := by
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mass_one.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    hl.eventually (eventually_gt_atTop (2/ε)),eventually_gt_atTop (1:ℕ)] with X hm hL hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  simp only [FMZPrimeBlocks.mass,FMZPrimeBlocks.scale,sum_const,nsmul_eq_mul,mul_one,
    div_mul_eq_mul_div] at hm
  have h1 := (div_lt_iff₀ hx0).mp hm
  have h2 := (div_lt_iff₀ hε).mp hL
  apply lt_of_mul_lt_mul_left _ (Real.log_pos hx').le
  linarith only [h1,mul_lt_mul_of_pos_right h2 hx0]

private theorem trace_majorant {T D : ℝ} {X : ℕ} (hD : 0 < D) (ht : 9 ≤ T)
    (hx : (X : ℝ) + 1 ≤ T) (hl : 1 ≤ Real.log T) :
    traceBudget D T X 1 ≤ ((P X).card : ℝ) * ((8*D+2)*T*(Real.log T)^2*4) := by
  have ht0 : 0 < T := by linarith
  have hlog : Real.log (T+3) ≤ 2 * Real.log T := by
    have h := Real.log_le_log (show 0 < T+3 by linarith) (show T+3 ≤ T*T by nlinarith)
    rw [Real.log_mul ht0.ne' ht0.ne'] at h
    linarith
  have hn := Real.log_nonneg (show 1 ≤ T+3 by linarith)
  have hl0 : 0 ≤ Real.log T := by linarith
  unfold traceBudget
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p _
  let m := ((cols X 1 p).erase (p + 2)).card
  have hm : (m : ℝ) ≤ T := by
    have h1 : m ≤ (Ioc (X+1) (2*X+2)).card :=
      card_le_card ((erase_subset _ _).trans (filter_subset _ _))
    rw [Nat.card_Ioc] at h1
    exact (Nat.cast_le.mpr (show m ≤ X+1 by omega)).trans (by push_cast; exact hx)
  have hh : H m ≤ 3 * Real.log T := by
    have hg := Real.log_le_log (by positivity : 0 < (m : ℝ)+1)
      (show (m : ℝ)+1 ≤ T+3 by linarith)
    linarith [harmonic_log m]
  change (m : ℝ) * (D * Real.log (T+3)^2 + 2) +
    D * Real.log (T+3) * (2*X+2) / (1 : ℕ) * H m ≤ _
  rw [Nat.cast_one,div_one]
  have hY : 2*(X : ℝ)+2 ≤ 2*T := by linarith
  have hh0 : 0 ≤ H m := by unfold H; exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ T * (D * (2 * Real.log T)^2 + 2) +
        D * (2 * Real.log T) * (2*T) * (3 * Real.log T) := by gcongr
    _ ≤ _ := by
      have hu : 1 ≤ Real.log T ^ 2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hu ht0.le,
        show 0 ≤ D * T * Real.log T ^ 2 by positivity, ht0]

private theorem small_budget {D K : ℝ} (hD : 0 < D) (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, traceBudget D (K*((X : ℝ) + 1)) X 1 <
      δ * cappedMass (K*((X : ℝ) + 1)) := by
  obtain ⟨c,hc,hcount⟩ := exists_count_normalization
  let ε := δ * c^2 / (8 * (8*D+2))
  have hε : 0 < ε := by unfold ε; positivity
  have ht : Tendsto (fun X : ℕ => (X:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun X : ℕ => (X:ℝ)) (g := fun X => (X:ℝ) + 1)
      (fun X => by change (X : ℝ) ≤ (X : ℝ) + 1; linarith) tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun X : ℕ => K*((X:ℝ) + 1)) atTop atTop :=
    ht.const_mul_atTop (by linarith : 0 < K)
  filter_upwards [few_rows ε hε,hk.eventually hcount,hk.eventually (eventually_ge_atTop 9),
    hk.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hk.eventually eventually_count_pos] with X hp hN h9 hl hn
  let T := K*((X : ℝ) + 1)
  have hT : (X : ℝ) + 1 ≤ T := le_mul_of_one_le_left (by positivity) hK
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := lt_of_lt_of_le (by norm_num) hl
  have hn' : (1 : ℝ) ≤ Ncount 0 T := by exact_mod_cast (show 1 ≤ Ncount 0 T from hn)
  have hpr : ((P X).card : ℝ) < ε * T := hp.trans_le
    (mul_le_mul_of_nonneg_left (by linarith) hε.le)
  calc
    _ ≤ ((P X).card : ℝ) * ((8*D+2)*T*(Real.log T)^2*4) := trace_majorant hD h9 hT hl
    _ < ε * T * ((8*D+2)*T*(Real.log T)^2*4) :=
      mul_lt_mul_of_pos_right hpr (by positivity)
    _ = δ * ((c*T*Real.log T)^2 / 2) := by
      unfold ε
      have hne : 0 < 8*D+2 := by positivity
      field_simp
      ring
    _ ≤ δ * ((Ncount 0 T : ℝ)^2 / 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN 2) (by norm_num)) hδ.le
    _ ≤ δ * cappedMass T := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      unfold cappedMass
      nlinarith

/-- Every congruence filter uses a subset of the same odd columns.
The error is little-o of a single matched mass, uniformly in the modulus.
The height constant is independent of the requested accuracy. -/
theorem linear_uniform (rh : RiemannHypothesis) :
    ∃ D K : ℝ, 0 < D ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
      let T := K*((X : ℝ) + 1)
      traceBudget D T X 2 < δ * cappedMass T ∧
      ∀ w : ℕ, |total X w (capped T) - ((shiftSet X 2).card : ℝ) * cappedMass T| ≤
        traceBudget D T X 2 := by
  obtain ⟨b,hb',hgap⟩ := PrimeCountingWindow.exists_right_gap 0
  obtain ⟨A,ha,hlt⟩ := exists_between hb'
  have hb : cutoff A = ∅ := by
    rw [(hgap A ⟨ha,hlt⟩).1]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ρ hρ
    obtain ⟨_,hp,hle⟩ := mem_cutoff.mp hρ
    exact hp.not_ge hle
  obtain ⟨K,hK,hdata⟩ := linear_data rh
  obtain ⟨D,hD,h⟩ := doubled_trace rh
  refine ⟨D,K,hD,hK,?_⟩
  intro δ hδ
  filter_upwards [hdata,small_budget hD hK hδ,eventually_ge_atTop (2 : ℕ)] with X hx hs hX
  intro T
  constructor
  · refine lt_of_le_of_lt ?_ hs
    have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by have ht : 9 ≤ T := hx.1; linarith)
    unfold traceBudget
    apply sum_le_sum
    intro p hp
    rw [prime_cols hX hp]
    let m := ((cols X 2 p).erase (p + 2)).card
    have hm : 0 ≤ H m := by unfold H; exact sum_nonneg fun _ _ => by positivity
    change (m : ℝ) * (D * Real.log (T+3)^2 + 2) +
        D * Real.log (T+3) * (2*(X:ℝ)+2) / (2 : ℕ) * H m ≤
      (m : ℝ) * (D * Real.log (T+3)^2 + 2) +
        D * Real.log (T+3) * (2*(X:ℝ)+2) / (1 : ℕ) * H m
    rw [Nat.cast_one, div_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (by norm_num)) hm)
  · intro w
    rw [capped_split rh w ha hb hx.2.1 (hx.2.2 A ha hb),dyadic_exact (hx.2.2 A ha hb),
      sub_right_comm,sub_self,zero_sub,abs_neg]
    unfold rest traceBudget
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro p hp
    have hsub : cols X w p ⊆ cols X 2 p := by
      rw [← prime_cols hX hp]
      intro b hmem
      obtain ⟨hi,hpr,hf,_⟩ := mem_filter.mp hmem
      exact mem_filter.mpr ⟨hi,hpr,hf,by rw [Nat.mod_one, Nat.mod_one]⟩
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (h T _ hx.1 (p + 2) (cols X 2 p) 2 (by decide) (fun b hb' => (mem_filter.mp hb').2.2.2)
        (by omega) (row_upper hp) (fun b hb' => col_bounds X 2 p hb')))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro b hb'
    exact mem_erase.mpr ⟨(mem_erase.mp hb').1,hsub (mem_erase.mp hb').2⟩

/-- No size assumption on the error remains. This gives a signed test for
every sufficiently large block, conditional only on RH. -/
theorem linear_half_iff (rh : RiemannHypothesis) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      let T := K*((X : ℝ) + 1)
      cappedMass T / 2 < total X 1 (capped T) ↔ 0 < (shiftSet X 2).card := by
  obtain ⟨D,K,_,hK,h⟩ := linear_uniform rh
  refine ⟨K,hK,?_⟩
  filter_upwards [h (1/2) (by norm_num)] with X hx
  intro T
  refine half_unit (hx.2 1) ?_
  exact hx.1.trans_eq (by ring)

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.prime_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_cols

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.prime_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_total

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.linear_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linear_uniform

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.total_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms total_split

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.raw_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_zero

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.raw_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_error

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.linear_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linear_error

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.half_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_unit

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.capped_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capped_zero

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.capped_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capped_split

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.linear_capped_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linear_capped_error

/--
info: 'RiemannResearch.Analysis.ShiftedGramContour.linear_half_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linear_half_iff

end RiemannResearch.Analysis.ShiftedGramContour
