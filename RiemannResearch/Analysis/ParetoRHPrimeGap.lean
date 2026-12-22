/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoNormalizedResidueHilbert
import RiemannResearch.Analysis.TwinRieszGram
import RiemannResearch.Analysis.ParetoTwinArrival
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TiltedPrimorial
import RiemannResearch.Analysis.TiltedScale
import RiemannResearch.Analysis.TiltedConverse
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.PrimeTupleCountLaws
import RiemannResearch.NumberTheory.PrimeGapProviders
import RiemannResearch.RH.ParetoDisjointRepairSummability
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Pareto arrival energy resolves actual consecutive prime gaps

Source: ParetoTwinArrival.md and Sections 1, 4 and 5 of the tilted catalog.
The non-twin estimate is uniform over all blocks, including blocks with
many pairs. A gap is assigned by its left endpoint, even for the last gap.
-/
noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ParetoRHPrimeGap
open RiemannResearch.NumberTheory.PrimeGapProviders RiemannResearch.RH.Pareto
open ParetoTwin TiltedPrimeOrdinate CalibratedTwins PrimeTupleCountLaws

def gapIndices (X : ℕ) :=
  (dyadicIndices X).filter fun i => X < prime i ∧ gap i = 2

def starts (X : ℕ) :=
  (Ioc X (2*X)).filter fun n => n.Prime ∧ (n + 2).Prime

def noise (X : ℕ) := (block X).filter fun n => ¬(n.Prime ∧ (n + 2).Prime)

theorem odd_prime {n : ℕ} (hn : 2 < n) (hp : n.Prime) : n % 2 = 1 := by
  by_contra h
  have hd : 2 ∣ n := by omega
  rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega

theorem gap_two_iff {i : ℕ} (hi : 2 < prime i) :
    gap i = 2 ↔ (prime i + 2).Prime := by
  have he : gap i = 2 ↔ prime (i+1) = prime i + 2 := by
    rw [gap, sub_eq_iff_eq_add, add_comm (2:ℝ)]
    norm_cast
  rw [he]
  constructor
  · intro h
    rw [← h]
    exact prime_isPrime _
  · intro hp
    have h₁ := next_prime_le hp (by omega : prime i < prime i + 2)
    have h₂ : prime i < prime (i+1) := prime_strictMono (Nat.lt_succ_self i)
    have h₃ := odd_prime hi (prime_isPrime i)
    have h₄ := odd_prime (hi.trans h₂) (prime_isPrime _)
    omega

theorem gap_bijection {X : ℕ} (hx : 2 ≤ X) :
    (gapIndices X).image prime = starts X := by
  ext n
  constructor
  · intro hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hl,hg⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,(mem_dyadicIndices.mp hi).2⟩,prime_isPrime _,
      (gap_two_iff (hx.trans_lt hl)).mp hg⟩
  · intro hn
    obtain ⟨hm,hp,hq⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    obtain ⟨i,hi⟩ := Nat.subset_range_nth hp
    change prime i = n at hi
    subst n
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_dyadicIndices.mpr ⟨hl.le,hu⟩,hl,
      (gap_two_iff (hx.trans_lt hl)).mpr hq⟩,rfl⟩

theorem rate_gap {X : ℕ} (hx : 2 ≤ X) :
    rate twin X = (Real.log X)^2 / X * ((gapIndices X).card : ℝ) := by
  rw [twin_rate]
  change (Real.log X)^2 / X * ((starts X).card : ℝ) = _
  rw [← gap_bijection hx,card_image_of_injective _ prime_strictMono.injective]

theorem late_twin {n : ℕ} (hn : 8192 < n) (hp : n.Prime) (hq : (n + 2).Prime) :
    arrival n = n := by
  have h7 : 7 ≤ n := by omega
  have ho := odd_prime (by omega) hp
  have h := first_le_arrival h7 ho
  rw [first_twin hp hq] at h
  rcases arrival_dichotomy h7 ho with ha|ha
  · exact ha.trans (first_twin hp hq)
  have h₁ : 8192 < n^2 := hn.trans_le (by nlinarith)
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0 < n)
  rw [← pow_succ] at h₂
  exact False.elim ((Nat.not_lt.mpr ((Nat.pow_le_pow_left h 3).trans ha)) h₂)

theorem energy_split {X : ℕ} (hx : 8192 ≤ X) :
    ParetoTwin.energy X = ((gapIndices X).card : ℝ) +
      ∑ n ∈ noise X, ((arrival n : ℝ) / n)^2 := by
  have hh : (block X).filter (fun n => n.Prime ∧ (n + 2).Prime) = starts X := by
    ext n
    simp only [block, starts, mem_filter]
    constructor
    · rintro ⟨⟨hm,_⟩,hp⟩
      exact ⟨hm,hp⟩
    · rintro ⟨hm,hp,hq⟩
      have := (mem_Ioc.mp hm).1
      exact ⟨⟨hm,odd_prime (by omega) hp⟩,hp,hq⟩
  rw [ParetoTwin.energy, ← sum_filter_add_sum_filter_not (block X)
    (fun n => n.Prime ∧ (n + 2).Prime), hh]
  refine congrArg (· + ∑ n ∈ noise X, ((arrival n : ℝ) / n)^2) ?_
  have he : ∑ n ∈ starts X, ((arrival n : ℝ) / n)^2 = ∑ _n ∈ starts X, (1:ℝ) := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hm,hp,hq⟩ := mem_filter.mp hn
    have := (mem_Ioc.mp hm).1
    have hp' : 0 < n := by omega
    rw [late_twin (by omega) hp hq, div_self (by positivity), one_pow]
  rw [he, sum_const, nsmul_eq_mul, mul_one, ← gap_bijection (by omega : 2 ≤ X),
    card_image_of_injective _ prime_strictMono.injective]

theorem energy_error {X K : ℕ} (hx : 8192 ≤ X) (ht : threshold K 1 ≤ X) :
    0 ≤ ParetoTwin.energy X - ((gapIndices X).card : ℝ) ∧
    (K : ℝ) * (ParetoTwin.energy X - ((gapIndices X).card : ℝ)) ≤ 20 := by
  have h7 : 7 ≤ X := by omega
  have h := subset_cap (K := K) (D := 1) h7 ht
    (fun p hp => by simpa only [one_mul] using fiber_bound h7 (mem_filter.mp hp).2)
    (show noise X ⊆ block X from filter_subset _ _)
    (fun _ hn => (mem_filter.mp hn).2)
  rw [Nat.cast_one, mul_one] at h
  rw [energy_split hx, add_sub_cancel_left]
  exact ⟨sum_nonneg fun _ _ => sq_nonneg _,h⟩

theorem energy_limit :
    Tendsto (fun X => ParetoTwin.energy X - ((gapIndices X).card : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (20 / ε)
  filter_upwards [eventually_ge_atTop 8192, eventually_ge_atTop (threshold K 1)] with X hx ht
  obtain ⟨h₀,h₁⟩ := energy_error hx ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
  have hkp : 0 < (K:ℝ) := (by positivity : 0 < 20 / ε).trans hK
  exact lt_of_mul_lt_mul_left (h₁.trans_lt ((div_lt_iff₀ he).mp hK)) hkp.le

theorem floor_energy {X : ℕ} (hx : 8192 ≤ X) (ht : threshold 21 1 ≤ X) :
    ⌊ParetoTwin.energy X⌋₊ = (gapIndices X).card := by
  obtain ⟨h₀,h₁⟩ := energy_error hx ht
  norm_num at h₁
  rw [Nat.floor_eq_iff (by linarith : 0 ≤ ParetoTwin.energy X)]
  constructor <;> linarith

theorem tilted_arrival {X : ℕ} (hx : 8192 ≤ X) (ht : threshold 21 1 ≤ X) :
    rate twin X = (Real.log X)^2 / X * (⌊ParetoTwin.energy X⌋₊ : ℝ) := by
  rw [floor_energy hx ht, rate_gap (by omega : 2 ≤ X)]

theorem simultaneous_gap_RH (rh : RiemannHypothesis) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, (X:ℝ)^4 ≤ T → ∀ y : ℝ,
      (1+Real.log T)^k * |signal twin X T y -
        (Real.log X)^2 / X * (⌊ParetoTwin.energy X⌋₊ : ℝ)| < ε := by
  filter_upwards [eventually_ge_atTop 8192, eventually_ge_atTop (threshold 21 1),
    simultaneous_signal_RH rh twin k he] with X hx ht h
  rw [← tilted_arrival hx ht]
  exact h

theorem bound_gap_count (h : Bound twin) :
    Tendsto (fun X : ℕ => (Real.log X)^2 / X * ((gapIndices X).card : ℝ))
      atTop (𝓝 (tupleSingularSeries twin)) := by
  apply (show Tendsto (rate twin) atTop _ from hl_of_bound h).congr'
  filter_upwards [eventually_ge_atTop 2] with X hx
  exact rate_gap hx

theorem cofinal_gap_iff : PositiveEnergy ↔ ∀ M : ℕ, ∃ i ≥ M, gap i = 2 := by
  rw [equation_three_iff]
  constructor
  · intro h M
    obtain ⟨n,hn,hp,hq⟩ := h (max (prime M) 2)
    obtain ⟨i,hi⟩ := Nat.subset_range_nth hp
    change prime i = n at hi
    subst n
    exact ⟨i,(prime_strictMono.lt_iff_lt.mp ((le_max_left _ _).trans_lt hn)).le,
      (gap_two_iff ((le_max_right _ _).trans_lt hn)).mpr hq⟩
  · intro h M
    obtain ⟨i,hi,hg⟩ := h (M+3)
    have := hi.trans (index_le_prime i)
    exact ⟨prime i,by omega, prime_isPrime i,(gap_two_iff (by omega)).mp hg⟩

/-- Pareto repair variances on actual consecutive prime intervals are
summable, even when the right endpoint leaves the dyadic block. -/
theorem summable_gap_repairs :
    Summable (fun i => paretoVariance (arithmeticRepair 2 (prime i) (prime (i+1)))) :=
  summable_ordered_disjoint_arithmeticRepair_variance prime (fun i => prime (i+1))
    (fun i => (prime_isPrime i).pos) (fun i => prime_strictMono (Nat.lt_succ_self i))
    next_prime_le_two_mul (fun _ => le_rfl)

/-- Evaluate the actual Pareto Hilbert vector at the two sides of a jump. -/
def atomJump (n j : ℕ) (hj : 2 ≤ j) : ℝ :=
  let v := hilbertSequence (normalizedResidueHilbert j (by omega))
  v n - v (n-1)

theorem atomJump_eq {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 2 ≤ j) :
    atomJump n j hj = 1 / (j : ℝ) - (if j ∣ n then 1 else 0) := by
  unfold atomJump
  rw [normalizedResidueHilbert_sequence]
  exact row_jump hn hj

/-- No primality test is used at the right endpoint. The same finite
set of coordinates works for every possible successor through 2p. -/
def agrees (p q : ℕ) : Prop :=
  ∀ j : ℕ, ∀ hj : 2 ≤ j, j^2 ≤ 2*p → atomJump p j hj = atomJump q j hj

theorem agrees_iff {p q : ℕ} (hp : p.Prime) (h₀ : 2 < p) (hl : p < q) (hu : q ≤ 2*p) :
    agrees p q ↔ q.Prime := by
  have hs (j : ℕ) (hj : 2 ≤ j) (hb : j^2 ≤ 2*p) :
      atomJump p j hj = atomJump q j hj ↔ ¬ j ∣ q := by
    have hlt : j < p := by
      by_contra! h
      have h2 := Nat.pow_le_pow_left h 2
      nlinarith
    have hn : ¬ j ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
    rw [atomJump_eq hp.pos, atomJump_eq (hp.pos.trans hl), if_neg hn]
    by_cases h : j ∣ q <;> simp [h] <;> linarith
  constructor
  · intro h
    by_contra hc
    have ht : 2 ≤ q.minFac := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have hm := (Nat.minFac_sq_le_self (by omega : 0 < q) hc).trans hu
    exact (hs _ ht hm).mp (h _ ht hm) (Nat.minFac_dvd q)
  · intro h j hj hb
    apply (hs j hj hb).mpr
    intro hd
    rcases (Nat.dvd_prime h).mp hd with h|h
    · omega
    · subst j
      nlinarith

theorem next_prime_from_atoms {i : ℕ} (hi : 2 < prime i) :
    IsLeast {q : ℕ | prime i < q ∧ q ≤ 2 * prime i ∧ agrees (prime i) q}
      (prime (i+1)) := by
  have hl := prime_strictMono (Nat.lt_succ_self i)
  have hu := next_prime_le_two_mul i
  refine ⟨⟨hl,hu,(agrees_iff (prime_isPrime _) hi hl hu).mpr (prime_isPrime _)⟩,?_⟩
  rintro q ⟨hl',hu',ha⟩
  exact next_prime_le ((agrees_iff (prime_isPrime _) hi hl' hu').mp ha) hl'

theorem gap_two_atoms {i : ℕ} (hi : 2 < prime i) :
    gap i = 2 ↔ agrees (prime i) (prime i + 2) := by
  rw [gap_two_iff hi, agrees_iff (prime_isPrime _) hi (by omega) (by omega)]

theorem gap_two_arrival {i : ℕ} (hi : 8192 < prime i) :
    gap i = 2 ↔ arrival (prime i) = prime i := by
  rw [gap_two_iff (by omega : 2 < prime i)]
  refine ⟨late_twin hi (prime_isPrime i),?_⟩
  intro ha
  by_contra hn
  have h7 : 7 ≤ prime i := by omega
  have h := first_composite h7 (fun hh => hn hh.2)
  rcases arrival_dichotomy h7 (odd_prime (by omega) (prime_isPrime i)) with h'|h'
  · rw [← h',ha] at h
    nlinarith
  · rw [ha] at h'
    have ht := Nat.mul_lt_mul_of_pos_right (show 8192 < prime i ^ 2 by nlinarith)
      (prime_isPrime i).pos
    rw [← pow_succ] at ht
    exact (not_lt_of_ge h') ht

theorem pareto_riesz_iff (grh : TwinRieszGram.ProgressionGRH) :
    PositiveEnergy ↔ ∃ᶠ M : ℕ in atTop, Real.log M ≤ TwinRieszGram.readout M :=
  equation_three_iff.trans (TwinRieszGram.twins_iff_log grh)

theorem count_from_ordinates_RH (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, (X:ℝ)^4 ≤ T → ∀ z : ℝ,
      let m := (X:ℝ) * signal twin X T z / (Real.log X)^2
      ⌊m + 1/2⌋₊ = (gapIndices X).card ∧ ⌊m + 1/2⌋₊ = ⌊ParetoTwin.energy X⌋₊ := by
  filter_upwards [one_pair_signal_RH rh, eventually_ge_atTop 8192,
    eventually_ge_atTop (threshold 21 1)] with X h hx ht
  intro T hT z
  dsimp only
  have hx' : 2 ≤ X := by omega
  have hp : 0 < (X:ℝ) := by positivity
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have he := h T hT z
  rw [rate_gap hx', abs_lt] at he
  have hd : |(X:ℝ)*signal twin X T z / (Real.log X)^2 - ((gapIndices X).card : ℝ)| <
      1/2 := by
    rw [abs_lt]
    obtain ⟨h₁,h₂⟩ := he
    field_simp at h₁ h₂ ⊢
    constructor <;> linarith
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
  have hn : (0:ℝ) ≤ (gapIndices X).card := by positivity
  rw [floor_energy hx ht, and_self, Nat.floor_eq_iff (by linarith)]
  constructor <;> linarith

def arrivalAsymptotic : Prop :=
  Tendsto (fun X : ℕ => (Real.log X)^2 / X * ParetoTwin.energy X)
    atTop (𝓝 (tupleSingularSeries twin))

theorem hl_iff_arrival : HardyLittlewood twin ↔ arrivalAsymptotic := by
  have ht : Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_pow_atTop (1:ℝ) 2 (by norm_num)
  have hh := (ht.comp tendsto_natCast_atTop_atTop).mul energy_limit
  rw [mul_zero] at hh
  unfold HardyLittlewood arrivalAsymptotic
  constructor
  · intro h
    have hh' := h.add hh
    rw [add_zero] at hh'
    apply hh'.congr'
    filter_upwards [eventually_ge_atTop 2] with X hx
    simp only [Function.comp_apply,rate_gap hx]
    ring
  · intro h
    have hh' := h.sub hh
    rw [sub_zero] at hh'
    apply hh'.congr'
    filter_upwards [eventually_ge_atTop 2] with X hx
    simp only [Function.comp_apply,rate_gap hx]
    ring

theorem bound_iff_pareto (rh : RiemannHypothesis) :
    Bound twin ↔ (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ∧
      UnifiedPrimeOrdinate.GUE ∧ arrivalAsymptotic := by
  rw [twin_bound_iff rh, hl_iff_arrival]

/-- A single prescribed sequence of deleted heights suffices. The
threshold is half a pair in the original normalized units. -/
theorem positive_iff_quartic (rh : RiemannHypothesis) (z : ℕ → ℝ) :
    PositiveEnergy ↔ ∃ᶠ X : ℕ in atTop,
      (Real.log X)^2 / X / 2 < signal twin X ((X:ℝ)^4) (z X) := by
  refine equation_three_iff.trans (TwinPowerTransfer.infinite_iff
    TiltedPrimorial.g (fun X => signal twin X ((X:ℝ)^4) (z X)) ?_)
  filter_upwards [one_pair_signal_RH rh] with X hx
  have hd : TwinPowerTransfer.detector X (TiltedPrimorial.g X) = rate twin X := by
    rw [TwinPowerTransfer.detector_exact, twin_rate]
    rfl
  rw [hd, TwinPowerTransfer.onePair, show (Real.log X)^2 / X / 2 =
    (Real.log X)^2 / (2*X) by ring]
  exact hx _ le_rfl (z X)

end RiemannResearch.Analysis.ParetoRHPrimeGap
