import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SilentLowerPassage
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.SilentPrimeTraceHeight
import RiemannResearch.Analysis.TiltedSilentSeparation
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.Analysis.TwinJointTail
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.OrdinateTailInterpolation
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# First passages of the signed Mellin trace

Source: user's question about the silent lower test, actual ordinate tails
and the primes 2 and 3. Running records are taken in the unscaled count.
The first block attaining a high level maximizes the normalized rate at
that level. The existence of arbitrarily high levels reached soon enough
for the lower test remains open.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent
open TwinJointGram SilentPrimeTrace TwinDelta ActualZeroOrdinate UnifiedPrimeOrdinate

/-- The level is first reached at X, with all smaller blocks included. -/
def FirstCount (k X : ℕ) : Prop :=
  k ≤ delta X ∧ ∀ Y < X, delta Y < k

/-- The unrounded signed trace uses only individual prime observations
and a sum over zero occurrences at the prescribed height X^5. -/
def crosses (k X : ℕ) : Prop :=
  2 * (k : ℝ) - 1 < deficit X (SilentPrimeTrace.height X)

def FirstTrace (k X : ℕ) : Prop :=
  crosses k X ∧ ∀ Y < X, ¬ crosses k Y

private theorem delta_bound (X : ℕ) : delta X ≤ X := by
  change (twinSites X).card ≤ X
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)

/-- A first passage at a high enough level is an exact unit step.
The two possible boundary changes cannot cancel, by reduction mod 2 and 3. -/
theorem FirstCount.entry {k X : ℕ} (hf : FirstCount k X) (hk : 4 ≤ k) :
    delta X = k ∧ delta (X - 1) + 1 = k ∧ 3 ∣ X ∧
      (2 * X - 1).Prime ∧ (2 * X + 1).Prime := by
  have hx := hf.1.trans (delta_bound X)
  obtain ⟨Y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : X ≠ 0)
  have ha : k ≤ delta (Y + 1) := hf.1
  have hb := hf.2 Y (by omega)
  have hi := (TwinDelta.inversion (X := Y) (by omega)).2
  simp only [up, Nat.add_sub_cancel] at hi
  have hn : bit (2 * Y + 1) ≠ 0 := by omega
  have hs := (TwinDelta.support (by omega) hn).2
  have hp : (2 * Y + 1).Prime ∧ (2 * Y + 1 + 2).Prime := by
    by_contra h
    exact hn (if_neg h)
  rw [bit, if_pos hp] at hi
  refine ⟨show delta (Y+1) = k by omega, show delta Y + 1 = k by omega, by omega, ?_, ?_⟩
  · rw [show 2 * (Y + 1) - 1 = 2 * Y + 1 by omega]
    exact hp.1
  · rw [show 2 * (Y + 1) + 1 = 2 * Y + 1 + 2 by omega]
    exact hp.2

/-- Unlike a fixed-X approximation, this comparison is simultaneous for
all blocks at each sufficiently high level, including the finite prefix. -/
theorem crosses_iff :
    ∀ᶠ k : ℕ in atTop, ∀ X, crosses k X ↔ k ≤ delta X := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 eventually_recover
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ X ∈ range B, ¬ crosses k X := by
    rw [eventually_all_finset]
    intro X _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((deficit X (SilentPrimeTrace.height X) + 1) / 2)] with k hk
    unfold crosses
    linarith
  filter_upwards [hsmall, eventually_ge_atTop B] with k hsmall hk X
  by_cases h : B ≤ X
  · have he : |deficit X (SilentPrimeTrace.height X) - 2 * (delta X : ℝ)| ≤ 3 / 16 :=
      hB X h
    obtain ⟨hl,hu⟩ := abs_le.mp he
    unfold crosses
    constructor
    · intro hh
      by_contra! hn
      have hd : (delta X : ℝ) + 1 ≤ k := by exact_mod_cast (show delta X + 1 ≤ k by omega)
      linarith
    · intro hle
      have hd : (k : ℝ) ≤ delta X := by exact_mod_cast hle
      linarith
  · exact iff_of_false (hsmall X (mem_range.mpr (by omega))) (by have := delta_bound X; omega)

theorem firstTrace_iff :
    ∀ᶠ k : ℕ in atTop, ∀ X, FirstTrace k X ↔ FirstCount k X := by
  filter_upwards [crosses_iff] with k hk X
  simp only [FirstTrace, FirstCount, hk, not_le]

theorem mask_entry_eq (X : ℕ) : entry X (mask 0) (mask 2) = (delta X : ℝ) := by
  change entry X (mask 0) (mask 2) = ((twinSites X).card : ℝ)
  rw [entry, twinSites, ← sum_boole]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;> simp [mask,hp,hq]

/-- One packet, common to every subblock up to B and every level k.
The ordinate cutoff is arbitrary and can be chosen after B. -/
theorem simultaneous_packet (H : ℝ) (B : ℕ) :
    ∃ (s : Finset (OrdinateRigidity.TailIndex H)) (c : OrdinateRigidity.TailIndex H → ℝ),
    ∀ X ≤ B, surplus X (mask 0) (mask 2) (synth s c) = 2 * (delta X : ℝ) := by
  let I := Ioc 0 (2 * B)
  let x : ↥I → ℝ := fun n => Real.log (n.val : ℝ)
  have hp (n : ↥I) : (0 : ℝ) < n.val := by exact_mod_cast (mem_Ioc.mp n.property).1
  have hx : Function.Injective x := by
    intro n m h
    apply Subtype.ext
    exact_mod_cast Real.log_injOn_pos (hp n) (hp m) h
  obtain ⟨s,c,he⟩ := OrdinateRigidity.interpolate H x hx
    (fun n => mask 0 n.val + mask 2 n.val)
  refine ⟨s,c,fun X hX => ?_⟩
  have hr := joint_identity X (mask 0) (mask 2) (synth s c)
  have hz : (∑ n ∈ Ioc X (2 * X), (synth s c n - mask 0 n - mask 2 n)^2) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have h : synth s c n = mask 0 n + mask 2 n :=
      he ⟨n,mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    rw [h]
    ring
  rwa [hz, add_zero, mask_entry_eq] at hr

/-- The same crossing can be certified by a finite Mellin fit on actual
zeta ordinates above *any* prescribed cutoff. -/
def TailCrosses (H : ℝ) (k X : ℕ) : Prop :=
  ∃ w ∈ attainable H X (mask 0) (mask 2), 2 * (k : ℝ) - 1 < w

theorem tailCrosses_iff (H : ℝ) (k X : ℕ) :
    TailCrosses H k X ↔ k ≤ delta X := by
  have ht := max_tail H X (mask 0) (mask 2)
  rw [mask_entry_eq] at ht
  constructor
  · rintro ⟨w,hw,hl⟩
    by_contra! h
    have he : (delta X : ℝ) + 1 ≤ k := by exact_mod_cast (show delta X + 1 ≤ k by omega)
    linarith [ht.2 hw]
  · intro h
    have he : (k : ℝ) ≤ delta X := by exact_mod_cast h
    exact ⟨_, ht.1, by linarith⟩

/-- The entering pair and the size of the jump are visible at two
prescribed heights, even with the finite error left unrounded. -/
theorem firstTrace_entry :
    ∀ᶠ k : ℕ in atTop, ∀ X, FirstTrace k X →
      3 ∣ X ∧ (2 * X - 1).Prime ∧ (2 * X + 1).Prime ∧
      |deficit X (SilentPrimeTrace.height X) -
        deficit (X - 1) (SilentPrimeTrace.height (X - 1)) - 2| ≤ 3 / 8 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp eventually_recover
  filter_upwards [firstTrace_iff, eventually_ge_atTop (B+4)] with k he hk X hf
  have hc := (he X).mp hf
  have hle := hc.1.trans (delta_bound X)
  obtain ⟨hd,hp,ht,h₁,h₂⟩ := hc.entry (by omega)
  refine ⟨ht,h₁,h₂,?_⟩
  have hd' : (delta (X-1) : ℝ) + 1 = delta X := by
    exact_mod_cast hp.trans hd.symm
  have hb (Z : ℕ) (hz : B ≤ Z) :
      |deficit Z (SilentPrimeTrace.height Z) - 2 * (delta Z : ℝ)| ≤ 3 / 16 := hB Z hz
  obtain ⟨hl,hu⟩ := abs_le.mp (hb X (by omega))
  obtain ⟨hl',hu'⟩ := abs_le.mp (hb (X-1) (by omega))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The weaker question of infinitude alone can be read from two
adjacent unrounded traces. The gap of one separates all possibilities. -/
theorem twins_iff_trace_falls :
    CalibratedTwins.Twins ↔ ∃ᶠ X : ℕ in atTop,
      deficit (X+1) (SilentPrimeTrace.height (X+1)) + 1 <
        deficit X (SilentPrimeTrace.height X) := by
  rw [TwinDelta.twins_iff_falls]
  apply frequently_congr
  obtain ⟨B,hB⟩ := eventually_atTop.mp eventually_recover
  filter_upwards [eventually_ge_atTop B] with X hx
  have hb (Z : ℕ) (hz : B ≤ Z) :
      |deficit Z (SilentPrimeTrace.height Z) - 2 * (delta Z : ℝ)| ≤ 3 / 16 := hB Z hz
  obtain ⟨hl,hu⟩ := abs_le.mp (hb X hx)
  obtain ⟨hl',hu'⟩ := abs_le.mp (hb (X+1) (by omega))
  constructor
  · intro h
    have hd : (delta (X+1) : ℝ) + 1 ≤ delta X := by
      exact_mod_cast (show delta (X+1) + 1 ≤ delta X from h)
    linarith
  · intro h
    by_contra! hh
    have hd : (delta X : ℝ) ≤ delta (X+1) := by exact_mod_cast hh
    linarith

private def unitRate (X : ℕ) : ℝ := Real.log X ^ 2 / X

private theorem unitRate_mul (X : ℕ) :
    rate twin X = unitRate X * delta X := twin_rate X

private theorem unitRate_zero : Tendsto unitRate atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_def, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]
  exact ht.comp tendsto_natCast_atTop_atTop

private theorem unitRate_step :
    ∀ᶠ Y : ℕ in atTop, unitRate (Y+1) < unitRate Y := by
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3]
    with Y hY hl
  change 3 ≤ Real.log (Y : ℝ) at hl
  have hx : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hp : (0 : ℝ) < Y := by linarith
  have hi : 1 / (Y : ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hh := Real.log_le_sub_one_of_pos (show 0 < ((Y : ℝ) + 1) / Y by positivity)
  rw [Real.log_div (by positivity) hp.ne', add_div, div_self hp.ne'] at hh
  have hb : Real.log ((Y : ℝ) + 1) ≤ Real.log Y + 1 / Y := by linarith
  rw [unitRate,unitRate,Nat.cast_add,Nat.cast_one,div_lt_div_iff₀ (by positivity) hp]
  calc
    _ ≤ (Real.log (Y : ℝ) + 1 / Y) ^ 2 * Y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hb 2) hp.le
    _ = Real.log (Y : ℝ) ^ 2 * Y + 2 * Real.log Y + 1 / Y := by field_simp; ring
    _ < _ := by nlinarith [sq_nonneg (Real.log (Y : ℝ) - 3)]

private theorem unitRate_strict :
    ∀ᶠ Y : ℕ in atTop, ∀ X > Y, unitRate X < unitRate Y := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp unitRate_step
  filter_upwards [eventually_ge_atTop B] with Y hy X hx
  change Y + 1 ≤ X at hx
  induction X, hx using Nat.le_induction with
  | base => exact hB Y hy
  | succ X hx ih => exact (hB X (by omega)).trans ih

/-- A passing height sequence forces the unscaled counts to escape
every fixed bound along the passing blocks. -/
theorem counts_escape (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, (∃ᶠ T : ℝ in atTop, LowerTest X T) → k ≤ delta X := by
  have hl := unitRate_zero.mul_const (k : ℝ)
  rw [zero_mul] at hl
  filter_upwards [eventually_ge_atTop 1, hl.eventually_lt_const (half_pos S_pos)]
    with X hx hs h
  have he := rate_of_lower hx h
  rw [unitRate_mul] at he
  by_contra! hh
  have hk : (delta X : ℝ) ≤ k := by exact_mod_cast hh.le
  exact hs.not_ge (he.trans (mul_le_mul_of_nonneg_left hk (by unfold unitRate; positivity)))

private theorem earlier_strict :
    ∀ᶠ Y : ℕ in atTop, ∀ X > Y, delta X ≤ delta Y →
      (∃ᶠ T : ℝ in atTop, LowerTest X T) → S / 2 < rate twin Y := by
  filter_upwards [unitRate_strict, eventually_ge_atTop 1] with Y hY hy X hx hd hp
  have h := rate_of_lower (by omega : 1 ≤ X) hp
  rw [unitRate_mul] at h
  have hpos : 0 < delta X := by
    by_contra! h0
    rw [show delta X = 0 by omega, Nat.cast_zero, mul_zero] at h
    exact (half_pos S_pos).not_ge h
  rw [unitRate_mul]
  exact h.trans_lt ((mul_lt_mul_of_pos_right (hY X hx) (by positivity : 0 < (delta X : ℝ))).trans_le
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by unfold unitRate; positivity)))

/-- The first visit to the same level is strictly better unless this
block itself is the first visit. No conclusion by continuity at equality. -/
theorem earlier_pass :
    ∀ᶠ Y : ℕ in atTop, ∀ X > Y, delta X ≤ delta Y →
      (∃ᶠ T : ℝ in atTop, LowerTest X T) → ∀ᶠ T : ℝ in atTop, LowerTest Y T := by
  filter_upwards [earlier_strict, eventually_ge_atTop 1] with Y hs hy X hx hd hp
  exact lower_of_strict hy (hs X hx hd hp)

private theorem localize {P : ℕ → Prop}
    (weak : ∀ X, P X → ∃ᶠ T : ℝ in atTop, LowerTest X T)
    (strong : ∀ X, 1 ≤ X → S / 2 < rate twin X → P X) :
    (∃ᶠ X : ℕ in atTop, P X) ↔ ∃ᶠ k : ℕ in atTop, ∃ Y, FirstTrace k Y ∧ P Y := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp firstTrace_iff
  constructor
  · intro hp
    obtain ⟨B,hB⟩ := eventually_atTop.mp earlier_strict
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨X,hX,hk⟩ := (hp.and_eventually (counts_escape (N+A+B+1))).exists
    let k := delta X
    have hex : ∃ Y, k ≤ delta Y := ⟨X, le_rfl⟩
    let Y := Nat.find hex
    have hf : FirstCount k Y :=
      ⟨Nat.find_spec hex, fun Z hz => lt_of_not_ge (Nat.find_min hex hz)⟩
    have hy : k ≤ Y := hf.1.trans (delta_bound Y)
    specialize hk (weak X hX)
    change N+A+B+1 ≤ k at hk
    refine ⟨k, by omega, Y, (hA k (by omega) Y).mpr hf, ?_⟩
    have hle : Y ≤ X := Nat.find_min' hex (show k ≤ delta X from le_rfl)
    rcases hle.eq_or_lt with he | hl
    · rwa [he]
    · exact strong Y (by omega) (hB Y (by omega) X hl hf.1 (weak X hX))
  · intro hp
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨k, hk, X, hf, hX⟩ := frequently_atTop.mp hp (N+A)
    have hle := ((hA k (by omega) X).mp hf).1.trans (delta_bound X)
    exact ⟨X, by omega, hX⟩

/-- Localization to the very first crossing of each trace level.
Cofinality moves from the block variable to the integer level. -/
theorem lower_iff_firstTrace :
    (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, LowerTest X T) ↔
    ∃ᶠ k : ℕ in atTop, ∃ Y, FirstTrace k Y ∧ ∃ᶠ T : ℝ in atTop, LowerTest Y T := by
  exact localize (fun _ h => h) (fun _ hx h => (lower_of_strict hx h).frequently)

/-- Exact localization for a strict excess, with no equality alternative. -/
theorem early_iff_rate :
    (∃ᶠ k : ℕ in atTop, ∃ X, FirstTrace k X ∧
      S / 2 < Real.log X ^ 2 / X * (k : ℝ)) ↔
    ∃ᶠ X : ℕ in atTop, S / 2 < rate twin X := by
  have hi : ∀ X, S / 2 < rate twin X → ∃ᶠ T : ℝ in atTop, LowerTest X T := by
    intro X h
    rcases Nat.eq_zero_or_pos X with rfl | hx
    · rw [twin_rate] at h
      simp only [Nat.cast_zero, div_zero, zero_mul] at h
      exact (lt_asymm h (half_pos S_pos)).elim
    · exact (lower_of_strict hx h).frequently
  rw [localize (P := fun X => S / 2 < rate twin X) hi (fun _ _ h => h)]
  apply frequently_congr
  filter_upwards [firstTrace_iff, eventually_ge_atTop 4] with k he hk
  refine exists_congr fun X => and_congr_right fun hf => ?_
  rw [unitRate_mul, (((he X).mp hf).entry hk).1, unitRate]

/-- The boundary clause keeps the sign of the finite-height remainder.
It is needed only at an exact tie in the count comparison. -/
def Timely (k X : ℕ) : Prop :=
  S / 2 < Real.log X ^ 2 / X * (k : ℝ) ∨
    (Real.log X ^ 2 / X * (k : ℝ) = S / 2 ∧
      ∃ᶠ T : ℝ in atTop, S / 4 * curvature X T < moment twin X silent T - S / 2)

theorem FirstCount.timely_iff {k X : ℕ} (hf : FirstCount k X) (hk : 4 ≤ k) :
    Timely k X ↔ ∃ᶠ T : ℝ in atTop, LowerTest X T := by
  have hx := hf.1.trans (delta_bound X)
  have hr : rate twin X = Real.log X ^ 2 / X * (k : ℝ) := by
    rw [unitRate_mul, (hf.entry hk).1, unitRate]
  rw [Timely, ← hr]
  constructor
  · rintro (hs | ⟨_,ht⟩)
    · exact (lower_of_strict (by omega) hs).frequently
    · exact (ht.and_eventually eventually_count_pos).mono fun T h =>
        (endpoint_iff X h.2).mpr h.1
  · intro ht
    rcases (rate_of_lower (by omega) ht).eq_or_lt with he | hl
    · exact Or.inr ⟨he.symm, (ht.and_eventually eventually_count_pos).mono fun T h =>
        (endpoint_iff X h.2).mp h.1⟩
    · exact Or.inl hl

theorem lower_iff_timely :
    (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, LowerTest X T) ↔
    ∃ᶠ k : ℕ in atTop, ∃ X, FirstTrace k X ∧ Timely k X := by
  rw [lower_iff_firstTrace]
  apply frequently_congr
  filter_upwards [firstTrace_iff, eventually_ge_atTop 4] with k he hk
  exact exists_congr fun X => and_congr_right fun hf =>
    (((he X).mp hf).timely_iff hk).symm

/-- Height floors may depend on both variables. This formulation uses
the same first level as the prescribed-height trace. -/
theorem lower_iff_tail (H : ℕ → ℕ → ℝ) :
    (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, LowerTest X T) ↔
    ∃ᶠ k : ℕ in atTop, ∃ X, TailCrosses (H k X) k X ∧
      (∀ Y < X, ¬ TailCrosses (H k Y) k Y) ∧ Timely k X := by
  rw [lower_iff_timely]
  apply frequently_congr
  filter_upwards [firstTrace_iff] with k he
  simp only [he, FirstCount, tailCrosses_iff, not_le, and_assoc]

/-- The strict part of the record test has no secondary limit. -/
theorem lower_of_early_trace
    (h : ∃ᶠ k : ℕ in atTop, ∃ X, FirstTrace k X ∧
      S / 2 < Real.log X ^ 2 / X * (k : ℝ)) :
    ∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, LowerTest X T := by
  apply lower_iff_timely.mpr
  exact h.mono fun _ ⟨X,hf,ht⟩ => ⟨X,hf,Or.inl ht⟩

end RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent

run_cmd do
  for decl in [``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.simultaneous_packet,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.twins_iff_trace_falls,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.firstTrace_entry,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.tailCrosses_iff,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.earlier_pass,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.lower_iff_firstTrace,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.lower_iff_timely,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.lower_iff_tail,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.lower_of_early_trace] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
