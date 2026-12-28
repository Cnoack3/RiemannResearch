import Mathlib.Data.Nat.Prime.Basic
import RiemannResearch.Analysis.JacobiGapValuation
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.JacobiResolventStability
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.OrdinateConsecutive
import RiemannResearch.Analysis.OrdinateBandResolvent
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# A local divisibility test on the stable Jacobi prime tensor

Source: user's question on tensor geometry and Mellin rigidity, December 2026.
The finite product comparison is developed in JacobiGapValuation. The
existence of positive scores on arbitrarily large blocks remains open.
-/
noncomputable section
open Filter Finset ArithmeticFunction Zeta23
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi PrimorialProjection TwinPowerTransfer CalibratedTwins TwinDelta

open scoped Classical in
def pairMask (X : ℕ) (r : ℕ → ℝ) (p k : ℕ) : ℝ :=
  if p + 2 * k ≤ 2 * X + 2 ∧ Detect r p ∧ Detect r (p + 2 * k) then 1 else 0

theorem binary (X : ℕ) (r : ℕ → ℝ) (p k : ℕ) :
    pairMask X r p k = 0 ∨ pairMask X r p k = 1 := by
  unfold pairMask
  split <;> simp

def tensor (H X : ℕ) (r : ℕ → ℝ) :=
  ∑ m ∈ Icc 1 H, Λ m * ∑ p ∈ block X, localRow (X / 2) (pairMask X r p) m

def remainder (X : ℕ) (r : ℕ → ℝ) := ∑ p ∈ block X, defect (X / 2) (pairMask X r p)

variable {X H : ℕ} {r : ℕ → ℝ}

theorem row_bit (hr : Recovered X r) {p : ℕ} (hp : p ∈ block X) :
    pairMask X r p 1 = (bit p : ℝ) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  have he : p + 2 ≤ 2 * X + 2 := by omega
  simp only [pairMask,mul_one,he,true_and,hr.primes p hl (by omega),
    hr.primes (p + 2) (by omega) he,bit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem positive_row (hx : 3 ≤ X) (hr : Recovered X r) (hh : X / 2 + 2 ≤ H)
    {p : ℕ} (hp : p ∈ block X) :
    0 < score H (X / 2) (pairMask X r p) ↔ delta p < delta (p - 1) := by
  have h := (mem_Ioc.mp hp).1
  rw [row_sign hh (binary X r p),row_bit hr hp,← down_eq (by omega)]
  have hb : down p ≤ 1 := by
    rw [down_eq (by omega),bit]
    split <;> omega
  rw [Nat.cast_eq_one]
  unfold down at *
  omega

theorem valuation_identity (hr : Recovered X r) (hh : X / 2 + 2 ≤ H) :
    tensor H X r + remainder X r = (delta X : ℝ) * jumpWeight H := by
  have ht : tensor H X r = ∑ p ∈ block X, score H (X / 2) (pairMask X r p) := by
    unfold tensor score
    simp only [mul_sum]
    rw [sum_comm]
  rw [ht,remainder,← sum_add_distrib,delta_sum,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [local_global hh,row_bit hr hp]

theorem remainder_bounds (hr : Recovered X r) :
    0 ≤ remainder X r ∧ remainder X r ≤ height (2 * X) := by
  have hd (p : ℕ) := defect_bounds (K := X / 2) (w := pairMask X r p) (by
    intro j
    rcases binary X r p j with h|h <;> rw [h] <;> norm_num)
  refine ⟨sum_nonneg fun p _ => (hd p).1,?_⟩
  have hs : block X ⊆ Icc 1 (2 * X) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega,hu⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p => Λ p)
    hs (fun _ _ _ => vonMangoldt_nonneg))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  by_cases h : p.Prime
  · rw [vonMangoldt_apply_prime h]
    exact (hd p).2.le.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (show 2 ≤ p by omega)))
  · have he : ¬ Detect r p := mt (hr.primes p hl (by omega)).mp h
    have hz : defect (X / 2) (pairMask X r p) = 0 := by simp [defect,pairMask,he]
    rw [hz]
    exact vonMangoldt_nonneg

theorem tensor_sign (hx : 3 ≤ X) (hr : Recovered X r) :
    0 < tensor (2 * X) X r ↔ 0 < delta X := by
  have he := valuation_identity hr (show X / 2 + 2 ≤ 2 * X by omega)
  obtain ⟨hl,hu⟩ := remainder_bounds hr
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  constructor
  · intro h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_mul] at he
    linarith
  · intro h
    have ha : (1 : ℝ) ≤ delta X := by exact_mod_cast h
    have hw : 0 < jumpWeight (2 * X) := h2.trans (weight_gt (by omega))
    have ht := le_mul_of_one_le_left hw.le ha
    unfold jumpWeight at ht he
    linarith

/-- Every detected distance contributes, including the nearest possible one. -/
def inverseSum (X : ℕ) (r : ℕ → ℝ) :=
  ∑ p ∈ block X, inverseEnergy (X / 2) (pairMask X r p)

theorem negative_threshold (hx : 3 ≤ X) (hr : Recovered X r) :
    -inverseSum X r < tensor (2 * X) X r ↔ 0 < delta X := by
  have h0 (p k : ℕ) : 0 ≤ pairMask X r p k := by
    rcases binary X r p k with h|h <;> rw [h] <;> norm_num
  have hl : 0 ≤ inverseSum X r := sum_nonneg fun p _ => energy_nonneg (h0 p)
  have hu : inverseSum X r ≤ (delta X : ℝ) + remainder X r := by
    rw [delta_sum,Nat.cast_sum,remainder,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [← row_bit hr hp]
    exact energy_le (h0 p)
  constructor
  · intro h
    by_contra! hn
    have he := valuation_identity hr (show X / 2 + 2 ≤ 2 * X by omega)
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero] at he hu
    linarith
  · exact fun h => (neg_nonpos.mpr hl).trans_lt ((tensor_sign hx hr).mpr h)

theorem cofinal {rows : ℕ → ℕ → ℝ} (hr : ∀ᶠ X in atTop, Recovered X (rows X)) :
    (∃ᶠ X in atTop, 0 < tensor (2 * X) X (rows X)) ↔ Twins := by
  rw [← count_iff block_covers]
  have h : ∀ᶠ X in atTop, 0 < tensor (2 * X) X (rows X) ↔ 0 < count (block X) := by
    filter_upwards [hr,eventually_ge_atTop (3 : ℕ)] with X he hx
    exact tensor_sign hx he
  exact ⟨fun f => (f.and_eventually h).mono fun _ e => e.2.mp e.1,
    fun f => (f.and_eventually h).mono fun _ e => e.2.mpr e.1⟩

/-- Work at any positive Poisson scale. This budget uses only the exact
packet, allowing a single radius for all perturbations. -/
def majorant (X : ℕ) (η : ℝ) :=
  ∑ n ∈ Ioc X (2 * X + 2), |OrdinateJacobi.envelope (bandPacket X) η (payoff X η n)|

def radius (X : ℕ) (η : ℝ) :=
  min 1 (Real.log X / (32 * (majorant X η + 1)))

theorem radius_pos (hx : 1 < X) (η : ℝ) : 0 < radius X η := by
  have hl := Real.log_pos (by exact_mod_cast hx : (1 : ℝ) < X)
  have hd : 0 ≤ majorant X η := sum_nonneg fun _ _ => abs_nonneg _
  exact lt_min zero_lt_one (div_pos hl (by positivity))

def read (X : ℕ) (η : ℝ) (P : Packet) (n : ℕ) := readProfile P η (payoff X η n)

def Near (X : ℕ) (η : ℝ) (P : Packet) : Prop :=
  (bandPacket X).N = P.N ∧ ∃ a b : ℝ, CloseRows (bandPacket X).data P.data a b ∧
    a + b * η⁻¹ ≤ radius X η * η

theorem center_near (hx : 1 < X) {η : ℝ} (hp : 0 < η) : Near X η (bandPacket X) := by
  have he : Edges (bandPacket X).data := by
    intro j
    by_cases h : j + 1 < Fintype.card (BandCopy X)
    · simpa [bandPacket,Packet.data,encode,h] using b_nonneg (bandOrd X) (j+1)
    · simp [bandPacket,Packet.data,encode,h]
  refine ⟨rfl,0,0,⟨he,he,fun _ => by simp,fun _ => by simp⟩,?_⟩
  simpa using mul_nonneg (radius_pos hx η).le hp.le

theorem uniform_ball (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ η : ℝ, 0 < η → ∀ P, Near X η P → Recovered X (read X η P) := by
  obtain ⟨C,hC,hb⟩ := band_error
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (16 : ℕ),
    ht.eventually (eventually_ge_atTop (16 * C))] with X hx hl
  change 16 * C ≤ Real.log X at hl
  rintro η hp P ⟨hn,a,b,hc,ho⟩
  have hs := (radius_pos (by omega : 1 < X) η).le
  have hu : radius X η ≤ 1 := min_le_left _ _
  have hd : 0 ≤ majorant X η := sum_nonneg fun _ _ => abs_nonneg _
  have hrad : radius X η * (32 * (majorant X η + 1)) ≤ Real.log X :=
    (le_div_iff₀ (by positivity : 0 < 32 * (majorant X η + 1))).mp (min_le_right _ _)
  have he : RowError X (guinandRow X) (C / X) := by
    rw [guinand_eq_band rh]
    exact hb X hx
  have hs' : CloseRows P.data (bandPacket X).data a b :=
    ⟨hc.right,hc.left,fun j => by rw [abs_sub_comm]; exact hc.diag j,
      fun j => by rw [abs_sub_comm]; exact hc.edge j⟩
  refine recover_of_error (by omega) (e := 2 * radius X η * majorant X η + C / X) ?_ ?_
  · intro n h1 h2
    obtain ⟨hi,hv⟩ := exact_profile hx h1 h2 hp
    have h := profile_stability hn.symm hs' hp hs hu ho (rounded_integrable hn hc hp hs hu ho hi) hi
    rw [hv,abs_sub_comm] at h
    have hd' : OrdinateJacobi.envelope (bandPacket X) η (payoff X η n) ≤ majorant X η :=
      (le_abs_self _).trans (single_le_sum (f := fun m =>
        |OrdinateJacobi.envelope (bandPacket X) η (payoff X η m)|)
        (fun _ _ => abs_nonneg _) (mem_Ioc.mpr ⟨h1,h2⟩))
    refine (abs_sub_le _ (guinandRow X n) _).trans ?_
    exact add_le_add (h.trans (mul_le_mul_of_nonneg_left hd' (by positivity))) (he n h1 h2)
  · have hx' : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    linarith only [div_le_self hC hx',hs,hrad,hl]

theorem actual_iff (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) :
    (∃ᶠ X in atTop, 0 < tensor (2 * X) X (read X (η X) (P X))) ↔ Twins := by
  apply cofinal (rows := fun X => read X (η X) (P X))
  filter_upwards [uniform_ball rh,hp] with X h hX
  exact h _ hX.1 _ hX.2

theorem actual_falls (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) :
    (∃ᶠ X in atTop, -inverseSum X (read X (η X) (P X)) <
      tensor (2 * X) X (read X (η X) (P X))) ↔
    ∃ᶠ n : ℕ in atTop, delta (n+1) < delta n := by
  rw [← twins_iff_falls,← actual_iff rh hp]
  have he : ∀ᶠ X in atTop, -inverseSum X (read X (η X) (P X)) <
      tensor (2 * X) X (read X (η X) (P X)) ↔ 0 < tensor (2 * X) X (read X (η X) (P X)) := by
    filter_upwards [uniform_ball rh,hp,eventually_ge_atTop (3 : ℕ)] with X hh h hx
    have hr := hh _ h.1 _ h.2
    exact (negative_threshold hx hr).trans (tensor_sign hx hr).symm
  exact ⟨fun f => (f.and_eventually he).mono fun _ e => e.2.mp e.1,
    fun f => (f.and_eventually he).mono fun _ e => e.2.mpr e.1⟩

run_cmd do
  for decl in [``positive_row,
      ``valuation_identity,
      ``remainder_bounds,
      ``tensor_sign,
      ``cofinal,
      ``radius_pos,
      ``center_near,
      ``uniform_ball,
      ``actual_iff,
      ``negative_threshold,
      ``actual_falls] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
