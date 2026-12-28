import RiemannResearch.Analysis.TwinDivisorSurvivors
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# The remaining proper-divisor charge at the progression cutoff

For D = floor(sqrt X / log^6 X), only O(log log X) dyadic prime bands
remain below sqrt(2X+2). Use the two-form sieve of TwinSurvivorSieve
at R = cutoff (cutoff D). The constants below are deliberately coarse.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer CalibratedTwins

private theorem cutoff_size :
    ∀ᶠ X : ℕ in atTop, 2 ≤ cutoff X ∧ cutoff X ≤ X ∧
      (cutoff X : ℝ)^2 ≤ X ∧ 1 ≤ Real.log (cutoff X) ∧
      Real.log X ≤ 3 * Real.log (cutoff X) := by
  filter_upwards [cutoff_le, cutoff_top.eventually (eventually_ge_atTop 2),
    log_top.eventually (eventually_ge_atTop 1),
    (log_top.comp cutoff_top).eventually (eventually_ge_atTop 1),
    cutoff_log.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/3 < 1/2))]
    with X hd h2 hl ht hr
  have hl' : 1 ≤ Real.log X := hl
  have hsq : (cutoff X:ℝ) ≤ Real.sqrt X := hd.2.trans
    (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hl'))
  have h : 1/3 * Real.log X < Real.log (cutoff X) :=
    (lt_div_iff₀ (by linarith : 0 < Real.log X)).mp hr
  exact ⟨h2,hd.1,(pow_le_pow_left₀ (Nat.cast_nonneg _) hsq 2).trans_eq
    (Real.sq_sqrt (by positivity)),ht,by linarith⟩

theorem cutoff_cube : ∀ᶠ X : ℕ in atTop, 2 * X + 2 < (cutoff X)^3 := by
  filter_upwards [cutoff_size, eventually_ge_atTop (2:ℕ),
    log_top.eventually (eventually_gt_atTop (5 * Real.log 4)),
    cutoff_log.eventually (lt_mem_nhds (by norm_num : (2:ℝ)/5 < 1/2))]
      with X ht hx hu he
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast (show 1 < X from hx))
  have h := (lt_div_iff₀ hl).mp (show 2/5 < Real.log (cutoff X) / Real.log X from he)
  have hd : (0:ℝ) < cutoff X := by exact_mod_cast (show 0 < cutoff X by have := ht.1; omega)
  have hr : 4*(X:ℝ) < (cutoff X:ℝ)^3 := by
    apply lt_of_not_ge
    intro hg
    have ha := Real.log_le_log (by positivity) hg
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at ha
    norm_num at ha
    linarith only [ha,h,show 5 * Real.log 4 < Real.log X from hu]
  have hh : 4*X < (cutoff X)^3 := by exact_mod_cast hr
  omega

/-- Number of dyadic bands sufficient to reach twice the square root. -/
private def bandFactor : ℝ := 3 + 6 / Real.log 2

private theorem bandFactor_pos : 0 < bandFactor := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bandFactor
  positivity

private theorem bands_exist :
    ∀ᶠ X : ℕ in atTop, ∃ J : ℕ,
      2 * X + 2 ≤ (cutoff X * 2 ^ J) * (cutoff X * 2 ^ J) ∧
      (↑(cutoff X * 2 ^ J) : ℝ) ≤ 4 * Real.sqrt X ∧
      (J:ℝ) ≤ bandFactor * Real.log (Real.log X) := by
  filter_upwards [cutoff_size, eventually_ge_atTop (2:ℕ),
    log_top.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp log_top).eventually (eventually_ge_atTop 1)]
      with X ht hx hl hp
  have hL : 0 < Real.log X := hl
  have hP : 1 ≤ Real.log (Real.log X) := hp
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : (1:ℝ) ≤ cutoff X := by exact_mod_cast (show 1 ≤ cutoff X by have := ht.1; omega)
  have hS : 0 < Real.sqrt X := by positivity
  have hds : (cutoff X:ℝ) ≤ Real.sqrt X :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr ht.2.2.1
  let t := (Real.log (Real.sqrt X) - Real.log (cutoff X)) / Real.log 2
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hds)) h2.le
  let J := ⌊t⌋₊ + 2
  have hlo : t+1 < (J:ℝ) := by
    have h := Nat.lt_floor_add_one t
    unfold J
    push_cast
    linarith
  have hhi : (J:ℝ) ≤ t+2 := by
    unfold J
    push_cast
    linarith [Nat.floor_le ht0]
  have hlo' := (div_lt_iff₀ h2).mp (show t < (J:ℝ)-1 by linarith)
  have hhi' := (le_div_iff₀ h2).mp (show (J:ℝ)-2 ≤ t by linarith)
  let v := cutoff X * 2 ^ J
  have htpos : 0 < cutoff X := by have := ht.1; omega
  have hv : (0:ℝ) < v := by unfold v; positivity
  have hvlog : Real.log v = Real.log (cutoff X) + J * Real.log 2 := by
    unfold v
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hlow : 2 * Real.sqrt X ≤ v := by
    by_contra! h
    have he := Real.log_lt_log hv h
    rw [Real.log_mul (by norm_num) hS.ne'] at he
    linarith only [he,hvlog,hlo']
  have hupp : (v:ℝ) ≤ 4 * Real.sqrt X := by
    by_contra! h
    have he := Real.log_lt_log (by positivity) h
    rw [Real.log_mul (by norm_num) hS.ne',h4] at he
    linarith only [he,hvlog,hhi']
  refine ⟨J,?_,hupp,?_⟩
  · have hs : (4:ℝ)*X ≤ (v:ℝ) * v := by
      have he := pow_le_pow_left₀ (by positivity) hlow 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at he
      nlinarith only [he]
    have ha : 4*X ≤ v*v := by exact_mod_cast hs
    exact (show 2 * X + 2 ≤ 4*X by omega).trans ha
  · have hfloor : scale X < (cutoff X:ℝ)+1 := Nat.lt_floor_add_one _
    have hbound : Real.sqrt X / Real.log X ^ 6 ≤ 2 * (cutoff X:ℝ) :=
      hfloor.le.trans (by linarith)
    have he := Real.log_le_log (by positivity) hbound
    rw [Real.log_div hS.ne' (by positivity),Real.log_pow,Real.log_mul (by norm_num)
      (by positivity)] at he
    norm_num at he
    have ha : t ≤ 1 + 6 / Real.log 2 * Real.log (Real.log X) := by
      unfold t
      field_simp
      linarith only [he]
    unfold bandFactor
    linarith only [ha,hhi,hP]

/-- A constant independent of the conductor and of the block. -/
def terminalConstant : ℝ :=
  3 * Real.log 4 * 27^2 * (256 * bandFactor + 32768)

theorem terminalConstant_pos : 0 < terminalConstant := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have h' := bandFactor_pos
  unfold terminalConstant
  positivity

private theorem combined_estimate {x t v r a b l w j : ℝ}
    (hx2 : 2 ≤ x) (ht : 0 ≤ t) (hr : 1 ≤ r) (ha : 0 < a) (hb : 1 ≤ b)
    (hl : 0 < l) (hw : 1 ≤ w) (_hj : 0 ≤ j)
    (hv : v ≤ 4 * Real.sqrt x) (hu : r ^ 4 ≤ Real.sqrt x)
    (hla : l ≤ 3 * a) (hlb : l ≤ 27 * b) (hjw : j ≤ bandFactor * w) :
    Real.log 4 / a *
      (j * (64 * (2*x+2) / b^2) +
        2048 * r^2 * (r+1)^2 / b^4 * (v-t)) ≤
      terminalConstant * x * w / l^3 := by
  have hx : 0 < x := by linarith
  have hb' : 0 < b := by linarith
  have hw' : 0 < w := by linarith
  have hr' : 0 < r := by linarith
  have h4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hf := bandFactor_pos
  have he : 2048 * r^2 * (r+1)^2 / b^4 * (v-t) ≤ 32768 * x * w / b^2 := by
    calc
      _ ≤ 2048 * r^2 * (2*r)^2 / b^4 * (4 * Real.sqrt x) := by
        refine (mul_le_mul_of_nonneg_left (show v-t ≤ 4 * Real.sqrt x by linarith)
          (by positivity : 0 ≤ 2048 * r^2 * (r+1)^2 / b^4)).trans ?_
        have h2 : r+1 ≤ 2*r := by linarith
        gcongr
      _ = 32768 * r^4 * Real.sqrt x / b^4 := by ring
      _ ≤ 32768 * Real.sqrt x * Real.sqrt x / b^4 := by gcongr
      _ = 32768 * x / b^4 := by rw [mul_assoc,Real.mul_self_sqrt hx.le]
      _ ≤ 32768 * x * w / b^2 := by
        have e : b^2 ≤ b^4 := pow_le_pow_right₀ hb (by decide)
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) e).trans
          (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (sq_nonneg b))
  have hd : j * (64 * (2*x+2) / b^2) ≤ bandFactor*w * (64 * (4*x) / b^2) := by
    gcongr
    linarith
  calc
    _ ≤ Real.log 4 / a * (bandFactor*w * (64 * (4*x) / b^2) +
        32768 * x * w / b^2) := mul_le_mul_of_nonneg_left (add_le_add hd he) (by positivity)
    _ = Real.log 4 * (256 * bandFactor + 32768) * x * w / (a*b^2) := by ring
    _ ≤ Real.log 4 * (256 * bandFactor + 32768) * x * w / ((l/3)*(l/27)^2) := by
      have h1 : l/3 ≤ a := by linarith
      have h2 : l/27 ≤ b := by linarith
      gcongr
    _ = terminalConstant * x * w / l^3 := by unfold terminalConstant; ring

/-- An unconditional upper bound for the actual number of composite survivors. -/
theorem terminal_bound :
    ∀ᶠ X : ℕ in atTop, ((chargedRows X).card : ℝ) ≤
      terminalConstant * X * Real.log (Real.log X) / Real.log X ^ 3 := by
  filter_upwards [bands_exist, cutoff_size, cutoff_top.eventually cutoff_size,
    (cutoff_top.comp cutoff_top).eventually cutoff_size, eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp log_top).eventually (eventually_ge_atTop 1)]
      with X hJ hx hd hr h2 hl
  obtain ⟨J,hm,hv,hw⟩ := hJ
  let t := cutoff X
  let u := cutoff t
  let R := cutoff u
  have hr2 : 2 ≤ R := hr.1
  have hrt : R ≤ t := hr.2.1.trans hd.2.1
  have hsq : (t:ℝ) ≤ Real.sqrt X :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hx.2.2.1
  have h4 : (R:ℝ)^4 ≤ Real.sqrt X := by
    have hR : (R:ℝ)^2 ≤ u := hr.2.2.1
    have hu : (u:ℝ)^2 ≤ t := hd.2.2.1
    rw [show 4 = 2*2 by rfl, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hR 2).trans (hu.trans hsq)
  have hratio : Real.log X ≤ 27 * Real.log R := by
    have h1 : Real.log X ≤ 3*Real.log t := hx.2.2.2.2
    have h2' : Real.log t ≤ 3*Real.log u := hd.2.2.2.2
    have h3 : Real.log u ≤ 3*Real.log R := hr.2.2.2.2
    linarith
  have hb := sieve_debit hr2 hrt hx.2.1 hm
  rw [show (↑(2 * X + 2 : ℕ) : ℝ) = 2 * X + 2 by push_cast; rfl] at hb
  have hpos := Real.log_pos (by exact_mod_cast (show 1 < X from h2) : (1:ℝ) < X)
  have hlog : 0 < Real.log t := zero_lt_one.trans_le hx.2.2.2.1
  exact hb.trans (combined_estimate (by exact_mod_cast h2 : (2:ℝ) ≤ X)
    (Nat.cast_nonneg t) (by exact_mod_cast (show 1 ≤ R by omega) : (1:ℝ) ≤ R)
    hlog (show 1 ≤ Real.log R from hr.2.2.2.1) hpos hl (Nat.cast_nonneg J)
    hv h4 hx.2.2.2.2 hratio hw)

/-- Any strict excess above this explicit budget gives the one-pair crossing.
This is only a sufficient condition. -/
theorem twins_of_rough_lower
    (h : ∃ᶠ X : ℕ in atTop, terminalConstant * X * Real.log (Real.log X) /
      Real.log X ^ 3 < ((survivors X).card : ℝ)) : Twins := by
  apply (count_iff block_covers).mp
  refine (h.and_eventually (terminal_bound.and cutoff_le)).mono ?_
  rintro X ⟨hh,hb,hd⟩
  have he := Nat.cast_lt.mp (hb.trans_lt hh)
  rw [survivor_split hd.1] at he
  omega

run_cmd do
  for decl in [``cutoff_cube,
      ``terminalConstant_pos,
      ``terminal_bound,
      ``twins_of_rough_lower] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
end
