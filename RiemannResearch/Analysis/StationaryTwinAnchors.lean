import RiemannResearch.Analysis.ActualFixedFrequencyLandau
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.ActualZeroFixedStripConcentration
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TwinDeltaVariation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Distinct height anchors for the prescribed shift-two row

Source: the user's stationary-process question and Mixed paper 4692.
For each integer in a fixed block, use one period in the first arm and
two periods in the companion arm. The actual zeta ordinates are sampled
with multiplicity. The evaluation offsets are distinct translates, not
assumed to be zeros themselves. For each fixed block and fixed lag the
result is an unconditional limit. No uniformity in the block is assumed.
-/
noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.StationaryTwinAnchors
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer CalibratedTwins

def τ (n : ℕ) : ℝ := 2 * Real.pi / Real.log n

private theorem large {X n : ℕ} (hX : 3 ≤ X) (hn : n ∈ block X) :
    (1:ℝ) < n := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  exact_mod_cast (show 1 < n by omega)

private theorem log_id {p q : ℕ} (hp : (1:ℝ) < p) (hq : (1:ℝ) < q)
    (h : Real.log p = Real.log q) : p = q := by
  have he := congrArg Real.exp h
  rw [Real.exp_log (by linarith : (0:ℝ) < p),Real.exp_log (by linarith : (0:ℝ) < q)] at he
  exact_mod_cast he

theorem separated {X p q : ℕ} (hx : 3 ≤ X) (hp : p ∈ block X) (hq : q ∈ block X) :
    (τ p = τ q ↔ p = q) ∧ τ p < 2 * τ q := by
  have lp := Real.log_pos (large hx hp)
  have lq := Real.log_pos (large hx hq)
  have hpi := Real.pi_pos
  constructor
  · refine ⟨fun h => log_id (large hx hp) (large hx hq) ?_, fun h => by rw [h]⟩
    unfold τ at h
    field_simp at h
    linarith
  · have hp' := (mem_Ioc.mp hp).1
    have hq' := (mem_Ioc.mp hq).2
    have he : (q:ℝ) < (p:ℝ)^2 := by
      exact_mod_cast (show q < p ^ 2 by nlinarith)
    have hlt := Real.log_lt_log (by linarith [large hx hq] : (0:ℝ) < q) he
    rw [Real.log_pow] at hlt
    norm_num at hlt
    unfold τ
    field_simp
    linarith

theorem periodic {n : ℕ} (hn : (1:ℝ) < n) (t : ℝ) :
    phase (Real.log n) (t + τ n) = phase (Real.log n) t ∧
    phase (Real.log n) (t + 2 * τ n) = phase (Real.log n) t := by
  have hl := Real.log_pos hn
  have he (u : ℝ) : phase (Real.log n) (u + τ n) = phase (Real.log n) u := by
    have e : Real.log n * (u + τ n) = Real.log n * u + 2 * Real.pi := by
      unfold τ
      field_simp
      <;> ring
    unfold phase
    rw [e,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul (2:ℝ) Real.pi,
        Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one]
  refine ⟨he t, ?_⟩
  rw [two_mul,← add_assoc,he,he]

def starts (X : ℕ) := (block X).filter Nat.Prime
def row (X : ℕ) := (block X).filter (fun n => (n+2).Prime)

def firstArm (X : ℕ) (t : ℝ) := ∑ p ∈ starts X, phase (Real.log p) (t + τ p)
def secondArm (X : ℕ) (t : ℝ) := ∑ n ∈ row X, phase (Real.log n) (t + 2 * τ n)

def signal (X : ℕ) (h t : ℝ) := secondArm X (t+h) * star (firstArm X t)
def measured (X : ℕ) (h T : ℝ) := average T (fun ρ => signal X h ρ.im)
def modes (X : ℕ) (h : ℝ) := ∑ n ∈ (row X ∩ starts X), phase (Real.log n) h

private theorem pair {p n : ℕ} (hp : (1:ℝ) < p) (hn : (1:ℝ) < n) (h t : ℝ) :
    phase (Real.log n) (t+h + 2 * τ n) * star (phase (Real.log p) (t + τ p)) =
    phase (Real.log n) h * phase (Real.log n - Real.log p) t := by
  rw [(periodic hn _).2,(periodic hp _).1,phase_sub]
  have he : phase (Real.log n) (t+h) = phase (Real.log n) h * phase (Real.log n) t := by
    unfold phase
    rw [add_comm t h,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [he,mul_assoc]

theorem expansion {X : ℕ} (hx : 3 ≤ X) (h T : ℝ) :
    measured X h T = ∑ n ∈ row X, ∑ p ∈ starts X, phase (Real.log n) h *
      (ordinateSum T (Real.log n - Real.log p) / (Ncount 0 T : ℂ)) := by
  have e (t : ℝ) : signal X h t = ∑ n ∈ row X, ∑ p ∈ starts X,
      phase (Real.log n) h * phase (Real.log n - Real.log p) t := by
    unfold signal firstArm secondArm
    rw [star_sum, Finset.sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun p hp => ?_
    exact pair (large hx (mem_filter.mp hp).1) (large hx (mem_filter.mp hn).1) h t
  unfold measured average ordinateSum ActualZeroOrdinate.sum
  simp only [e,Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [Finset.sum_comm,Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun ρ _ => ?_
  ring

private theorem single (u : ℝ) :
    Tendsto (fun T : ℝ => ordinateSum T u / (Ncount 0 T : ℂ)) atTop
      (𝓝 (if u = 0 then 1 else 0)) := by
  by_cases hu : u = 0
  · rw [if_pos hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_count_pos] with T ht
    have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp [hu,ordinateSum_zero,hn]
  rw [if_neg hu]
  have hE : Tendsto (fun T : ℝ => horizontalEnergy T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    simpa only [show 1+1 = (2:ℕ) by decide, displacementMoment_two] using
      tendsto_displacementMoment 1
  have hs := fixedStrip_of_relativeEnergy_tendsto_zero hE
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · simpa [ordinateSum_neg] using
      (tendsto_ordinate_div_count_of_pos (neg_pos.mpr hneg) hs).star
  · exact tendsto_ordinate_div_count_of_pos hpos hs

theorem actual_limit {X : ℕ} (hx : 3 ≤ X) (h : ℝ) :
    Tendsto (measured X h) atTop (𝓝 (modes X h)) := by
  have he : modes X h = ∑ n ∈ row X, ∑ p ∈ starts X, phase (Real.log n) h *
      (if Real.log n - Real.log p = 0 then 1 else 0) := by
    unfold modes
    rw [show row X ∩ starts X = (row X).filter (fun n => n ∈ starts X) by
          ext; simp, sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have ht (p : ℕ) (hp : p ∈ starts X) :
        phase (Real.log n) h * (if Real.log n - Real.log p = 0 then 1 else 0) =
          if n = p then phase (Real.log n) h else 0 := by
      have hi : Real.log n - Real.log p = 0 ↔ n = p :=
        sub_eq_zero.trans ⟨log_id (large hx (mem_filter.mp hn).1)
          (large hx (mem_filter.mp hp).1),fun hnp => by rw [hnp]⟩
      simp [hi]
    rw [sum_congr rfl ht]
    simp
  rw [he, show measured X h = _ from funext (expansion hx h)]
  refine tendsto_finsetSum _ fun n _ => tendsto_finsetSum _ fun p _ => ?_
  exact tendsto_const_nhds.mul (single _)

theorem at_zero {X : ℕ} (hx : 3 ≤ X) :
    Tendsto (measured X 0) atTop (𝓝 (TwinDelta.delta X : ℂ)) := by
  have hs : row X ∩ starts X = (block X).filter (fun n => n.Prime ∧ (n+2).Prime) := by
    ext n
    simp [row,starts]
    tauto
  have he : modes X 0 = (TwinDelta.delta X : ℂ) := by
    simp [modes,hs,TwinDelta.delta,count,phase]
  rw [← he]
  exact actual_limit hx 0

/-- info: 'RiemannResearch.Analysis.StationaryTwinAnchors.separated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separated

/-- info: 'RiemannResearch.Analysis.StationaryTwinAnchors.periodic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms periodic

/-- info: 'RiemannResearch.Analysis.StationaryTwinAnchors.expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expansion

/-- info: 'RiemannResearch.Analysis.StationaryTwinAnchors.actual_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_limit

/-- info: 'RiemannResearch.Analysis.StationaryTwinAnchors.at_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms at_zero

end RiemannResearch.Analysis.StationaryTwinAnchors
