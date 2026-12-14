import RiemannResearch.Analysis.FZSampleWindow
import RiemannResearch.Analysis.FZWeakProduct
import RiemannResearch.Analysis.FZProductControl
import Mathlib.Tactic

/-!
# What remains of the sampled product criterion

Only low levels require disk tests. Only positive bins strictly below
the transition require an arithmetic count. In particular the hypotheses
below do not require any analytic bound on high-energy samples.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open Metric

theorem nodes_card {T α : ℝ} (ht : 1 < T) (ha : 0 < α) (z : ℝ) :
    ((nodes α T z).card : ℝ) ≤ (α+3)*T := by
  have hT : 0 < T := by linarith
  have h0 : (0:ℤ) ≤ ⌊α*T⌋ := Int.floor_nonneg.mpr (by positivity)
  refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
  rw [Int.card_Icc]
  have hi : (0:ℤ) ≤ ⌊α*T⌋ + 1 + 1 - -1 := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]
  push_cast
  linarith [Int.floor_le (α*T)]

theorem low_bins {α c T z b B : ℝ} {X Y : ℕ}
    (ha : 0 < α) (ht : 1 < T)
    (h : ∀ n : ℕ, 1 ≤ n → (n:ℝ) < sampleCut c T →
      ((logBand (lowEnergy α c T z X Y) (sampleLevel α T z X Y) n).card : ℝ) ≤
        B*T*Real.exp (-b*n)) :
    ∀ n : ℕ, ((logBand (lowEnergy α c T z X Y) (sampleLevel α T z X Y) n).card : ℝ)
      ≤ max B (α+3)*T*Real.exp (-b*n) := by
  have hT : 0 < T := by linarith
  intro n
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    have hs : logBand (lowEnergy α c T z X Y) (sampleLevel α T z X Y) 0 ⊆ nodes α T z :=
      fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
      ((nodes_card ht ha z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT.le))
  by_cases hsmall : (n:ℝ) < sampleCut c T
  · exact (h n (by omega) hsmall).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT.le)
        (Real.exp_nonneg _))
  have hempty : logBand (lowEnergy α c T z X Y) (sampleLevel α T z X Y) n = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
    have hl := (Finset.mem_filter.mp hj).2
    apply hsmall
    rw [← he]
    exact (Nat.floor_le (Real.log_nonneg (sampleLevel_ge_one ht α z X Y j))).trans_lt hl
  rw [hempty,Finset.card_empty,Nat.cast_zero]
  positivity

/-- This test specifies the multiplier rather than existentially choosing one. -/
def FlatTest (T δ t h κ K A : ℝ) (X Y : ℕ) : Prop :=
  let r := κ * (1 + Real.log A)
  let Q := riemannZeta * flatMollifier X Y
  256*r < Real.log T →
    (∀ w ∈ sphere (center T t r) (6*(r/Real.log T)),
      ‖Q w‖ ≤ A * Real.exp (K*r)) ∧
    ∀ w : ℂ, |w.im - t| ≤ h → 0 ≤ w.re - 1/2 →
      w.re - 1/2 ≤ max δ (r / Real.log T) →
      ‖Q w - 1‖ ≤ A * Real.exp (-(Real.log T * (w.re - 1/2)) / κ)

theorem productControl_of_flat {T δ t h κ K A : ℝ} {X Y : ℕ}
    (p : FlatTest T δ t h κ K A X Y) : ProductControl T δ t h κ K A :=
  fun hs => ⟨flatMollifier X Y,fun w _ => flat_analytic _ _ w,p hs⟩

def SampleTransition (α κ K b c : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0:ℝ) 1,
    ∃ X Y : ℕ, 1 ≤ X ∧ X < Y ∧ (Y:ℝ) ≤ 2*T ∧
      (∀ j ∈ lowEnergy α c T z X Y,
        FlatTest T (coreRadius c T) (node α z j) (halfWidth α T)
          κ K (sampleLevel α T z X Y j) X Y) ∧
      ∀ n : ℕ, 1 ≤ n → (n:ℝ) < sampleCut c T →
        ((logBand (lowEnergy α c T z X Y) (sampleLevel α T z X Y) n).card : ℝ)
          ≤ B*T*Real.exp (-b*n)


theorem low_of_transition {α κ K b c : ℝ}
    (ha : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 ≤ c) (hcost : c * κ < b)
    (hp : SampleTransition α κ K b c) : LowEnergyCount α c := by
  obtain ⟨B,hB,hp⟩ := hp
  obtain ⟨D,hD,hd⟩ := weak_price (zero_lt_one.trans_le hk) hc hcost
  obtain ⟨E,hE,he⟩ := uniform_tubeCost (show 0 ≤ K+1 by positivity)
  refine ⟨E * (D * max B (α+3)),by positivity,?_⟩
  filter_upwards [hp,eventually_ge_atTop (4:ℝ),
    (coreRadius_tendsto c).eventually_le_const (show (0:ℝ) < 1/256 by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1/α))] with T ht hT hδ hl
  have ht' : 1 < T := by linarith
  have ht0 : 0 < T := by linarith
  have hL := Real.log_pos ht'
  have hq := (div_lt_iff₀ ha).mp hl
  have hv : halfWidth α T < 1 / 2 := by
    rw [halfWidth,div_lt_iff₀ (by positivity)]
    linarith
  intro z hz
  obtain ⟨X,Y,hx,hy,hY,hm,hbins⟩ := ht z hz
  refine ⟨X,Y,hx,hy,hY,?_⟩
  have hs := hd _ _ (max B (α+3)*T) (by positivity) (low_bins ha ht' hbins)
  rw [mul_assoc E,mul_assoc D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hE)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  let A := sampleLevel α T z X Y j
  let r := κ*(1+Real.log A)
  have hA : 1 ≤ A := sampleLevel_ge_one ht' _ _ _ _ _
  have hle : κ ≤ r := by unfold r; nlinarith [Real.log_nonneg hA]
  have hh : halfWidth α T ≤ r / Real.log T := by
    unfold halfWidth
    have ha' : 0 < 2*α := by positivity
    rw [show 1 / (2*α*Real.log T) = (1 / (2*α)) / Real.log T by ring]
    exact div_le_div_of_nonneg_right (((div_le_iff₀ ha').mpr (by linarith)).trans hle) hL.le
  have hn : |node α z j| ≤ T+1 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  refine he hT hc hn hv (hk.trans hle) hh ?_
  by_cases hg : 256*r < Real.log T
  · exact Or.inr (small_disk_test ht' (by unfold halfWidth; positivity) hk hA
      (productControl_of_flat (hm j hj)) hg)
  · exact Or.inl ⟨le_of_not_gt hg,by nlinarith⟩

theorem localMass_of_transition {α κ K b c : ℝ}
    (ha : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 ≤ c) (hc' : c ≤ 1/3) (hcost : c * κ < b)
    (hp : SampleTransition α κ K b c) : ∃ H : ℝ, LocalMass α c H :=
  low_energy_suffices ha hc hc' (low_of_transition ha hk hK hw hc hcost hp)

theorem log_of_transition {α κ K b c : ℝ}
    (ha : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 < c) (hc' : c ≤ 1/3) (hcost : c * κ < b)
    (hp : SampleTransition α κ K b c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨_,hm⟩ := localMass_of_transition ha hk hK hw hc.le hc' hcost hp
  exact log_of_localMass ha hc hm

#print axioms localMass_of_transition
#print axioms log_of_transition

end RiemannResearch.Analysis.FZInterval
