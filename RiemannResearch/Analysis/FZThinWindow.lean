import RiemannResearch.Analysis.FZExactWindow
import RiemannResearch.Analysis.FZShiftedDistribution
import RiemannResearch.Analysis.ActualSelbergOne
import Mathlib.Tactic

/-!
# The slope-one core and its high shifted levels

Each tube in the smaller core costs at most a constant times
exp(thinMark). Square summability pays for every tube above half
this logarithmic threshold, including equality.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def thinMark (c T : ℝ) := Real.log (Real.log T) / (1-c)

def thinRow (α c T z : ℝ) (j : ℤ) :=
  tubeMass T c (radiusCut 1 1 c T 0) (node α z j) (halfWidth α T)

theorem thinRadius_tendsto (c : ℝ) :
    Tendsto (fun T => radiusCut 1 1 c T 0) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero
  have hh := (h.comp Real.tendsto_log_atTop).const_mul (1 / (1-c))
  convert hh using 1
  · ext T
    dsimp [radiusCut]
    simp only [div_eq_mul_inv, mul_inv_rev, Nat.cast_one]
    ring
  · simp

theorem localMass_iff_thin_core {α c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    (∃ H : ℝ, LocalMass α c H) ↔ CoreMass α c (fun T => radiusCut 1 1 c T 0) :=
  localMass_iff_one_log_core uniformSelbergDensity_one hc hc'

theorem thinTube_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 4 ≤ T → 1 ≤ Real.log T →
      ∀ c : ℝ, 0 ≤ c → c < 1 → ∀ t h : ℝ, |t| ≤ T+1 → h < 1/2 →
        tubeMass T c (radiusCut 1 1 c T 0) t h ≤ B * Real.exp (thinMark c T) := by
  obtain ⟨B,hB,hb⟩ := local_zero_count
  have hb0 := zero_lt_one.trans_le hB
  refine ⟨2*B,by positivity,?_⟩
  intro T ht hl c hc hc' t h hpos hh
  have ht' : 1 < T := by linarith
  have hlt : |t-1/2|+3 ≤ T^2 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hpos
    have hh' : |t-1/2| ≤ T+2 := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith
  have hlog := Real.log_le_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hL := Real.log_pos ht'
  have hr : Real.log T * radiusCut 1 1 c T 0 = thinMark c T := by
    simp only [radiusCut,Nat.cast_one,one_mul,add_zero,thinMark]
    have ha := sub_pos.mpr hc'
    field_simp
  refine (tubeMass_unit ht' hc hh hr.le).trans ?_
  refine (mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left hlog hb0.le))
    (Real.exp_nonneg _)).trans_eq ?_
  have he : Real.exp (thinMark c T) = Real.exp (c*thinMark c T) * Real.log T := by
    have hh' : c*thinMark c T + Real.log (Real.log T) = thinMark c T := by
      unfold thinMark
      have ha := sub_pos.mpr hc'
      field_simp
      <;> ring
    exact (congrArg Real.exp hh'.symm).trans (by rw [Real.exp_add,Real.exp_log hL])
  rw [he]
  ring


theorem shifted_high_tubes {α : ℝ} (ha : 0 < α) :
    ∃ H D : ℝ, 1 < H ∧ 0 < D ∧ ∀ T : ℝ, 4 ≤ T → 1 ≤ Real.log T →
      halfWidth α T < 1 / 2 → ∀ m : ℕ, blockRange H T m →
      ∀ z c : ℝ, 0 ≤ c → c < 1 → ∀ g : ℝ, 0 ≤ g →
      ∑ j ∈ (nodes α T z).filter (fun j =>
        thinMark c T / 2 + g ≤ Real.log (shiftedLevel α T z m j)), thinRow α c T z j ≤
        D*T*Real.exp (-2*g) := by
  obtain ⟨H,B,hH,hB,hb⟩ := shiftedLevel_sum ha
  obtain ⟨C,hC,h⟩ := thinTube_uniform
  refine ⟨H,C*B,hH,by positivity,?_⟩
  intro T ht hl hw m hm z c hc hc' g _
  have ht' : 1 < T := by linarith
  let J := (nodes α T z).filter fun j =>
    thinMark c T / 2 + g ≤ Real.log (shiftedLevel α T z m j)
  let f (j : ℤ) := Real.exp (2*Real.log (shiftedLevel α T z m j))
  refine le_trans (b:=∑ j ∈ J, C*Real.exp (-2*g)*f j) ?_ ?_
  · refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp hj
    refine (h T ht hl c hc hc' _ _ (Finset.mem_filter.mp hj').2 hw).trans ?_
    unfold f
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hj''])) hC.le
  · have hs : ∑ j ∈ J, f j ≤ B*T :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => Real.exp_nonneg _)).trans (hb T ht' m hm z)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C * Real.exp (-2*g))).trans_eq
      (by ring)

#print axioms localMass_iff_thin_core
#print axioms shifted_high_tubes

end RiemannResearch.Analysis.FZInterval
