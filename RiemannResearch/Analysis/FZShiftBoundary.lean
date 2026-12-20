import RiemannResearch.Analysis.FZShiftRows
import RiemannResearch.Analysis.FZShiftPrice
import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZEdgeTiles
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.FZTentLower
import RiemannResearch.Analysis.BandSpectral
import Mathlib.Tactic

/-!
# Endpoint costs uniform in the length of a translated sum

For a displacement of k cells only k terms at either end move.
If their combined support has length at most one, one unit triangle
suffices. Longer supports are covered by consecutive unit triangles.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open OrdinateCollisionCertificate DyadicAnchoredSinePairs CosinePacket

def fee (m k : ℕ) : ℕ :=
  if k = 0 then 0 else if k < m then m+k+1 else k+2*m

def expense (m : ℕ) (b : List ℤ) := tally (fun k z => |z| * (fee m k : ℤ)) b 0

theorem extend_interval {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, 0 ≤ f x)
    {u a b v : ℝ} (hu : u ≤ a) (hv : b ≤ v) :
    (∫ x in a..b, f x) ≤ ∫ x in u..v, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable u a) (hf.intervalIntegrable a v),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b v)]
  exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hv (fun x _ => h x))).trans
    (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hu (fun x _ => h x)))

private theorem small_span {T : ℝ} (ht : 1 < T)
    (h : ∀ x, highTriangle T 1 x ≤ 2 * (1 / (1 : ℝ) + 1 / 3) + 1 / 300)
    {a b : ℝ} (hab : a ≤ b) (hd : b - a ≤ 1) :
    (∫ x in a..b, foldedZeroPower T x) ≤ (1 + (b - a)) * (267 / 100) := by
  let c := (a+b)/2
  have hn := folded_positive ht
  have hc := (shiftHat_cont 1 c).mul (folded_continuous T)
  have hp : 0 ≤ 1+(b-a) := by linarith
  have hh := h c
  rw [highTriangle_exact _ _ zero_lt_one] at hh
  calc
    _ ≤ ∫ x in a..b, (1+(b-a))*(shiftHat 1 c x * foldedZeroPower T x) := by
      apply intervalIntegral.integral_mono_on hab ((folded_continuous T).intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _)
      intro x hx
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (hn x)
      have hx' : |x-c| ≤ (b-a)/2 := by
        unfold c
        exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hw : 1-(b-a)/2 ≤ shiftHat 1 c x := by
        unfold shiftHat
        exact le_max_of_le_right (by rw [div_one]; linarith)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hp)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hd)]
    _ ≤ (1+(b-a))*(∫ x in c-1..c+1, shiftHat 1 c x * foldedZeroPower T x) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (extend_interval hc (fun x => mul_nonneg (le_max_left _ _) (hn x))
          (by unfold c; linarith) (by unfold c; linarith)) hp
    _ ≤ _ := by
      rw [shifted_integral _ _ zero_lt_one]
      exact mul_le_mul_of_nonneg_left (by linarith only [hh]) hp

private theorem unit_blocks {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (k : ℝ) + 1 ≤ ((k / m : ℕ) + 1 : ℝ) * m ∧ ((k / m : ℕ) + 2 : ℝ) * m ≤ k + 2 * (m : ℝ) := by
  have hd := Nat.mod_add_div k m
  have he := Nat.mod_lt k hm
  rw [Nat.mul_comm m] at hd
  constructor
  · rw [add_mul,one_mul]
    exact_mod_cast (show k+1 ≤ k/m*m+m by omega)
  rw [add_mul]
  exact_mod_cast (show k/m*m+2*m ≤ k+2*m by omega)

theorem testRow_fee (hRH : RiemannHypothesis) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ T : ℝ in atTop, ∀ (k : ℕ) (a : ℝ),
      2*testRow T (grid m) a k ≤ 267/100*(fee m k : ℝ) := by
  have hr := grid_pos hm
  have hm' : 0 < (m : ℝ) := by positivity
  have hmr : (m : ℝ)*grid m = 1 := by unfold grid; field_simp
  filter_upwards [translated_upper hRH zero_lt_one le_rfl (show (0 : ℝ) < 1/300 by norm_num),
    high_tiles_of_RH hRH zero_lt_one le_rfl (show (0 : ℝ) < 1/300 by norm_num),
    eventually_gt_atTop (1 : ℝ)] with T h₁ h₂ ht
  intro k a
  by_cases hk : k = 0
  · simp [hk,testRow,fee]
  have hb := testRow_inside ht hr a k
  have hlen : a-grid m ≤ a+k*grid m := by
    linarith [show 0 ≤ (k : ℝ)*grid m by positivity]
  have heq : (m : ℝ)*(a+k*grid m-(a-grid m)) = (k : ℝ)+1 := by
    rw [show a+k*grid m-(a-grid m) = grid m*((k : ℝ)+1) by ring,← mul_assoc,hmr,one_mul]
  have hs : (m : ℝ)*(2*grid m*testRow T (grid m) a k) = 2*testRow T (grid m) a k := by
    rw [← mul_assoc,mul_left_comm (m : ℝ),hmr, mul_one]
  rw [fee,if_neg hk]
  split_ifs with hkm
  · have hd : a+k*grid m-(a-grid m) ≤ 1 := by
      apply le_of_mul_le_mul_left _ hm'
      rw [heq,mul_one]
      exact_mod_cast Nat.succ_le_of_lt hkm
    have hc := mul_le_mul_of_nonneg_left (hb.trans (small_span ht h₁ hlen hd)) hm'.le
    push_cast
    linarith only [hc,heq,hs]
  obtain ⟨h₃,h₄⟩ := unit_blocks hm k
  have hv : a+k*grid m ≤ a-grid m+((k/m : ℕ)+1 : ℕ)*(1 : ℝ) := by
    push_cast
    apply le_of_mul_le_mul_left _ hm'
    linarith only [heq,h₃]
  have hc := hb.trans ((extend_interval (folded_continuous T) (folded_positive ht)
    le_rfl hv).trans (h₂ (a-grid m) (k/m+1)))
  push_cast at hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc hm'.le,hs,h₄]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.testRow_fee' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms testRow_fee

end RiemannResearch.Analysis.AnnularPairs
