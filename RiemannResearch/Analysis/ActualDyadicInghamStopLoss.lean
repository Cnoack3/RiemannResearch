import RiemannResearch.Analysis.ActualDyadicInghamOneLogBand
import RiemannResearch.Analysis.ActualBGSTBDyadicSignedLog
import RiemannResearch.Analysis.ActualBGSTBExcessIncrements
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The inner stop-loss increment on the dyadic Ingham grid

The signed Littlewood identity is used with both horizontal argument integrals.
The lower height is excluded, the upper height is included, and a zero at the
exterior abscissa belongs to the exterior. The grid tests the curved count
of rStation Paper 184, Theorem 1, <https://rstation.ai/problems/riemann_hypothesis/papers/184/v1>.
The equivalence identifies the uniform analytic estimate still needed.
-/

noncomputable section
open Complex Set Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand

/-- The clipped stop-loss increment below the exterior abscissa. The first
summand counts the plateau at full weight and the second keeps the open ramp. -/
def innerStep (S a s : ℝ) : ℝ :=
  (s-a) * bandCount S (2*S) s (edge S s) + rightLogExcessBandWindow S (2*S) a s

/-- Exact partition at the exterior abscissa, including ties at either strike. -/
theorem step_eq_inner_add_exterior {S a s : ℝ} (has : a ≤ s) (hb : s ≤ edge S s) :
    rightLogExcessWindow S (2*S) a - rightLogExcessWindow S (2*S) s =
      innerStep S a s + (s-a) * rightInclusiveWindow S (2*S) (edge S s) := by
  rw [rightLogExcessWindow_sub_exact _ _ _ _ has, ← bandCount_add_exterior S (2*S) hb]
  unfold innerStep
  ring

theorem innerStep_le_left_count {S a s : ℝ} (has : a ≤ s) (hb : s ≤ edge S s) :
    innerStep S a s ≤ (s-a) * rightInclusiveWindow S (2*S) a := by
  have h := (rightLogExcessWindow_sub_bounds S (2*S) a s has).2
  rw [step_eq_inner_add_exterior has hb] at h
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr has)
    (rightInclusiveWindow_nonneg _ _ _))).trans h

/-- The two horizontal arguments keep opposite signs. The exterior contribution
is subtracted explicitly before the contour is used to estimate the inner sum. -/
theorem innerStep_signed_contour {S a s : ℝ} (hS : 0 < S) (ha : 1 / 2 ≤ a)
    (has : a ≤ s) (hs : s ≤ 1) (hb : s ≤ edge S s)
    (hl : zetaRegularRectangle S (2 * S) a) (hr : zetaRegularRectangle S (2 * S) s) :
    ∃ B U : ℝ → ℂ, Continuous B ∧ Continuous U ∧
      (∀ x ∈ Icc a 2, Complex.exp (B x) = riemannZeta (zetaLinePoint x S)) ∧
      (∀ x ∈ Icc a 2, Complex.exp (U x) = riemannZeta (zetaLinePoint x (2*S))) ∧
      B 2 = Complex.log (riemannZeta (zetaLinePoint 2 S)) ∧
      U 2 = Complex.log (riemannZeta (zetaLinePoint 2 (2*S))) ∧
      2*Real.pi*innerStep S a s =
        zetaVerticalLog S (2*S) a - zetaVerticalLog S (2*S) s +
        (∫ x in a..s, (U x).im) - (∫ x in a..s, (B x).im) -
        2*Real.pi*((s-a)*rightInclusiveWindow S (2*S) (edge S s)) := by
  obtain ⟨B,U,hB,hU,hBe,hUe,hB2,hU2,h⟩ :=
    zeta_adjacent_signed_littlewood hS (by linarith : S ≤ 2*S) ha has (by linarith) hl hr
  refine ⟨B,U,hB,hU,hBe,hUe,hB2,hU2,?_⟩
  rw [step_eq_inner_add_exterior has hb, mul_add] at h
  linarith only [h]

def gridStrike (S : ℝ) (k : ℕ) : ℝ := 1/2 + (k:ℝ)/Real.log S

/-- The first two microscopic cells are already covered by the total count. -/
def GridInnerStopLoss : Prop :=
  ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ k : ℕ, 2 ≤ k →
    let s := gridStrike S k
    s < 1 → innerStep S (s-1/Real.log S) s ≤ D * S ^ exponent s

private theorem window_antitone (H T : ℝ) : Antitone (rightInclusiveWindow H T) := by
  intro a s has
  apply realSum_mono
  intro z _
  by_cases h : H < z.im ∧ s ≤ z.re
  · simp [h, has.trans h.2]
  · simp only [if_neg h]
    split_ifs <;> norm_num

private theorem grid_left {S : ℝ} (hL : 0 < Real.log S) {k : ℕ} (hk : 2 ≤ k) :
    1/2 < gridStrike S k - 1/Real.log S := by
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have := div_lt_div_of_pos_right hk' hL
  unfold gridStrike
  linarith

private theorem step_shift {S s : ℝ} (hS : 1 < S) (hs : s ≤ 1) :
    S ^ exponent (s-1/Real.log S) ≤ Real.exp 3 * S ^ exponent s := by
  have hL := Real.log_pos hS
  have he : 3*(s-(s-1/Real.log S))*Real.log S = 3 := by field_simp [hL.ne']; ring
  simpa only [he,exponent] using dyadicIngham_threshold_shift (v := s-1/Real.log S)
    hS.le (sub_le_self s (one_div_pos.mpr hL).le) hs

/-- A single bound over heights and integer strikes is equivalent to the
curved one-log count at every real threshold. -/
theorem oneLog_iff_gridInnerStopLoss : DyadicInghamOneLog ↔ GridInnerStopLoss := by
  constructor
  · rintro ⟨C,H,hC,hH,hcnt⟩
    refine ⟨C*Real.exp 3,max H (Real.exp 1),by positivity,hH.trans_le (le_max_left _ _),?_⟩
    intro S hS k hk
    dsimp only
    intro hs
    let s := gridStrike S k
    have hSH := (le_max_left H (Real.exp 1)).trans hS
    have h1 := hH.trans_le hSH
    have hL := Real.log_pos h1
    have hw := one_div_pos.mpr hL
    have ha := grid_left hL hk
    have has : s-1/Real.log S ≤ s := sub_le_self _ hw.le
    have hb := (edge_mem (((le_max_right H (Real.exp 1)).trans hS).trans
      (show S ≤ 2*S by linarith)) hs.le).1
    have hc := hcnt S hSH _ ⟨ha.le,has.trans_lt hs⟩
    change rightInclusiveWindow S (2*S) _ ≤ C*S ^ exponent (s-1/Real.log S)*Real.log S at hc
    calc
      innerStep S (s-1/Real.log S) s ≤ _ := innerStep_le_left_count has hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr has)
      _ = C*S ^ exponent (s-1/Real.log S) := by field_simp [hL.ne']; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (step_shift h1 hs.le) hC).trans_eq (by ring)
  · rintro ⟨D,H,hD,hH,hinner⟩
    obtain ⟨K,hK,hext⟩ := exists_exterior_one_log
    apply (oneLog_iff_band_above_fixed_depth 3).2
    refine ⟨(D+K)*Real.exp 3,max H (max 2 (Real.exp 1)),by positivity,
      hH.trans_le (le_max_left _ _),?_⟩
    intro S hS σ hσ hdeep
    have hSH := (le_max_left H (max 2 (Real.exp 1))).trans hS
    have hSE := (le_max_right H (max 2 (Real.exp 1))).trans hS
    have h1 := hH.trans_le hSH
    have hL := Real.log_pos h1
    have hT := ((le_max_right (2:ℝ) (Real.exp 1)).trans hSE).trans
      (show S ≤ 2*S by linarith)
    let y := (σ-1/2)*Real.log S
    let k := ⌊y⌋₊
    let s := gridStrike S k
    have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hσ.1) hL.le
    have hfloor : (k : ℝ) ≤ y := Nat.floor_le hy
    have hnext : y < (k : ℝ)+1 := Nat.lt_floor_add_one y
    have hk : 2 ≤ k := by
      apply Nat.le_floor
      change (2 : ℝ) ≤ (σ-1/2)*Real.log S
      linarith
    have hcoord : (s-1/2)*Real.log S = (k:ℝ) := by
      dsimp [s,gridStrike]
      field_simp [hL.ne']
      ring
    have hsσ : s ≤ σ := by
      apply le_of_mul_le_mul_right _ hL
      change _ ≤ (σ-1/2)*Real.log S at hfloor
      linarith only [hcoord,hfloor]
    have hgap : (σ-s)*Real.log S ≤ 1 := by
      change (σ-1/2)*Real.log S < _ at hnext
      linarith only [hnext,hcoord]
    have hs1 := hsσ.trans_lt hσ.2
    have ha := grid_left hL hk
    have has : s-1/Real.log S ≤ s := sub_le_self _ (one_div_pos.mpr hL).le
    have hs0 : 1/2 ≤ s := ha.le.trans has
    have hband := hinner S hSH k hk hs1
    have hlow : (s-(s-1/Real.log S))*bandCount S (2*S) s (edge S s) ≤
        D*S ^ exponent s :=
      (le_add_of_nonneg_right (rightLogExcessBandWindow_nonneg _ _ _ _)).trans hband
    have hbc : bandCount S (2*S) s (edge S s) ≤ D*S ^ exponent s*Real.log S := by
      have hh := mul_le_mul_of_nonneg_right hlow hL.le
      calc
        _ = ((s-(s-1/Real.log S))*bandCount S (2*S) s (edge S s))*Real.log S := by
          field_simp [hL.ne']; ring
        _ ≤ _ := hh
    have hc : rightInclusiveWindow S (2*S) s ≤ (D+K)*S ^ exponent s*Real.log S := by
      rw [← bandCount_add_exterior S (2*S) (edge_mem hT hs1.le).1]
      exact (add_le_add hbc (hext S hSE s ⟨hs0,hs1.le⟩)).trans_eq (by ring)
    have hprice := dyadicIngham_threshold_shift h1.le hsσ hσ.2.le
    have hexp : Real.exp (3*(σ-s)*Real.log S) ≤ Real.exp 3 :=
      Real.exp_le_exp.mpr (by linarith only [hgap])
    have hq : S ^ exponent s ≤ Real.exp 3 * S ^ exponent σ :=
      hprice.trans (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (by linarith) _))
    have hpart := bandCount_add_exterior S (2*S) (edge_mem hT hσ.2.le).1
    calc
      _ ≤ rightInclusiveWindow S (2*S) σ := by
        linarith only [hpart,rightInclusiveWindow_nonneg S (2*S) (edge S σ)]
      _ ≤ rightInclusiveWindow S (2*S) s := window_antitone _ _ hsσ
      _ ≤ _ := hc
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq (add_nonneg hD hK.le)) hL.le).trans_eq (by ring)

/-- An outward perturbation of the two vertical strikes. The horizontal
heights are moved to the right in height without adding or losing a zero. -/
structure GridContour (S s : ℝ) where
  bottom : ℝ
  top : ℝ
  left : ℝ
  right : ℝ
  bottom_mem : bottom ∈ Ioo S (S+1)
  top_mem : top ∈ Ioo (2*S) (2*S+1)
  bottom_cutoff : cutoff bottom = cutoff S
  top_cutoff : cutoff top = cutoff (2*S)
  left_mem : left ∈ Icc (1/2) (s-1/Real.log S)
  right_mem : right ∈ Icc s 2
  width_le : right-left ≤ 3/Real.log S
  regular_left : zetaRegularRectangle bottom top left
  regular_right : zetaRegularRectangle bottom top right

def GridContour.verticalDifference {S s : ℝ} (c : GridContour S s) : ℝ :=
  zetaVerticalLog c.bottom c.top c.left - zetaVerticalLog c.bottom c.top c.right

/-- Every interior grid cell admits a single regular dyadic rectangle with
two common heights, including when a zero lies at an original endpoint. -/
theorem exists_gridContour {S s : ℝ} (hS : 5 ≤ S)
    (ha : 1 / 2 < s - 1 / Real.log S) (hs : s < 1) : Nonempty (GridContour S s) := by
  classical
  let F : Set ℂ := ↑(cutoff (2*S+1))
  have hf : F.Finite := (cutoff (2*S+1)).finite_toSet
  obtain ⟨d,hd,hd1,hstable⟩ := exists_right_stable_zero_cutoff S
  obtain ⟨e,he,he1,hstable'⟩ := exists_right_stable_zero_cutoff (2*S)
  obtain ⟨H,hH,havoidH⟩ :=
    ((Ioo_infinite (show S < S+d by linarith)).sdiff (hf.image Complex.im)).nonempty
  obtain ⟨T,hT,havoidT⟩ :=
    ((Ioo_infinite (show 2*S < 2*S+e by linarith)).sdiff (hf.image Complex.im)).nonempty
  let h := 1/Real.log S
  have hh : 0 < h := one_div_pos.mpr (Real.log_pos (by linarith))
  have ha' : 1/2 < s-h := ha
  obtain ⟨l,hl,havoidl⟩ := ((Ioo_infinite
    (max_lt ha' (show s-2*h < s-h by linarith))).sdiff (hf.image Complex.re)).nonempty
  obtain ⟨r,hr,havoidr⟩ := ((Ioo_infinite
    (lt_min (show s < 2 by linarith) (show s < s+h by linarith))).sdiff
      (hf.image Complex.re)).nonempty
  have hl0 := (le_max_left (1/2:ℝ) (s-2*h)).trans hl.1.le
  have hr2 := hr.2.le.trans (min_le_left (2:ℝ) (s+h))
  have hHT : H ≤ T := by linarith [hH.2,hT.1]
  have hreg (v : ℝ) (hv : 1/2 ≤ v) (hv2 : v ≤ 2) (hav : v ∉ Complex.re '' F) :
      zetaRegularRectangle H T v := by
    intro z hborder hz
    have hm := (zetaLinePoint_mem_rectangle_iff hv2 hHT z).mp
      (rectangleBorder_subset_rectangle _ _ hborder)
    have hz1 : z.re < 1 := lt_of_not_ge (fun hw => riemannZeta_ne_zero_of_one_le_re hw hz)
    have hmem : z ∈ F := mem_cutoff.mpr ⟨⟨hz,by linarith [hm.1],hz1⟩,
      by linarith [hm.2.2.1,hH.1],by linarith [hm.2.2.2,hT.2]⟩
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff] at hborder
    rcases hborder with ((⟨_, heq⟩ | ⟨heq, _⟩) | ⟨_, heq⟩) | ⟨heq, _⟩
    · exact havoidH ⟨z,hmem,by simpa [zetaLinePoint] using heq⟩
    · exact hav ⟨z,hmem,by simpa [zetaLinePoint] using heq⟩
    · exact havoidT ⟨z,hmem,by simpa [zetaLinePoint] using heq⟩
    · have hz2 : z.re = 2 := by simpa [zetaLinePoint] using heq
      linarith
  refine ⟨⟨H,T,l,r,⟨hH.1,by linarith [hH.2]⟩,⟨hT.1,by linarith [hT.2]⟩,
    hstable H ⟨hH.1.le,hH.2⟩,hstable' T ⟨hT.1.le,hT.2⟩,
    ⟨hl0,hl.2.le⟩,⟨hr.1.le,hr2⟩,?_,hreg l hl0 (by linarith [hl.2]) havoidl,
    hreg r (by linarith [hr.1]) hr2 havoidr⟩⟩
  have hl2 := (le_max_right (1/2:ℝ) (s-2*h)).trans hl.1.le
  have hr1 := hr.2.le.trans (min_le_right (2:ℝ) (s+h))
  change r-l ≤ 3/Real.log S
  calc
    _ ≤ 3*h := by linarith
    _ = _ := by dsimp [h]; ring

private theorem GridContour.excess_eq {S s : ℝ} (c : GridContour S s) (hS : 5 ≤ S) (v : ℝ) :
    rightLogExcessWindow c.bottom c.top v = rightLogExcessWindow S (2*S) v := by
  have hHT : c.bottom ≤ c.top := by linarith [c.bottom_mem.2,c.top_mem.1]
  have heq {p q : ℝ} (h : cutoff p = cutoff q) :
      rightLogExcessWindow 0 p v = rightLogExcessWindow 0 q v := by
    unfold rightLogExcessWindow realSum
    rw [h]
  linarith only [rightLogExcessWindow_split_height hHT v,
    rightLogExcessWindow_split_height (by linarith : S ≤ 2*S) v,
    heq c.bottom_cutoff,heq c.top_cutoff]

/-- The sum of the two signed horizontal cap integrals costs an absolute
constant on every admissible rectangle, even at the right-hand end of the strip. -/
theorem exists_gridContour_error :
    ∃ B : ℝ, 0 < B ∧ ∀ S : ℝ, max 5 (Real.exp 1) ≤ S → ∀ s : ℝ,
      ∀ c : GridContour S s,
      |2*Real.pi*(rightLogExcessWindow S (2*S) c.left -
        rightLogExcessWindow S (2*S) c.right) - c.verticalDifference| ≤ B := by
  obtain ⟨C,hC,hbound⟩ := exists_zeta_adjacent_log_error
  refine ⟨9*C,by positivity,?_⟩
  intro S hS s c
  have h5 := (le_max_left (5:ℝ) (Real.exp 1)).trans hS
  have hL : 1 ≤ Real.log S := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right (5:ℝ) (Real.exp 1)).trans hS)
  have hLp : 0 < Real.log S := zero_lt_one.trans_le hL
  have hHT : c.bottom ≤ c.top := by linarith [c.bottom_mem.2,c.top_mem.1]
  have hlr := c.left_mem.2.trans ((sub_le_self s (one_div_pos.mpr hLp).le).trans c.right_mem.1)
  have he := hbound c.bottom c.top c.left c.right (by linarith [c.bottom_mem.1])
    hHT c.left_mem.1 hlr c.right_mem.2 c.regular_left c.regular_right
  rw [c.excess_eq h5, c.excess_eq h5] at he
  have htop : 0 < c.top := by linarith [c.top_mem.1]
  have hss : c.top ≤ S*S := by
    nlinarith only [c.top_mem.2,h5,sq_nonneg (S-2)]
  have hSp : 0 < S := by linarith only [h5]
  have hlog : Real.log c.top ≤ 2*Real.log S := by
    calc
      _ ≤ Real.log (S*S) := Real.log_le_log htop hss
      _ = _ := by rw [Real.log_mul hSp.ne' hSp.ne',two_mul]
  have ht1 : 1 ≤ c.top := by linarith only [c.top_mem.1,h5]
  have hnon : 0 ≤ 1 + Real.log c.top := by linarith only [Real.log_nonneg ht1]
  apply he.trans
  calc
    _ ≤ (3/Real.log S) * (C*(3*Real.log S)) := mul_le_mul c.width_le
      (mul_le_mul_of_nonneg_left (by linarith only [hlog,hL]) hC.le)
      (mul_nonneg hC.le hnon) (by positivity)
    _ = 9*C := by field_simp [hLp.ne']; ring

/-- A bound on the signed difference of two actual zeta vertical log integrals.
One choice of a regular rectangle per tested grid point suffices. -/
def GridSignedUpper : Prop :=
  ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ k : ℕ, 2 ≤ k →
    let s := gridStrike S k
    s < 1 → ∃ c : GridContour S s, c.verticalDifference ≤ D * S ^ exponent s

theorem oneLog_iff_gridSignedUpper : DyadicInghamOneLog ↔ GridSignedUpper := by
  obtain ⟨B,hB,hcap⟩ := exists_gridContour_error
  constructor
  · rintro ⟨C,H,hC,hH,hcount⟩
    refine ⟨2*Real.pi*(3*C*Real.exp 9)+B,max H (max 5 (Real.exp 1)), by positivity,
      hH.trans_le (le_max_left _ _),?_⟩
    intro S hS k hk
    dsimp only
    intro hs
    let s := gridStrike S k
    have hSH := (le_max_left H (max 5 (Real.exp 1))).trans hS
    have hSE := (le_max_right H (max 5 (Real.exp 1))).trans hS
    have h5 := (le_max_left (5:ℝ) (Real.exp 1)).trans hSE
    have h1 := hH.trans_le hSH
    have hL := Real.log_pos h1
    obtain ⟨c⟩ := exists_gridContour h5 (grid_left hL hk) hs
    refine ⟨c,?_⟩
    have hls : c.left ≤ s := c.left_mem.2.trans (sub_le_self _ (one_div_pos.mpr hL).le)
    have hlr := hls.trans c.right_mem.1
    have hc := hcount S hSH c.left ⟨c.left_mem.1,hls.trans_lt hs⟩
    change rightInclusiveWindow S (2*S) c.left ≤ C*S ^ exponent c.left*Real.log S at hc
    have hg : (s-c.left)*Real.log S ≤ 3 :=
      (le_div_iff₀ hL).mp ((sub_le_sub_right c.right_mem.1 _).trans c.width_le)
    have hq : S ^ exponent c.left ≤ Real.exp 9 * S ^ exponent s :=
      (dyadicIngham_threshold_shift h1.le hls hs.le).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith only [hg])) (Real.rpow_nonneg (by linarith) _))
    have hw := (rightLogExcessWindow_sub_bounds S (2*S) c.left c.right hlr).2
    have hmain : rightLogExcessWindow S (2*S) c.left - rightLogExcessWindow S (2*S) c.right ≤
        (3*C*Real.exp 9)*S ^ exponent s := by
      calc
        _ ≤ _ := hw
        _ ≤ (3/Real.log S)*(C*S ^ exponent c.left*Real.log S) :=
          mul_le_mul c.width_le hc (rightInclusiveWindow_nonneg _ _ _) (by positivity)
        _ = (3*C)*S ^ exponent c.left := by field_simp [hL.ne']
        _ ≤ _ := (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3*C)).trans_eq (by ring)
    have hq0 : 0 ≤ exponent s := div_nonneg (by linarith : 0 ≤ 3*(1-s)) (by linarith : 0 ≤ 2-s)
    have hp := Real.one_le_rpow h1.le hq0
    have herr := (abs_le.mp (hcap S hSE s c)).1
    nlinarith only [herr,mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2*Real.pi),
      mul_le_mul_of_nonneg_left hp hB.le]
  · rintro ⟨D,H,hD,hH,hV⟩
    apply oneLog_iff_gridInnerStopLoss.mpr
    refine ⟨(D+B)/(2*Real.pi),max H (max 5 (Real.exp 1)),by positivity,
      hH.trans_le (le_max_left _ _),?_⟩
    intro S hS k hk
    dsimp only
    intro hs
    let s := gridStrike S k
    let a := s-1/Real.log S
    have hSH := (le_max_left H (max 5 (Real.exp 1))).trans hS
    have hSE := (le_max_right H (max 5 (Real.exp 1))).trans hS
    have h1 := hH.trans_le hSH
    have hL := Real.log_pos h1
    have hT := ((le_max_right (5:ℝ) (Real.exp 1)).trans hSE).trans (show S ≤ 2*S by linarith)
    obtain ⟨c,hc⟩ := hV S hSH k hk hs
    have has : a ≤ s := sub_le_self _ (one_div_pos.mpr hL).le
    have hex := step_eq_inner_add_exterior has (edge_mem hT hs.le).1
    have hex0 := mul_nonneg (sub_nonneg.mpr has) (rightInclusiveWindow_nonneg S (2*S) (edge S s))
    have hmono (v w : ℝ) (h : v ≤ w) :
        rightLogExcessWindow S (2*S) w ≤ rightLogExcessWindow S (2*S) v := by
      have := (rightLogExcessWindow_sub_bounds S (2*S) v w h).1
      linarith only [this,mul_nonneg (sub_nonneg.mpr h) (rightInclusiveWindow_nonneg S (2*S) w)]
    have hi : innerStep S a s ≤
        rightLogExcessWindow S (2*S) c.left - rightLogExcessWindow S (2*S) c.right := by
      linarith only [hex,hex0,hmono _ _ c.left_mem.2,hmono _ _ c.right_mem.1]
    have hp := Real.one_le_rpow h1.le (show 0 ≤ exponent s from div_nonneg
      (by linarith : 0 ≤ 3*(1-s)) (by linarith : 0 ≤ 2-s))
    have hh := (abs_le.mp (hcap S hSE s c)).2
    change innerStep S a s ≤ (D+B)/(2*Real.pi) * S ^ exponent s
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*Real.pi)]
    nlinarith only [hh,hc,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*Real.pi),
      mul_le_mul_of_nonneg_left hp hB.le]

/-- The all-heights Ingham profile bounds the inner increment with its
actual left exponent. This estimate holds at every displacement. -/
theorem exists_innerStep_profile :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, max 2 (Real.exp 1) ≤ S →
      ∀ a ∈ Icc (1/2 : ℝ) 1, ∀ s ∈ Icc a 1,
      innerStep S a s ≤ (s-a) * (C * min ((2*S)*Real.log (2*S))
        ((2*S) ^ exponent a * Real.log (2*S) ^ (2 + exponent a))) := by
  obtain ⟨C,hC,hcount⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨C,hC,?_⟩
  intro S hS a ha s hs
  have h2 := (le_max_left (2:ℝ) (Real.exp 1)).trans hS
  have hT : S ≤ 2*S := by linarith
  apply (innerStep_le_left_count hs.1 (edge_mem
    (((le_max_right (2:ℝ) (Real.exp 1)).trans hS).trans hT) hs.2).1).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.1)
  rw [rightInclusiveWindow_eq_sub hT]
  exact (sub_le_self _ (rightInclusiveCount_nonneg S a)).trans
    (hcount (2*S) (h2.trans hT) a ha)

/-- The desired stop-loss scale at every bounded microscopic depth, with one
constant for all heights and an explicit price for increasing the depth. -/
theorem exists_innerStep_bounded_depth :
    ∃ C : ℝ, 0 < C ∧ ∀ A S s : ℝ, max 9 (Real.exp 1) ≤ S →
      1/2 ≤ s-1/Real.log S → s ≤ 1 → (s-1/2)*Real.log S ≤ A →
      innerStep S (s-1/Real.log S) s ≤ C*Real.exp (3*A)*S ^ exponent s := by
  obtain ⟨C,hC,hcount⟩ := exists_one_log_on_bounded_displacement
  refine ⟨4*C*Real.exp 3,by positivity,?_⟩
  intro A S s hS ha hs hA
  have h9 := (le_max_left (9:ℝ) (Real.exp 1)).trans hS
  have h1 : 1 < S := by linarith
  have hL := Real.log_pos h1
  have has : s-1/Real.log S ≤ s := sub_le_self _ (one_div_pos.mpr hL).le
  have hb := (edge_mem (((le_max_right (9:ℝ) (Real.exp 1)).trans hS).trans
    (show S ≤ 2*S by linarith)) hs).1
  have hc := hcount A S h9 _ ⟨ha,has.trans hs⟩
    ((mul_le_mul_of_nonneg_right (sub_le_sub_right has (1/2)) hL.le).trans hA)
  calc
    _ ≤ _ := innerStep_le_left_count has hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr has)
    _ = (4*C*Real.exp (3*A))*S ^ exponent (s-1/Real.log S) := by
      field_simp [hL.ne']
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (step_shift h1 hs)
      (by positivity : 0 ≤ 4*C*Real.exp (3*A))).trans_eq (by ring)

/-- Uniform unconditional grid estimate after shifting the curved exponent all
the way to the right strike. The surplus factor is log(S)^(1+q(s)). -/
theorem exists_innerStep_log_loss :
    ∃ K : ℝ, 0 < K ∧ ∀ S s : ℝ, max 5 (Real.exp 1) ≤ S →
      1/2 ≤ s-1/Real.log S → s ≤ 1 →
      innerStep S (s-1/Real.log S) s ≤
        K * S ^ exponent s * Real.log S ^ (1 + exponent s) := by
  obtain ⟨C,hC,hprofile⟩ := exists_innerStep_profile
  refine ⟨16*C*Real.exp 12,by positivity,?_⟩
  intro S s hS ha hs
  let L := Real.log S
  let U := Real.log (2*S)
  let P := (2*S)*U
  let a := s-1/L
  have h5 := (le_max_left (5:ℝ) (Real.exp 1)).trans hS
  have hSp : 0 < S := by linarith
  have hT : 0 < 2*S := by positivity
  have hL1 : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1)
      ((le_max_right (5:ℝ) (Real.exp 1)).trans hS)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLU : L ≤ U := Real.log_le_log hSp (by linarith)
  have hU := hL.trans_le hLU
  have hU2 : U ≤ 2*L := by
    dsimp [U,L]
    rw [Real.log_mul (by norm_num) hSp.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ S)]
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by linarith) (hL1.trans hLU)
  have hP0 := zero_le_one.trans hP1
  have hPl : Real.log P ≤ 4*L := by
    rw [show Real.log P = U + Real.log U from Real.log_mul hT.ne' hU.ne']
    linarith only [Real.log_le_sub_one_of_pos hU,hU2]
  have has : a ≤ s := sub_le_self _ (one_div_pos.mpr hL).le
  have hw : s-a = 1/L := by dsimp [a]; ring
  have hg : (s-a)*Real.log P ≤ 4 := by
    rw [hw,one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hL).mpr hPl
  have hshift : P ^ exponent a ≤ Real.exp 12 * P ^ exponent s :=
    (dyadicIngham_threshold_shift hP1 has hs).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [hg])) (Real.rpow_nonneg hP0 _))
  have hslo : 1/2 ≤ s := ha.trans has
  have hden : 0 < 2-s := by linarith
  have hq0 : 0 ≤ exponent s := div_nonneg (by linarith) hden.le
  have hq1 : exponent s ≤ 1 := (div_le_iff₀ hden).mpr (by linarith only [hslo])
  have hP : P ≤ (4*S)*L :=
    (mul_le_mul_of_nonneg_left hU2 hT.le).trans_eq (by ring)
  have h4 : (4:ℝ) ^ exponent s ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hq1
  have hPq : P ^ exponent s ≤ 4*S ^ exponent s*L ^ exponent s := by
    apply (Real.rpow_le_rpow hP0 hP hq0).trans
    rw [Real.mul_rpow (by positivity) hL.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hSp.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hSp.le _))
      (Real.rpow_nonneg hL.le _)
  have hright := hshift.trans (mul_le_mul_of_nonneg_left hPq (Real.exp_pos 12).le)
  have hsq : U^2/L ≤ 4*L := (div_le_iff₀ hL).mpr (by
    nlinarith only [mul_self_le_mul_self hU.le hU2])
  have heq : (2*S) ^ exponent a * U ^ (2+exponent a) = P ^ exponent a * U^2 := by
    rw [Real.rpow_add hU,Real.rpow_two,show P = (2*S)*U from rfl,Real.mul_rpow hT.le hU.le]
    ring
  have hprof := hprofile S (max_le (by linarith) ((le_max_right _ _).trans hS))
    a ⟨ha,has.trans hs⟩ s ⟨has,hs⟩
  apply hprof.trans
  calc
    _ ≤ (s-a)*(C*((2*S)^exponent a*U^(2+exponent a))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le) (sub_nonneg.mpr has)
    _ = (C*P ^ exponent a)*(U^2/L) := by rw [hw,heq]; ring
    _ ≤ (C*(Real.exp 12*(4*S ^ exponent s*L ^ exponent s)))*(4*L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hright hC.le) hsq
        (div_nonneg (sq_nonneg _) hL.le) (by positivity)
    _ = _ := by
      change _ = _ * L ^ (1+exponent s)
      rw [Real.rpow_add hL,Real.rpow_one]
      ring

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.oneLog_iff_gridSignedUpper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oneLog_iff_gridSignedUpper

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.exists_innerStep_log_loss' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_innerStep_log_loss

end RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand
