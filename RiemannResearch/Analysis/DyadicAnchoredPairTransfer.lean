/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From anchored dyadic pairs to cumulative GLSS counts

We split the full square of labels into the two subsquares and the two
rectangles across their common endpoint. We use the same physical width in
all four terms. In the local limit the endpoint rectangles are controlled by
two unit-interval counts. A dyadic induction controls the change of unfolding
scale, uniformly down to width zero. The sine input is exactly the anchored
second factorial hypothesis of DyadicAnchoredSinePairs.

The cumulative quantities are those of Goldston, Lee, Schettler and Suriajaya,
https://arxiv.org/abs/2503.15449, §§5–8. Here the tied-label mass is included
in the premise and the deduction uses no extra second-moment estimate.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicAnchoredSinePairs
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap

private theorem uniform_counts_of_pointwise (counts : ℝ → ℝ → ℝ)
    (hmono : ∀ T : ℝ, ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → counts T a ≤ counts T b)
    (h : ∀ q : ℝ, 0 ≤ q → Tendsto (fun T => counts T q) atTop (𝓝 (2*sineGapMass q)))
    (Q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc 0 Q, |counts T q - 2*sineGapMass q| ≤ ε := by
  let d := ε/4
  have hd : 0 < d := by dsimp [d]; positivity
  let x := fun k : ℕ => (k:ℝ)*d
  have hx (k : ℕ) : 0 ≤ x k := mul_nonneg (Nat.cast_nonneg _) hd.le
  have hg : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Finset.range (⌊Q/d⌋₊+2),
      |counts T (x k)-2*sineGapMass (x k)| < ε/2 := by
    apply (eventually_all_finset _).2
    intro k _
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (h (x k) (hx k))) _ (half_pos hε)
  filter_upwards [hg] with T ht
  intro q hq
  let k := ⌊q/d⌋₊
  have hk : k ≤ ⌊Q/d⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hq.2 hd.le)
  have h1 : x k ≤ q := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hq.1 hd.le))
  have h2 : q ≤ x (k+1) := by
    have ha := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (q/d))
    simpa [x,k] using ha.le
  have hstep : x (k+1) = x k + ε/4 := by simp [x,d,add_mul]
  have a := (abs_lt.mp (ht k (Finset.mem_range.mpr (by omega)))).1
  have b := (abs_lt.mp (ht (k+1) (Finset.mem_range.mpr (by omega)))).2
  have hlo := hmono T (hx k) h1
  have hhi := hmono T hq.1 h2
  have hu := (sineGapMass_increment_bounds h1).2
  have hv := (sineGapMass_increment_bounds h2).2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Pointwise fixed box limits give a uniform estimate on each bounded interval,
including zero, by monotonicity and a finite mesh. -/
theorem uniform_boxes_of_box_limits
    (h : ∀ q : ℝ, 0 ≤ q → Tendsto (fun T => boxMean T q) atTop (𝓝 (2*sineGapMass q)))
    (Q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc 0 Q, |boxMean T q - 2*sineGapMass q| ≤ ε :=
  uniform_counts_of_pointwise boxMean boxMean_mono h Q hε

/-- Unnormalized symmetric box at physical width w, with the self-pairs included. -/
def full (T w : ℝ) : ℝ := pairSum (cutoff T) (cutoff T) (box w)

/-- One of the two rectangles crossing the dyadic endpoint. -/
def cross (T w : ℝ) : ℝ := pairSum (cutoff T) (block T) (box w)

private theorem at_scale {L : ℝ} (hL : 0 < L) (w d : ℝ) : box (L*w) (L*d) = box w d := by
  simp only [box, abs_mul, abs_of_pos hL, mul_le_mul_iff_of_pos_left hL]

private theorem pairSum_nonneg (S U : Finset ℂ) (w : ℝ) : 0 ≤ pairSum S U (box w) := by
  unfold pairSum box
  apply Finset.sum_nonneg
  intro z _
  apply Finset.sum_nonneg
  intro y _
  split_ifs <;> positivity

private theorem full_bound (T w : ℝ) : full T w ≤ (Ncount 0 T:ℝ)^2 := by
  calc
    _ ≤ pairSum (cutoff T) (cutoff T) (fun _ => 1) :=
      pairSum_mono (fun d => by unfold box; split_ifs <;> norm_num)
    _ = _ := by rw [pairSum_const,mass_cutoff,pow_two]

private theorem pairSum_symm (S U : Finset ℂ) (w : ℝ) :
    pairSum S U (box w) = pairSum U S (box w) := by
  rw [← pairSum_neg U S (box w)]
  simp only [box,abs_neg]
  rfl

private theorem pairSum_union (A B S : Finset ℂ) (K : ℝ → ℝ) (hd : Disjoint A B) :
    pairSum (A ∪ B) S K = pairSum A S K + pairSum B S K := Finset.sum_union hd

private theorem pairSum_union_right (A B S : Finset ℂ) (K : ℝ → ℝ) (hd : Disjoint A B) :
    pairSum S (A ∪ B) K = pairSum S A K + pairSum S B K := by
  simp only [pairSum, Finset.sum_union hd,Finset.sum_add_distrib]

/-- The exact decomposition keeps all endpoint contributions. -/
theorem full_double {T w : ℝ} (hT : 1 < T) (hw : 0 ≤ w) (hm : 0 < mass (block T)) :
    full (2*T) w = full T w + mass (block T)*(1 + boxMean T (unfoldingScale T*w)) +
      2*cross T w := by
  let S := cutoff T
  let B := block T
  have hd : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    exact fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have he : cutoff (2*T) = S ∪ B := by
    ext z
    simp only [S,B,block,Finset.mem_union,Finset.mem_sdiff,mem_cutoff]
    constructor
    · intro hx
      by_cases h : z.im ≤ T
      · exact Or.inl ⟨hx.1,hx.2.1,h⟩
      · exact Or.inr ⟨hx,fun hu => h hu.2.2⟩
    · rintro (hx|hx)
      · exact ⟨hx.1,hx.2.1,by linarith [hx.2.2]⟩
      · exact hx.1
  have hb : mass B*(1+boxMean T (unfoldingScale T*w)) = pairSum B B (box w) := by
    unfold boxMean anchoredTest
    simp_rw [at_scale (scale_pos hT)]
    have hzero : box (unfoldingScale T*w) 0 = 1 := by simp [box,mul_nonneg (scale_pos hT).le hw]
    rw [hzero]
    dsimp only [B]
    field_simp [hm.ne']
    ring
  rw [hb,full,he,pairSum_union _ _ _ _ hd,pairSum_union_right _ _ _ _ hd,
    pairSum_union_right _ _ _ _ hd,pairSum_symm B S]
  change _ = pairSum S S _ + pairSum B B _ + 2 * pairSum S B _
  ring

/-- Each endpoint of a crossing pair at distance ≤ 1 lies in its own unit interval. -/
theorem cross_bound {T w : ℝ} (hT : 1 ≤ T) (hw : w ≤ 1) :
    cross T w ≤ (Ncount (T-1) T:ℝ) * (Ncount T (T+1):ℝ) := by
  let S := cutoff T \ cutoff (T-1)
  let B := cutoff (T+1) \ cutoff T
  have hs : S ⊆ cutoff T := Finset.sdiff_subset
  have hb : B ⊆ block T := by
    intro y hy
    obtain ⟨⟨hz,hp,hu⟩,hn⟩ := (Finset.mem_sdiff.mp hy).imp_left mem_cutoff.mp
    exact Finset.mem_sdiff.mpr ⟨mem_cutoff.mpr ⟨hz,hp,by linarith⟩,hn⟩
  let f := fun p : ℂ × ℂ => (zeroMult p.1:ℝ) * zeroMult p.2 * box w (p.2.im-p.1.im)
  have he : pairSum S B (box w) = cross T w := by
    have hg : (∑ p ∈ S ×ˢ B, f p) = ∑ p ∈ (cutoff T) ×ˢ (block T), f p := by
      apply Finset.sum_subset
      · exact fun _ hp => Finset.mem_product.mpr
          ⟨hs (Finset.mem_product.mp hp).1,hb (Finset.mem_product.mp hp).2⟩
      rintro ⟨x,y⟩ hp hn
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      obtain ⟨hy',hn'⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hy'
      have hu : T < y.im := lt_of_not_ge (fun hh => hn' (mem_cutoff.mpr ⟨hz,hp,hh⟩))
      have hx' := (mem_cutoff.mp hx).2.2
      have hfar : ¬|y.im-x.im| ≤ w := by
        intro hf
        have hv := (le_abs_self _).trans (hf.trans hw)
        apply hn
        refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,?_⟩,Finset.mem_sdiff.mpr
          ⟨mem_cutoff.mpr ⟨hz,hp,by linarith⟩,hn'⟩⟩
        intro hc
        have ha := (mem_cutoff.mp hc).2.2
        linarith
      simp [f,box,hfar]
    rw [Finset.sum_product, Finset.sum_product] at hg
    exact hg
  rw [← he,← mass_sdiff (s:=T-1) (by linarith) (by linarith),
    ← mass_sdiff (s:=T) (by linarith) (by linarith), ← pairSum_const]
  apply pairSum_mono
  intro d
  unfold box
  split_ifs <;> norm_num


private theorem n_intensity : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/(T*unfoldingScale T))
    atTop (𝓝 1) := by
  simpa only [unfoldingScale,mul_div_assoc] using tendsto_count_div_mainTerm

private theorem n_grow : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [n_intensity.eventually_const_lt (show (1/2:ℝ)<1 by norm_num),
    scale_grow.eventually_ge_atTop 2, eventually_gt_atTop (0:ℝ),eventually_ge_atTop b]
    with T hn hl ht hb
  have he := (lt_div_iff₀ (mul_pos ht (by linarith))).mp hn
  nlinarith

private theorem n_add {T : ℝ} (hT : 0 ≤ T) :
    (Ncount 0 (2*T):ℝ) = Ncount 0 T + mass (block T) := by
  rw [block_mass hT, Ncount_add (a:=0) (b:=T) hT (by linarith), Nat.cast_add]

private theorem n_ratio : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/mass (block T)) atTop (𝓝 1) := by
  have ht := n_intensity.div anchor_intensity_one one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos] with T hT hM
  have hL := scale_pos hT
  change (_ / (T*unfoldingScale T)) / (_ / (T*unfoldingScale T)) = _
  field_simp

private theorem double_grow : Tendsto (fun T:ℝ => 2*T) atTop atTop :=
  tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b/2)).mono fun _ ht => by linarith)

private theorem local_log {T : ℝ} (ht : 3 ≤ T) : Real.log (T+3) ≤ 2 * Real.log T := by
  rw [two_mul,← Real.log_mul (by linarith : T ≠ 0) (by linarith : T ≠ 0)]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem eventually_cross_ratio_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ w ≤ 1,
      cross T w / mass (block T) ≤ C * (Real.log T/T) := by
  obtain ⟨A,hA,hb⟩ := local_zero_count
  refine ⟨16*Real.pi*A^2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    anchor_intensity_one.eventually_const_lt (show (1/2:ℝ)<1 by norm_num),block_mass_pos]
    with T ht hm hm0
  have ht' : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have h₁ := hb (T-1)
  have h₂ := hb T
  rw [sub_add_cancel,abs_of_nonneg (by linarith : 0 ≤ T-1)] at h₁
  rw [abs_of_pos ht'] at h₂
  have hx : Real.log (T-1+3) ≤ 2*Real.log T :=
    (Real.log_le_log (by linarith) (by linarith : T-1+3 ≤ T+3)).trans (local_log ht)
  have hy := local_log ht
  have hh := mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left hx (by linarith)))
    (h₂.trans (mul_le_mul_of_nonneg_left hy (by linarith))) (Nat.cast_nonneg _) (by positivity)
  have hn : (1/2:ℝ)*(T*unfoldingScale T) ≤ mass (block T) :=
    (le_div_iff₀ (mul_pos ht' (scale_pos (by linarith)))).mp hm.le
  intro w hw
  apply (div_le_iff₀ hm0).mpr
  calc
    _ ≤ (A*(2*Real.log T))*(A*(2*Real.log T)) := (cross_bound (by linarith) hw).trans hh
    _ = (16*Real.pi*A^2*(Real.log T/T))*((1/2)*(T*unfoldingScale T)) := by
      unfold unfoldingScale
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

private theorem scale_double {T : ℝ} (ht : 0 < T) :
    unfoldingScale (2*T) = unfoldingScale T + unfoldingScale 2 := by
  simp only [unfoldingScale,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ht.ne']
  ring

private theorem cross_zero (T : ℝ) : cross T 0 = 0 := by
  classical
  unfold cross pairSum
  refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun y hy => ?_
  have hzT : z.im ≤ T := (mem_cutoff.mp hz).2.2
  obtain ⟨hy₂,hy₁⟩ := Finset.mem_sdiff.mp hy
  have hyT : T < y.im := lt_of_not_ge fun h =>
    hy₁ (mem_cutoff.mpr ⟨(mem_cutoff.mp hy₂).1,(mem_cutoff.mp hy₂).2.1,h⟩)
  have hd : 0 < |y.im-z.im| := abs_pos.mpr (sub_pos.mpr (hzT.trans_lt hyT)).ne'
  simp [box,not_le.mpr hd]

/-- The self and equal-ordinate pairs in either prefix can be subtracted before
normalization. Crossing pairs always have strictly different ordinates. -/
private theorem full_sub_ties_double (a : ℝ) {T w : ℝ}
    (hT : 1 < T) (hw : 0 ≤ w) (hm : 0 < mass (block T)) :
    full (2*T) w - a*full (2*T) 0 =
      (full T w - a*full T 0) +
        mass (block T)*(1-a+boxMean T (unfoldingScale T*w)-a*tieMean T) + 2*cross T w := by
  have hzero := full_double hT (w:=0) le_rfl hm
  simp only [mul_zero, boxMean_zero, cross_zero, add_zero] at hzero
  rw [full_double hT hw hm,hzero]
  ring

private def model (a q : ℝ) : ℝ := 1-a+2*sineGapMass q

private theorem model_bounds {a q : ℝ} (ha : a ∈ Icc 0 1) (hq : 0 ≤ q) :
    0 ≤ model a q ∧ model a q ≤ 1+2*q := by
  have h := sineGapMass_increment_bounds hq
  rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at h
  unfold model
  constructor <;> linarith [h.1,h.2,ha.1,ha.2]

private def err (a T w : ℝ) : ℝ :=
  full T w - a*full T 0 - (Ncount 0 T:ℝ)*model a (unfoldingScale T*w)

private theorem step {a Q ε : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc 0 Q,
      |boxMean T q - a*tieMean T - 2*sineGapMass q| ≤ η) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ w : ℝ, 0 ≤ w → unfoldingScale (2*T)*w ≤ Q →
      |err a (2*T) w| ≤ |err a T w| + ε*mass (block T) := by
  obtain ⟨C,hC,hb⟩ := eventually_cross_ratio_bound
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul C
  rw [mul_zero] at hl
  have hl2 := scale_pos (T:=2) (by norm_num)
  filter_upwards [h _ (half_pos hε),hb,
    hl.eventually_lt_const (by positivity : 0 < ε/4),
    n_ratio.eventually_lt_const (by norm_num : (1:ℝ)<2),block_mass_pos,
    eventually_gt_atTop (1:ℝ), scale_grow.eventually_ge_atTop Q,
    scale_grow.eventually_ge_atTop (12*unfoldingScale 2*Q/ε)]
    with T hbox hc hsmall hn hm ht hlarge htol
  intro w hw hmax
  have ht0 := zero_lt_one.trans ht
  have hL := scale_pos ht
  let x := unfoldingScale T*w
  let y := unfoldingScale (2*T)*w
  have hxy : y = x + unfoldingScale 2*w := by dsimp [x,y]; rw [scale_double ht0]; ring
  have hx : 0 ≤ x := mul_nonneg hL.le hw
  have hle : x ≤ y := by linarith [mul_nonneg hl2.le hw]
  have hxq : x ≤ Q := hle.trans hmax
  have hw₁ : w ≤ 1 := (mul_le_mul_iff_of_pos_left hL).mp (by simpa [x] using hxq.trans hlarge)
  have hgap : 12*(y-x) ≤ ε := by
    have hbound := (div_le_iff₀ hε).mp htol
    have hu := mul_le_mul_of_nonneg_left hxq (by positivity : 0 ≤ 12*unfoldingScale 2)
    apply (mul_le_mul_iff_of_pos_left hL).mp
    rw [hxy]
    dsimp only [x] at hu
    nlinarith only [hbound,hu]
  have hmodel := sineGapMass_increment_bounds hle
  have had := n_add ht0.le
  have hn₁ : (Ncount 0 (2*T):ℝ) ≤ 3*mass (block T) := by
    linarith only [(div_le_iff₀ hm).mp hn.le,had]
  have hg := mul_le_mul hn₁ (show 2*(sineGapMass y-sineGapMass x) ≤ ε/6 by linarith [hmodel.2])
    (by linarith [hmodel.1]) (by positivity)
  have hg0 := mul_nonneg (show (0:ℝ) ≤ Ncount 0 (2*T) by positivity) hmodel.1
  have hcp : 0 ≤ cross T w := pairSum_nonneg _ _ _
  have hcs := (div_le_iff₀ hm).mp ((hc w hw₁).trans hsmall.le)
  have he := full_sub_ties_double a ht hw hm
  have h₁ := (abs_le.mp (hbox x ⟨hx,hxq⟩))
  have hu := mul_le_mul_of_nonneg_left h₁.2 hm.le
  have hv := mul_le_mul_of_nonneg_left h₁.1 hm.le
  have heq : err a (2*T) w - err a T w =
      mass (block T)*(boxMean T x-a*tieMean T-2*sineGapMass x) + 2*cross T w -
        (Ncount 0 (2*T):ℝ)*(2*(sineGapMass y-sineGapMass x)) := by
    unfold err model
    rw [he,had]
    dsimp only [x,y]
    ring
  have hinc : |err a (2*T) w-err a T w| ≤ ε*mass (block T) :=
    abs_le.mpr ⟨by linarith only [heq,hg,hcp,hv],by linarith only [heq,hg0,hcs,hu]⟩
  linarith only [abs_sub_abs_le_abs_sub (err a (2*T) w) (err a T w),hinc]

/-- Sum the step estimates at the same physical width, down to a bounded initial prefix. -/
private theorem accumulated {a Q ε : ℝ} (ha : a ∈ Icc 0 1)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc 0 Q,
      |boxMean T q - a*tieMean T - 2*sineGapMass q| ≤ η) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ T : ℝ in atTop, ∀ w : ℝ, 0 ≤ w → unfoldingScale T*w ≤ Q →
      |err a T w| ≤ K + ε*(Ncount 0 T:ℝ) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (step (Q:=Q) h hε)
  let A := max 2 B
  have hA : 2 ≤ A := le_max_left _ _
  let M : ℝ := Ncount 0 (2*A)
  let K := M^2 + M*(1+2*Q)
  have hr (n : ℕ) (T : ℝ) (ht : A ≤ T) (hn : T ≤ (n:ℝ)) (w : ℝ) (hw : 0 ≤ w)
      (hmax : unfoldingScale T*w ≤ Q) : |err a T w| ≤ K + ε*(Ncount 0 T:ℝ) := by
    induction n generalizing T with
    | zero => simp only [Nat.cast_zero] at hn; linarith
    | succ n ih =>
      by_cases hu : T ≤ 2*A
      · have hm : (Ncount 0 T : ℝ) ≤ M := Nat.cast_le.mpr (Ncount_mono le_rfl hu)
        have hl := scale_pos (by linarith : 1 < T)
        obtain ⟨hlo,hhi⟩ := model_bounds ha (mul_nonneg hl.le hw)
        have hp := mul_le_mul hm (show model a (unfoldingScale T*w) ≤ 1+2*Q by linarith)
          hlo (by positivity)
        have hf := (full_bound T w).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
        have hf₀ : 0 ≤ full T 0 := pairSum_nonneg _ _ _
        have hw₀ : full T 0 ≤ full T w := by
          unfold full
          exact pairSum_mono (fun d => by unfold box; split_ifs <;> linarith)
        have hn₀ : 0 ≤ full T w - a*full T 0 := by
          linarith [mul_le_of_le_one_left hf₀ ha.2]
        have hn₁ : full T w - a*full T 0 ≤ M^2 := by
          linarith [mul_nonneg ha.1 hf₀]
        have hp0 := mul_nonneg (show (0:ℝ) ≤ Ncount 0 T by positivity) hlo
        have hb0 : 0 ≤ ε*(Ncount 0 T:ℝ) := by positivity
        unfold err
        dsimp only [K]
        exact abs_le.mpr ⟨by linarith only [hn₀,hn₁,hp,hb0],by linarith only [hn₁,hp,hp0,hb0]⟩
      · have hh : A ≤ T/2 := by linarith
        have hhalf : T/2 ≤ (n:ℝ) := by push_cast at hn; linarith
        have hd : 2*(T/2)=T := by ring
        have hs := hB (T/2) ((le_max_right _ _).trans hh)
        rw [hd] at hs
        have ha := n_add (by linarith : 0 ≤ T/2)
        rw [hd] at ha
        have hl : unfoldingScale (T/2) ≤ unfoldingScale T :=
          div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) (by positivity)
        have hprev := ih (T/2) hh hhalf ((mul_le_mul_of_nonneg_right hl hw).trans hmax)
        rw [ha]
        linarith only [hs w hw hmax,hprev]
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop A] with T ht
  obtain ⟨n,hn⟩ := exists_nat_gt T
  exact hr n T ht hn.le

private theorem cumulative_box_sub_ties_limit_of_uniform {a q : ℝ}
    (ha : a ∈ Icc 0 1) (hq : 0 ≤ q)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc 0 q,
      |boxMean T u - a*tieMean T - 2*sineGapMass u| ≤ η) :
    Tendsto (fun T : ℝ => (full T (q/unfoldingScale T)-a*full T 0) / (Ncount 0 T:ℝ))
      atTop (𝓝 (model a q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := accumulated (Q:=q) ha h (half_pos hε)
  filter_upwards [hK, n_grow.eventually_gt_atTop 0,
    n_grow.eventually_gt_atTop (K/(ε/2)),eventually_gt_atTop (1:ℝ)] with T hb hn hs ht
  have hL := scale_pos ht
  let w := q/unfoldingScale T
  have he : unfoldingScale T*w=q := by dsimp [w]; field_simp
  have hb' := hb w (div_nonneg hq hL.le) he.le
  have hh := (div_lt_iff₀ (half_pos hε)).mp hs
  rw [Real.dist_eq]
  have hval : (full T w-a*full T 0) / (Ncount 0 T:ℝ) - model a q =
      err a T w / (Ncount 0 T:ℝ) := by
    rw [err,he]
    field_simp
  rw [hval,abs_div,abs_of_pos hn,div_lt_iff₀ hn]
  linarith only [hb',hh]

/-- To transfer the cumulative box at q, only dyadic widths from zero through q
are required. At q=0 this uses just the tied-label statistic. -/
theorem cumulative_box_limit_of_uniform {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc 0 q,
      |boxMean T u - 2*sineGapMass u| ≤ η) :
    Tendsto (fun T : ℝ => full T (q/unfoldingScale T) / (Ncount 0 T:ℝ))
      atTop (𝓝 (1+2*sineGapMass q)) := by
  have ha : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  exact (by simpa only [zero_mul,sub_zero,model] using
    cumulative_box_sub_ties_limit_of_uniform ha hq (by simpa only [zero_mul,sub_zero] using h))

theorem cumulative_box_limit (h : DyadicGUE2) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => full T (q/unfoldingScale T) / (Ncount 0 T:ℝ))
      atTop (𝓝 (1+2*sineGapMass q)) :=
  cumulative_box_limit_of_uniform hq (fun _ hη =>
    uniform_boxes_of_box_limits (fun _ hu => boxMean_tendsto h hu) q hη)

private theorem sum_copies (T : ℝ) (k : ℝ → ℝ) :
    pairSum (cutoff T) (cutoff T) k =
      ∑ i : Copies T, ∑ j : Copies T, k (copyOrdinate T j-copyOrdinate T i) := by
  calc
    _ = realSum T (fun z => realSum T (fun y => k (y.im-z.im))) := by
      simp only [pairSum,realSum, Finset.mul_sum,mul_assoc]
    _ = _ := by simp only [realSum_eq_copies,copyOrdinate]

theorem full_zero (T : ℝ) : full T 0 = actualCollision T := by
  unfold full
  rw [sum_copies]
  simp only [box,abs_nonpos_iff,sub_eq_zero,actualCollision,
    OrdinateCollisionCertificate.occurrenceCollision,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]
  exact Finset.sum_comm

theorem collision_ratio_tendsto_one (h : DyadicGUE2) :
    Tendsto (fun T : ℝ => (actualCollision T:ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) := by
  simpa [sineGapMass,full_zero] using cumulative_box_limit h (le_refl 0)

theorem glss_of_dyadicGUE2 (h : DyadicGUE2) : GLSSCountAsymptotics := by
  apply glss_counts_of_horizontal_multiplicity
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun T : ℝ => (∑ t ∈ actualOrdinateSupport T,
    (actualOrdinateMultiplicity T t:ℝ)^2) / (Ncount 0 T:ℝ)) atTop (𝓝 1)
  simpa only [actualCollision_eq_sum_multiplicity_sq,Nat.cast_sum,Nat.cast_pow] using
    collision_ratio_tendsto_one h

/-- Exact comparison with the two orientations of the original positive PCC statistic. -/
theorem cumulative_box_eq {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) :
    full T (q/unfoldingScale T) = (actualCollision T:ℝ) +
      2*(T*unfoldingScale T)*positiveGapMass T q := by
  let L := unfoldingScale T
  let S := cutoff T
  have hL : 0 < L := scale_pos ht
  have he (d : ℝ) : box (q/L) d = box q (L*d) := by
    simp only [box,abs_mul,abs_of_pos hL,le_div_iff₀ hL,mul_comm |d|]
  have hz : (fun d => if L*d = 0 then (1:ℝ) else 0) = box 0 := by
    funext d
    simp [box,hL.ne']
  have hp : pairSum S S (fun d => if 0 < L*d ∧ L*d ≤ q then 1 else 0) =
      (T*L)*positiveGapMass T q := by
    rw [sum_copies]
    have hmain : T*Real.log T/(2*Real.pi)=T*L := mul_div_assoc _ _ _
    unfold positiveGapMass
    rw [hmain, mul_div_cancel₀ _ (mul_pos (zero_lt_one.trans ht) hL).ne']
    rfl
  change pairSum S S (box (q/L)) = _
  rw [funext he,box_sum_split _ _ hq,hz,hp,← full_zero]
  dsimp only [full,S,L]
  ring

/-- The fixed-width dyadic closed boxes include tied pairs. Their sine limits
give the repository's cumulative strict-positive PCC. -/
theorem positiveGapPCC_of_box_limits
    (h : ∀ q : ℝ, 0 ≤ q → Tendsto (fun T => boxMean T q) atTop (𝓝 (2*sineGapMass q))) :
    PositiveGapPCC := by
  have hc {q : ℝ} (hq : 0 ≤ q) := cumulative_box_limit_of_uniform hq
    (fun _ hη => uniform_boxes_of_box_limits h q hη)
  have h0 : Tendsto (fun T : ℝ => (actualCollision T : ℝ)/(Ncount 0 T : ℝ))
      atTop (𝓝 1) := by simpa [sineGapMass,full_zero] using hc (le_refl 0)
  apply positiveGapPCC_of_pointwise
  intro q hq
  have hl := (((hc hq.le).sub h0).mul
    n_intensity).div_const 2
  rw [show ((1+2*sineGapMass q-1)*1)/2=sineGapMass q by ring] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),n_grow.eventually_gt_atTop 0] with T ht hn
  rw [cumulative_box_eq ht hq.le]
  have hL := scale_pos ht
  field_simp
  ring

private theorem forward_count_mono (T : ℝ) : Monotone (forwardMean T) := by
  intro a b hab
  simp only [forwardMean, anchoredTest, lt_self_iff_false, false_and, ite_false, mul_zero, sub_zero]
  apply div_le_div_of_nonneg_right _ (mass_nonneg _)
  apply pairSum_mono
  intro d
  by_cases hd : 0 < unfoldingScale T*d ∧ unfoldingScale T*d ≤ a
  · rw [if_pos hd,if_pos ⟨hd.1,hd.2.trans hab⟩]
  · rw [if_neg hd]
    split_ifs <;> norm_num

private theorem forward_limit_of_rational
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun T => forwardMean T q) atTop (𝓝 (sineGapMass q)))
    (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun T => forwardMean T q) atTop (𝓝 (sineGapMass q)) := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · have hzero (T : ℝ) : forwardMean T 0 = 0 := by
      have he := boxMean_eq_ties_add_twice_forward T (q:=0) le_rfl
      rw [boxMean_zero] at he
      linarith only [he]
    simp [hzero,sineGapMass]
  · apply tendsto_order.2
    constructor
    · intro l hl
      obtain ⟨a,ha,haq⟩ := exists_rat_btwn
        (show max 0 (q-(sineGapMass q-l)) < q from max_lt hq (by linarith only [hl]))
      have ha₀ := (le_max_left _ _).trans_lt ha
      have hl' : l < sineGapMass a := by
        linarith only [(sineGapMass_increment_bounds haq.le).2,(le_max_right _ _).trans_lt ha]
      filter_upwards [(h a (by exact_mod_cast ha₀)).eventually_const_lt hl'] with T ht
      exact ht.trans_le (forward_count_mono T haq.le)
    · intro u hu
      obtain ⟨b,hqb,hb⟩ := exists_rat_btwn (show q < q+(u-sineGapMass q) by linarith only [hu])
      have hbu : sineGapMass b < u := by linarith only [(sineGapMass_increment_bounds hqb.le).2,hb]
      have hb₀ := hq.trans hqb
      filter_upwards [(h b (by exact_mod_cast hb₀)).eventually_lt_const hbu] with T ht
      exact (forward_count_mono T hqb.le).trans_lt ht

/-- The strictly positive dyadic pair limits imply ordinary cumulative PCC.
Equal-ordinate pairs are subtracted before the dyadic summation. -/
theorem positiveGapPCC_of_dyadic_rational_forward_limits
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun T => forwardMean T q) atTop (𝓝 (sineGapMass q))) :
    PositiveGapPCC := by
  have hf (q : ℝ) (hq : 0 ≤ q) :
      Tendsto (fun T => 2*forwardMean T q) atTop (𝓝 (2*sineGapMass q)) :=
    (forward_limit_of_rational h q hq).const_mul 2
  have hm (T : ℝ) {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) :
      2*forwardMean T a ≤ 2*forwardMean T b := by
    exact mul_le_mul_of_nonneg_left (forward_count_mono T hab) (by norm_num)
  apply positiveGapPCC_of_pointwise
  intro q hq
  have he (T u : ℝ) (hu : 0 ≤ u) :
      boxMean T u - 1*tieMean T = 2*forwardMean T u := by
    rw [boxMean_eq_ties_add_twice_forward T hu]
    ring
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hc := cumulative_box_sub_ties_limit_of_uniform h1 hq.le (fun ε hε => by
    filter_upwards [uniform_counts_of_pointwise (fun T u => 2*forwardMean T u) hm hf q hε]
      with T ht
    intro u hu
    rw [he T u hu.1]
    exact ht u hu)
  have hl := (hc.mul n_intensity).div_const 2
  rw [show (model 1 q*1)/2 = sineGapMass q by unfold model; ring] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),n_grow.eventually_gt_atTop 0] with T ht hn
  rw [cumulative_box_eq ht hq.le,full_zero]
  have hL := scale_pos ht
  field_simp
  ring


private theorem moving_positive_gap_limit (h : PositiveGapPCC)
    {height width : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hheight : Tendsto height atTop atTop) (hwidth : Tendsto width atTop (𝓝 q)) :
    Tendsto (fun T => positiveGapMass (height T) (width T)) atTop (𝓝 (sineGapMass q)) := by
  have hnear : ∀ᶠ T : ℝ in atTop, width T ∈ Icc (q/2) (2*q) := by
    filter_upwards [hwidth.eventually_const_lt (show q/2 < q by linarith),
      hwidth.eventually_lt_const (show q < 2*q by linarith)] with T ha hb
    exact ⟨ha.le,hb.le⟩
  have herror :
      Tendsto (fun T => positiveGapMass (height T) (width T) - sineGapMass (width T))
        atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hlocal := hheight.eventually
      (h (q/2) (2*q) (half_pos hq) (by linarith) (ε/2) (half_pos hε))
    filter_upwards [hlocal,hnear] with T ht hn
    rw [Real.dist_eq,sub_zero]
    exact (ht _ hn).trans_lt (half_lt_self hε)
  have hmodel : Tendsto (fun T => sineGapMass (width T)) atTop (𝓝 (sineGapMass q)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hwidth ε hε] with T ht
    rw [Real.dist_eq] at ht ⊢
    have hb : |sineGapMass (width T)-sineGapMass q| ≤ |width T-q| := by
      rcases le_total q (width T) with hq' | hq'
      · obtain ⟨hn,hp⟩ := sineGapMass_increment_bounds hq'
        rw [abs_of_nonneg hn,abs_of_nonneg (sub_nonneg.mpr hq')]
        exact hp
      · obtain ⟨hn,hp⟩ := sineGapMass_increment_bounds hq'
        have hbar : sineGapMass (width T) - sineGapMass q ≤ 0 := by linarith only [hn]
        rw [abs_of_nonpos hbar,abs_of_nonpos (sub_nonpos.mpr hq')]
        linarith only [hp]
    exact hb.trans_lt ht
  simpa only [sub_add_cancel,zero_add] using herror.add hmodel

/-- Cumulative PCC implies the strictly positive dyadic limit by subtracting the
two prefixes at the same physical width and removing the crossing pairs. -/
theorem dyadic_forward_limit_of_positiveGapPCC (h : PositiveGapPCC)
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T => forwardMean T q) atTop (𝓝 (sineGapMass q)) := by
  let w := fun T : ℝ => q/unfoldingScale T
  let adjusted := fun T : ℝ => unfoldingScale (2*T)*w T
  have hw : Tendsto w atTop (𝓝 0) := scale_grow.const_div_atTop q
  have hadj : Tendsto adjusted atTop (𝓝 q) := by
    have hd := (tendsto_const_nhds (x:=q)).add (hw.const_mul (unfoldingScale 2))
    rw [mul_zero,add_zero] at hd
    apply hd.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    dsimp only [adjusted,w]
    rw [scale_double (zero_lt_one.trans ht)]
    field_simp [(scale_pos ht).ne'] <;> ring
  have hp₁ : Tendsto (fun T : ℝ => positiveGapMass T q) atTop (𝓝 (sineGapMass q)) :=
    moving_positive_gap_limit h hq tendsto_id tendsto_const_nhds
  have hp₂ := moving_positive_gap_limit h hq double_grow hadj
  have hn₁ : Tendsto (fun T : ℝ => (T*unfoldingScale T)/mass (block T)) atTop (𝓝 1) := by
    have hn := (tendsto_const_nhds (x:=(1:ℝ))).div anchor_intensity_one one_ne_zero
    rw [div_one] at hn
    apply hn.congr'
    exact Eventually.of_forall fun T => by
      change (1:ℝ)/(mass (block T)/(T*unfoldingScale T)) =
        (T*unfoldingScale T)/mass (block T)
      rw [one_div,inv_div]
  have hscale :
      Tendsto (fun T : ℝ => unfoldingScale (2*T)/unfoldingScale T) atTop (𝓝 1) := by
    have hl := (tendsto_const_nhds (x:=(1:ℝ))).add
      (scale_grow.const_div_atTop (unfoldingScale 2))
    rw [add_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    rw [scale_double (zero_lt_one.trans ht),add_div,div_self (scale_pos ht).ne']
  have hn₂ :
      Tendsto (fun T : ℝ => ((2*T)*unfoldingScale (2*T))/mass (block T)) atTop (𝓝 2) := by
    have hl := (hn₁.mul hscale).const_mul 2
    simp only [mul_one] at hl
    apply hl.congr'
    filter_upwards [block_mass_pos,eventually_gt_atTop (1:ℝ)] with T hm ht
    field_simp [hm.ne',(scale_pos ht).ne'] <;> ring
  have hcross : Tendsto (fun T : ℝ => cross T (w T)/mass (block T)) atTop (𝓝 0) := by
    obtain ⟨C,_,hb⟩ := eventually_cross_ratio_bound
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul C
    rw [mul_zero] at hl
    refine squeeze_zero' ?_ ?_ hl
    · exact Eventually.of_forall fun T => div_nonneg (pairSum_nonneg _ _ _) (mass_nonneg _)
    · filter_upwards [hb, hw.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with T he hwt
      exact he (w T) hwt.le
  have hd := ((hn₂.mul hp₂).sub (hn₁.mul hp₁)).sub hcross
  rw [show 2*sineGapMass q - 1*sineGapMass q - 0 = sineGapMass q by ring] at hd
  apply hd.congr'
  filter_upwards [block_mass_pos,eventually_gt_atTop (1:ℝ)] with T hm ht
  have ht₂ : 1 < 2*T := by linarith
  have hw₀ : 0 ≤ w T := div_nonneg hq.le (scale_pos ht).le
  have hadj₀ : 0 ≤ adjusted T := mul_nonneg (scale_pos ht₂).le hw₀
  have hx : unfoldingScale T*w T = q := by
    dsimp only [w]
    field_simp [(scale_pos ht).ne']
  have hy : adjusted T/unfoldingScale (2*T) = w T := by
    dsimp only [adjusted]
    field_simp [(scale_pos ht₂).ne']
  have h₂ := cumulative_box_eq ht₂ hadj₀
  rw [hy] at h₂
  have hb := full_sub_ties_double 1 ht hw₀ hm
  rw [hx,boxMean_eq_ties_add_twice_forward T hq.le,h₂,cumulative_box_eq ht hq.le,
    full_zero,full_zero] at hb
  field_simp [hm.ne']
  linarith only [hb]

theorem positiveGapPCC_of_dyadicGUE2 (h : DyadicGUE2) : PositiveGapPCC :=
  positiveGapPCC_of_box_limits (fun _ hq => boxMean_tendsto h hq)

private theorem prefix_to_block (f : ℝ → ℝ)
    (hf : Tendsto (fun T : ℝ => f T / (Ncount 0 T:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => (f (2*T)-f T)/mass (block T)) atTop (𝓝 1) := by
  have hh := ((hf.comp double_grow).mul (n_ratio.add_const 1)).sub (hf.mul n_ratio)
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),n_grow.eventually_gt_atTop 0,block_mass_pos]
    with T ht hn hm
  rw [n_add (T:=T) (by linarith)]
  field_simp

/-- The fraction of all positive occurrences that are simple and on the line. -/
theorem simpleCritical_ratio_tendsto_one (h : DyadicGUE2) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) := by
  have hn := (n_grow.eventually_gt_atTop 0).mono fun _ ht => ht.ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hn).mp (glss_of_dyadicGUE2 h).simpleCritical

/-- The same conclusion for a uniform occurrence in the dyadic block itself. -/
theorem dyadic_simpleCritical_ratio_tendsto_one (h : DyadicGUE2) :
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T):ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T):ℝ)) atTop (𝓝 1) := by
  apply (prefix_to_block (fun T => (simpleCriticalCount T:ℝ))
    (simpleCritical_ratio_tendsto_one h)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  rw [block_mass ht]


/-- Vanishing tied partners suffices for density one, both cumulatively and
in each dyadic block. No positive-gap limit occurs in the premise. -/
theorem simpleCritical_of_dyadic_ties (h : Tendsto tieMean atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T):ℝ)-simpleCriticalCount T) /
      (Ncount T (2*T):ℝ)) atTop (𝓝 1) := by
  have hb := cumulative_box_limit_of_uniform (q := 0) le_rfl (by
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp h η hη] with T hT
    intro u hu
    have hu' : u = 0 := le_antisymm hu.2 hu.1
    simpa [hu', sineGapMass, Real.dist_eq] using hT.le)
  have hx : Tendsto (fun T : ℝ => (actualCollision T:ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) := by
    simpa [sineGapMass,full_zero] using hb
  have hmain := hx.mul n_intensity
  have hm : Tendsto (fun T : ℝ => (actualCollision T:ℝ)/(T*Real.log T/(2*Real.pi)))
      atTop (𝓝 1) := by
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) from by simpa only [one_mul] using hmain).congr'
    filter_upwards [n_grow.eventually_gt_atTop 0] with T ht
    change (actualCollision T:ℝ)/(Ncount 0 T:ℝ)*((Ncount 0 T:ℝ)/(T*unfoldingScale T)) =
      (actualCollision T:ℝ)/(T*Real.log T/(2*Real.pi))
    rw [mul_div_assoc T (Real.log T)]
    unfold unfoldingScale
    field_simp [ht.ne']
  have hp := (density_one_of_collision_limit hm).1
  refine ⟨hp, (prefix_to_block _ hp).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  rw [block_mass ht]

/-- Partners may continue to the right of the dyadic anchor block. -/
def forwardCountMean (T q : ℝ) : ℝ :=
  (∑ z ∈ block T, (zeroMult z:ℝ) * Ncount z.im (z.im + q/unfoldingScale T)) / mass (block T)

private theorem count_interval {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (Ncount a b:ℝ) = realSum T (fun z => if a < z.im ∧ z.im ≤ b then 1 else 0) := by
  classical
  rw [← mass_sdiff ha hab]
  have he : cutoff b \ cutoff a = (cutoff T).filter (fun z => a < z.im ∧ z.im ≤ b) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_sdiff,mem_cutoff]
    constructor
    · rintro ⟨⟨hz,hp,hu⟩,hn⟩
      exact ⟨⟨hz,hp,hu.trans hb⟩,lt_of_not_ge (fun hh => hn ⟨hz,hp,hh⟩),hu⟩
    · rintro ⟨⟨hz,hp,_⟩,hg,hu⟩
      exact ⟨⟨hz,hp,hu⟩,fun h => hg.not_ge h.2.2⟩
  rw [he]
  simp [mass,realSum,Finset.sum_filter]

private theorem outside {T : ℝ} {z : ℂ} (hz : z ∈ block T) : T < z.im ∧ z.im ≤ 2*T := by
  obtain ⟨⟨h,hp,hu⟩,hn⟩ := (Finset.mem_sdiff.mp hz).imp_left mem_cutoff.mp
  exact ⟨lt_of_not_ge (fun hh => hn (mem_cutoff.mpr ⟨h,hp,hh⟩)),hu⟩

/-- Exact upper-endpoint correction to the strict mean. -/
theorem forwardCountMean_eq {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q)
    (hw : q/unfoldingScale T ≤ 1) :
    forwardCountMean T q = forwardMean T q + cross (2*T) (q/unfoldingScale T) / mass (block T) := by
  let w := q/unfoldingScale T
  let S := block T
  let B := block (2*T)
  let U := cutoff (2*(2*T))
  let k := fun d : ℝ => if 0 < d ∧ d ≤ w then (1:ℝ) else 0
  have hL := scale_pos ht
  have hw0 : 0 ≤ w := div_nonneg hq hL.le
  have he : forwardCountMean T q = pairSum S U k / mass S := by
    unfold forwardCountMean pairSum
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨ha,hb⟩ := outside hz
    rw [count_interval (T:=2*(2*T)) (by linarith) (by linarith) (by linarith), realSum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hiff : z.im < y.im ∧ y.im ≤ z.im+w ↔ 0 < y.im-z.im ∧ y.im-z.im ≤ w := by
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    change (zeroMult z:ℝ)*((zeroMult y:ℝ)*(if z.im < y.im ∧ y.im ≤ z.im+w then 1 else 0)) = _
    simp only [hiff,k,mul_assoc]
  have hf : forwardMean T q = pairSum S S k / mass S := by
    unfold forwardMean anchoredTest
    have hk : (fun d : ℝ => if 0 < unfoldingScale T*d ∧ unfoldingScale T*d ≤ q
        then (1:ℝ) else 0) = k := by
      funext d
      simp only [k,w,le_div_iff₀ hL,mul_pos_iff_of_pos_left hL,mul_comm d]
    simp only [lt_self_iff_false,false_and,ite_false, mul_zero,sub_zero,hk]
    rfl
  have hsub : S ⊆ cutoff (2*T) := Finset.sdiff_subset
  have hold : pairSum S (cutoff (2*T)) k = pairSum S S k := by
    unfold pairSum
    refine Finset.sum_congr rfl fun z hz => ?_
    symm
    refine Finset.sum_subset hsub fun y hy hn => ?_
    have hh : y ∈ cutoff T := by
      by_contra h'
      exact hn (Finset.mem_sdiff.mpr ⟨hy,h'⟩)
    have ha := (mem_cutoff.mp hh).2.2
    have hu := (outside hz).1
    simp [k,show ¬0 < y.im-z.im by linarith]
  have hnew : pairSum S B k = cross (2*T) w := by
    unfold cross
    have hy (x : ℂ) (hx : x ∈ cutoff (2*T)) (y : ℂ) (hy : y ∈ B) :
        k (y.im-x.im) = box w (y.im-x.im) := by
      have hd : 0 < y.im-x.im :=
        sub_pos.mpr ((mem_cutoff.mp hx).2.2.trans_lt (outside hy).1)
      simp [k,hd,box,abs_of_pos hd]
    calc
      _ = pairSum (cutoff (2*T)) B k := by
        apply Finset.sum_subset hsub
        intro x hx hn
        have hh : x ∈ cutoff T := by
          by_contra h'
          exact hn (Finset.mem_sdiff.mpr ⟨hx,h'⟩)
        apply Finset.sum_eq_zero
        intro y hy'
        have hu := (outside hy').1
        have ht' := (mem_cutoff.mp hh).2.2
        simp [k,show ¬y.im-x.im ≤ w by linarith]
      _ = _ := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy' => ?_
        rw [hy x hx y hy']
  have hs : pairSum S U k = pairSum S B k + pairSum S (cutoff (2*T)) k := by
    unfold pairSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (Finset.sum_sdiff (subcut (by linarith : 2*T ≤ 2*(2*T)))).symm
  rw [he,hf,hs,hold,hnew,add_div,add_comm]

theorem forwardCountMean_tendsto_sine (h : DyadicGUE2) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => forwardCountMean T q) atTop (𝓝 (sineGapMass q)) := by
  have hw : ∀ᶠ T : ℝ in atTop, q/unfoldingScale T ≤ 1 := by
    filter_upwards [scale_grow.eventually_ge_atTop q,scale_grow.eventually_gt_atTop 0] with T hL hL0
    exact (div_le_one hL0).mpr hL
  obtain ⟨C,_,hc⟩ := eventually_cross_ratio_bound
  have h0 : Tendsto (fun T : ℝ => C*(Real.log (2*T)/(2*T))) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp double_grow).const_mul C
  let c := fun T => cross (2*T) (q/unfoldingScale T)
  have hs : Tendsto (fun T => c T / mass (block (2*T))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (pairSum_nonneg _ _ _)
      (mass_nonneg _)) ?_ h0
    filter_upwards [double_grow.eventually hc,hw] with T hu ht
    exact hu _ ht
  have hh := hs.mul ((n_ratio.add_const 1).div (n_ratio.comp double_grow) one_ne_zero)
  rw [zero_mul] at hh
  have hsum := (forwardMean_tendsto_sine h hq).add hh
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), hw,block_mass_pos,
    double_grow.eventually block_mass_pos,
    n_grow.eventually_gt_atTop 0] with T ht hw hm hm2 hn
  rw [forwardCountMean_eq ht hq hw]
  dsimp only [Function.comp_apply,c]
  change _ + _ * (((Ncount 0 T:ℝ)/mass (block T)+1) /
    ((Ncount 0 (2*T):ℝ)/mass (block (2*T)))) = _
  rw [n_add (T:=T) (by linarith)]
  field_simp

/-- No equal-height pair straddles a dyadic endpoint. Subtract the anchor
count from the increment of the squared horizontal multiplicities. -/
theorem dyadic_tie_identity {T : ℝ} (ht : 1 < T) (hm : 0 < mass (block T)) :
    mass (block T) * tieMean T =
      (actualCollision (2*T):ℝ) - actualCollision T - mass (block T) := by
  have hz : cross T 0 = 0 := by
    unfold cross pairSum
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hn : y.im-x.im ≠ 0 :=
      (sub_pos.mpr ((mem_cutoff.mp hx).2.2.trans_lt (outside hy).1)).ne'
    simp [box,hn]
  have he := full_double ht (le_refl 0) hm
  simp only [hz,mul_zero,add_zero,boxMean_zero,full_zero] at he
  linarith only [he]

open MontgomeryFormFactor

/-- At resolving radii the anchored second factorial law gives a vanishing
per-occurrence excess. A bound below two for the numerator is a separate target. -/
theorem fejer_excess_per_occurrence_tendsto_zero (h : DyadicGUE2) {r : ℝ → ℝ}
    (hr : ∀ᶠ T in atTop, fejerResolvingRadius T ≤ r T) :
    Tendsto (fun T : ℝ =>
      ((T * Real.log T / (2 * Real.pi)) * fejerFormFactor T (r T) - (analyticPairCount T:ℝ)) /
        (Ncount 0 T:ℝ)) atTop (𝓝 0) := by
  have ha (T : ℝ) : (Ncount 0 T:ℝ) ≤ analyticPairCount T := by
    have hn : Ncount 0 T ≤ analyticPairCount T := by
      rw [count_eq_sum,analyticPairCount_eq_sum_sq]
      apply Finset.sum_le_sum
      intro z hz
      have hm := multiplicity_pos hz
      nlinarith
    exact_mod_cast hn
  have hl := ((collision_ratio_tendsto_one h).sub_const 1).add (tendsto_inv_atTop_zero.comp n_grow)
  simp only [sub_self,zero_add] at hl
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [hr,eventually_gt_atTop (1:ℝ)] with T hR ht
    have hh := (normalized_fejer_sub_analytic_in_collision_unit_interval ht hR).1
    exact div_nonneg ((Nat.cast_nonneg _).trans hh) (Nat.cast_nonneg _)
  · filter_upwards [hr,eventually_gt_atTop (1:ℝ),n_grow.eventually_gt_atTop 0] with T hR ht hn
    rw [normalized_fejer_eq_collision_add_nonzeroGap ht ((fejerResolvingRadius_pos _).trans_le hR)]
    have hh := fejerNonzeroGapRemainder_lt_one_of_resolving_radius ht hR
    calc
      _ ≤ ((actualCollision T:ℝ) - (Ncount 0 T:ℝ) + 1) / (Ncount 0 T:ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [ha T,hh]) hn.le
      _ = _ := by simp [add_div,sub_div,hn.ne']

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.full_double'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms full_double

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.eventually_cross_ratio_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_cross_ratio_bound

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.forwardCountMean_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forwardCountMean_eq

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.forwardCountMean_tendsto_sine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forwardCountMean_tendsto_sine

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.collision_ratio_tendsto_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_ratio_tendsto_one

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.positiveGapPCC_of_dyadicGUE2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_of_dyadicGUE2

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.glss_of_dyadicGUE2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glss_of_dyadicGUE2

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.simpleCritical_ratio_tendsto_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCritical_ratio_tendsto_one

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.dyadic_simpleCritical_ratio_tendsto_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_simpleCritical_ratio_tendsto_one

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.dyadic_tie_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_tie_identity

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.fejer_excess_per_occurrence_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_excess_per_occurrence_tendsto_zero

end RiemannResearch.Analysis.DyadicAnchoredSinePairs
