/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBDyadicEndpoint
import RiemannResearch.Analysis.ActualBGSTBRegularContours
import RiemannResearch.Analysis.ActualInghamMovingBand

/-!
# Signed vertical logarithms and the dyadic near-line excess

The adjacent Littlewood formula uses the same upper and lower heights on both
vertical sides. Outward regularization preserves the inclusive cutoff. The
one-log Selberg count, at each fixed admissible slope, removes a further
outer part of the weighted sum. The formal Ingham tangent also removes the
exterior at displacement (9 log log T + 3 g)/(4 log T) for every diverging
dyadic margin g. For the range of the one-log Selberg input, see
Baluyot, *On the zeros of Riemann's zeta-function* (2017), Theorem 1.2.1.
BGSTB, Theorem 3 (<https://arxiv.org/abs/2306.04799>), assumes strong density
on a strip including this moving endpoint.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The positive-height cutoff is locally constant to its right, even if
there is an occurrence exactly at the given height. -/
theorem exists_right_stable_zero_cutoff (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ U ∈ Ico T (T+δ), cutoff U = cutoff T := by
  classical
  have gap (s : Finset ℂ) :
      ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, T < z.im → T+d ≤ z.im := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert z s _ ih =>
      obtain ⟨d, hd, hs⟩ := ih
      let e := if T < z.im then z.im-T else 1
      have he : 0 < e := by dsimp [e]; split_ifs <;> linarith
      refine ⟨min d e, lt_min hd he, ?_⟩
      intro x hx hxT
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hz : min d e ≤ x.im-T := by simp [e,hxT]
        linarith
      · exact (add_le_add_right (min_le_left d e) T).trans (hs x hx hxT)
  obtain ⟨d,hd,hgap⟩ := gap (cutoff (T+1))
  refine ⟨min d 1, lt_min hd zero_lt_one, min_le_right _ _, ?_⟩
  intro U hU
  ext z
  simp only [mem_cutoff]
  constructor
  · rintro ⟨hz, hp, hu⟩
    refine ⟨hz,hp,?_⟩
    by_contra! ht
    have hz1 : z ∈ cutoff (T+1) := mem_cutoff.mpr
      ⟨hz, hp, hu.trans (hU.2.le.trans (add_le_add_right (min_le_right d 1) T))⟩
    have := hgap z hz1 ht
    linarith [hU.2,min_le_left d (1:ℝ)]
  · exact fun ⟨hz,hp,ht⟩ => ⟨hz,hp,ht.trans hU.1⟩

/-- A common pair of regular contours reproduces the original signed
increment up to a two-sided error of order width times logarithmic height.
The upper perturbation captures precisely the original zero occurrences. -/
theorem exists_regular_zeta_vertical_approximation :
    ∃ H C : ℝ, H ∈ Ioo 4 5 ∧ 0 < C ∧ ∀ T a s : ℝ, 5 ≤ T → 1/2 < a → a < s → s < 2 →
      ∃ U l r : ℝ, U ∈ Ioo T (T+1) ∧ cutoff U = cutoff T ∧
        l ∈ Icc (1/2) a ∧ r ∈ Icc s 2 ∧ zetaRegularRectangle H U l ∧
        zetaRegularRectangle H U r ∧ r-l ≤ 3*(s-a) ∧
        |2*Real.pi*(rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s) -
          (zetaVerticalLog H U l - zetaVerticalLog H U r)| ≤
          (s-a)*(C*(1+Real.log (T+1))) := by
  obtain ⟨H, _, hH, _, hreg⟩ := exists_regular_zeta_vertical_majorant
  obtain ⟨C,hC,herr⟩ := exists_zeta_cumulative_adjacent_log_error H hH.1.le
  refine ⟨H, 4*Real.pi+3*C, hH, by positivity, ?_⟩
  intro T a s hT ha has hs
  obtain ⟨d,hd,hd1,hstable⟩ := exists_right_stable_zero_cutoff T
  let M := realSum T (fun _ => 1)
  have hM : 0 ≤ M := realSum_nonneg _ _ (by simp)
  let δ := min d ((s-a)/(M+1))
  have hδ : 0 < δ := lt_min hd (div_pos (sub_pos.mpr has) (by linarith))
  have hδ' : δ*(M+1) ≤ s-a :=
    (le_div_iff₀ (by linarith : 0 < M+1)).mp (min_le_right _ _)
  have hδM : δ*M ≤ s-a := by linarith
  have hwidth : δ ≤ s-a := by nlinarith only [hδ', mul_nonneg hδ.le hM]
  obtain ⟨U,l,r,hU,hl,hr,hl0,hr2,hRl,hRr,_⟩ := hreg T a s δ hT ha has.le hs hδ
  have hU1 : U < T+1 := hU.2.trans_le (add_le_add_right ((min_le_left _ _).trans hd1) _)
  have hEq := hstable U ⟨hU.1.le,hU.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩
  have hW (v : ℝ) : rightLogExcessWindow 0 U v = rightLogExcessWindow 0 T v := by
    unfold rightLogExcessWindow realSum
    rw [hEq]
  have hcount (v : ℝ) : rightInclusiveWindow 0 T v ≤ M := by
    apply realSum_mono
    intro z _
    split_ifs <;> norm_num
  have bound (x y : ℝ) (hxy : x ≤ y) (hδxy : y-x ≤ δ) :
      0 ≤ rightLogExcessWindow 0 T x - rightLogExcessWindow 0 T y ∧
      rightLogExcessWindow 0 T x - rightLogExcessWindow 0 T y ≤ s-a := by
    have h := rightLogExcessWindow_sub_bounds 0 T x y hxy
    exact ⟨(mul_nonneg (sub_nonneg.mpr hxy) (rightInclusiveWindow_nonneg _ _ _)).trans h.1,
      h.2.trans ((mul_le_mul hδxy (hcount x) (rightInclusiveWindow_nonneg _ _ _) hδ.le).trans hδM)⟩
  have hla := bound l a hl.2.le (by linarith [hl.1])
  have hsr := bound s r hr.1.le (by linarith [hr.2])
  have hw : r-l ≤ 3*(s-a) := by linarith [hr.2,hl.1]
  have hlr := hl.2.le.trans (has.le.trans hr.1.le)
  have hu := herr U l r (hH.2.le.trans (hT.trans hU.1.le)) hl0 hlr hr2 hRl hRr
  rw [hW l,hW r] at hu
  have hlog : Real.log U ≤ Real.log (T+1) := Real.log_le_log (by linarith [hU.1]) hU1.le
  have hln : 0 ≤ Real.log (T+1) := Real.log_nonneg (by linarith)
  have hprice := mul_le_mul hw (mul_le_mul_of_nonneg_left (by linarith : 1+Real.log U ≤
    1+Real.log (T+1)) hC.le) (mul_nonneg hC.le (by
      linarith [Real.log_nonneg (by linarith [hU.1] : 1 ≤ U)]))
    (by linarith : 0 ≤ 3*(s-a))
  have hrest : (s-a)*(4*Real.pi) ≤ (s-a)*((4*Real.pi)*(1+Real.log (T+1))) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (by linarith))
      (sub_nonneg.mpr has.le)
  refine ⟨U,l,r,⟨hU.1,hU1⟩,hEq,⟨hl0,hl.2.le⟩,⟨hr.1.le,hr2⟩,hRl,hRr,hw,?_⟩
  have hπ : 0 ≤ 2*Real.pi := by positivity
  have low := mul_nonneg hπ (add_nonneg hla.1 hsr.1)
  have high := mul_le_mul_of_nonneg_left (add_le_add hla.2 hsr.2) hπ
  rcases abs_le.mp (hu.trans hprice) with ⟨lo,hi⟩
  exact abs_le.mpr ⟨by linarith only [lo, high, hrest], by
    linarith only [hi, low, hrest, mul_nonneg
      (sub_nonneg.mpr has.le) (show 0 ≤ 4*Real.pi by positivity)]⟩

/-- Selberg cutoff with an arbitrary diverging excess above log log T. -/
def dyadicSelbergLine (A : ℝ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  let L := Real.log ((2:ℝ)^j)
  1/2 + (Real.log L + g j)/(A*L)

/-- Given the uniform Selberg slope, the count above this moving line is
at most C T exp(-g). This estimate retains the complete logarithmic prefactor. -/
theorem dyadicSelbergLine_count_bound {A : ℝ} (hA : 0 < A) (hS : UniformSelbergDensity A)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      rightInclusiveCount (2^j) (dyadicSelbergLine A g j) ≤ C*(2:ℝ)^j*Real.exp (-(g j)) := by
  obtain ⟨C,H,hC,_,hD⟩ := hS
  refine ⟨C,hC,?_⟩
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [hp.eventually_ge_atTop H, (Real.tendsto_log_atTop.comp hp).eventually_ge_atTop 1,
    hg.eventually_ge_atTop 0] with j hH hL hgj
  let T : ℝ := 2^j
  let L := Real.log T
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  let v := dyadicSelbergLine A g j
  have hv : 1/2 ≤ v := le_add_of_nonneg_right (div_nonneg (add_nonneg hl hgj) (mul_pos hA hLp).le)
  by_cases hv1 : v ≤ 1
  · have h := (selbergDensityBound_iff_exp T C A (by dsimp [T]; positivity)).mp (hD T hH) v ⟨hv,hv1⟩
    have hx : -(A*L)*(v-1/2) = -Real.log L + -(g j) := by
      change -(A*L)*((1/2+(Real.log L + g j)/(A*L))-1/2) = _
      field_simp
      ring
    change rightInclusiveCount T v ≤ C*T*Real.exp (-(g j))
    change rightInclusiveCount T v ≤ C*T*L*Real.exp (-(A*L)*(v-1/2)) at h
    rwa [hx, Real.exp_add, Real.exp_neg (Real.log L), Real.exp_log hLp,
      show C*T*L*(L⁻¹*Real.exp (-(g j))) = C*T*Real.exp (-(g j)) by field_simp] at h
  · have hz : rightInclusiveCount T v = 0 := by
      unfold rightInclusiveCount realSum
      apply Finset.sum_eq_zero
      intro z hz
      simp [not_le.mpr ((mem_cutoff.mp hz).1.2.2.trans (lt_of_not_ge hv1))]
    change rightInclusiveCount T v ≤ _
    rw [hz]
    positivity

/-- The Selberg cutoff keeps the inclusive count at its boundary in the far term. -/
abbrev dyadicSelbergCut (A : ℝ) (g : ℕ → ℝ) (j : ℕ) :=
  max (bgstbLeftEndpoint (2^j)) (dyadicSelbergLine A g j)

def dyadicSelbergFar (A : ℝ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  (1/(2*Real.log 2*(j:ℝ)*(j+1))) * rightInclusiveCount (2^j) (dyadicSelbergCut A g j)

def dyadicSelbergNear (A : ℝ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  bgstbNearIncrement (2^j) (bgstbLeftEndpoint (2^(j+1))) (bgstbLeftEndpoint (2^j))
    (dyadicSelbergCut A g j)

theorem bgstbDyadicExcess_eq_selbergNear_add_far (A : ℝ) (g : ℕ → ℝ) {j : ℕ} (hj : 0 < j) :
    bgstbDyadicExcess j = dyadicSelbergNear A g j + dyadicSelbergFar A g j := by
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hg := bgstb_dyadic_endpoint_gap hj
  have horder : bgstbLeftEndpoint (2^(j+1)) ≤ bgstbLeftEndpoint (2^j) := by
    apply sub_nonneg.mp
    rw [hg]
    positivity
  unfold bgstbDyadicExcess dyadicSelbergNear dyadicSelbergFar
  rw [bgstb_increment_near_add_far _ _ _ _ horder (le_max_left _ _), hg]

private theorem dyadicSelbergFar_isLittleO_of_count {A : ℝ} (g decay : ℕ → ℝ)
    (hg : Tendsto decay atTop atTop)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      rightInclusiveCount (2^j) (dyadicSelbergLine A g j) ≤ C*(2:ℝ)^j*Real.exp (-(decay j))) :
    dyadicSelbergFar A g =o[atTop] (fun j : ℕ => (2:ℝ)^j / (j:ℝ)^2) := by
  obtain ⟨C,hC,hb⟩ := hbound
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hg
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hsmall := hexp.eventually (gt_mem_nhds (show 0 < ε*(2*Real.log 2)/(C+1) by positivity))
  filter_upwards [hb,hsmall,eventually_gt_atTop (0:ℕ)] with j hb hj hj0
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj0
  have htop := (rightInclusiveCount_antitone ((2:ℝ)^j)
    (le_max_right (bgstbLeftEndpoint (2^j)) (dyadicSelbergLine A g j))).trans hb
  have hεC : C * Real.exp (-(decay j)) ≤ ε*(2*Real.log 2) := by
    have hx : Real.exp (-(decay j)) < ε*(2*Real.log 2)/(C+1) := hj
    have := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hx
    nlinarith only [this,Real.exp_pos (-(decay j))]
  have w0 : 0 ≤ 1/(2*Real.log 2*(j:ℝ)*(j+1)) := by positivity
  have h0 : 0 ≤ dyadicSelbergFar A g j := mul_nonneg w0 (rightInclusiveCount_nonneg _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left htop w0).trans
  calc
    _ = (C*Real.exp (-(decay j)))*((2:ℝ)^j/(2*Real.log 2*(j:ℝ)*(j+1))) := by ring
    _ ≤ (ε*(2*Real.log 2))*((2:ℝ)^j/(2*Real.log 2*(j:ℝ)*(j+1))) :=
      mul_le_mul_of_nonneg_right hεC (by positivity)
    _ = (ε*((2:ℝ)^j/(j:ℝ)^2))*((j:ℝ)/(j+1)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem dyadicSelbergFar_isLittleO {A : ℝ} (hA : 0 < A) (hS : UniformSelbergDensity A)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    dyadicSelbergFar A g =o[atTop] (fun j : ℕ => (2:ℝ)^j / (j:ℝ)^2) :=
  dyadicSelbergFar_isLittleO_of_count g g hg (dyadicSelbergLine_count_bound hA hS g hg)

private theorem bgstb_endpoint_iff_selbergNear_of_far (A : ℝ) (g : ℕ → ℝ)
    (hf : dyadicSelbergFar A g =o[atTop] (fun j : ℕ => (2:ℝ)^j / (j:ℝ)^2)) :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
      (dyadicSelbergNear A g =o[atTop] (fun j : ℕ => (2:ℝ)^j / (j:ℝ)^2)) := by
  rw [bgstb_endpoint_iff_dyadicExcess]
  have he : bgstbDyadicExcess =ᶠ[atTop] dyadicSelbergNear A g + dyadicSelbergFar A g :=
    (eventually_gt_atTop (0:ℕ)).mono fun _ hj => bgstbDyadicExcess_eq_selbergNear_add_far A g hj
  constructor
  · intro h
    apply (h.sub hf).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [he] with j hj
    change bgstbDyadicExcess j - dyadicSelbergFar A g j = dyadicSelbergNear A g j
    change bgstbDyadicExcess j = dyadicSelbergNear A g j + dyadicSelbergFar A g j at hj
    linarith
  · intro h
    exact (h.add hf).congr' he.symm Filter.EventuallyEq.rfl

/-- The formerly isolated Ingham near part can be tested at the finer
Selberg cutoff when the uniform density provider is supplied. -/
theorem bgstbDyadicNearExcess_iff_selbergNear {A : ℝ} (hA : 0 < A) (hS : UniformSelbergDensity A)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    (bgstbDyadicNearExcess =o[atTop] (fun j : ℕ => (2:ℝ)^j / (j:ℝ)^2)) ↔
      (dyadicSelbergNear A g =o[atTop] (fun j : ℕ => (2:ℝ)^j / (j:ℝ)^2)) :=
  bgstb_endpoint_iff_dyadicNearExcess.symm.trans
    (bgstb_endpoint_iff_selbergNear_of_far A g (dyadicSelbergFar_isLittleO hA hS g hg))

/-- At displacement (9 log log T + 3 g)/(4 log T) the inclusive far part of
the dyadic excess is negligible for each diverging margin g. -/
theorem dyadicInghamMarginFar_isLittleO (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    dyadicSelbergFar (4/9) (fun j => g j / 3) =o[atTop]
      (fun j : ℕ => (2:ℝ)^j / (j:ℝ)^2) := by
  apply dyadicSelbergFar_isLittleO_of_count _ g hg
  obtain ⟨C, hC, hbound⟩ := ingham_movingBand_count_bound
  refine ⟨C, hC, ?_⟩
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [hp.eventually hbound, (Real.tendsto_log_atTop.comp hp).eventually_ge_atTop 1,
    hg.eventually_ge_atTop 0] with j hcount hlog hgj
  let L := Real.log ((2:ℝ)^j)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hl : 0 ≤ Real.log L := Real.log_nonneg hlog
  apply hcount _ (g j)
  · change 1/2 ≤ 1/2 + (Real.log L + g j / 3) / ((4/9)*L)
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg hl (div_nonneg hgj (by norm_num)))
      (mul_nonneg (by norm_num) hL.le))
  · change 3 * Real.log L + g j ≤ (4/3)*L*((1/2 + (Real.log L + g j/3)/((4/9)*L)) - 1/2)
    apply le_of_eq
    field_simp [hL.ne'] <;> ring

/-- The all-height endpoint is equivalent to the weighted near sum at the
formal Ingham margin, with equality at the upper cutoff assigned to the far term. -/
theorem bgstb_endpoint_iff_dyadicInghamMarginNear (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
      (dyadicSelbergNear (4/9) (fun j => g j / 3) =o[atTop]
        (fun j : ℕ => (2:ℝ)^j / (j:ℝ)^2)) :=
  bgstb_endpoint_iff_selbergNear_of_far _ _ (dyadicInghamMarginFar_isLittleO g hg)

/-- On dyadic heights a single signed vertical difference approximates the
full inclusive increment with absolute error O(1/j), on contours containing
exactly the original positive-height zeros. -/
theorem exists_dyadic_signed_vertical_log :
    ∃ H K : ℝ, H ∈ Ioo 4 5 ∧ 0 < K ∧ ∀ᶠ j : ℕ in atTop,
      ∃ U l r : ℝ, U ∈ Ioo (2^j) (2^j+1) ∧ cutoff U = cutoff (2^j) ∧
        l ∈ Icc (1/2) (bgstbLeftEndpoint (2^(j+1))) ∧
        r ∈ Icc (bgstbLeftEndpoint (2^j)) 2 ∧
        zetaRegularRectangle H U l ∧ zetaRegularRectangle H U r ∧
        r-l ≤ 3*(bgstbLeftEndpoint (2^j) - bgstbLeftEndpoint (2^(j+1))) ∧
        |2*Real.pi*bgstbDyadicExcess j - (zetaVerticalLog H U l - zetaVerticalLog H U r)| ≤
          K/(j:ℝ) := by
  obtain ⟨H,C,hH,hC,hr⟩ := exists_regular_zeta_vertical_approximation
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨H, C*(1+Real.log 2)/(2*Real.log 2), hH, by positivity, ?_⟩
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [hp.eventually_ge_atTop 5, (Real.tendsto_log_atTop.comp hp).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with j ht hlog hj
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hnext : 1 < (2:ℝ)^(j+1) := by rw [pow_succ]; linarith
  have ha : 1/2 < bgstbLeftEndpoint (2^(j+1)) :=
    lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos hnext)))
  have hgap := bgstb_dyadic_endpoint_gap hj
  have has : bgstbLeftEndpoint (2^(j+1)) < bgstbLeftEndpoint (2^j) := by
    apply sub_pos.mp
    rw [hgap]
    positivity
  change 1 ≤ Real.log ((2:ℝ)^j) at hlog
  have hx : 1/(2*Real.log ((2:ℝ)^j)) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hs : bgstbLeftEndpoint (2^j) < 2 := by
    unfold bgstbLeftEndpoint bgstbHalfWidth
    linarith
  obtain ⟨U,l,r,hU,hEq,hl,hr',hRl,hRr,hw,hb⟩ := hr _ _ _ ht ha has hs
  refine ⟨U,l,r,hU,hEq,hl,hr',hRl,hRr,hw,hb.trans ?_⟩
  rw [hgap]
  have hm : Real.log ((2:ℝ)^j+1) ≤ ((j:ℝ)+1)*Real.log 2 := by
    have := Real.log_le_log (by positivity : 0 < (2:ℝ)^j+1)
      (show (2:ℝ)^j+1 ≤ (2:ℝ)^(j+1) by rw [pow_succ]; linarith)
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using this
  have htlog : 1+Real.log ((2:ℝ)^j+1) ≤ ((j:ℝ)+1)*(1+Real.log 2) := by
    linarith
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htlog hC.le) (by positivity)).trans_eq
  field_simp
  <;> ring

/-- At the upper dyadic abscissa the Selberg envelope, weighted by the width,
exceeds the target by the explicit factor on the right. -/
theorem dyadic_selberg_endpoint_envelope_ratio (A : ℝ) {j : ℕ} (hj : 0 < j) :
    let T : ℝ := 2^j
    let h := bgstbLeftEndpoint T - bgstbLeftEndpoint (2^(j+1))
    (h * (T*Real.log T*Real.exp (-(A*Real.log T)*(bgstbLeftEndpoint T-1/2)))) /
        (T/(j:ℝ)^2) = Real.exp (-A/2)*(j:ℝ)^2/(2*((j:ℝ)+1)) := by
  intro T h
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht : 0 < T := by dsimp [T]; positivity
  have hlog : 0 < Real.log T := by dsimp [T]; rw [Real.log_pow]; positivity
  have hpow : -(A*Real.log T)*(bgstbLeftEndpoint T-1/2) = -A/2 := by
    unfold bgstbLeftEndpoint bgstbHalfWidth
    field_simp
    ring
  rw [hpow]
  dsimp only [h,T]
  rw [bgstb_dyadic_endpoint_gap hj,Real.log_pow]
  field_simp

/-- For any selection of the signed adjacent integrals with the proved
regularization accuracy, little-o of that signed sequence is equivalent to
the outstanding weighted near-line estimate. -/
theorem bgstbDyadicNearExcess_iff_signed_of_error {V : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (herr : ∀ᶠ j : ℕ in atTop, |2*Real.pi*bgstbDyadicExcess j - V j| ≤ K/(j:ℝ)) :
    (bgstbDyadicNearExcess =o[atTop] (fun j : ℕ => (2:ℝ)^j/(j:ℝ)^2)) ↔
      (V =o[atTop] (fun j : ℕ => (2:ℝ)^j/(j:ℝ)^2)) := by
  rw [← bgstb_endpoint_iff_dyadicNearExcess, bgstb_endpoint_iff_dyadicExcess]
  let P := fun j => 2*Real.pi*bgstbDyadicExcess j
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have he : (P-V) =o[atTop] (fun j : ℕ => (2:ℝ)^j/(j:ℝ)^2) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hlog := hp.eventually (Real.isLittleO_log_id_atTop.bound
      (show 0 < ε*Real.log 2/K by positivity))
    filter_upwards [herr,hlog,eventually_gt_atTop (0:ℕ)] with j hj hl hj0
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj0
    have ht : 0 < (2:ℝ)^j := by positivity
    change ‖Real.log ((2:ℝ)^j)‖ ≤ ε*Real.log 2/K * ‖(2:ℝ)^j‖ at hl
    rw [Real.log_pow,Real.norm_eq_abs,abs_of_pos (mul_pos hj' hL),Real.norm_eq_abs,abs_of_pos ht] at hl
    have hk : (j:ℝ)*K ≤ ε*(2:ℝ)^j := by
      apply (mul_le_mul_iff_left₀ hL).mp
      calc
        (j:ℝ)*K*Real.log 2 = ((j:ℝ)*Real.log 2)*K := by ring
        _ ≤ (ε*Real.log 2/K * (2:ℝ)^j)*K := mul_le_mul_of_nonneg_right hl hK.le
        _ = _ := by field_simp
    change ‖2*Real.pi*bgstbDyadicExcess j-V j‖ ≤ ε*‖(2:ℝ)^j/(j:ℝ)^2‖
    simp only [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2:ℝ)^j/(j:ℝ)^2)]
    apply hj.trans
    calc
      K/(j:ℝ) = ((j:ℝ)*K)/(j:ℝ)^2 := by field_simp
      _ ≤ (ε*(2:ℝ)^j)/(j:ℝ)^2 := div_le_div_of_nonneg_right hk (by positivity)
      _ = _ := by ring
  constructor
  · intro hd
    exact ((hd.const_mul_left (2*Real.pi)).sub he).congr'
      (Filter.Eventually.of_forall fun j => by change P j - (P j-V j) = V j; ring) .rfl
  · intro hv
    apply ((he.add hv).const_mul_left (1/(2*Real.pi))).congr' _ .rfl
    apply Filter.Eventually.of_forall
    intro j
    change 1/(2*Real.pi)*((2*Real.pi*bgstbDyadicExcess j - V j)+V j) = bgstbDyadicExcess j
    field_simp
    <;> ring

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.exists_dyadic_signed_vertical_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_dyadic_signed_vertical_log

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.dyadicSelbergFar_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadicSelbergFar_isLittleO

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstbDyadicNearExcess_iff_selbergNear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstbDyadicNearExcess_iff_selbergNear

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstbDyadicNearExcess_iff_signed_of_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstbDyadicNearExcess_iff_signed_of_error

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.dyadic_selberg_endpoint_envelope_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_selberg_endpoint_envelope_ratio

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.dyadicInghamMarginFar_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadicInghamMarginFar_isLittleO

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstb_endpoint_iff_dyadicInghamMarginNear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstb_endpoint_iff_dyadicInghamMarginNear

end RiemannResearch.Analysis.ActualZeroOrdinate
