import RiemannResearch.Analysis.SignCompression
import RiemannResearch.Analysis.OccupiedWindowShortGaps

/-!
# Charging the actual parity loss to a compressed energy

A cell containing exactly one critical copy is detected even in the
presence of reflected pairs. The signed contour identity handles clipping.
The Fourier realization and the external pair estimate are discussed in
SPARSE_SIGN_BAND.md. No energy upper estimate is assumed by the
finite comparison. The limiting arithmetic input is stated separately.
-/

noncomputable section
open MeasureTheory Set Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FixedRankContour
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs SignCompression

def lineBlock (T : ℝ) := (block T).filter fun z => z.re = 1/2

abbrev LineCopy (T : ℝ) := Label (lineBlock T)

def lineHeight {T : ℝ} (i : LineCopy T) := i.1.1.im

def lineCell (T h t : ℝ) :=
  (Finset.univ : Finset (LineCopy T)).filter fun i =>
    t ∈ Ico (lineHeight i - h) (lineHeight i)

theorem lineCell_prefix {T h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    (lineCell T h t).card + criticalPrefix (max T (min t (2*T))) =
      criticalPrefix (max T (min (t+h) (2*T))) := by
  classical
  let a := max T (min t (2*T))
  let b := max T (min (t+h) (2*T))
  have hab : a ≤ b := max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  let S := (lineBlock T).filter fun z => t ∈ Ico (z.im-h) z.im
  have hs : S = (cutoff b \ cutoff a).filter (fun z => z.re = 1/2) := by
    ext z
    simp only [S, lineBlock, block, Finset.mem_filter, Finset.mem_sdiff,
      mem_cutoff, Set.mem_Ico, a, b, le_max_iff, le_min_iff]
    grind
  have he : (lineCell T h t).card = ∑ z ∈ S, zeroMult z := by
    unfold S
    rw [Finset.sum_filter, ← Finset.sum_attach, lineCell,
      Finset.card_filter]
    rw [Fintype.sum_sigma]
    simp [lineHeight]
  rw [he, hs, Finset.sum_filter]
  exact Finset.sum_sdiff (f := fun z : ℂ => if z.re = 1/2 then zeroMult z else 0) (subcut hab)

theorem grid_zero_le {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) (n : ℕ) (t : ℝ) :
    grid 0 T h t ≤ grid n T h t := by
  induction n generalizing h t with
  | zero => exact le_rfl
  | succ n ih =>
    have hp := div_nonneg hh (by norm_num : (0:ℝ) ≤ 2)
    have he : grid 0 T h t ≤ grid 1 T h t := by
      simp only [grid, pulse_blockSign ht hp, pulse_blockSign ht hh, show t+h/2+h/2 = t+h by ring]
      rcases blockSign_cases T t with a|a <;>
        rcases blockSign_cases T (t+h/2) with b|b <;>
        rcases blockSign_cases T (t+h) with c|c <;> norm_num [a,b,c]
    exact he.trans (max_le_max (ih hp t) (ih hp (t+h/2)))

theorem lineCell_single {T h t : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (he : (lineCell T h t).card = 1) (n : ℕ) : 1 ≤ grid n T h t := by
  have hp := lineCell_prefix (T := T) hh t
  rw [he] at hp
  refine le_trans ?_ (grid_zero_le ht hh n t)
  rw [grid, pulse_blockSign ht hh]
  unfold blockSign criticalSign
  rw [← hp, pow_add]
  rcases neg_one_pow_eq_or ℝ (criticalPrefix (max T (min t (2*T)))) with hv|hv <;> norm_num [hv]

abbrev LineFrame (T : ℝ) := Frame (LineCopy T) (Ncount T (2*T) : ℝ)

/-- A local lower bound for the unprojected scalar products. -/
def LineKernelLower {T : ℝ} (F : LineFrame T) (h c : ℝ) :=
  ∀ i j : LineCopy T, |lineHeight i - lineHeight j| ≤ h → c ≤ F.K i j

private theorem grid_charge_pointwise {T h c : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (F : LineFrame T) (hc : 0 ≤ c) (hc' : c ≤ 1) (hk : LineKernelLower F h c)
    (n : ℕ) (t : ℝ) :
    ∑ i : LineCopy T, (Ico (lineHeight i - h) (lineHeight i)).indicator
      (fun _ => c^2 - F.charge lineHeight h i) t ≤ c^2 * grid n T h t := by
  classical
  let S := lineCell T h t
  have he : (∑ i : LineCopy T, (Ico (lineHeight i - h) (lineHeight i)).indicator
      (fun _ => c^2 - F.charge lineHeight h i) t) =
      S.card * c^2 - ∑ i ∈ S, F.charge lineHeight h i := by
    simp [S, lineCell, Set.indicator, ← Finset.sum_filter, Finset.sum_sub_distrib, nsmul_eq_mul]
  rw [he]
  have hn := mul_nonneg (sq_nonneg c) (grid_bounds n ht hh t).1
  by_cases hm : 1 < S.card
  · have hS : ∀ i ∈ S, ∀ j ∈ S, |lineHeight i - lineHeight j| ≤ h := by
      intro i hi j hj
      obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,hd,he⟩ := Finset.mem_filter.mp hj
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith only [hn, F.cluster_le hc hc' hk S hm hS]
  have hs : 0 ≤ ∑ i ∈ S, F.charge lineHeight h i :=
    Finset.sum_nonneg fun _ _ => F.charge_nonneg _ _ _
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with hz|hz
  · rw [hz, Nat.cast_zero, zero_mul]; linarith
  · rw [hz, Nat.cast_one, one_mul]
    exact (sub_le_self _ hs).trans (le_mul_of_one_le_right (sq_nonneg _)
      (lineCell_single ht hh hz n))

private theorem grid_charge_integral {T h c : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (F : LineFrame T) (hc : 0 ≤ c) (hc' : c ≤ 1) (hk : LineKernelLower F h c)
    (n : ℕ) :
    h * (Fintype.card (LineCopy T) * c^2 - ∑ i, F.charge lineHeight h i) ≤
      c^2 * ∫ t, grid n T h t := by
  classical
  let f (i : LineCopy T) := (Ico (lineHeight i - h) (lineHeight i)).indicator
    (fun _ => c^2 - F.charge lineHeight h i)
  have hi (i : LineCopy T) (_ : i ∈ Finset.univ) : Integrable (f i) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have he (i : LineCopy T) : (∫ t, f i t) = h * (c^2 - F.charge lineHeight h i) := by
    unfold f
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul,
      sub_sub_cancel, max_eq_left hh]
  have hg : Integrable (grid n T h) := by
    have hp : 0 ≤ h / (2:ℝ)^n := by positivity
    have e (t : ℝ) := grid_eq_signGrid ht hp n t
    simp_rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0), signGrid_expand] at e
    rw [funext e]
    exact (integrable_finsetSum _ fun A ha =>
      integrable_jointSign_defect ht hp (n := n) (Finset.mem_powerset.mp ha)).div_const _
  have hv := integral_mono (integrable_finsetSum _ hi) (hg.const_mul (c^2))
    (fun t => grid_charge_pointwise ht hh F hc hc' hk n t)
  rw [integral_finsetSum _ hi, integral_const_mul] at hv
  simpa only [he, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using hv

/-- Keep the distant squared entries and the compression remainder.
The estimate is uniform over every fixed or moving grid depth. -/
theorem parityMass_compression {T q c : ℝ} (ht : 1 < T) (hq : 0 < q)
    (hm : 0 < (Ncount T (2 * T) : ℝ)) (F : LineFrame T) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hk : LineKernelLower F (q / unfoldingScale T) c) (n : ℕ) :
    c^2 * (q - parityMass T q n) ≤
      q * ((F.energy - F.far lineHeight (q/unfoldingScale T) - F.remainder) /
        (Ncount T (2 * T) : ℝ) - 1) := by
  let h := q / unfoldingScale T
  have hs := scale_pos ht
  have hh := (div_pos hq hs).le
  have hv := mul_le_mul_of_nonneg_left (grid_charge_integral (zero_lt_one.trans ht).le
    hh F hc hc' hk n) hs.le
  rw [← mul_assoc, mul_div_cancel₀ _ hs.ne'] at hv
  have hr := sub_nonneg.mpr ((show (0:ℝ) ≤ 2*F.r by positivity).trans F.rank)
  have hu := mul_nonneg hq.le (mul_nonneg hr (sub_nonneg.mpr (pow_le_one₀ hc (n := 2) hc')))
  rw [F.energy_eq lineHeight h, parityMass]
  unfold h
  field_simp
  linarith only [hv,hu]

/-- A sufficient one-sided bound using only the energy outside the
projected far pairs and the retained square remainders. -/
def CompressedUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧ q < ε ∧
    ∀ᶠ T : ℝ in atTop, ∃ F : LineFrame T,
      LineKernelLower F (q/unfoldingScale T) (1/2) ∧
      (F.energy - F.far lineHeight (q/unfoldingScale T) - F.remainder) /
        (Ncount T (2 * T) : ℝ) ≤ 1 + ε

theorem sparseSignUpper_of_compressed (hu : CompressedUpper) : SparseSignUpper := by
  intro ε hε
  let δ := min (ε/8) (min 1 (ε / (8 * Real.exp 2)))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,hδ,hT⟩ := hu δ hd
  have h₁ : δ ≤ ε/8 := min_le_left _ _
  have h₂ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ ≤ ε / (8 * Real.exp 2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨q,hq,hδ.trans_le (h₁.trans (by linarith)),0,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), block_mass_pos, hT] with T ht hm h
  obtain ⟨F,hk,he⟩ := h
  rw [block_mass (zero_lt_one.trans ht).le] at hm
  have hb := parityMass_compression ht hq hm F (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk 0
  have hs := mul_le_mul_of_nonneg_left (he.trans (show 1 + δ ≤ 1 + ε/8 by linarith)) hq.le
  have hg := (abs_le.mp (SineParity.gridMass_linear hq (hδ.le.trans h₂) 0)).2
  have hh := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : (0:ℝ) < 8 * Real.exp 2)).mp (hδ.le.trans h₃)) hq.le
  rw [signError_eq ht hq.le]
  linarith only [hb,hg,hh,hs]

/-- Uniform continuity at zero on the unfolded scale, tested only
at differences between the actual critical copies. -/
def LineKernelLocal (F : ∀ T : ℝ, LineFrame T) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ d : ℝ, 0 < d ∧
    ∀ᶠ T : ℝ in atTop, LineKernelLower (F T) (d / unfoldingScale T) c

/-- A normalized upper estimate with slack B gives sign discrepancy
at most (B+ε)q, simultaneously for all sufficiently small widths and depths. -/
theorem signError_of_energy {B : ℝ} (hb : 0 ≤ B) {F : ∀ T : ℝ, LineFrame T}
    (hf : LineKernelLocal F)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (F T).energy / (Ncount T (2 * T) : ℝ) ≤ 1 + B + ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ δ →
      ∀ n : ℕ, signError T q n ≤ (B + ε)*q := by
  let c := Real.sqrt ((B+ε/4)/(B+ε/2))
  have hp : 0 < B+ε/2 := by positivity
  have hc : 0 < c := by unfold c; positivity
  have he : c^2 * (B+ε/2) = B+ε/4 := by
    rw [show c^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ (B+ε/4)/(B+ε/2))]
    field_simp
  have hc' : c < 1 := by
    by_contra! h
    have hle := mul_le_mul_of_nonneg_right (one_le_pow₀ h (n := 2)) hp.le
    linarith
  obtain ⟨d,hd,hf'⟩ := hf c hc hc'
  refine ⟨min d (min 1 (ε/(8*Real.exp 2))), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), block_mass_pos, hu (ε/4) (by positivity), hf']
    with T ht hm hE hk
  rw [block_mass (zero_lt_one.trans ht).le] at hm
  intro q hq hδ n
  obtain ⟨hd', h1, h2⟩ := (show q ≤ d ∧ q ≤ 1 ∧ q ≤ ε/(8*Real.exp 2) by
    simpa only [le_min_iff] using hδ)
  have hl : LineKernelLower (F T) (q / unfoldingScale T) c := fun i j hij =>
    hk i j (hij.trans (div_le_div_of_nonneg_right hd' (scale_pos ht).le))
  have hs := parityMass_compression ht hq hm (F T) hc.le hc'.le hl n
  have hu' : ((F T).energy - (F T).far lineHeight (q / unfoldingScale T) - (F T).remainder) /
      (Ncount T (2 * T) : ℝ) - 1 ≤ c^2 * (B+ε/2) := by
    rw [he]
    have hw := div_le_div_of_nonneg_right (show (F T).energy -
        (F T).far lineHeight (q / unfoldingScale T) - (F T).remainder ≤ (F T).energy from
      (sub_le_self _ (F T).remainder_nonneg).trans (sub_le_self _ ((F T).far_nonneg _ _))) hm.le
    linarith only [hE,hw]
  have hw : q - parityMass T q n ≤ q * (B+ε/2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
    exact hs.trans ((mul_le_mul_of_nonneg_left hu' hq.le).trans_eq (by ring))
  have hg := (abs_le.mp (SineParity.gridMass_linear hq h1 n)).2
  have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp h2) hq.le
  rw [signError_eq ht hq.le]
  linarith only [hg,hw,hh]

/-- With one fixed near-continuous kernel it suffices to recover the
entire excess by the far squared entries and retained remainders. -/
theorem sparseSignUpper_of_far {B : ℝ} {F : ∀ T : ℝ, LineFrame T}
    (hf : LineKernelLocal F)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (F T).energy / (Ncount T (2 * T) : ℝ) ≤ 1 + B + ε)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop,
      B - ε ≤ ((F T).far lineHeight (d / unfoldingScale T) + (F T).remainder) /
        (Ncount T (2 * T) : ℝ)) : SparseSignUpper := by
  apply sparseSignUpper_of_compressed
  intro ε hε
  obtain ⟨d,hd,hL⟩ := hl (ε/2) (half_pos hε)
  obtain ⟨r,hr,hR⟩ := hf (1/2) (by norm_num) (by norm_num)
  let q := min d (min r (ε/2))
  have hq : 0 < q := by unfold q; positivity
  have hqd : q ≤ d := min_le_left _ _
  have hqr : q ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨q,hq,lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε),?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hu (ε/2) (half_pos hε),hL,hR] with T ht hE hF hK
  have hs := (scale_pos ht).le
  refine ⟨F T,fun i j hij => hK i j (hij.trans (div_le_div_of_nonneg_right hqr hs)),?_⟩
  have hm : (F T).far lineHeight (d/unfoldingScale T) ≤
      (F T).far lineHeight (q/unfoldingScale T) := by
    refine Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro j hj
    obtain ⟨hj', hn⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj',fun he => hn (he.trans (div_le_div_of_nonneg_right hqd hs))⟩
  rw [sub_div, sub_div]
  rw [add_div] at hF
  linarith only [hF,hE,div_le_div_of_nonneg_right hm (Nat.cast_nonneg (Ncount T (2*T)))]

/-- info: 'RiemannResearch.Analysis.FixedRankContour.parityMass_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parityMass_compression

/-- info: 'RiemannResearch.Analysis.FixedRankContour.signError_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signError_of_energy

/-- info: 'RiemannResearch.Analysis.FixedRankContour.sparseSignUpper_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseSignUpper_of_far

end RiemannResearch.Analysis.FixedRankContour
