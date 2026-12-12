import RiemannResearch.Analysis.OccupiedWindowCompression
import RiemannResearch.Analysis.PrimeMellinMarkReadout
import RiemannResearch.Analysis.SampledHorizontalArgument
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separated critical pairs from signed contour jumps

The powers of 2 give exact weights at each height. A lower estimator uses
only the parity of the inclusive minus exclusive horizontal argument.
Both sums run over distinct heights in (T, 2T] and retain both orientations.
See also PrimeMellinMarkReadout for the finite polynomial minimum.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FixedRankContour
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs SignCompression
open ActualZeroCollisionCertificate SignedOccurrenceSlidingDetector
open PrimeMellinJumps PrimeMellinMomentRecovery PrimeMellinMarkReadout MontgomeryPrimeTrace

/-- Powers of one prime, evaluated at the critical mark. -/
def contourLine (t : ℝ) :=
  sInf (energiesAt (jumpMoment 1 t (Real.log 2)) 1)

/-- This also counts multiple critical roots at an ordinate shared with off-line roots. -/
theorem contourLine_eq (t : ℝ) :
    contourLine t =
      ∑ z ∈ ordinateFiber t, if z.re = 1 / 2 then (zeroMult z : ℝ) else 0 := by
  rw [contourLine, (atomWeight_isLeast zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty t (Real.log 2) 1).csInf_eq]
  simp_rw [mark_eq_one_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem contourLine_nonneg (t : ℝ) : 0 ≤ contourLine t := by
  rw [contourLine_eq]
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

/-- Parity of the zeroth jump, obtained without marking the real part. -/
def oddJump (t : ℝ) : ℝ :=
  ((⌊inclusiveHorizontalArgument t - exclusiveHorizontalArgument t⌋₊ % 2 : ℕ) : ℝ)

theorem oddJump_nonneg (t : ℝ) : 0 ≤ oddJump t := Nat.cast_nonneg _

def lineFiber (T t : ℝ) :=
  (Finset.univ : Finset (LineCopy T)).filter fun i => lineHeight i = t

theorem lineFiber_count {T t : ℝ} (ht : t ∈ heights T (2 * T)) :
    ((lineFiber T t).card : ℝ) = contourLine t := by
  classical
  obtain ⟨_,hlo,hhi⟩ := Finset.mem_filter.mp ht
  have he : (lineBlock T).filter (fun z => z.im = t) =
      (ordinateFiber t).filter (fun z => z.re = 1 / 2) := by
    ext z
    simp only [lineBlock, block, ordinateFiber, Finset.mem_filter, Finset.mem_sdiff, mem_cutoff]
    grind
  rw [contourLine_eq, ← Finset.sum_filter, ← he, Finset.sum_filter, ← Finset.sum_attach,
    lineFiber, Finset.card_filter, Fintype.sum_sigma]
  simp only [Finset.univ_eq_attach, Finset.sum_boole, Nat.cast_id, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases heq : x.1.im = t <;> simp [lineHeight, heq]

theorem lineHeight_mem {T : ℝ} (i : LineCopy T) :
    lineHeight i ∈ heights T (2 * T) := by
  classical
  obtain ⟨hb,_⟩ := Finset.mem_filter.mp i.1.property
  obtain ⟨hu,hl⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hz,hp,hhi⟩ := mem_cutoff.mp hu
  refine Finset.mem_filter.mpr ⟨?_,lt_of_not_ge (fun h =>
    hl (mem_cutoff.mpr ⟨hz,hp,h⟩)),hhi⟩
  exact Finset.mem_image.mpr ⟨⟨⟨i.1.1,hu⟩,i.2⟩, Finset.mem_univ _, rfl⟩

/-- Reflection also acts within a single height. -/
theorem fiberOrder_split (t : ℝ) :
    fiberOrder t = (∑ z ∈ ordinateFiber t, if z.re = 1 / 2 then zeroMult z else 0) +
      2 * ∑ z ∈ ordinateFiber t, if 1 / 2 < z.re then zeroMult z else 0 := by
  classical
  let f (z : ℂ) := if 1 / 2 < z.re then zeroMult z else 0
  have h : (∑ z ∈ ordinateFiber t, f (reflect z)) = ∑ z ∈ ordinateFiber t, f z := by
    apply Finset.sum_bij (fun z _ => reflect z)
    · exact fun _ hz => reflect_mem_fiber hz
    · intro a ha b hb hab
      simpa only [reflect_reflect] using congrArg reflect hab
    · intro z hz
      exact ⟨reflect z, reflect_mem_fiber hz, reflect_reflect z⟩
    · intro z _
      rfl
  change fiberOrder t = _ + 2 * ∑ z ∈ ordinateFiber t, f z
  rw [fiberOrder, two_mul, ← h]
  conv_rhs => rhs; rhs; rw [h]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [f, reflect_re, zetaSeam.mult_reflect z (mem_cutoff.mp (Finset.mem_filter.mp hz).1).1]
  rcases lt_trichotomy z.re (1 / 2) with hl|he|hr
  · rw [if_neg hl.ne, if_pos (by linarith : 1 / 2 < 1 - z.re), if_neg (not_lt.mpr hl.le)]
    simp
  · rw [if_pos he, if_neg (by linarith : ¬ 1 / 2 < 1 - z.re), if_neg (not_lt.mpr he.le)]
    simp
  · rw [if_neg hr.ne', if_neg (by linarith : ¬ 1 / 2 < 1 - z.re), if_pos hr]
    simp

theorem oddJump_eq {T t : ℝ} (hT : 1 < T) (ht : t ∈ heights T (2 * T)) :
    oddJump t = (((lineFiber T t).card % 2 : ℕ) : ℝ) := by
  obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp ht
  have h : (actualOrdinateMultiplicity (2 * T) t : ℝ) = (fiberOrder t : ℝ) := by
    rw [fiberOrder_eq_jumpZero zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty t 0,
      zeroModeJump_eq_heightOrder zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty hr]
  have he : (lineFiber T t).card =
      ∑ z ∈ ordinateFiber t, if z.re = 1 / 2 then zeroMult z else 0 := by
    have hs := lineFiber_count ht
    rw [contourLine_eq] at hs
    exact_mod_cast hs
  rw [oddJump, horizontalArgument_jump (hT.trans hl) hr, h, Nat.floor_natCast,
    fiberOrder_split, he]
  congr 1
  omega

theorem oddJump_le {T t : ℝ} (hT : 1 < T) (ht : t ∈ heights T (2 * T)) :
    oddJump t ≤ contourLine t := by
  rw [oddJump_eq hT ht, ← lineFiber_count ht]
  exact Nat.cast_le.mpr (Nat.mod_le _ _)

theorem sum_lineFiber (T : ℝ) (f : LineCopy T → ℝ) :
    (∑ t ∈ heights T (2 * T), ∑ i ∈ lineFiber T t, f i) = ∑ i, f i := by
  classical
  exact Finset.sum_fiberwise_of_maps_to (fun i _ => lineHeight_mem i) f

theorem sum_lineHeight (T : ℝ) (f : ℝ → ℝ) :
    (∑ i : LineCopy T, f (lineHeight i)) =
      ∑ t ∈ heights T (2 * T), contourLine t * f t := by
  rw [← sum_lineFiber T (fun i => f (lineHeight i))]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← lineFiber_count ht, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2

/-- Use a strict cut, including neither ties nor the two boundary differences. -/
def separated (h : ℝ) (G : ℝ → ℝ → ℝ) (s t : ℝ) :=
  if h < |s - t| then G s t else 0

/-- Weighted sum over the distinct occupied heights, in both directions. -/
def heightPairs (T h : ℝ) (G : ℝ → ℝ → ℝ) (w : ℝ → ℝ) : ℝ :=
  ∑ s ∈ heights T (2 * T), ∑ t ∈ heights T (2 * T),
    w s * w t * separated h G s t

/-- Height representation of the squared projected entries. The hypothesis only
concerns realized critical copies. It requires no extension property off their support. -/
def Represents {T : ℝ} (F : LineFrame T) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ i j : LineCopy T, F.g i j = G (lineHeight i) (lineHeight j)

theorem far_eq_heightPairs {T h : ℝ} (hh : 0 ≤ h) {F : LineFrame T}
    {G : ℝ → ℝ → ℝ} (hg : Represents F G) :
    F.far lineHeight h = heightPairs T h G contourLine := by
  classical
  have he (i : LineCopy T) :
      (∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ |lineHeight i - lineHeight j| ≤ h),
        F.g i j) = ∑ j : LineCopy T, separated h G (lineHeight i) (lineHeight j) := by
    rw [Finset.sum_filter, ← Finset.sum_erase_add _ (fun j : LineCopy T => separated h G
      (lineHeight i) (lineHeight j)) (Finset.mem_univ i)]
    simp [separated, not_le, show ∀ a b, F.g a b = G (lineHeight a) (lineHeight b) from hg, hh]
  rw [SignCompression.Frame.far]
  simp_rw [he]
  rw [sum_lineHeight T (fun s => ∑ j : LineCopy T, separated h G s (lineHeight j))]
  unfold heightPairs
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_lineHeight T (separated h G s), Finset.mul_sum]
  simp only [mul_assoc]

/-- Total incident mass per copy, with both orientations. -/
def incidence (T h : ℝ) (G : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ t ∈ heights T (2 * T), contourLine t * (separated h G s t + separated h G t s)

/-- Exact correction for pairs with at least one omitted endpoint.
The second sum undoes double counting of pairs with two omitted endpoints. -/
theorem heightPairs_sub (T h : ℝ) (G : ℝ → ℝ → ℝ) (w : ℝ → ℝ) :
    heightPairs T h G contourLine - heightPairs T h G w =
      (∑ s ∈ heights T (2 * T), (contourLine s - w s) * incidence T h G s) -
        heightPairs T h G (fun t => contourLine t - w t) := by
  let S := heights T (2 * T)
  let v := fun s => contourLine s - w s
  let R := separated h G
  have hs :
      (∑ s ∈ S, v s * incidence T h G s) =
        ∑ s ∈ S, ∑ t ∈ S, (v s * contourLine t + contourLine s * v t) * R s t := by
    simp only [incidence, S, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
        dsimp [R]; ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
        dsimp [R]; ring
  rw [hs]
  unfold heightPairs
  simp only [S, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
    dsimp [v,R]; ring

theorem heightPairs_nonneg {T h : ℝ} {G : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hg : ∀ s t, 0 ≤ G s t) (hw : ∀ t ∈ heights T (2 * T), 0 ≤ w t) :
    0 ≤ heightPairs T h G w := by
  refine Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun t ht =>
    mul_nonneg (mul_nonneg (hw s hs) (hw t ht)) ?_
  unfold separated
  split
  · exact hg _ _
  · exact le_rfl

theorem oddPairs_le_far {T h : ℝ} (ht : 1 < T) (hh : 0 ≤ h) {F : LineFrame T}
    {G : ℝ → ℝ → ℝ} (hG : ∀ s t, 0 ≤ G s t) (hg : Represents F G) :
    heightPairs T h G oddJump ≤ F.far lineHeight h := by
  rw [far_eq_heightPairs hh hg]
  refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht' => ?_
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul (oddJump_le ht hs) (oddJump_le ht ht') (oddJump_nonneg t)
      (contourLine_nonneg s)) ?_
  unfold separated
  split
  · exact hG _ _
  · exact le_rfl

/-- A strict positive gap keeps both endpoints outside the charged region.
Omitted copies are charged only at their own height. -/
theorem oddJump_loss_le {T h c : ℝ} (ht : 1 < T) (hh : 0 ≤ h)
    {F : LineFrame T} (hc : 0 ≤ c) (hc' : c ≤ 1) (hk : LineKernelLower F 0 c) :
    c^2 * (∑ t ∈ heights T (2 * T), (contourLine t - oddJump t)) ≤
      F.energy - Ncount T (2 * T) - F.far lineHeight h - F.remainder := by
  have hl : c^2 * (∑ t ∈ heights T (2 * T), (contourLine t - oddJump t)) ≤
      ∑ i, F.charge lineHeight h i := by
    rw [← sum_lineFiber T (F.charge lineHeight h), Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht' => ?_
    rw [oddJump_eq ht ht', ← lineFiber_count ht']
    by_cases hm : 1 < (lineFiber T t).card
    · have he (i : LineCopy T) (hi : i ∈ lineFiber T t) :
          lineHeight i = t := (Finset.mem_filter.mp hi).2
      have hcut (i j : LineCopy T) (hij : |lineHeight i - lineHeight j| ≤ (0:ℝ)) :
          c ≤ F.K i j := hk i j hij
      have h1 := F.cluster_le (x := lineHeight) (h := 0) hc hc' hcut (lineFiber T t) hm
        (fun i hi j hj => by rw [he i hi, he j hj, sub_self, abs_zero])
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (sq_nonneg c)).trans
        (h1.trans (Finset.sum_le_sum fun i _ => ?_))
      unfold Frame.charge
      refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => sq_nonneg _))
      intro j hj
      obtain ⟨hj',he'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj', he'.trans hh⟩
    · rw [Nat.mod_eq_of_lt (by omega : (lineFiber T t).card < 2), sub_self, mul_zero]
      exact Finset.sum_nonneg fun i _ => F.charge_nonneg _ _ _
  rw [F.energy_eq lineHeight h]
  have hr := F.rank
  linarith only [hl,hr, Nat.cast_nonneg (α := ℝ) F.r]

def incidenceMoment (T h : ℝ) (G : ℝ → ℝ → ℝ) :=
  ∑ s ∈ heights T (2 * T), contourLine s * (incidence T h G s)^2

theorem incidenceMoment_nonneg (T h : ℝ) (G : ℝ → ℝ → ℝ) :
    0 ≤ incidenceMoment T h G :=
  Finset.sum_nonneg fun s _ => mul_nonneg (contourLine_nonneg s) (sq_nonneg _)

/-- All quantities are unnormalized. The incidence moment is needed only to
bound the loss when passing from the marked jumps to the horizontal parity. -/
theorem oddPairs_error_sq {T h c : ℝ} (ht : 1 < T) (hh : 0 ≤ h) {F : LineFrame T}
    {G : ℝ → ℝ → ℝ} (hG : ∀ s t, 0 ≤ G s t) (hg : Represents F G)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hk : LineKernelLower F 0 c) :
    c^2 * (F.far lineHeight h - heightPairs T h G oddJump)^2 ≤
      (F.energy - Ncount T (2 * T) - F.far lineHeight h - F.remainder) *
        incidenceMoment T h G := by
  let e := fun t => contourLine t - oddJump t
  let S := heights T (2 * T)
  have hn (t : ℝ) (h : t ∈ S) : 0 ≤ e t := sub_nonneg.mpr (oddJump_le ht h)
  have hu : F.far lineHeight h - heightPairs T h G oddJump ≤
      ∑ t ∈ S, e t * incidence T h G t := by
    rw [far_eq_heightPairs hh hg, heightPairs_sub]
    exact sub_le_self _ (heightPairs_nonneg hG hn)
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) S
    (r := fun x => e x * incidence T h G x)
    (f := e) (g := fun x => contourLine x * (incidence T h G x)^2)
    hn (fun x _ => mul_nonneg (contourLine_nonneg x) (sq_nonneg _))
    (fun x hx => by
      rw [mul_pow, sq (e x), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sub_le_self _ (oddJump_nonneg _)) (sq_nonneg _)) (hn x hx))
  have hlo := sub_nonneg.mpr (oddPairs_le_far ht hh hG hg)
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hlo hu 2).trans hs)
    (sq_nonneg c)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (oddJump_loss_le ht hh hc hc' hk)
    (incidenceMoment_nonneg _ _ _)


/-- Width chosen before height. Includes the rank and square remainder. -/
def FarLower (F : ∀ T : ℝ, LineFrame T) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop,
    B - ε ≤ ((F T).far lineHeight (d / unfoldingScale T) + (F T).remainder) /
      (Ncount T (2 * T) : ℝ)

/-- Only the parity of the horizontal jumps enters the pair weights. -/
def OddFarLower (F : ∀ T : ℝ, LineFrame T) (G : ℝ → ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop,
    B - ε ≤ (heightPairs T (d / unfoldingScale T) (G T) oddJump + (F T).remainder) /
      (Ncount T (2 * T) : ℝ)

def FrameUpper (F : ∀ T : ℝ, LineFrame T) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    (F T).energy / (Ncount T (2 * T) : ℝ) ≤ 1 + B + ε

theorem farLower_of_odd {F : ∀ T : ℝ, LineFrame T} {G : ℝ → ℝ → ℝ → ℝ} {B : ℝ}
    (hG : ∀ T s t, 0 ≤ G T s t) (hg : ∀ T, Represents (F T) (G T))
    (ho : OddFarLower F G B) : FarLower F B := by
  intro ε hε
  obtain ⟨d,hd,he⟩ := ho ε hε
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),he] with T ht h
  exact h.trans (div_le_div_of_nonneg_right
    (add_le_add (oddPairs_le_far ht (div_pos hd (scale_pos ht)).le (hG T) (hg T)) le_rfl)
    (Nat.cast_nonneg _))

/-- Sufficient direction. No row moment or spacing law is assumed. -/
theorem sparseSignUpper_of_oddFar {F : ∀ T : ℝ, LineFrame T}
    {G : ℝ → ℝ → ℝ → ℝ} {B : ℝ}
    (hf : LineKernelLocal F) (hu : FrameUpper F B)
    (hG : ∀ T s t, 0 ≤ G T s t) (hg : ∀ T, Represents (F T) (G T))
    (ho : OddFarLower F G B) : SparseSignUpper :=
  sparseSignUpper_of_far hf hu (farLower_of_odd hG hg ho)

/-- For the converse a bounded average square of the two-sided row sums
suffices. The heights, marks and kernel all come from the same block. -/
def IncidenceBound (G : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 ≤ h →
    incidenceMoment T h (G T) ≤ C * (Ncount T (2 * T) : ℝ)

theorem farLower_iff_odd {F : ∀ T : ℝ, LineFrame T}
    {G : ℝ → ℝ → ℝ → ℝ} {B : ℝ}
    (hf : LineKernelLocal F) (hu : FrameUpper F B)
    (hG : ∀ T s t, 0 ≤ G T s t) (hg : ∀ T, Represents (F T) (G T))
    (hi : IncidenceBound G) : FarLower F B ↔ OddFarLower F G B := by
  refine ⟨?_, farLower_of_odd hG hg⟩
  intro hl ε hε
  obtain ⟨C,hC,hI⟩ := hi
  let δ := min (ε / 2) (ε^2 / (32 * C))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ ≤ ε / 2 := min_le_left _ _
  have hCδ : δ * (32 * C) ≤ ε^2 :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 32 * C)).mp (min_le_right _ _)
  obtain ⟨d,hd,hL⟩ := hl δ hδ
  obtain ⟨r,hr,hR⟩ := hf (1 / 2) (by norm_num) (by norm_num)
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos,hI,hL,hu δ hδ,hR]
    with T ht hm hI' hL' hU' hR'
  rw [block_mass (zero_lt_one.trans ht).le] at hm
  let D : ℝ := Ncount T (2 * T)
  let h := d / unfoldingScale T
  have hh : 0 ≤ h := (div_pos hd (scale_pos ht)).le
  have hk : LineKernelLower (F T) 0 (1 / 2) :=
    fun i j hij => hR' i j (hij.trans (div_pos hr (scale_pos ht)).le)
  have hu' := (div_le_iff₀ hm).mp hU'
  have hl' := (le_div_iff₀ hm).mp hL'
  have hb : (F T).energy - D - (F T).far lineHeight h - (F T).remainder ≤ 2 * δ * D := by
    unfold D h
    linarith only [hu',hl']
  have hs := (oddPairs_error_sq ht hh (hG T) (hg T) (by norm_num) (by norm_num) hk).trans
    (mul_le_mul hb (hI' h hh) (incidenceMoment_nonneg _ _ _) (by unfold D; positivity))
  let z := (F T).far lineHeight h - heightPairs T h (G T) oddJump
  have hz : z ≤ ε / 2 * D := by
    have hs' : (1 / 2 : ℝ)^2 * z^2 ≤ 2 * δ * D * (C * D) := hs
    have H : z^2 ≤ (ε / 2 * D)^2 := by
      linarith only [hs', mul_le_mul_of_nonneg_right hCδ (sq_nonneg D)]
    exact le_of_sq_le_sq H (by unfold D; positivity)
  apply (le_div_iff₀ hm).mpr
  unfold z h D at hz
  linarith only [hl',hz,mul_le_mul_of_nonneg_right he hm.le]

/-- info: 'RiemannResearch.Analysis.FixedRankContour.far_eq_heightPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_eq_heightPairs

/-- info: 'RiemannResearch.Analysis.FixedRankContour.oddPairs_error_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oddPairs_error_sq

/-- info: 'RiemannResearch.Analysis.FixedRankContour.sparseSignUpper_of_oddFar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseSignUpper_of_oddFar

/-- info: 'RiemannResearch.Analysis.FixedRankContour.farLower_iff_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farLower_iff_odd

end RiemannResearch.Analysis.FixedRankContour
