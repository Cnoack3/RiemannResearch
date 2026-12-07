import RiemannResearch.Analysis.DyadicSupportedBandBlocks
import RiemannResearch.Analysis.GLSSHorizontalThirdMoment
import RiemannResearch.Analysis.DyadicHMHContour

/-! # Uniform deletion of endpoints of an exact ordinate gap

Deleting X occurrence labels from a finite sample changes each translated
singleton count by at most 2 sqrt(X Q₃), where Q₃ is the sum of the cubes
of its ordinate multiplicities. This is uniform over the translation. -/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.DyadicSingletonBandDeletion
open ActualZeroOrdinate DyadicPrimeGapZeroMode

def fibre (s : Finset ℕ) (h : ℕ → ℝ) (t : ℝ) : ℝ :=
  ((s.filter (fun i => h i = t)).card : ℝ)

def cubic (s : Finset ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.image h, (fibre s h t)^3

def pairs (s t : Finset ℕ) (h : ℕ → ℝ) (d : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, if h j = h i+d then (1:ℝ) else 0

private theorem fibre_nonneg (s : Finset ℕ) (h : ℕ → ℝ) (t : ℝ) : 0 ≤ fibre s h t :=
  Nat.cast_nonneg _

private theorem pairs_eq (s t : Finset ℕ) (h : ℕ → ℝ) (d : ℝ) :
    pairs s t h d = ∑ i ∈ s, fibre t h (h i+d) := by
  simp [pairs, fibre, Finset.sum_boole]

private theorem pairs_swap (s t : Finset ℕ) (h : ℕ → ℝ) (d : ℝ) :
    pairs s t h d = pairs t s h (-d) := by
  unfold pairs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have he : h j = h i + d ↔ h i = h j + -d := by constructor <;> intro hh <;> linarith
  simp only [he]

private theorem translated_cubic_le (s : Finset ℕ) (h : ℕ → ℝ) (d : ℝ) :
    (∑ t ∈ s.image h, (fibre s h (t+d))^3) ≤ cubic s h := by
  let S := s.image h
  let V := S.image (fun t : ℝ => t+d)
  have he : (∑ t ∈ S, (fibre s h (t+d))^3) = ∑ v ∈ V, (fibre s h v)^3 := by
    change (∑ t ∈ S, (fibre s h (t+d))^3) = ∑ v ∈ S.image (fun t : ℝ => t+d), (fibre s h v)^3
    symm
    apply Finset.sum_image
    intro a _ b _ hab
    exact add_right_cancel (show a+d = b+d from hab)
  rw [he]
  have hzero : ∀ v ∈ V \ S, (fibre s h v)^3 = 0 := by
    intro v hv
    have hn := (Finset.mem_sdiff.mp hv).2
    have hempty : s.filter (fun i => h i=v) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      obtain ⟨hi, hv⟩ := Finset.mem_filter.mp hi
      exact hn (Finset.mem_image.mpr ⟨i,hi,hv⟩))
    simp [fibre,hempty]
  calc
    (∑ v ∈ V, (fibre s h v)^3) ≤ ∑ v ∈ V ∪ S, (fibre s h v)^3 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun v _ _ => pow_nonneg (fibre_nonneg ..) 3)
    _ = cubic s h := by
      have hu : V ∪ S = (V \ S) ∪ S := by
        ext v
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hd : Disjoint (V \ S) S := Finset.disjoint_left.mpr
        (fun _ hv hs => (Finset.mem_sdiff.mp hv).2 hs)
      rw [hu, Finset.sum_union hd, Finset.sum_eq_zero hzero, zero_add]
      rfl

private theorem shifted_row_square_le (s : Finset ℕ) (h : ℕ → ℝ) (d : ℝ) :
    (∑ i ∈ s, (fibre s h (h i+d))^2) ≤ cubic s h := by
  let S := s.image h
  let m := fibre s h
  have hf := Finset.sum_fiberwise_of_maps_to' (s := s) (t := S) (g := h)
    (fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩) (fun v => (m (v+d))^2)
  have hid : (∑ i ∈ s, (m (h i+d))^2) = ∑ v ∈ S, m v * (m (v+d))^2 := by
    rw [← hf]
    apply Finset.sum_congr rfl
    intro v _
    simp [m, fibre, nsmul_eq_mul]
  have hy (v : ℝ) : 3*(m v*(m (v+d))^2) ≤ (m v)^3 + 2*(m (v+d))^3 := by
    have hh := mul_nonneg (sq_nonneg (m v-m (v+d))) (add_nonneg (fibre_nonneg s h v)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (fibre_nonneg s h (v+d))))
    nlinarith only [hh]
  have H := Finset.sum_le_sum (s := S) (fun v _ => hy v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  change 3*(∑ v ∈ S, m v*(m (v+d))^2) ≤ cubic s h + 2*(∑ v ∈ S, (m (v+d))^3) at H
  have hshift := translated_cubic_le s h d
  change (∑ v ∈ S, (m (v+d))^3) ≤ cubic s h at hshift
  rw [hid]
  linarith

/-- The bound for one orientation uses only the cubic fibre mass. -/
theorem one_endpoint_bound {s e : Finset ℕ} (he : e ⊆ s) (h : ℕ → ℝ) (d : ℝ) :
    pairs e s h d ≤ Real.sqrt ((e.card:ℝ)*cubic s h) := by
  rw [pairs_eq]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) e
    (r := fun i => fibre s h (h i+d)) (f := fun _ => (1:ℝ)) (g := fun i => (fibre s h (h i+d))^2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg he (fun i _ _ => sq_nonneg (fibre s h (h i+d)))).trans
    (shifted_row_square_le s h d)
  have hx := hcs.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  exact (Real.le_sqrt_of_sq_le hx)

private theorem pairs_add_left {a b : Finset ℕ} (hab : Disjoint a b)
    (s : Finset ℕ) (h : ℕ → ℝ) (d : ℝ) :
    pairs (a ∪ b) s h d = pairs a s h d + pairs b s h d := Finset.sum_union hab

private theorem deletion_of_rows {s k : Finset ℕ} (hk : k ⊆ s) (h : ℕ → ℝ) (d b : ℝ)
    (h1 : pairs (s \ k) s h d ≤ b) (hm : pairs (s \ k) s h (-d) ≤ b) :
    0 ≤ pairs s s h d - pairs k k h d ∧ pairs s s h d - pairs k k h d ≤ 2*b := by
  let e := s \ k
  have he : e ⊆ s := Finset.sdiff_subset
  have hd : Disjoint e k := Finset.disjoint_left.mpr (fun _ hi hki => (Finset.mem_sdiff.mp hi).2 hki)
  have hu : e ∪ k = s := by
    ext i
    simp only [e,Finset.mem_union,Finset.mem_sdiff]
    by_cases hi : i ∈ k
    · simp [hi,hk hi]
    · simp [hi]
  have hl := pairs_add_left hd s h d
  rw [hu] at hl
  have hr := pairs_add_left hd k h (-d)
  rw [hu, ← pairs_swap k s h d, ← pairs_swap k k h d] at hr
  have hsub : pairs e k h (-d) ≤ pairs e s h (-d) := by
    unfold pairs
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum_of_subset_of_nonneg hk (fun j _ _ => by split <;> norm_num)
  have h2 := hsub.trans hm
  have nonneg (a b : Finset ℕ) (v : ℝ) : 0 ≤ pairs a b h v := by
    rw [pairs_eq]; exact Finset.sum_nonneg (fun i _ => fibre_nonneg ..)
  change 0 ≤ _ ∧ _ ≤ 2 * b
  constructor <;> linarith [nonneg e k (-d),nonneg e s d]

/-- Removal of either endpoint costs at most twice the one-orientation bound. -/
theorem both_endpoints_bound {s k : Finset ℕ} (hk : k ⊆ s) (h : ℕ → ℝ) (d : ℝ) :
    0 ≤ pairs s s h d - pairs k k h d ∧
    pairs s s h d - pairs k k h d ≤ 2*Real.sqrt (((s \ k).card:ℝ)*cubic s h) := by
  exact deletion_of_rows hk h d _ (one_endpoint_bound Finset.sdiff_subset h d)
    (one_endpoint_bound Finset.sdiff_subset h (-d))

def retainedReading (T u : ℝ) (k : Finset ℕ) : ℝ :=
  pairs k k (cutoffOrdinate (2*T)) (u/scale T) / ((ranks T).card : ℝ)

theorem horizontal_eq_pairs {T u : ℝ} (hT : 2*Real.pi < T) (hu : u ≠ 0)
    (hn : (ranks T).Nonempty) :
    horizontalMean T u u = retainedReading T u (ranks T) := by
  have hh := SignedPairEndpoints.singleton_identity hT (by rwa [signedRanks_eq]) u
  rw [if_neg hu,zero_add] at hh
  rw [hh]
  unfold actualIntervalMean retainedReading pairs
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hzero : weight T u u i i = 0 := by
    simp only [weight, sub_self, mul_zero]
    exact if_neg (fun h => hu (le_antisymm h.1 h.2))
  have hsum := Finset.sum_erase_add (ranks T) (weight T u u i) hi
  rw [hzero,add_zero] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  have hiff : (u ≤ scale T * (cutoffOrdinate (2*T) j-cutoffOrdinate (2*T) i) ∧
      scale T * (cutoffOrdinate (2*T) j-cutoffOrdinate (2*T) i) ≤ u) ↔
      cutoffOrdinate (2*T) j = cutoffOrdinate (2*T) i + u / scale T := by
    have hL := (scale_pos hT).ne'
    constructor
    · intro he
      have hx : cutoffOrdinate (2*T) j-cutoffOrdinate (2*T) i = u/scale T :=
        (eq_div_iff hL).mpr (by rw [mul_comm]; exact le_antisymm he.2 he.1)
      linarith only [hx]
    · intro he
      have hx : cutoffOrdinate (2*T) j-cutoffOrdinate (2*T) i = u/scale T := by linarith only [he]
      have hy := (eq_div_iff hL).mp hx
      rw [mul_comm] at hy
      exact ⟨hy.ge,hy.le⟩
  simp only [weight,hiff]

/-- This estimate holds at every admissible height, including every exceptional
height in the singleton theorem, and is uniform over all nonzero unfolded gaps. -/
theorem signed_singleton_deletion {T : ℝ} (hT : 2*Real.pi < T) (hn : (ranks T).Nonempty)
    {k : Finset ℕ} (hk : k ⊆ ranks T) (u : ℝ) (hu : u ≠ 0) :
    0 ≤ horizontalMean T u u - retainedReading T u k ∧
    horizontalMean T u u - retainedReading T u k ≤
      2*Real.sqrt ((((ranks T) \ k).card:ℝ)*cubic (ranks T) (cutoffOrdinate (2*T))) / ((ranks T).card:ℝ) := by
  rw [horizontal_eq_pairs hT hu hn]
  unfold retainedReading
  rw [← sub_div]
  obtain ⟨h0,hb⟩ := both_endpoints_bound hk (cutoffOrdinate (2*T)) (u/scale T)
  exact ⟨div_nonneg h0 (Nat.cast_nonneg _),div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)⟩

private theorem fibre_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → ∀ y : ℝ,
      fibre (ranks T) (cutoffOrdinate (2*T)) y ≤ C*Real.log (2*T+3) := by
  obtain ⟨C,hC,h⟩ := MontgomeryLocalMass.exists_actual_cauchy_row_bound
  refine ⟨C,hC,?_⟩
  intro T ht y
  have hsub : ranks T ⊆ Finset.range (Ncount 0 (2*T)) := fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hx := Finset.card_le_card (Finset.filter_subset_filter (p := fun i => cutoffOrdinate (2*T) i=y) hsub)
  have hs := cutoffOrdinate_sum (2*T) (fun z => if z=y then (1:ℝ) else 0)
  have hh (i : Copies (2*T)) : (if copyOrdinate (2*T) i=y then (1:ℝ) else 0) ≤
      MontgomeryPoisson.cauchyWeight (y-copyOrdinate (2*T) i) := by
    by_cases hi : copyOrdinate (2*T) i=y
    · simp [hi,MontgomeryPoisson.cauchyWeight]
    · simpa [hi] using MontgomeryLocalMass.cauchyWeight_nonneg (y-copyOrdinate (2*T) i)
  calc
    _ ≤ (((Finset.range (Ncount 0 (2*T))).filter (fun i => cutoffOrdinate (2*T) i=y)).card : ℝ) := by
      unfold fibre
      exact_mod_cast hx
    _ = ∑ i : Copies (2*T), if copyOrdinate (2*T) i=y then (1:ℝ) else 0 := by simpa only [Finset.sum_boole] using hs
    _ ≤ _ := (Finset.sum_le_sum (fun i _ => hh i)).trans (h (2*T) (by linarith) y)

/-- An unconditional all-height estimate for deleting the exterior of the
Ingham strip in a signed singleton. It is uniform in the unfolded gap. -/
theorem ingham_singleton_deletion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ : ℝ, 0 ≤ δ → ∀ u : ℝ, u ≠ 0 →
      |horizontalMean T u u - retainedReading T u
        (DyadicSupportedAnchors.retained T 0 (DyadicSupportedAnchors.band T δ))| ≤
        C*(Real.log (2*T))^3*Real.exp (-(4/3:ℝ)*Real.log (2*T)*δ) := by
  obtain ⟨A,hA,hI⟩ := DyadicSupportedAnchors.ingham_block_loss
  obtain ⟨B,hB,hrow⟩ := fibre_log_bound
  refine ⟨4*B*A,by positivity,?_⟩
  filter_upwards [hI,eventually_gt_atTop (2*Real.pi),eventually_anchor_nonempty] with T hI hπ hn
  intro δ hδ u hu
  rw [signedRanks_eq] at hn
  have ht : 3 < 2*T := by linarith [Real.pi_gt_three]
  have ht0 : 0 < T := by linarith
  let K := DyadicSupportedAnchors.retained T 0 (DyadicSupportedAnchors.band T δ)
  let X : ℝ := ((ranks T \ K).card : ℝ)
  let D : ℝ := (ranks T).card
  let L := Real.log (2*T)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlog : Real.log (2*T+3) ≤ 2*L := by
    calc
      _ ≤ Real.log ((2*T)*(2*T)) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by linarith : 2*T ≠ 0) (by linarith : 2*T ≠ 0)]; ring
  have hk := DyadicSupportedAnchors.retained_subset T 0 (DyadicSupportedAnchors.band T δ)
  have hX : X/D ≤ A*L^2*Real.exp (-(4/3:ℝ)*L*δ) := by
    have he := hI 0 δ hδ
    simp only [Nat.cast_zero,zero_div,zero_add,one_mul] at he
    change (((ranks T \ K).card : ℝ)/D) ≤ _
    rw [Finset.card_sdiff_of_subset hk]
    exact he
  have hor (d : ℝ) : pairs (ranks T \ K) (ranks T) (cutoffOrdinate (2*T)) d ≤ X*(B*(2*L)) := by
    rw [pairs_eq]
    calc
      _ ≤ ∑ _i ∈ ranks T \ K, B*(2*L) := Finset.sum_le_sum (fun i _ =>
        (hrow T ht0.le _).trans (mul_le_mul_of_nonneg_left hlog hB.le))
      _ = _ := by simp [X,nsmul_eq_mul]
  obtain ⟨h0,he⟩ := deletion_of_rows hk (cutoffOrdinate (2*T)) (u/scale T) _
    (hor (u/scale T)) (hor (-(u/scale T)))
  rw [horizontal_eq_pairs hπ hu hn]
  unfold retainedReading
  rw [← sub_div, abs_of_nonneg (div_nonneg h0 (Nat.cast_nonneg _))]
  calc
    _ ≤ (2*(X*(B*(2*L))))/D := div_le_div_of_nonneg_right he (Nat.cast_nonneg _)
    _ = (X/D)*(4*B*L) := by ring
    _ ≤ (A*L^2*Real.exp (-(4/3:ℝ)*L*δ))*(4*B*L) :=
      mul_le_mul_of_nonneg_right hX (by positivity)
    _ = _ := by ring

open ActualZeroCollisionCertificate GLSSHorizontalThirdMoment in
/-- The dyadic cubic fibre mass is bounded by the actual prefix cubic mass. -/
theorem dyadic_cubic_le (T : ℝ) : cubic (ranks T) (cutoffOrdinate (2*T)) ≤ horizontalThird (2*T) := by
  classical
  let s := ranks T
  let h := cutoffOrdinate (2*T)
  let m : ℝ → ℝ := fun v => actualOrdinateMultiplicity (2*T) v
  have hsub : s ⊆ Finset.range (Ncount 0 (2*T)) := fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hM (v : ℝ) : fibre s h v ≤ m v := by
    have hc := Finset.card_le_card (Finset.filter_subset_filter (p := fun i => h i=v) hsub)
    have hs := cutoffOrdinate_sum (2*T) (fun w => if w=v then (1:ℕ) else 0)
    simp only [Finset.sum_boole] at hs
    change ((s.filter (fun i => h i=v)).card:ℝ) ≤
      (((Finset.univ : Finset (Copies (2*T))).filter (fun i => copyOrdinate (2*T) i=v)).card:ℝ)
    exact_mod_cast hc.trans_eq hs
  have hun (i : ℕ) (hi : i ∈ s) : h i ∈ actualOrdinateSupport (2*T) := by
    obtain ⟨c, hc⟩ := mem_chronologicalList.mp (cutoffOrdinate_mem (Finset.mem_range.mp (hsub hi)))
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
  have him : s.image h ⊆ actualOrdinateSupport (2*T) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact hun i hi
  apply (Finset.sum_le_sum (s := s.image h) (g := fun v => (m v)^3)
    (fun v _ => pow_le_pow_left₀ (fibre_nonneg ..) (hM v) 3)).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg him (fun v _ _ => by dsimp [m]; positivity)

open GLSSHorizontalThirdMoment in
/-- With the published cubic moment input, o(D) exceptional labels may be
deleted uniformly in every nonzero gap, along every sufficiently large real
cutoff height, including the exceptional heights of that gap. -/
theorem uniform_deletion_of_cubic (h3 : CubicUpper) (k : ℝ → Finset ℕ)
    (hk : ∀ᶠ T : ℝ in atTop, k T ⊆ ranks T)
    (hx : Tendsto (fun T => (((ranks T) \ k T).card:ℝ)/((ranks T).card:ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, u ≠ 0 →
      |horizontalMean T u u - retainedReading T u (k T)| < ε := by
  obtain ⟨C,hC,hM⟩ := h3
  have htop : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
    tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b/2)).mono (fun _ h => by linarith))
  have hr := DyadicHMHContour.total_count_div_dyadic_count.eventually_lt_const (by norm_num : (2:ℝ)<3)
  intro ε hε
  have hsmall := hx.eventually_lt_const (div_pos (sq_pos_of_pos hε) (by positivity : 0 < 12*C))
  filter_upwards [hk,hsmall,hr,htop.eventually hM,eventually_gt_atTop (2*Real.pi),eventually_anchor_nonempty] with T hk hx hr hM hπ hn
  have ht : 0 < T := (by positivity : 0 < 2*Real.pi).trans hπ
  rw [signedRanks_eq] at hn
  let D : ℝ := (ranks T).card
  let X : ℝ := ((ranks T) \ k T).card
  let Q := cubic (ranks T) (cutoffOrdinate (2*T))
  have hd : 0 < D := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  have hD : D = (Ncount T (2*T):ℝ) := by dsimp [D]; rw [← signedRanks_eq,ranks_card_eq ht.le]
  change (Ncount 0 (2*T):ℝ)/(Ncount T (2*T):ℝ) < 3 at hr
  rw [← hD] at hr
  have hQ : Q ≤ C*(3*D) := (dyadic_cubic_le T).trans (hM.trans
    (mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hr).le hC.le))
  have hX : X*(12*C) < ε^2*D := by
    change X/D < ε^2/(12*C) at hx
    exact (div_lt_div_iff₀ hd (by positivity)).mp hx
  have hprod : X*Q < (ε*D/2)^2 := by
    have hz : 0 ≤ X := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hQ hz, mul_lt_mul_of_pos_right hX hd]
  have hsq : Real.sqrt (X*Q) < ε*D/2 := (Real.sqrt_lt' (by positivity)).mpr hprod
  intro u hu
  obtain ⟨h0,hb⟩ := signed_singleton_deletion hπ hn hk u hu
  rw [abs_of_nonneg h0]
  apply hb.trans_lt
  apply (div_lt_iff₀ hd).mpr
  change 2*Real.sqrt (X*Q) < ε*D
  linarith

/-- Only the retained resonant pairs at exceptional heights enter the remaining
criterion, with the quantifiers taken separately for each prescribed gap. -/
def ExceptionalComparison (S : Set ℝ) (k : ℝ → Finset ℕ) : Prop :=
  ∃ E : Set ℝ, E.Countable ∧ ∀ u ∈ S, u ≠ 0 →
    (Tendsto (fun T => horizontalMean T u u) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ∈ E → retainedReading T u (k T) < ε)

private theorem exceptional_of_uniform (S : Set ℝ) (hS : S.Countable) (k : ℝ → Finset ℕ)
    (hk : ∀ᶠ T : ℝ in atTop, k T ⊆ ranks T)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, u ≠ 0 →
      |horizontalMean T u u - retainedReading T u (k T)| < ε) :
    ExceptionalComparison S k := by
  obtain ⟨E,hE,he⟩ := singleton_tests_off_countable_heights S hS
  refine ⟨E,hE,?_⟩
  intro u hu hu0
  constructor
  · intro hl ε hε
    filter_upwards [hl.eventually_lt_const hε,hk,eventually_gt_atTop (2*Real.pi),eventually_anchor_nonempty] with T hT hk hπ hn
    rw [signedRanks_eq] at hn
    have ha := (signed_singleton_deletion hπ hn hk u hu0).1
    exact fun _ => (sub_nonneg.mp ha).trans_lt hT
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh := half_pos hε
    filter_upwards [h (ε/2) hh,hclose (ε/2) hh,
      eventually_gt_atTop (2*Real.pi),eventually_anchor_nonempty] with T hT hbound hπ hn
    change dist (horizontalMean T u u) 0 < ε
    rw [Real.dist_eq,sub_zero]
    by_cases hTE : T ∈ E
    · have ha := (abs_lt.mp (hbound u hu0)).2
      rw [signedRanks_eq] at hn
      have hz : 0 ≤ horizontalMean T u u := by
        rw [horizontal_eq_pairs hπ hu0 hn,retainedReading,pairs_eq]
        exact div_nonneg (Finset.sum_nonneg (fun i _ => fibre_nonneg ..)) (Nat.cast_nonneg _)
      rw [abs_of_nonneg hz]
      linarith only [ha,hT hTE]
    · rw [(he T hTE hπ u hu hu0).2,abs_zero]
      exact hε


/-- The cubic moment input permits any vanishing fraction of removed labels. -/
theorem limit_iff_kept_exceptional (S : Set ℝ) (hS : S.Countable)
    (h3 : GLSSHorizontalThirdMoment.CubicUpper) (k : ℝ → Finset ℕ)
    (hk : ∀ᶠ T : ℝ in atTop, k T ⊆ ranks T)
    (hx : Tendsto (fun T => (((ranks T) \ k T).card:ℝ)/((ranks T).card:ℝ)) atTop (𝓝 0)) :
    ExceptionalComparison S k :=
  exceptional_of_uniform S hS k hk (uniform_deletion_of_cubic h3 k hk hx)

/-- This exceptional-height reduction has no moment or zero-density
hypothesis. The only asymptotic premise specifies the chosen strip widths. -/
theorem ingham_limit_iff_kept_exceptional (S : Set ℝ) (hS : S.Countable)
    (δ : ℝ → ℝ) (hδ : ∀ᶠ T : ℝ in atTop, 0 ≤ δ T)
    (hw : Tendsto (fun T : ℝ => (Real.log (2*T))^3 *
      Real.exp (-(4/3:ℝ)*Real.log (2*T)*δ T)) atTop (𝓝 0)) :
    ExceptionalComparison S (fun T => DyadicSupportedAnchors.retained T 0 (DyadicSupportedAnchors.band T (δ T))) := by
  obtain ⟨C,_,h⟩ := ingham_singleton_deletion
  apply exceptional_of_uniform S hS _ (Eventually.of_forall (fun T => DyadicSupportedAnchors.retained_subset ..))
  intro ε hε
  have hc := hw.const_mul C
  rw [mul_zero] at hc
  filter_upwards [h,hδ,hc.eventually_lt_const hε] with T hT hδT hsmall
  intro u hu
  exact (hT (δ T) hδT u hu).trans_lt (by simpa only [mul_assoc] using hsmall)

#print axioms ingham_singleton_deletion
#print axioms ingham_limit_iff_kept_exceptional
#print axioms limit_iff_kept_exceptional
#print axioms uniform_deletion_of_cubic
#print axioms one_endpoint_bound
#print axioms signed_singleton_deletion
end RiemannResearch.Analysis.DyadicSingletonBandDeletion
