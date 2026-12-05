import RiemannResearch.Analysis.ActualInghamMovingBand
import RiemannResearch.Analysis.ActualSelbergDyadicAssembly
import RiemannResearch.Analysis.ActualSelbergInghamSwitch
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import RiemannResearch.Analysis.PrimeBoundaryMaskEnergy
import RiemannResearch.Analysis.PrimeBoundaryMaskHorizontal
import RiemannResearch.Analysis.PrimeBoundaryMaskMesh

/-!
# Empty exterior rectangles from the horizontal density estimates

Use the same moving edge at the top of a finite family of disjoint height
intervals. Reflection puts a right-hand witness into any interval with a
left-hand exterior zero. Each occupied interval costs at least one occurrence.
The KPZ prime-array cutoff gives a quantitative estimate for unit intervals.
The alternative one-log deduction keeps its analytic hypothesis explicit.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- A single occurrence at or past the edge already costs one full unit. -/
theorem one_le_rightInclusiveWindow_iff (a b σ : ℝ) :
    1 ≤ rightInclusiveWindow a b σ ↔ ∃ ρ ∈ cutoff b, a < ρ.im ∧ σ ≤ ρ.re := by
  classical
  constructor
  · intro hc
    by_contra! hn
    have hz : rightInclusiveWindow a b σ = 0 := by
      unfold rightInclusiveWindow realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      have hno : ¬ (a < ρ.im ∧ σ ≤ ρ.re) := by
        rintro ⟨hh, he⟩
        exact (hn ρ hρ hh).not_ge he
      simp [hno]
    linarith
  · rintro ⟨ρ, hρ, hh, he⟩
    have hm : (1 : ℝ) ≤ (zeroMult ρ : ℝ) := by exact_mod_cast multiplicity_pos hρ
    unfold rightInclusiveWindow realSum
    have hterm := Finset.single_le_sum
      (f := fun z : ℂ => (zeroMult z : ℝ) * (if a < z.im ∧ σ ≤ z.re then 1 else 0))
      (s := cutoff b)
      (fun z _ => by split_ifs <;> positivity) hρ
    simpa only [if_pos (And.intro hh he), mul_one] using hm.trans
      (by simpa only [if_pos (And.intro hh he), mul_one] using hterm : (zeroMult ρ : ℝ) ≤ _)

/-- Strict smallness in the right inclusive count certifies both exterior
rectangles, including zeros on the two vertical edges. -/
theorem rectangle_lt_one_iff (a b d : ℝ) :
    rightInclusiveWindow a b (1 / 2 + d) < 1 ↔
      ∀ ρ ∈ cutoff b, a < ρ.im → |ρ.re - 1 / 2| < d := by
  constructor
  · intro hc ρ hρ hh
    rw [abs_lt]
    constructor
    · by_contra! he
      have hr : 1 / 2 + d ≤ (reflect ρ).re := by rw [reflect_re]; linarith
      have hi : a < (reflect ρ).im := by simpa only [reflect_im] using hh
      exact hc.not_ge ((one_le_rightInclusiveWindow_iff _ _ _).2
        ⟨reflect ρ, reflect_mem hρ, hi, hr⟩)
    · by_contra! he
      exact hc.not_ge ((one_le_rightInclusiveWindow_iff _ _ _).2
        ⟨ρ, hρ, hh, by linarith⟩)
  · intro hall
    by_contra! hc
    obtain ⟨ρ, hρ, hh, he⟩ := (one_le_rightInclusiveWindow_iff _ _ _).1 hc
    have hx := (abs_lt.mp (hall ρ hρ hh)).2
    linarith

/-- A criterion for RH restricted to this finite rectangle permits any
multiplicity on the line. The two height edges are open below and closed above. -/
theorem finiteRectangle_onLine_iff (a b : ℝ) :
    (∀ ρ ∈ cutoff b, a < ρ.im → ρ.re = 1 / 2) ↔
      ∀ d : ℝ, 0 < d → rightInclusiveWindow a b (1 / 2 + d) < 1 := by
  constructor
  · intro hall d hd
    apply (rectangle_lt_one_iff _ _ _).2
    intro ρ hρ hh
    simpa [hall ρ hρ hh] using hd
  · intro hall ρ hρ hh
    by_contra hne
    have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact (lt_irrefl _)
      ((rectangle_lt_one_iff _ _ _).1 (hall _ hd) ρ hρ hh)

/-- A right-hand exterior witness and its distinct reflection both contribute
to the unnormalized horizontal mass of the same finite window. -/
theorem exterior_pair_horizontal_lower {a b u d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : 0 < u) (hd : 0 < d) (hc : 1 ≤ rightInclusiveWindow a b (1 / 2 + d)) :
    2 * PrimeBoundaryMask.lowerSlope u ^ 2 * d ^ 2 ≤
      PrimeBoundaryMask.cutoffMass b u - PrimeBoundaryMask.cutoffMass a u := by
  classical
  obtain ⟨ρ, hρ, hh, he⟩ := (one_le_rightInclusiveWindow_iff _ _ _).1 hc
  let W := (zerosIn_finite a b).toFinset
  let f := fun z : ℂ => (zeroMult z : ℝ) * PrimeBoundaryMask.mark u (z.re - 1 / 2)
  have hin (z : ℂ) (hz : z ∈ cutoff b) (hi : a < z.im) : z ∈ W :=
    (zerosIn_finite a b).mem_toFinset.mpr ⟨(mem_cutoff.mp hz).1, hi, (mem_cutoff.mp hz).2.2⟩
  have hR := reflect_mem hρ
  have hiR : a < (reflect ρ).im := by simpa only [reflect_im] using hh
  have hne : ρ ≠ reflect ρ := by
    intro eq
    have hre := congrArg Complex.re eq
    rw [reflect_re] at hre
    linarith
  have hpos (z : ℂ) : 0 ≤ f z := mul_nonneg (Nat.cast_nonneg _) (PrimeBoundaryMask.mark_nonneg _ _)
  have hcharge (z : ℂ) (hz : z ∈ cutoff b) (hw : d ≤ |z.re - 1 / 2|) :
      PrimeBoundaryMask.lowerSlope u ^ 2 * d ^ 2 ≤ f z := by
    have hsq : d ^ 2 ≤ (z.re - 1 / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hd.le hw 2
    have hm : (1 : ℝ) ≤ (zeroMult z : ℝ) := by exact_mod_cast multiplicity_pos hz
    exact ((mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans
      (PrimeBoundaryMask.mark_quadratic_bounds hu.le (displacement_lt_half hz).le).1).trans
      (le_mul_of_one_le_left (PrimeBoundaryMask.mark_nonneg _ _) hm)
  have hδ : d ≤ |ρ.re - 1 / 2| := (show d ≤ ρ.re - 1 / 2 by linarith).trans (le_abs_self _)
  have hδR : d ≤ |(reflect ρ).re - 1 / 2| := by
    rw [reflect_re, show 1 - ρ.re - 1 / 2 = -(ρ.re - 1 / 2) by ring, abs_neg]
    exact hδ
  have hsub : ({ρ, reflect ρ} : Finset ℂ) ⊆ W := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hin _ hρ hh
    · exact hin _ hR hiR
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun z _ _ => hpos z)
  have hni : ρ ∉ ({reflect ρ} : Finset ℂ) := by simpa only [Finset.mem_singleton] using hne
  rw [Finset.sum_insert hni, Finset.sum_singleton] at hpair
  rw [PrimeBoundaryMask.cutoffMass_sub_eq_window ha hab]
  change _ ≤ ∑ z ∈ W, f z
  have h1 := hcharge ρ hρ hδ
  have h2 := hcharge (reflect ρ) hR hδR
  linarith only [h1, h2, hpair]

/-- A certified upper enclosure of the translated signed prime reading
excludes an individual reflected pair at displacement d or larger.
Regular endpoints are required for this contour representation. -/
theorem rectangle_of_signed_horizontal {a b u h d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : 0 < u) (hh : 0 < h) (hband : 6*u*h < Real.pi) (hd : 0 < d)
    (hrega : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ a)
    (hregb : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ b)
    (hreading : (PrimeBoundaryMask.horizontalAverage u h a b).re <
      2 * PrimeBoundaryMask.lowerSlope u ^ 2 * d ^ 2) :
    ∀ ρ ∈ cutoff b, a < ρ.im → |ρ.re - 1 / 2| < d := by
  apply (rectangle_lt_one_iff _ _ _).1
  by_contra! he
  have hl := exterior_pair_horizontal_lower ha.le hab hu hd he
  rw [PrimeBoundaryMask.horizontalAverage_eq_cutoffMass_sub hu.le hh hband ha hab hrega hregb,
    Complex.ofReal_re] at hreading
  exact hreading.not_ge hl

/-- Indices of the exterior rectangles containing at least one occurrence.
The grid may have unequal gaps and may include zero ordinates as endpoints. -/
def occupiedBandRectangles (t : ℕ → ℝ) (n : ℕ) (σ : ℝ) : Finset ℕ :=
  (Finset.range n).filter fun j => 1 ≤ rightInclusiveWindow (t j) (t (j+1)) σ

/-- Bound the number of occupied grid rectangles by the exact difference of
actual counts across the entire grid. Shared height edges are counted once. -/
theorem occupiedBandRectangles_le_sub (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) (σ : ℝ) :
    ((occupiedBandRectangles t n σ).card : ℝ) ≤
      rightInclusiveCount (t n) σ - rightInclusiveCount (t 0) σ := by
  let F := fun j : ℕ => rightInclusiveWindow (t j) (t (j+1)) σ
  have hsum (k : ℕ) : ∑ j ∈ Finset.range k, F j =
      rightInclusiveCount (t k) σ - rightInclusiveCount (t 0) σ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change _ + rightInclusiveWindow (t k) (t (k+1)) σ = _
      rw [rightInclusiveWindow_eq_sub (ht (Nat.le_succ k))]
      ring
  let S := occupiedBandRectangles t n σ
  calc
    (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ S, F j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j ∈ Finset.range n, F j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun j _ _ => rightInclusiveWindow_nonneg _ _ _)
    _ = _ := hsum n

theorem occupiedBandRectangles_le_count (t : ℕ → ℝ) (ht : Monotone t)
    (n : ℕ) {T σ : ℝ} (hT : t n ≤ T) :
    ((occupiedBandRectangles t n σ).card : ℝ) ≤ rightInclusiveCount T σ := by
  exact (occupiedBandRectangles_le_sub t ht n σ).trans
    ((sub_le_self _ (rightInclusiveCount_nonneg _ _)).trans
      (rightInclusiveCount_monotone_height σ hT))

/-- The same rectangle estimate with an arbitrary Ingham surplus. Dividing
by the number of unit rectangles uses T as the scale, so the leading cutoff
here is (9/4) log log T / log T. The outer edge is inclusive. -/
theorem occupiedRectangles_ingham_margin :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ (t : ℕ → ℝ), Monotone t →
      ∀ n : ℕ, t n ≤ T → ∀ σ g : ℝ, 1 / 2 ≤ σ →
      3 * Real.log (Real.log T) + g ≤ (4 / 3) * Real.log T * (σ - 1 / 2) →
      ((occupiedBandRectangles t n σ).card : ℝ) ≤ C * T * Real.exp (-g) := by
  obtain ⟨C, hC, hc⟩ := ingham_movingBand_count_bound
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with T h t hm n hT σ g hσ hg
  exact (occupiedBandRectangles_le_count t hm n (σ := σ) hT).trans (h σ g hσ hg)

/-- The inverse-square occurrence cutoff on the KPZ site, anchored at the
upper height of the dyadic interval. -/
def kpzRectangleEdge (T : ℝ) : ℝ :=
  1 / 2 + PrimePhasePassage.SharedArray.inghamMarkCut T

def dyadicOccupiedRectangles (n : ℕ) : ℕ :=
  (occupiedBandRectangles (fun j : ℕ => (n : ℝ) + j) n (kpzRectangleEdge (2 * n))).card

private theorem doubleNat_tendsto :
    Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)

/-- Among the n unit-height intervals in (n,2n], only O(n / log(2n)) can
contain any zero at or past the KPZ edge on either side. -/
theorem dyadicOccupiedRectangles_fraction_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      (dyadicOccupiedRectangles n : ℝ) / n ≤ K / Real.log (2 * (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := ingham_movingBand_count_bound
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [doubleNat_tendsto.eventually hbound, eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp doubleNat_tendsto).eventually_ge_atTop 1] with n hb hn hL1
  let T : ℝ := 2 * n
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < Real.log T := zero_lt_one.trans_le hL1
  have hLL : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hL1
  have he : 1 / 2 ≤ kpzRectangleEdge T := le_add_of_nonneg_right (by
    exact div_nonneg (mul_nonneg (by norm_num) hLL) hL.le)
  have hm : 3 * Real.log (Real.log T) + Real.log (Real.log T) ≤
      (4 / 3) * Real.log T * (kpzRectangleEdge T - 1 / 2) := by
    apply le_of_eq
    unfold kpzRectangleEdge PrimePhasePassage.SharedArray.inghamMarkCut
    field_simp [hL.ne']
    all_goals ring
  have hc := hb (kpzRectangleEdge T) (Real.log (Real.log T)) he hm
  rw [Real.exp_neg, Real.exp_log hL] at hc
  have hgrid : Monotone (fun j : ℕ => (n : ℝ) + j) := by
    intro i j hij
    change (n : ℝ) + (i : ℝ) ≤ (n : ℝ) + (j : ℝ)
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    linarith only [hcast]
  have hg := occupiedBandRectangles_le_count (fun j : ℕ => (n : ℝ) + j) hgrid n
    (σ := kpzRectangleEdge T) (show (n : ℝ) + n ≤ T by dsimp [T]; linarith)
  change (dyadicOccupiedRectangles n : ℝ) / n ≤ 2*C / Real.log T
  calc
    _ ≤ (C * T * (Real.log T)⁻¹) / n := div_le_div_of_nonneg_right (hg.trans hc) hn0.le
    _ = _ := by dsimp [T]; field_simp [hn0.ne', hL.ne'] <;> ring

theorem tendsto_dyadicOccupiedRectangles_fraction :
    Tendsto (fun n : ℕ => (dyadicOccupiedRectangles n : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨K, _, hk⟩ := dyadicOccupiedRectangles_fraction_bound
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) hk
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp doubleNat_tendsto)).const_mul K

/-- A one-log Selberg slope permits a narrower exterior at the height scale.
The cutoff is (log log T + g)/(s log T). Baluyot's published range is
0 < s < 8/7. The analytic provider is an explicit hypothesis in this deduction. -/
theorem UniformSelbergDensity.occupiedRectangles {s : ℝ} (hs : 0 < s)
    (hS : UniformSelbergDensity s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (t : ℕ → ℝ), Monotone t → ∀ n : ℕ, t n ≤ T → ∀ g : ℝ, 0 ≤ g →
        let σ := 1 / 2 + (Real.log (Real.log T) + g) / (s * Real.log T)
        ((occupiedBandRectangles t n σ).card : ℝ) ≤ C * T * Real.exp (-g) := by
  obtain ⟨C, H, hC, hH, hd⟩ := hS
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop H, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T ht hL1 t hmono n htop g hg
  let L := Real.log T
  let σ := 1 / 2 + (Real.log L + g) / (s * L)
  have hT : 0 < T := zero_lt_one.trans (hH.trans_le ht)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hσ : 1 / 2 ≤ σ := le_add_of_nonneg_right
    (div_nonneg (add_nonneg (Real.log_nonneg hL1) hg) (mul_pos hs hL).le)
  apply (occupiedBandRectangles_le_count t hmono n (σ := σ) htop).trans
  by_cases hσ1 : σ ≤ 1
  · have hc := (selbergDensityBound_iff_exp T C s hT).mp (hd T ht) σ ⟨hσ, hσ1⟩
    have he : -(s * Real.log T) * (σ - 1 / 2) = -(Real.log L + g) := by
      dsimp only [σ]
      change -(s * L) * (1 / 2 + (Real.log L + g) / (s * L) - 1 / 2) = _
      field_simp [hs.ne', hL.ne']
      all_goals ring
    rw [he, neg_add, Real.exp_add, Real.exp_neg (Real.log L), Real.exp_log hL] at hc
    apply hc.trans_eq
    change C * T * L * (L⁻¹ * Real.exp (-g)) = _
    field_simp [hL.ne']
  · have hz : rightInclusiveCount T σ = 0 := by
      unfold rightInclusiveCount realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [not_le.mpr ((mem_cutoff.mp hρ).1.2.2.trans (lt_of_not_ge hσ1))]
    rw [hz]
    positivity

/-- Use the larger supported one-log slope at each displacement. This transfers
the actual Selberg--Ingham comparison to arbitrary finite rectangle grids. -/
theorem UniformSelbergDensity.occupiedRectangles_joint {s : ℝ} (hs : 0 < s)
    (hS : UniformSelbergDensity s) :
    ∃ K : ℝ, 0 < K ∧ ∀ T ≥ 2, ∀ d ∈ Ioc (0 : ℝ) (1 / 2),
      ∀ (t : ℕ → ℝ), Monotone t → ∀ n : ℕ, t n ≤ T →
        ((occupiedBandRectangles t n (1 / 2 + d)).card : ℝ) ≤
          K * T ^ (1 - max s (inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d) * d) *
            Real.log T := by
  obtain ⟨K, hK, hk⟩ := hS.joint_ingham_one_log hs
  exact ⟨K, hK, fun T hT d hd t hm n ht =>
    (occupiedBandRectangles_le_count t hm n ht).trans (hk T hT d hd)⟩

/-- Exact test for a 16 / 13 one-log slope in the curved majorant. -/
theorem ingham_sixteen_thirteenths_iff {u d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2) :
    16 / 13 ≤ inghamOneLogSlope u d ↔ 0 ≤ 32*d^2 + (4 + 104*u)*d - 78*u := by
  have hp : 0 < 13*d*(3-2*d) := by
    have hden : 0 < 3-2*d := by linarith
    positivity
  have hden : 3-2*d ≠ 0 := by linarith
  have he : (inghamOneLogSlope u d - 16 / 13) * (13*d*(3-2*d)) =
      32*d^2 + (4+104*u)*d - 78*u := by
    unfold inghamOneLogSlope
    field_simp [hd.ne', hden]
    all_goals ring
  rw [← he, mul_nonneg_iff_of_pos_right hp, sub_nonneg]

/-- The full open one-log range sharpens the decay at the KPZ cutoff itself.
For a grid ending by T its occupied count is at most C T (log T)^(1-3s).
The density input is explicit and the cutoff retains its boundary. -/
theorem kpzOccupiedRectangles_of_oneLog {T C s : ℝ} (hT : 1 < T)
    (hedge : kpzRectangleEdge T ∈ Icc (1 / 2 : ℝ) 1) (hS : SelbergDensityBound T C s)
    (t : ℕ → ℝ) (hm : Monotone t) (n : ℕ) (ht : t n ≤ T) :
    ((occupiedBandRectangles t n (kpzRectangleEdge T)).card : ℝ) ≤
      C*T*(Real.log T)^(1-3*s) := by
  have hL := Real.log_pos hT
  have hc := (selbergDensityBound_iff_exp T C s (zero_lt_one.trans hT)).mp hS _ hedge
  have he : -(s * Real.log T) * (kpzRectangleEdge T - 1 / 2) =
      Real.log (Real.log T) * (-(3*s)) := by
    unfold kpzRectangleEdge PrimePhasePassage.SharedArray.inghamMarkCut
    field_simp [hL.ne']
    all_goals ring
  rw [he, ← Real.rpow_def_of_pos hL] at hc
  apply (occupiedBandRectangles_le_count t hm n ht).trans (hc.trans_eq ?_)
  rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_one]
  ring

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.finiteRectangle_onLine_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteRectangle_onLine_iff

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.occupiedBandRectangles_le_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occupiedBandRectangles_le_sub

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_dyadicOccupiedRectangles_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_dyadicOccupiedRectangles_fraction

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.UniformSelbergDensity.occupiedRectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UniformSelbergDensity.occupiedRectangles

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.rectangle_of_signed_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rectangle_of_signed_horizontal

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.ingham_sixteen_thirteenths_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ingham_sixteen_thirteenths_iff

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.kpzOccupiedRectangles_of_oneLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kpzOccupiedRectangles_of_oneLog

end RiemannResearch.Analysis.ActualZeroOrdinate
