import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryOrdinateIntervalUpper
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Tactic

/-!
# A one-sided test on local histograms of actual zeta ordinates

A cell records a height block and a microscopic bin. Only occupancy
products of cells in the same block are used. The bin interval is
enlarged by one mesh on each side. In the shell touching zero the
diagonal is retained, including every pair of coincident occurrences.

The sufficiency proof uses the one-sided translated-window argument of
MontgomeryOrdinateIntervalUpper after applying FZAnnularPairCuts.
The needed local product upper bound is an open analytic input.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open ActualZeroCollisionCertificate OrdinateCollisionCertificate

def cellKey (α T δ s : ℝ) (Z : Finset ℝ) (x : ℝ) : (Z → ℤ) × ℤ :=
  (block α Z x, ⌊(unfoldingScale T * x - s) / δ⌋)

def binHit {Z : Finset ℝ} (δ a b : ℝ) (u v : (Z → ℤ) × ℤ) : ℝ :=
  let d := δ * ((v.2 : ℝ) - u.2)
  if u.1 = v.1 ∧ a < d + δ ∧ d < b + δ then 1 else 0

/-- The histogram uses only the occupied keys and their multiplicities.
The sum over the two keys is ordered. -/
def histogram (α T δ s a b : ℝ) (Z : Finset ℝ) : ℝ :=
  let k := fun i : Copies T => cellKey α T δ s Z (copyOrdinate T i)
  let U := Finset.univ.image k
  let n := fun u => ((Finset.univ.filter fun i => k i = u).card : ℝ)
  (∑ u ∈ U, ∑ v ∈ U, n u * n v * binHit (Z := Z) δ a b u v) / (T * unfoldingScale T)

private theorem by_cells {ι β : Type*} [DecidableEq β] (S : Finset ι) (k : ι → β) (f : β → ℝ) :
    (∑ i ∈ S, f (k i)) = ∑ u ∈ S.image k, ((S.filter fun i => k i = u).card : ℝ) * f u := by
  symm
  calc
    _ = ∑ u ∈ S.image k, ∑ i ∈ S, if k i = u then f u else 0 := by
      simp [← Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_image_of_mem k hi]

theorem histogram_exact (α T δ s a b : ℝ) (Z : Finset ℝ) :
    histogram α T δ s a b Z =
      pairMean T (fun x y => binHit (Z := Z) δ a b
        (cellKey α T δ s Z x) (cellKey α T δ s Z y)) := by
  let k := fun i : Copies T => cellKey α T δ s Z (copyOrdinate T i)
  let w := binHit (Z := Z) δ a b
  unfold histogram pairMean
  dsimp only
  congr 1
  symm
  refine (by_cells Finset.univ k (fun u => ∑ j, w u (k j))).trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [by_cells Finset.univ k (w u), Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => (mul_assoc _ _ _).symm

def bandHit (T a b x y : ℝ) : ℝ :=
  if (a = 0 ∧ x = y) ∨
    (a < unfoldingScale T * (y-x) ∧ unfoldingScale T * (y-x) ≤ b) then 1 else 0

/-- No assumption on the collision mass. The atom is measured exactly. -/
theorem band_exact {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (T : ℝ) :
    pairMean T (bandHit T a b) = positiveGapMass T b - positiveGapMass T a +
      (if a = 0 then (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) else 0) := by
  have hs (x y : ℝ) : bandHit T a b x y =
      strictHit T b x y - strictHit T a x y +
      (if a = 0 then (if x = y then 1 else 0) else 0) := by
    by_cases h : x = y
    · subst y
      by_cases hz : a = 0 <;> simp [bandHit,strictHit,hz,not_lt.mpr ha]
    · simp only [bandHit,strictHit,h, and_false,false_or,if_false,ite_self]
      split_ifs <;> grind
  rw [← strict_mean, ← strict_mean]
  unfold pairMean
  simp_rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [add_div, sub_div]
  congr 1
  by_cases h : a = 0
  · simp only [h, if_true, actualCollision, occurrenceCollision, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, unfoldingScale, mul_div_assoc]
  · simp [h]

private theorem bin_residual {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    δ * (⌊x / δ⌋ : ℝ) ≤ x ∧ x < δ * (⌊x / δ⌋ : ℝ) + δ := by
  have hl := (le_div_iff₀ hd).mp (Int.floor_le (x / δ))
  have hu := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / δ))
  constructor <;> linarith

theorem quantized_gap {δ : ℝ} (hd : 0 < δ) (α T s x y : ℝ) (Z : Finset ℝ) :
    let d := δ * (((cellKey α T δ s Z y).2 : ℝ) - (cellKey α T δ s Z x).2)
    unfoldingScale T * (y-x) < d + δ ∧ d < unfoldingScale T * (y-x) + δ := by
  dsimp only [cellKey]
  obtain ⟨hx,hx'⟩ := bin_residual hd (unfoldingScale T * x - s)
  obtain ⟨hy,hy'⟩ := bin_residual hd (unfoldingScale T * y - s)
  constructor <;> linarith

private theorem mean_le_sum {T : ℝ} (ht : 1 < T) {f g h : ℝ → ℝ → ℝ}
    (hh : ∀ x y, f x y ≤ g x y + h x y) :
    pairMean T f ≤ pairMean T g + pairMean T h := by
  unfold pairMean
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hh _ _

/-- Every genuine shell hit is counted, unless a cut separates its endpoints. -/
theorem band_le_histogram {T a b δ : ℝ} (ht : 1 < T) (ha : 0 ≤ a) (hab : a < b)
    (hd : 0 < δ) (α s : ℝ) (Z : Finset ℝ) :
    pairMean T (bandHit T a b) ≤ histogram α T δ s a b Z + crossingMass α T b Z := by
  rw [histogram_exact, crossingMass]
  apply mean_le_sum ht
  intro x y
  obtain ⟨hu,hv⟩ := quantized_gap hd α T s x y Z
  unfold bandHit binHit crossing
  dsimp only
  split
  · rename_i h
    rcases h with ⟨hz,rfl⟩ | ⟨hg,hle⟩
    · simp [hz,hd,show 0 < b + δ by linarith]
    · have hxy : x < y := by
        by_contra! hy
        exact (ha.trans_lt hg).not_ge
          (mul_nonpos_of_nonneg_of_nonpos (scale_pos ht).le (sub_nonpos.mpr hy))
      by_cases he : block α Z x = block α Z y
      · have h₁ := hg.trans hu
        have h₂ := hv.trans_le (add_le_add hle le_rfl)
        simp only [cellKey] at h₁ h₂
        simp [cellKey,he,h₁,h₂]
      · simp [cellKey,he,hxy,hle]
  · split_ifs <;> norm_num

/-- The converse allows one bin of quantization error on each end of the
enlarged shell. Backward pairs in a common bin cost at most the strict
mass at width 2δ. -/
theorem histogram_le_band {T a b δ : ℝ} (ht : 1 < T) (ha : 0 ≤ a) (hd : 0 < δ)
    (α s : ℝ) (Z : Finset ℝ) :
    histogram α T δ s a b Z ≤
      pairMean T (bandHit T (max 0 (a-2*δ)) (b+2*δ)) + positiveGapMass T (2*δ) := by
  have hs : positiveGapMass T (2*δ) = pairMean T (fun x y => strictHit T (2*δ) y x) := by
    rw [← strict_mean, pairMean, pairMean, Finset.sum_comm]
  rw [histogram_exact, hs]
  apply mean_le_sum ht
  intro x y
  obtain ⟨hu,hv⟩ := quantized_gap hd α T s x y Z
  unfold binHit bandHit strictHit
  dsimp only
  split
  · rename_i h
    obtain ⟨_,hl,hr⟩ := h
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · have hp := mul_pos (scale_pos ht) (sub_pos.mpr hxy)
      have h₁ : max 0 (a-2*δ) < unfoldingScale T * (y-x) := max_lt hp (by linarith)
      have h₂ : unfoldingScale T * (y-x) ≤ b+2*δ := by linarith
      simp only [h₁,h₂,and_self,or_true,if_true]
      split <;> norm_num
    · subst y
      have hz : max 0 (a-2*δ) = 0 := max_eq_left (by linarith)
      simp [hz]
    · have hp := mul_pos (scale_pos ht) (sub_pos.mpr hxy)
      have hg : 0 < unfoldingScale T * (x-y) ∧ unfoldingScale T * (x-y) ≤ 2*δ :=
        ⟨hp,by linarith⟩
      rw [if_pos hg]
      split <;> norm_num
  · split_ifs <;> norm_num

def modelBand (a b : ℝ) : ℝ :=
  sineGapMass b - sineGapMass a + (if a = 0 then 1 else 0)

/-- Only one favorable grid and one admissible cut family per height
are required. The mesh size and origin can both depend on the zeros. -/
def HistogramUpper (α : ℝ) (d : ℝ → ℕ) : Prop :=
  ∀ a b : ℚ, 0 ≤ a → a < b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, ∃ (Z : Finset ℝ) (δ s : ℝ),
      Z.Nonempty ∧ (↑Z : Set ℝ) ⊆ Icc 0 1 ∧ Z.card ≤ d T ∧ 0 < δ ∧
      histogram α T δ s a b Z ≤ modelBand a b + ε

theorem full_upper_of_histogram (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {d : ℝ → ℕ} (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    (hh : HistogramUpper α d) : FullOrdinateIntervalUpper := by
  intro a b h₀ hab ε he
  have h₁ : (0 : ℝ) ≤ a := by exact_mod_cast h₀
  have h₂ : (a : ℝ) < b := by exact_mod_cast hab
  filter_upwards [hh a b h₀ hab _ (half_pos he), eventually_gt_atTop (1:ℝ),
    crossing_small_of_RH hRH ha (h₁.trans_lt h₂) hd (half_pos he)] with T h ht hc
  obtain ⟨Z,δ,s,_,hz,hn,hδ,hhit⟩ := h
  have hb := band_le_histogram ht h₁ h₂ hδ α s Z
  rw [band_exact h₁ h₂] at hb
  unfold modelBand at hhit
  have hcost := hc Z hz hn
  by_cases h : a = 0
  · simp only [h, Rat.cast_zero, if_true] at hhit hb ⊢
    linarith only [hhit, hb, hcost]
  · have h' : (a : ℝ) ≠ 0 := by exact_mod_cast h
    simp only [if_neg h, if_neg h'] at hhit hb ⊢
    linarith only [hhit, hb, hcost]

theorem positiveGapPCC_of_histogram (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {d : ℝ → ℕ} (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    (hh : HistogramUpper α d) : PositiveGapPCC :=
  positiveGapPCC_of_fullOrdinateIntervalUpper (full_upper_of_histogram hRH ha hd hh)

private theorem fixed_gap_error (hp : PositiveGapPCC) {q ε : ℝ} (hq : 0 ≤ q) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, |positiveGapMass T q - sineGapMass q| ≤ ε := by
  rcases eq_or_lt_of_le hq with h|h
  · subst q
    have hz (x y T : ℝ) : strictHit T 0 x y = 0 := by
      unfold strictHit
      split
      · rename_i h
        exact absurd h.2 h.1.not_ge
      rfl
    filter_upwards with T
    rw [← strict_mean, pairMean]
    simpa [hz, sineGapMass] using he.le
  filter_upwards [hp q q h le_rfl ε he] with T hT
  exact hT q ⟨le_rfl,le_rfl⟩

/-- Necessity is uniform over all block refinements and all grid origins
at one sufficiently fine fixed mesh. No estimate at a moving gap width
is used. -/
theorem histogram_uniform (hf : FullOrdinateIntervalUpper)
    {a b ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε/12 ∧ ∀ᶠ T : ℝ in atTop, ∀ (α s : ℝ) (Z : Finset ℝ),
      histogram α T δ s a b Z ≤ modelBand a b + ε := by
  have hp := positiveGapPCC_of_fullOrdinateIntervalUpper hf
  obtain ⟨δ,hδ,hsmall,hz⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε/12 ∧
      (max 0 (a-2*δ) = 0 ↔ a = 0) := by
    rcases eq_or_lt_of_le ha with h|h
    · subst a
      exact ⟨ε/12,by positivity,le_rfl,iff_of_true (max_eq_left (by linarith)) rfl⟩
    · refine ⟨min (ε/12) (a/4), by positivity, min_le_left _ _, ?_⟩
      have hm := min_le_right (ε/12) (a/4)
      have ho := le_max_right (0:ℝ) (a - 2 * min (ε/12) (a/4))
      constructor <;> intro <;> linarith
  let l := max 0 (a-2*δ)
  have hl : 0 ≤ l := le_max_left _ _
  have hla : l ≤ a := max_le ha (by linarith)
  have hla' : a - 2*δ ≤ l := le_max_right _ _
  have hlb : l < b+2*δ := by linarith
  have he' : 0 < ε/8 := by positivity
  refine ⟨δ,hδ,hsmall,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), fixed_gap_error hp hl he',
    fixed_gap_error hp (hl.trans hlb.le) he', fixed_gap_error hp
      (show 0 ≤ 2*δ by positivity) he',
    (collision_limit_of_fullOrdinateIntervalUpper hf).eventually_lt_const
      (show (1:ℝ) < 1+ε/8 by linarith)] with T ht hu hv hw hc
  intro α s Z
  refine (histogram_le_band (b := b) ht ha hδ α s Z).trans ?_
  rw [band_exact hl hlb, modelBand]
  have h₁ := (sineGapMass_increment_bounds hla).2
  have h₂ := (sineGapMass_increment_bounds (show b ≤ b+2*δ by linarith)).2
  have h₃ := (sineGapMass_increment_bounds (show 0 ≤ 2*δ by positivity)).2
  rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at h₃
  have h₄ := (abs_le.mp hu).1
  have h₅ := (abs_le.mp hv).2
  have h₆ := (abs_le.mp hw).2
  change (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) < 1+ε/8 at hc
  have hz' : l = 0 ↔ a = 0 := hz
  rw [if_congr hz' rfl rfl]
  split <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hla',hsmall,hc,he]

/-- Exact target of the one-sided product test. The second conjunct is
a limit on multiplicities and is a consequence in the forward direction. -/
theorem histogram_iff (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {d : ℝ → ℕ} (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    (hd₁ : ∀ᶠ T in atTop, 1 ≤ d T) :
    HistogramUpper α d ↔ PositiveGapPCC ∧
      Tendsto (fun T : ℝ => (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)))
        atTop (𝓝 1) := by
  constructor
  · intro hh
    have hf := full_upper_of_histogram hRH ha hd hh
    exact ⟨positiveGapPCC_of_fullOrdinateIntervalUpper hf,
      collision_limit_of_fullOrdinateIntervalUpper hf⟩
  rintro ⟨hp,hc⟩
  have hf : FullOrdinateIntervalUpper := by
    intro a b h₀ hab ε he
    have h := (positiveGapPCC_iff_rationalShellUpper_and_cofinalAffineLower.mp hp).1
    filter_upwards [h a b h₀ hab _ (half_pos he), hc.eventually_lt_const
      (show (1:ℝ) < 1+ε/2 by linarith)] with T hs hT
    split <;> linarith
  intro a b h₀ hab ε he
  obtain ⟨δ,hδ,_,h⟩ := histogram_uniform hf (a := a) (b := b)
    (by exact_mod_cast h₀) (by exact_mod_cast hab) he
  filter_upwards [hd₁,h] with T ht hT
  refine ⟨{0},δ,0,Finset.singleton_nonempty _,?_,by simpa using ht,hδ,hT α 0 _⟩
  simp

/-- info: 'RiemannResearch.Analysis.AnnularPairs.histogram_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms histogram_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.positiveGapPCC_of_histogram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_of_histogram

/-- info: 'RiemannResearch.Analysis.AnnularPairs.histogram_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms histogram_iff

end RiemannResearch.Analysis.AnnularPairs
