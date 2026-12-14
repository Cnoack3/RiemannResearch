import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import RiemannResearch.Analysis.HarmonicCellSquare
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pulling the horizontal frequency cover back to the circle scales

The arithmetic input is a count of small bad cells on the **real frequency axis**,
uniform for all actual cutoffs in a dyadic block. The resulting exceptional set
of circle scales is independent of the surplus function. See
`RiemannResearch/RH/HorizontalTransferExceptionalDimension.md`, (5)–(8),
for the analytic proof of this input from zero density, the Bellotti edge
count, and the local Riemann–von Mangoldt bound.
-/

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology BigOperators

namespace RiemannResearch.Analysis.HorizontalHarmonicCover

open ActualZeroOrdinate

/-- The tail limsup permits a different cell at each height scale. -/
def cellLimsup {I : ℕ → Type*} (C : ∀ j, I j → Set ℝ) : Set ℝ :=
  {x | ∀ N : ℕ, ∃ j, N ≤ j ∧ ∃ i, x ∈ C j i}

theorem eventually_avoid_cells {I : ℕ → Type*} (C : ∀ j, I j → Set ℝ) {x : ℝ}
    (hx : x ∉ cellLimsup C) : ∀ᶠ j : ℕ in atTop, ∀ i, x ∉ C j i := by
  change ¬ (∀ N : ℕ, ∃ j, N ≤ j ∧ ∃ i, x ∈ C j i) at hx
  push Not at hx
  obtain ⟨N,hN⟩ := hx
  exact eventually_atTop.2 ⟨N,hN⟩

/-- Hausdorff–Cantelli for dyadic rows of variable finite size. -/
theorem hausdorff_null_of_cell_cost {I : ℕ → Type*} [∀ j, Fintype (I j)]
    (C : ∀ j, I j → Set ℝ) (r : ℕ → ℝ≥0∞) (hr : Antitone r)
    (hzero : Tendsto r atTop (𝓝 0)) (hdiam : ∀ j i, Metric.ediam (C j i) ≤ r j)
    (s : ℝ≥0) (hcost : (∑' j, (Fintype.card (I j) : ℝ≥0∞) * r j ^ (s : ℝ)) ≠ ∞) :
    μH[(s : ℝ)] (cellLimsup C) = 0 := by
  classical
  let tins (n : ℕ) (p : Σ l : ℕ, I (l+n)) := C (p.1+n) p.2
  have hD (n : ℕ) (p : Σ l : ℕ, I (l+n)) : Metric.ediam (tins n p) ≤ r n :=
    (hdiam _ _).trans (hr (by omega : n ≤ p.1+n))
  have hC (n : ℕ) : cellLimsup C ⊆ ⋃ p, tins n p := by
    intro x hx
    obtain ⟨j,hj,i,hi⟩ := hx n
    obtain ⟨l,rfl⟩ : ∃ l : ℕ, j = l+n := ⟨j-n,(Nat.sub_add_cancel hj).symm⟩
    exact mem_iUnion.2 ⟨⟨l,i⟩,hi⟩
  have hsum (n : ℕ) : (∑' p : Σ l : ℕ, I (l+n), Metric.ediam (tins n p) ^ (s : ℝ)) ≤
      ∑' l, (Fintype.card (I (l+n)) : ℝ≥0∞) * r (l+n) ^ (s : ℝ) := by
    rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro l
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _i : I (l+n), r (l+n) ^ (s : ℝ) :=
        Finset.sum_le_sum (fun i _ => ENNReal.rpow_le_rpow (hdiam _ i) s.property)
      _ = _ := by simp [nsmul_eq_mul]
  have hlim : Tendsto (fun n => ∑' p : Σ l : ℕ, I (l+n),
      Metric.ediam (tins n p) ^ (s : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add _ hcost) (fun _ => zero_le) hsum
  have hb := hausdorffMeasure_le_liminf_tsum (s : ℝ) (cellLimsup C) r hzero tins
    (Eventually.of_forall hD) (Eventually.of_forall hC)
  rw [hlim.liminf_eq] at hb
  exact le_antisymm hb zero_le

/-- Block `j` starts at height `2^j`. -/
def clock (T : ℝ) : ℕ := ⌊Real.log T / Real.log 2⌋₊

theorem clock_atTop : Tendsto clock atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num : (1:ℝ) < 2)))

def radius (j : ℕ) : ℝ := (1/2 : ℝ)^j

def harmonics (j : ℕ) : ℕ := (j+1)^2

def cutoff (T surplus : ℝ) : ℝ :=
  (2 * Real.log T - surplus) / (1 - 2 * (1 - bellottiAbscissa T))

def signedError (T u : ℝ) : ℝ :=
  ‖(landauSum T u - ordinateSum T u) / (T : ℂ)‖

private def speed (k : ℕ) := 2 * Real.pi * ((k : ℝ) + 1)

private theorem one_le_speed (k : ℕ) : 1 ≤ speed k := by
  unfold speed
  nlinarith [Real.pi_gt_three, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

/-- Cells cover absolute frequencies, so positive and negative harmonics share a cover. -/
private def pulled {M : ℕ → ℕ} (C : ∀ j, Fin (M j) → Set ℝ) (j : ℕ)
    (i : Fin (harmonics j) × Fin (M j)) : Set ℝ := {α | speed i.1.val * α ∈ C j i.2}

private theorem pulled_diam {M : ℕ → ℕ} (C : ∀ j, Fin (M j) → Set ℝ)
    (hdiam : ∀ j i, ∀ x ∈ C j i, ∀ y ∈ C j i, dist x y ≤ radius j)
    (j : ℕ) (i : Fin (harmonics j) × Fin (M j)) :
    Metric.ediam (pulled C j i) ≤ ENNReal.ofReal (radius j) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  have h := hdiam j i.2 _ hx _ hy
  rw [Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg ((zero_le_one' ℝ).trans (one_le_speed _))] at h
  rw [Real.dist_eq]
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_speed _)).trans h

/-- Strict `s`-cost counts all eligible harmonics before taking a limsup. -/
private theorem dimH_pulled {M : ℕ → ℕ} (C : ∀ j, Fin (M j) → Set ℝ)
    (hdiam : ∀ j i, ∀ x ∈ C j i, ∀ y ∈ C j i, dist x y ≤ radius j)
    (D : ℝ≥0) (hbudget : ∀ s : ℝ≥0, D < s →
      (∑' j, (harmonics j : ℝ≥0∞) * (M j : ℝ≥0∞) *
        (ENNReal.ofReal (radius j)) ^ (s : ℝ)) ≠ ∞) :
    dimH (cellLimsup (pulled C)) ≤ D := by
  apply dimH_le
  intro s hs
  by_contra! hd
  have hmono : Antitone (fun j => ENNReal.ofReal (radius j)) := by
    intro m n hmn
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn)
  have hzero : Tendsto (fun j => ENNReal.ofReal (radius j)) atTop (𝓝 0) := by
    have hz := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1))
    rw [ENNReal.ofReal_zero] at hz
    exact hz
  have hz := hausdorff_null_of_cell_cost (pulled C) _ hmono hzero (pulled_diam C hdiam) s
    (by simpa using hbudget s (by exact_mod_cast hd))
  exact ENNReal.zero_ne_top (hz.symm.trans hs)

/-- The frequency-side analytic input. At each fixed tolerance the bad frequencies,
maximized over *real* cutoffs in each height block, are covered by small cells with the
displayed summable costs. The single exponential term pays for the bounded edge
list. This hypothesis is independent of the sampling scale and surplus. -/
structure FrequencyCellBudget (D : ℝ≥0) where
  edge : ℝ
  edge_nonneg : 0 ≤ edge
  count : ℕ → ℕ → ℕ
  cells : ∀ n j, Fin (count n j) → Set ℝ
  diameter : ∀ n j i, ∀ x ∈ cells n j i, ∀ y ∈ cells n j i, dist x y ≤ radius j
  cost : ∀ n (s : ℝ≥0), D < s →
    (∑' j, (harmonics j : ℝ≥0∞) * (count n j : ℝ≥0∞) *
      (ENNReal.ofReal (radius j)) ^ (s : ℝ)) ≠ ∞
  covers : ∀ n : ℕ, ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ cutoff T 0 →
    edge * Real.exp ((1/2 - (1 - bellottiAbscissa T)) * |u| - Real.log T) +
        1 / ((n : ℝ) + 1) ≤ signedError T u →
    ∃ i, |u| ∈ cells n (clock T) i

private theorem abs_harmonic (k : ℤ) {α : ℝ} (hα : 0 < α) :
    |2 * Real.pi * (k:ℝ) * α| = (k.natAbs : ℝ) * (2 * Real.pi * α) := by
  rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp only [Nat.cast_natAbs, Int.cast_abs]
  ring

/-- Every eligible integer harmonic is covered by a single polynomial cap in the
block index, for each fixed positive scale. -/
private theorem eventually_harmonic_cap {α : ℝ} (hα : 0 < α) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, |2 * Real.pi * (k:ℝ) * α| ≤ cutoff T 0 →
      k.natAbs ≤ harmonics (clock T) := by
  have hc : 0 < 2 * Real.pi * α := by positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (4 * Real.log 2 / (2*Real.pi*α))
  filter_upwards [clock_atTop.eventually_ge_atTop m,
    tendsto_bellottiAbscissa.eventually (Ioi_mem_nhds (by norm_num : (3/4:ℝ) < 1))]
    with T hj hb k hk
  let v := (clock T : ℝ)+1
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hb' : 1/2 ≤ 1-2*(1-bellottiAbscissa T) := by linarith
  have hbpos : 0 < 1-2*(1-bellottiAbscissa T) := by linarith
  have h0 : |2 * Real.pi * (k:ℝ) * α| * (1-2*(1-bellottiAbscissa T)) ≤
      2 * Real.log T := (le_div_iff₀ hbpos).mp (by simpa [cutoff] using hk)
  have h1 := mul_le_mul_of_nonneg_left hb' (abs_nonneg (2 * Real.pi * (k:ℝ) * α))
  have h2' : (k.natAbs : ℝ) * (2 * Real.pi * α) ≤ 4 * Real.log T := by
    rw [← abs_harmonic k hα]; linarith
  have h3 : Real.log T < v * Real.log 2 :=
    (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one _)
  have hm' := (div_lt_iff₀ hc).mp hm
  have hj' : (m : ℝ) ≤ (clock T:ℝ) := by exact_mod_cast hj
  have h4 : 4 * Real.log 2 ≤ v * (2 * Real.pi * α) := by
    dsimp [v]
    nlinarith [mul_le_mul_of_nonneg_right hj' hc.le]
  have h5 := mul_le_mul_of_nonneg_left h4 hv
  have h6 : (k.natAbs : ℝ) * (2 * Real.pi * α) ≤ v^2 * (2 * Real.pi * α) := by
    nlinarith only [h2',h3,h5]
  have hc' := (mul_le_mul_iff_left₀ hc).mp h6
  dsimp [v] at hc'
  unfold harmonics
  exact_mod_cast hc'

/-- Simultaneously for all diverging surpluses and throughout every real height.
All exceptional null sets and choices are independent of `g`. -/
theorem all_harmonics_of_cell_budget {D : ℝ≥0} (H : FrequencyCellBudget D) :
    ∃ E : Set ℝ, dimH E ≤ D ∧ ∀ α : ℝ, 0 < α → α ∉ E →
      ∀ g : ℝ → ℝ, Tendsto g atTop atTop →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, k ≠ 0 →
        |2*Real.pi*(k:ℝ)*α| ≤ cutoff T (g T) →
          signedError T (2*Real.pi*(k:ℝ)*α) < ε := by
  classical
  let E := fun n : ℕ => cellLimsup (pulled (H.cells n))
  refine ⟨⋃ n, E n, ?_, ?_⟩
  · rw [dimH_iUnion]
    exact iSup_le fun n => dimH_pulled _ (H.diameter n) D (H.cost n)
  intro α hα hx g hg ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
  have hgood := eventually_avoid_cells (pulled (H.cells n))
    (fun h => hx (mem_iUnion.2 ⟨n,h⟩))
  have hdec : Tendsto (fun T => H.edge * Real.exp (-(g T / 2))) atTop (𝓝 0) := by
    have hz := tendsto_neg_atTop_atBot.comp (hg.atTop_div_const (by norm_num : (0:ℝ)<2))
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hz).const_mul H.edge
  filter_upwards [clock_atTop.eventually hgood, H.covers n, eventually_harmonic_cap hα,
    tendsto_bellottiAbscissa.eventually (Ioi_mem_nhds (by norm_num : (3/4:ℝ) < 1)),
    hg.eventually_ge_atTop 0, hdec.eventually_lt_const (by linarith : 0 < ε / 2)]
    with T havoid hcover hcap hb hgT hsmall k hk hband
  let u := 2 * Real.pi * (k:ℝ) * α
  have hbpos : 0 < 1-2*(1-bellottiAbscissa T) := by linarith
  have hfull : |u| ≤ cutoff T 0 :=
    hband.trans (div_le_div_of_nonneg_right (by linarith) hbpos.le)
  have hprod := (le_div_iff₀ hbpos).mp hband
  have he : (1/2 - (1 - bellottiAbscissa T)) * |u| - Real.log T ≤ -(g T / 2) := by
    change |u| * (1-2*(1-bellottiAbscissa T)) ≤ 2*Real.log T - g T at hprod
    nlinarith only [hprod]
  have hp : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hK : k.natAbs ≤ harmonics (clock T) := hcap k hfull
  let l : Fin (harmonics (clock T)) := ⟨k.natAbs - 1, by omega⟩
  have hl : l.val+1 = k.natAbs := by dsimp [l]; omega
  have hu : speed l.val * α = |u| := by
    change speed l.val * α = |2 * Real.pi * (k:ℝ) * α|
    rw [abs_harmonic k hα]
    have hcast : (l.val : ℝ) + 1 = (k.natAbs : ℝ) := by exact_mod_cast hl
    dsimp [speed]
    rw [hcast]
    ring
  have hmiss : ¬∃ i, |u| ∈ H.cells n (clock T) i := by
    rintro ⟨i,hi⟩
    apply havoid (l,i)
    change speed l.val * α ∈ H.cells n (clock T) i
    simpa only [hu] using hi
  have hstrict := lt_of_not_ge fun bad => hmiss (hcover u hfull bad)
  have hterm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) H.edge_nonneg
  change signedError T u < ε
  linarith only [hstrict,hterm,hsmall,hn]

/-- The complementary exponent to the power saving in the central-cell count. -/
theorem dimension_32447_of_cell_budget (H : FrequencyCellBudget (32447 / 56947)) :
    ∃ E : Set ℝ, dimH E ≤ ((32447/56947 : ℝ≥0) : ℝ≥0∞) ∧ ∀ α : ℝ, 0 < α → α ∉ E →
      ∀ g : ℝ → ℝ, Tendsto g atTop atTop →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, k ≠ 0 →
        |2*Real.pi*(k:ℝ)*α| ≤ cutoff T (g T) →
          signedError T (2*Real.pi*(k:ℝ)*α) < ε :=
  all_harmonics_of_cell_budget H

open HorizontalCellSquare

/-- Data on the real frequency axis before any choice of a circle scale. The central
prefix may depend on both the real height and the sign of the frequency. The
normalization change between a block and an actual cutoff costs at most two. -/
structure PrefixSquareBudget (D : ℝ≥0) where
  Prefix : ℕ → Type
  f : ∀ j, Prefix j → ℝ → ℂ
  df : ∀ j, Prefix j → ℝ → ℂ
  derivative : ∀ j m t, HasDerivAt (f j m) (df j m t) t
  derivative_continuous : ∀ j m, Continuous (df j m)
  W : ℕ → ℝ → ℝ
  continuous_W : ∀ j, Continuous (W j)
  nonneg_W : ∀ j t, 0 ≤ W j t
  dominates : ∀ j m t, ‖f j m t‖^2 + (radius j)^2 * ‖df j m t‖^2 ≤ W j t
  columns : ℕ → ℕ
  grid_extent : ∀ᶠ T : ℝ in atTop,
    cutoff T 0 < gridEdge (radius (clock T)) (columns (clock T))
  energy : ∀ d : ℝ, (D : ℝ) < d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ j : ℕ in atTop,
      (∫ t in 0..gridEdge (radius j) (columns j), W j t) ≤ C * ((2 : ℝ)^(d-1))^j

/-- A prefix budget with a comparison for the full signed error. -/
structure DyadicSquareInput (D : ℝ≥0) extends PrefixSquareBudget D where
  edge : ℝ
  edge_nonneg : 0 ≤ edge
  remainder : ℝ → ℝ
  remainder_zero : Tendsto remainder atTop (𝓝 0)
  comparison : ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ cutoff T 0 →
    ∃ m : Prefix (clock T), signedError T u ≤
      edge * Real.exp ((1/2 - (1 - bellottiAbscissa T)) * |u| - Real.log T) +
        remainder T + 2 * ‖f (clock T) m |u|‖

private def tolerance (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)) / 4
private theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

private def badCells {D : ℝ≥0} (H : PrefixSquareBudget D) (n j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (H.columns j)).filter
    (fun i => ∃ (m : H.Prefix j) (x : ℝ), x ∈ gridCell (radius j) i ∧
      tolerance n ≤ ‖H.f j m x‖)

private theorem grid_cell_of_lt {h x : ℝ} {N : ℕ} (hh : 0 < h) (h₀ : 0 ≤ x)
    (hx : x < gridEdge h N) : ∃ i ∈ Finset.range N, x ∈ gridCell h i := by
  let i := ⌊x/h⌋₊
  have ht : 0 ≤ x/h := div_nonneg h₀ hh.le
  have hi : i < N := (Nat.floor_lt ht).2 ((div_lt_iff₀ hh).2 hx)
  have hlo := (le_div_iff₀ hh).1 (Nat.floor_le ht)
  have hhi := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (x/h))
  refine ⟨i, Finset.mem_range.2 hi, hlo, ?_⟩
  simpa [gridEdge, i] using hhi.le

private theorem badCells_count {D : ℝ≥0} (H : PrefixSquareBudget D) (n : ℕ)
    (d : ℝ) (hd : (D : ℝ) < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      ((badCells H n j).card : ℝ) ≤ C * ((2 : ℝ)^d)^j := by
  classical
  obtain ⟨B,hB,hb⟩ := H.energy d hd
  have he := tolerance_pos n
  refine ⟨2*B/(tolerance n)^2, by positivity, ?_⟩
  filter_upwards [hb] with j hj
  have hh : 0 < radius j := by unfold radius; positivity
  have hc := maximal_bad_cell_count (H.f j) (H.df j) (H.derivative j)
    (H.derivative_continuous j) hh he.le (badCells H n j)
    (Finset.filter_subset _ _) (H.W j) (H.continuous_W j) (H.nonneg_W j)
    (H.dominates j) hj (fun i hi => (Finset.mem_filter.1 hi).2)
  have hpow : ((2 : ℝ)^(d-1))^j = ((2 : ℝ)^d)^j * radius j := by
    rw [radius, ← mul_pow, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    congr 1
    ring
  rw [hpow] at hc
  calc
    ((badCells H n j).card : ℝ) ≤ 2*B*((2 : ℝ)^d)^j/(tolerance n)^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos he)).2
      apply (mul_le_mul_iff_of_pos_right hh).mp
      nlinarith only [hc]
    _ = (2*B/(tolerance n)^2) * ((2 : ℝ)^d)^j := by ring


/-- Every prefix, before imposing an estimate for any complementary strip.
There is a single exceptional set for the exact cutoff and all real heights. -/
theorem all_prefixes_at_cutoff {D : ℝ≥0} (H : PrefixSquareBudget D) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ D ∧ ∀ α : ℝ, 0 < α → α ∉ E →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, k ≠ 0 →
        |2*Real.pi*(k:ℝ)*α| ≤ cutoff T 0 →
        ∀ m : H.Prefix (clock T), ‖H.f (clock T) m |2*Real.pi*(k:ℝ)*α|‖ < ε := by
  classical
  let C := fun n j (i : Fin (badCells H n j).card) =>
    gridCell (radius j) (((badCells H n j).equivFin.symm i).val)
  let E := fun n : ℕ => cellLimsup (pulled (C n))
  refine ⟨(⋃ n, E n) ∩ Ioi 0, inter_subset_right, (dimH_mono inter_subset_left).trans ?_, ?_⟩
  · rw [dimH_iUnion]
    refine iSup_le fun n => dimH_pulled (C n) ?_ D ?_
    · intro j i x hx y hy
      let q := ((badCells H n j).equivFin.symm i).val
      change x ∈ Icc (gridEdge (radius j) q) (gridEdge (radius j) (q+1)) at hx
      change y ∈ Icc (gridEdge (radius j) q) (gridEdge (radius j) (q+1)) at hy
      have hwidth : gridEdge (radius j) (q+1) = gridEdge (radius j) q + radius j := by
        simp [gridEdge, add_mul]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hwidth]
    · exact dyadic_cost_of_count _ (badCells_count H n)
  intro α hα hx ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  have hgood := eventually_avoid_cells (pulled (C n))
    (fun h => hx ⟨mem_iUnion.2 ⟨n,h⟩,hα⟩)
  filter_upwards [clock_atTop.eventually hgood, H.grid_extent, eventually_harmonic_cap hα]
    with T havoid hgrid hcap k hk hband m
  let u := 2*Real.pi*(k:ℝ)*α
  have hp : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hK : k.natAbs ≤ harmonics (clock T) := hcap k hband
  let l : Fin (harmonics (clock T)) := ⟨k.natAbs - 1, by omega⟩
  have hl : l.val+1 = k.natAbs := by dsimp [l]; omega
  have hu : speed l.val * α = |u| := by
    change speed l.val * α = |2 * Real.pi * (k:ℝ) * α|
    rw [abs_harmonic k hα]
    have hcast : (l.val : ℝ) + 1 = (k.natAbs : ℝ) := by exact_mod_cast hl
    dsimp [speed]
    rw [hcast]
    ring
  by_contra! h
  have hh : 0 < radius (clock T) := by unfold radius; positivity
  obtain ⟨i,hi,hcell⟩ := grid_cell_of_lt hh (abs_nonneg u) (hband.trans_lt hgrid)
  have hmem : i ∈ badCells H n (clock T) :=
    Finset.mem_filter.2 ⟨hi,m,|u|,hcell,by unfold tolerance; linarith only [hn,hε,h]⟩
  apply havoid (l, (badCells H n (clock T)).equivFin ⟨i,hmem⟩)
  change speed l.val * α ∈ C n (clock T) _
  simpa only [hu,C,Equiv.symm_apply_apply] using hcell

/-- The maximal frequency square estimate constructs the Hausdorff cover for all
real height cutoffs. The exceptional bad-cell count is a conclusion. -/
noncomputable def cellBudget_of_dyadicSquare {D : ℝ≥0} (H : DyadicSquareInput D) :
    FrequencyCellBudget D := by
  classical
  let E := fun n j => (badCells H.toPrefixSquareBudget n j).equivFin
  refine { edge := H.edge, edge_nonneg := H.edge_nonneg,
           count := fun n j => (badCells H.toPrefixSquareBudget n j).card,
           cells := fun n j i => gridCell (radius j) (((E n j).symm i).val),
           diameter := ?_, cost := ?_, covers := ?_ }
  · intro n j i x hx y hy
    let q := ((E n j).symm i).val
    change x ∈ Icc (gridEdge (radius j) q) (gridEdge (radius j) (q+1)) at hx
    change y ∈ Icc (gridEdge (radius j) q) (gridEdge (radius j) (q+1)) at hy
    have hwidth : gridEdge (radius j) (q+1) = gridEdge (radius j) q + radius j := by
      simp [gridEdge, add_mul]
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hwidth]
  · intro n s hs
    exact dyadic_cost_of_count (fun j => (badCells H.toPrefixSquareBudget n j).card)
      (badCells_count H.toPrefixSquareBudget n) s hs
  · intro n
    have hτ : 0 < (1 / ((n : ℝ) + 1)) / 2 := by positivity
    filter_upwards [H.grid_extent, H.comparison,
      H.remainder_zero.eventually_lt_const hτ] with T hgrid hcmp hrem u hu hbad
    obtain ⟨m,hm⟩ := hcmp u hu
    have hh : 0 < radius (clock T) := by unfold radius; positivity
    obtain ⟨i,hi,hcell⟩ := grid_cell_of_lt hh (abs_nonneg u) (hu.trans_lt hgrid)
    have hl : tolerance n ≤ ‖H.f (clock T) m |u|‖ := by
      unfold tolerance
      linarith only [hm,hrem,hbad]
    have hmem : i ∈ badCells H.toPrefixSquareBudget n (clock T) :=
      Finset.mem_filter.2 ⟨hi, m, |u|, hcell, hl⟩
    exact ⟨E n (clock T) ⟨i,hmem⟩, by simpa using hcell⟩

/-- Uniform horizontal transfer on the moving band, under the primitive
dyadic energy and edge estimates on actual frequencies. -/
theorem all_harmonics_of_dyadicSquare {D : ℝ≥0} (H : DyadicSquareInput D) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ D ∧ ∀ α : ℝ, 0 < α → α ∉ E →
      ∀ g : ℝ → ℝ, Tendsto g atTop atTop →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ,
        |2*Real.pi*(k:ℝ)*α| ≤ cutoff T (g T) →
          signedError T (2*Real.pi*(k:ℝ)*α) < ε := by
  obtain ⟨S,hS,htransfer⟩ := all_harmonics_of_cell_budget (cellBudget_of_dyadicSquare H)
  refine ⟨S ∩ Ioi 0, inter_subset_right, (dimH_mono inter_subset_left).trans hS, ?_⟩
  intro α hα hx g hg ε hε
  have h := htransfer α hα (fun h => hx ⟨h,hα⟩) g hg ε hε
  filter_upwards [h] with T hT k hband
  by_cases hk : k = 0
  · subst k
    simpa [signedError, landauSum_eq_cosh, ordinateSum] using hε
  · exact hT k hk hband

/-- info: 'RiemannResearch.Analysis.HorizontalHarmonicCover.all_harmonics_of_dyadicSquare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_harmonics_of_dyadicSquare

end RiemannResearch.Analysis.HorizontalHarmonicCover
