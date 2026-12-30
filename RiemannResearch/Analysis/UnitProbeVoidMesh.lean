import RiemannResearch.Analysis.UnitProbeMellinEnergy
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Probability.SinePalmWindowLaw
import RiemannResearch.Analysis.UnitProbeVoidAverage
import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.SinePoissonIntegrability
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An ordinary sine Laplace test as a limit of finite void sums

Source: user-provided weighted sine Fredholm question. Use lower step
functions to avoid any uniform bound on the number of points at infinity.
The configuration limit uses only simplicity and almost sure summability.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.VoidAverage
open RiemannResearch.Probability RiemannResearch.Probability.OrderedPalm
open PoissonWindow DysonFourPoint

def mark (n : ℕ) (x : ℝ) : ℤ := ⌊(n : ℝ) * x⌋

def grid (n : ℕ) : Finset ℤ :=
  Finset.Icc (mark n (-(n:ℝ))) (mark n n)

def cell (n : ℕ) (i : ℤ) : Window where
  carrier := Icc (-(n:ℝ)) (n:ℝ) ∩ {x | mark n x = i}
  measurable := measurableSet_Icc.inter
    (measurableSet_eq_fun (measurable_const.mul measurable_id).floor measurable_const)
  bounded := ⟨-(n:ℝ),(n:ℝ),inter_subset_left⟩

private theorem inside (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, mark n x ∈ grid n ∧ x ∈ (cell n (mark n x)).carrier := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  obtain ⟨hl,hu⟩ := abs_le.mp hn
  have h : Monotone (mark n) :=
    fun _ _ hxy => Int.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _))
  exact ⟨Finset.mem_Icc.mpr ⟨h hl,h hu⟩,⟨hl,hu⟩,rfl⟩

private theorem near (x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, mark n y = mark n x → dist y x < d := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1/d))] with n hn
  have h0 : 0 < (n:ℝ) := (by positivity : 0 < 1/d).trans hn
  have h1 : 1 < (n:ℝ) * d := (div_lt_iff₀ hd).mp hn
  intro y hy
  have hx₁ := Int.floor_le ((n:ℝ)*x)
  have hx₂ := Int.lt_floor_add_one ((n:ℝ)*x)
  have hy₁ := Int.floor_le ((n:ℝ)*y)
  have hy₂ := Int.lt_floor_add_one ((n:ℝ)*y)
  unfold mark at hy
  rw [hy] at hy₁ hy₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ h0.le <;> linarith

def level (s : Finset Center) (n : ℕ) (i : ℤ) : ℝ :=
  sInf (insert ((s.card : ℝ) / Real.pi) (profile s '' (cell n i).carrier))

private theorem level_nonneg (s : Finset Center) (n : ℕ) (i : ℤ) :
    0 ≤ level s n i := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro z (rfl | ⟨y,_,rfl⟩)
  · positivity
  · exact (profile_bounds s y).1

private theorem level_le (s : Finset Center) {n : ℕ} {i : ℤ} {x : ℝ}
    (hx : x ∈ (cell n i).carrier) : level s n i ≤ profile s x := by
  apply csInf_le _ (mem_insert_of_mem _ (mem_image_of_mem _ hx))
  refine ⟨0,?_⟩
  rintro z (rfl | ⟨y,_,rfl⟩)
  · positivity
  · exact (profile_bounds s y).1

private theorem level_limit (s : Finset Center) (x : ℝ) :
    Tendsto (fun n => level s n (mark n x)) atTop (𝓝 (profile s x)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp
      ((profile_cont s).continuousAt.eventually (lt_mem_nhds hb))
    filter_upwards [near x hd] with n hn
    refine hab.trans_le (le_csInf (insert_nonempty _ _) ?_)
    rintro z (rfl | ⟨y,hy,rfl⟩)
    · exact hb.le.trans (profile_bounds s x).2
    · exact (h (hn y hy.2)).le
  · intro b hb
    filter_upwards [inside x] with n hn
    exact (level_le s hn.2).trans_lt hb

open Classical in
def charge (s : Finset Center) (n : ℕ) (x : Config) (i : ℤ) : ℝ :=
  if x ∈ OrderedPalm.void (cell n i).carrier then 0 else level s n i

private theorem charge_nonneg (s : Finset Center) (n : ℕ) (x : Config) (i : ℤ) :
    0 ≤ charge s n x i := by
  unfold charge
  split
  · exact le_rfl
  · exact level_nonneg _ _ _

private theorem cost_upper (s : Finset Center) (n : ℕ) (x : Config) {v : ℝ}
    (hs : HasSum (fun j => profile s (pos x j)) v) :
    ∑ i ∈ grid n, charge s n x i ≤ v := by
  classical
  let t := (grid n).filter fun i => x ∉ OrderedPalm.void (cell n i).carrier
  have he : ∑ i ∈ grid n, charge s n x i = ∑ i ∈ t, level s n i := by
    simp only [t,Finset.sum_filter,charge,ite_not]
  have h (i : ℤ) : ∃ j, i ∈ t → pos x j ∈ (cell n i).carrier := by
    by_cases hi : i ∈ t
    · have hh : ¬ ∀ j, pos x j ∉ (cell n i).carrier := (Finset.mem_filter.mp hi).2
      obtain ⟨j,hj⟩ := not_forall.mp hh
      exact ⟨j,fun _ => not_not.mp hj⟩
    · exact ⟨0, fun hu => (hi hu).elim⟩
  choose j hj using h
  have hin : Set.InjOn j ↑t := by
    intro i hi k hk hik
    exact (hj i hi).2.symm.trans ((congrArg (fun l => mark n (pos x l)) hik).trans (hj k hk).2)
  rw [he,← hs.tsum_eq]
  apply le_trans _ (hs.summable.sum_le_tsum (t.image j) (fun k _ => (profile_bounds _ _).1))
  rw [Finset.sum_image hin]
  exact Finset.sum_le_sum fun i hi => level_le s (hj i hi)

private theorem cost_limit (s : Finset Center) (x : Config) {v : ℝ}
    (hs : HasSum (fun j => profile s (pos x j)) v) :
    Tendsto (fun n => ∑ i ∈ grid n, charge s n x i) atTop (𝓝 v) := by
  refine tendsto_order.2 ⟨?_, fun b hb => Eventually.of_forall fun n =>
    (cost_upper s n x hs).trans_lt hb⟩
  intro a ha
  have hsum : Tendsto (fun t : Finset ℤ => ∑ j ∈ t, profile s (pos x j)) atTop (𝓝 v) := hs
  obtain ⟨t,ht⟩ := (hsum.eventually (lt_mem_nhds ha)).exists
  have hin : ∀ᶠ n in atTop, Set.InjOn (fun j => mark n (pos x j)) ↑t := by
    have h : ∀ᶠ n in atTop, ∀ j ∈ t, ∀ k ∈ t,
        mark n (pos x j) = mark n (pos x k) → j = k := by
      refine (Finset.eventually_all t).mpr fun j _ => (Finset.eventually_all t).mpr fun k _ => ?_
      by_cases he : j = k
      · exact Eventually.of_forall fun _ _ => he
      have hd := dist_pos.mpr (x.property.1.injective.ne he)
      filter_upwards [near (pos x k) hd] with n hn
      exact fun heq => (lt_irrefl _ (hn _ heq)).elim
    exact h.mono fun _ h' i hi j hj => h' i hi j hj
  have hlim := tendsto_finsetSum t fun j _ => level_limit s (pos x j)
  filter_upwards [hin, (Finset.eventually_all t).mpr (fun j _ => inside (pos x j)),
    hlim.eventually (lt_mem_nhds ht)] with n hn hg hsum
  refine hsum.trans_le ?_
  let J := fun j => mark n (pos x j)
  have hsub : t.image J ⊆ grid n := Finset.image_subset_iff.mpr fun j hj => (hg j hj).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => charge_nonneg s n x i))
  rw [Finset.sum_image hn]
  apply Finset.sum_le_sum
  intro j hj
  classical
  rw [charge, if_neg (show x ∉ OrderedPalm.void (cell n (mark n (pos x j))).carrier
    from fun h => h j (hg j hj).2)]

private theorem profile_hasSum (sine : SineProcessExists) (s : Finset Center) :
    ∀ᵐ x ∂(ordinarySine sine : Measure Config),
      HasSum (fun j => profile s (pos x j)) (∑ q ∈ s, response sineCloud x q) := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards with x
    simp [profile]
  | @insert q s hq ih =>
    obtain ⟨hv,hc⟩ := ordinarySine_spec sine
    filter_upwards [ih,sine_finite hv hc (basis q)] with x hx h
    simp only [profile_basis,Finset.sum_insert hq] at hx ⊢
    have hq' : HasSum (fun j => (basis q).test (pos x j)) (response sineCloud x q) := by
      simpa only [response,Cloud.value,sineCloud,one_mul] using h.hasSum
    exact hq'.add hx

def selectProb (s : Finset Center) (n : ℕ) (i : ℤ) :=
  1 - Real.exp (-level s n i)

/-- Finite combination of the repository's Fredholm void series. -/
def gridTest (s : Finset Center) (n : ℕ) : ℝ :=
  ∑ t ∈ (grid n).powerset, weight (selectProb s n) (grid n) t *
    windowSeries (cells (cell n) t).uniform (cells (cell n) t).length

private theorem gridTest_eq (sine : SineProcessExists) (s : Finset Center) (n : ℕ) :
    gridTest s n = ∫ x, Real.exp (-(∑ i ∈ grid n, charge s n x i))
      ∂(ordinarySine sine : Measure Config) := by
  classical
  unfold gridTest
  rw [← weighted_void sine]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x ∈ OrderedPalm.void (cell n i).carrier <;> simp [charge,h,selectProb]

/-- A mesh limit of finite Bernoulli averages of bounded-window Fredholm
series, with no spectral or point-correlation input. -/
theorem gridTest_limit (sine : SineProcessExists) (s : Finset Center) :
    Tendsto (gridTest s) atTop (𝓝 (sineTest sine s)) := by
  have he : gridTest s = fun n => ∫ x, Real.exp (-(∑ i ∈ grid n, charge s n x i))
      ∂(ordinarySine sine : Measure Config) := funext (gridTest_eq sine s)
  rw [he,sineTest,transform]
  simp only [one_mul,id_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?meas
    (integrable_const _) ?bound ?lim
  case bound =>
    intro n
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => charge_nonneg s n x i)
  case lim =>
    filter_upwards [profile_hasSum sine s] with x hx
    exact (cost_limit s x hx).neg.rexp
  case meas =>
    intro n
    apply Measurable.aestronglyMeasurable
    apply Measurable.exp
    apply Measurable.neg
    apply Finset.measurable_fun_sum
    intro i _
    classical
    exact Measurable.ite (measurableSet_void (cell n i).measurable)
      measurable_const measurable_const

end RiemannResearch.Analysis.UnitProbe.VoidAverage
