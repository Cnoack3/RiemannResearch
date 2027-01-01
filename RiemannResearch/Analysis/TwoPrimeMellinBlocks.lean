import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleWindowDecay
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Filter.Finite

/-!
# Positive samples on closed dyadic blocks

Source for the test and quantifiers: UnitLimit_Two_Prime_Rigidity, pp. 1 and 12.
We compare with the Gaussian positive-part theorem in MellinSamplePositive.
The order of summation and height limit in this finite block matters. We keep
the original labels of ordinates throughout, including repeated heights.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.TwoPrime
open MellinSampling MellinSamplePositive ActualZeroOrdinate AriasRodgersHeight PoissonWindow
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm

/-- The points in [R,2R], counted with multiplicity. -/
def labels (R : ℝ) : Finset ℕ := hits (fun u => R ≤ u) (2 * R)

theorem mem_labels (R : ℝ) (j : ℕ) :
    j ∈ labels R ↔ R ≤ ordinate j ∧ ordinate j ≤ 2 * R := by
  rw [labels, mem_hits, and_comm]

/-- The four arguments are the centers, block parameter, height and ordinate. -/
abbrev Family := Finset Center → ℝ → ℝ → ℝ → ℝ

def positiveSum (A : Family) (s : Finset Center) (R : ℝ) : ℝ :=
  ∑ j ∈ labels R, max (limsup (fun T => A s R T (ordinate j)) atTop) 0

def BlockD (A : Family) : Prop :=
  ∀ s : Finset Center, s.Nonempty → ∃ κ : ℝ, 0 < κ ∧
    ∃ᶠ R : ℝ in atTop, positiveSum A s R ≤ Real.exp (-κ * R)

/-- An eventual version of the error bound on p. 12. The height threshold
can depend on R. The bound 4 absorbs the slack in (17). -/
def Approximation (A : Family) (G : Finset Center → ℝ → ℕ → ℝ) : Prop :=
  ∀ s : Finset Center, s.Nonempty → ∀ᶠ R : ℝ in atTop,
    ∀ j ∈ labels R, ∀ᶠ T : ℝ in atTop,
      |A s R T (ordinate j) - G s T j| ≤ 4 * Real.exp (-4 * R)

theorem single_bound {A : Family} {s : Finset Center} {R : ℝ} {j : ℕ} (hj : j ∈ labels R) :
    limsup (fun T => A s R T (ordinate j)) atTop ≤ positiveSum A s R :=
  (le_max_left _ 0).trans (Finset.single_le_sum (f := fun i =>
    max (limsup (fun T => A s R T (ordinate i)) atTop) 0)
    (fun _ _ => le_max_right _ _) hj)

/-- Under convergence of the readings the requested exponential estimate holds
on every sufficiently large block, with exponent one. -/
theorem block_of_tendsto {A : Family} {G : Finset Center → ℝ → ℕ → ℝ}
    (ha : Approximation A G)
    (hg : ∀ s : Finset Center, ∀ j : ℕ, Tendsto (fun T => G s T j) atTop (𝓝 0))
    (s : Finset Center) (hne : s.Nonempty) :
    ∀ᶠ R : ℝ in atTop, positiveSum A s R ≤ Real.exp (-1 * R) := by
  let M := ∑' j, Real.exp (-(ordinate j) / 4)
  filter_upwards [ha s hne, eventually_gt_atTop (0 : ℝ),
    eventually_mul_exp_lt (5 * M) (by norm_num : (1:ℝ) < 3)] with R h hR hM
  apply le_trans _ hM.le
  calc
    _ ≤ ∑ j ∈ labels R, 5 * Real.exp (-3 * R) * Real.exp (-(ordinate j) / 4) := by
      apply Finset.sum_le_sum
      intro j hj
      have he := Real.exp_pos (-4 * R)
      have hb : ∀ᶠ T in atTop, -5 * Real.exp (-4 * R) ≤ A s R T (ordinate j) ∧
          A s R T (ordinate j) ≤ 5 * Real.exp (-4 * R) := by
        filter_upwards [h j hj, (hg s j).eventually (lt_mem_nhds (neg_neg_of_pos he)),
          (hg s j).eventually (gt_mem_nhds he)] with T ht h₁ h₂
        rcases abs_le.mp ht with ⟨h₃,h₄⟩
        constructor <;> linarith
      refine max_le ((limsup_le_of_le
        (isCoboundedUnder_le_of_eventually_le _ (hb.mono fun _ h' => h'.1))
        (hb.mono fun _ h' => h'.2)).trans ?_) (by positivity)
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [((mem_labels R j).mp hj).2])) (by norm_num)
    _ ≤ 5 * Real.exp (-3 * R) * M := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (exp_label_sum.sum_le_tsum _ (fun _ _ =>
        (Real.exp_pos _).le)) (by positivity)
    _ = _ := by ring

private theorem edge_masses : ∀ᶠ R : ℝ in atTop,
    mass ordinate (2 / 3 * R) + mass ordinate (4 / 3 * R) ≤ 1 * Real.exp (R/32) * mass ordinate R := by
  have ht := ((mass_scaled (x := 2/3) (by norm_num)).add
    (mass_scaled (x := 4/3) (by norm_num))).add (count_ratio (x := 31/32) (by norm_num))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) + 0 + 31/32 < 1)),
    count_atTop.eventually (eventually_gt_atTop 0), eventually_gt_atTop (0 : ℝ)] with R h hN hR
  change mass ordinate (2 / 3 * R) / (Ncount 0 R : ℝ) +
    mass ordinate (4 / 3 * R) / (Ncount 0 R : ℝ) +
    (Ncount 0 (31/32*R) : ℝ) / (Ncount 0 R : ℝ) < 1 at h
  rw [← add_div, ← add_div] at h
  rw [div_lt_iff₀ hN, one_mul] at h
  let s := Finset.range (Ncount 0 R) \ Finset.range (Ncount 0 (31/32*R))
  have hs : mass ordinate ((2 / 3 * R)) + mass ordinate (4 / 3 * R) ≤ (s.card : ℝ) := by
    have hcover : Finset.range (Ncount 0 R) ⊆ s ∪ Finset.range (Ncount 0 (31/32*R)) := by
      intro j hj
      by_cases hj' : j ∈ Finset.range (Ncount 0 (31/32*R))
      · exact Finset.mem_union_right _ hj'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)
    have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Finset.card_range, Finset.card_range] at hcard
    have hc : (Ncount 0 R : ℝ) ≤ s.card + (Ncount 0 (31/32*R) : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [one_mul]
  refine hs.trans ?_
  have hmul : (s.card : ℝ) * Real.exp (-R/32) ≤ mass ordinate R := by
    calc
      _ = ∑ _j ∈ s, Real.exp (-R/32) := by simp
      _ ≤ ∑ j ∈ s, weight ordinate R j := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [s, Finset.mem_sdiff, Finset.mem_range, ← ordinate_le_iff_count] at hj
        rw [show -R / 32 = -(1/32)*R by ring]
        exact weight_lower hR (by norm_num) (abs_le.mpr (by constructor <;> linarith [hj.1, hj.2]))
      _ ≤ _ := (weight_sum R hR).sum_le_tsum _ (fun j _ => (weight_pos _ _ _).le)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm] at hmul
  exact hmul

variable {γ F : ℕ → ℝ} {R : ℝ} {j : ℕ}

private theorem left_weight (hR : 0 < R) (hj : 0 ≤ γ j) (hl : γ j ≤ 2 / 3 * R) :
    weight γ R j ≤ Real.exp (-R/18) * weight γ (2 / 3 * R) j := by
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 2 / 3 * R - γ j by linarith)
    (show 0 ≤ 2 / 3 * R + γ j by linarith)]

private theorem right_weight (hR : 0 < R) (hj : 4 / 3 * R ≤ γ j) :
    weight γ R j ≤ Real.exp (-R/18) * weight γ (4 / 3 * R) j := by
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ γ j + 4 / 3 * R by linarith)]

private theorem block_avg_bound {A D : ℝ}
    (hR : 0 < R) (hg : ∀ i, 0 ≤ γ i)
    (hw : ∀ r : ℝ, 0 < r → Summable (weight γ r))
    (hm : mass γ (2 / 3 * R) + mass γ (4 / 3 * R) ≤ D * mass γ R)
    (hf : Bounded F) (hA : 0 ≤ A)
    (hc : ∀ i, 2 / 3 * R ≤ γ i → γ i ≤ 4 / 3 * R → F i ≤ A) :
    avg γ R (pos F) ≤ A + 2 * Real.exp (-R / 18) * D := by
  have h₀ := hw R hR
  have h₁ := hw (2 / 3 * R) (by positivity)
  have h₂ := hw (4 / 3 * R) (by positivity)
  let k := 2 * Real.exp (-R / 18)
  have hk : 0 ≤ k := by unfold k; positivity
  have hpt (i : ℕ) :
      weight γ R i * pos F i ≤ weight γ R i * A +
      k * (weight γ (2 / 3 * R) i + weight γ (4 / 3 * R) i) := by
    have hp := (weight_pos γ R i).le
    have hp₁ := (weight_pos γ (2 / 3 * R) i).le
    have hp₂ := (weight_pos γ (4 / 3 * R) i).le
    have hu : weight γ R i * pos F i ≤ weight γ R i * 2 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (pos_bounded hf i)) hp
    by_cases hl : 2 / 3 * R ≤ γ i
    · by_cases ht : γ i ≤ 4 / 3 * R
      · exact (mul_le_mul_of_nonneg_left
          (max_le (hc i hl ht) hA) hp).trans
          (le_add_of_nonneg_right (mul_nonneg hk (add_nonneg hp₁ hp₂)))
      · have hh := right_weight hR (le_of_not_ge ht)
        apply hu.trans
        refine (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hp hA)))
        apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp₁) hk)
        unfold k
        linarith
    · have hh := left_weight hR (hg i) (le_of_not_ge hl)
      apply hu.trans
      refine (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hp hA)))
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp₂) hk)
      unfold k
      linarith
  apply (div_le_iff₀ (mass_pos h₀)).mpr
  calc
    _ ≤ ∑' i, (weight γ R i * A + k * (weight γ (2 / 3 * R) i + weight γ (4 / 3 * R) i)) :=
      (weighted_summable h₀ (pos_bounded hf)).tsum_le_tsum hpt
        ((h₀.mul_right A).add ((h₁.add h₂).mul_left k))
    _ = mass γ R * A + k * (mass γ (2 / 3 * R) + mass γ (4 / 3 * R)) := by
      rw [(h₀.mul_right A).tsum_add ((h₁.add h₂).mul_left k), h₀.tsum_mul_right,
        (h₁.add h₂).tsum_mul_left, h₁.tsum_add h₂]
      rfl
    _ ≤ _ := by
      change _ ≤ (A + k * D) * mass γ R
      linarith only [mul_le_mul_of_nonneg_left hm hk]

private theorem eventual_rows {A : Family} {G : Finset Center → ℝ → ℕ → ℝ}
    {s : Finset Center} {R κ : ℝ}
    (hb : ∀ T, Bounded (G s T))
    (ha : ∀ j ∈ labels R, ∀ᶠ T : ℝ in atTop,
      |A s R T (ordinate j) - G s T j| ≤ 4 * Real.exp (-4 * R))
    (hd : positiveSum A s R ≤ Real.exp (-κ * R)) :
    ∀ᶠ T : ℝ in atTop, ∀ j ∈ labels R,
      G s T j ≤ 2 * Real.exp (-κ * R) + 4 * Real.exp (-4 * R) := by
  apply (eventually_all_finset (labels R)).mpr
  intro j hj
  have hs : limsup (fun T => A s R T (ordinate j)) atTop < 2 * Real.exp (-κ * R) := by
    exact ((single_bound hj).trans hd).trans_lt (by linarith [Real.exp_pos (-κ * R)])
  have hup : ∀ᶠ T : ℝ in atTop, A s R T (ordinate j) ≤ 2 + 4 * Real.exp (-4 * R) := by
    filter_upwards [ha j hj] with T ht
    linarith [(abs_le.mp ht).2, (abs_le.mp (hb T j)).2]
  filter_upwards [ha j hj, eventually_lt_of_limsup_lt hs (isBoundedUnder_of_eventually_le hup)]
    with T ht h
  linarith [(abs_le.mp ht).1]

theorem cofinal_bound {A : Family} {G : Finset Center → ℝ → ℕ → ℝ}
    (ha : Approximation A G) (hd : BlockD A) (s : Finset Center) (hne : s.Nonempty)
    (hb : ∀ T, Bounded (G s T)) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∃ᶠ x : ℝ in atTop, positivePart ordinate (G s) x ≤ C * Real.exp (-d * x) := by
  obtain ⟨κ,hκ,hfreq⟩ := hd s hne
  let d := min (κ/2) (1/100)
  have hd₀ : 0 < d := by unfold d; positivity
  have ht : Tendsto (fun R : ℝ => 3/2*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3/2)
  refine ⟨8,d, by norm_num,hd₀,ht.frequently ?_⟩
  refine (hfreq.and_eventually ((ha s hne).and
    ((ht.eventually edge_masses).and (eventually_gt_atTop (0:ℝ))))).mono ?_
  rintro R ⟨hD,hA,hm,hR⟩
  let x := 3/2*R
  have hx : 0 < x := by unfold x; positivity
  have hr := eventual_rows hb hA hD
  unfold positivePart
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _
    (fun T => (avg_pos_bounds (weight_sum x hx) (hb T)).1)) ?_
  filter_upwards [hr] with T hT
  have hh := block_avg_bound hx (fun j => (label_positive j).le) weight_sum hm (hb T)
    (show 0 ≤ 2 * Real.exp (-κ * R) + 4 * Real.exp (-4 * R) by positivity)
    (fun j hl hu => hT j ((mem_labels R j).mpr (by unfold x at *; constructor <;> linarith)))
  change avg ordinate x (pos (G s T)) ≤ 8 * Real.exp (-d*x)
  apply hh.trans
  change _ + 2 * Real.exp (-x / 18) * (1 * Real.exp (x / 32)) ≤ _
  rw [one_mul, mul_assoc 2 (Real.exp (-x/18)), ← Real.exp_add]
  have he₁ : Real.exp (-κ*R) ≤ Real.exp (-d*x) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (show d ≤ κ/2 from min_le_left _ _) hR.le
    unfold x
    nlinarith
  have he₂ : Real.exp (-4*R) ≤ Real.exp (-d*x) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (show d ≤ 1/100 from min_le_right _ _) hx.le
    unfold x at *
    nlinarith
  have he₃ : Real.exp (-x/18 + x/32) ≤ Real.exp (-d*x) :=
    Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right (show d ≤ 1/100 from min_le_right _ _) hx.le
      linarith)
  linarith only [he₁,he₂,he₃]

end RiemannResearch.Analysis.UnitProbe.TwoPrime
