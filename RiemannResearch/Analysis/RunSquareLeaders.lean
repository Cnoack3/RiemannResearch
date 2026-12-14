import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.ActualInghamSharpDensity
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The exceptional square slopes have finite harmonic mass

Source: user-provided argument, Prime Windows and Fixed Zeros, §4.
A tie consumes its least-real-part leader forever. The counting estimate
is converted to a convergent p-series by ranking the exceptional indices.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def UniquePeak (j : ℕ) : Prop :=
  ∃ z ∈ modes j, 0 < rate j z ∧ (∀ w ∈ modes j, rate j w ≤ rate j z) ∧
    ∀ w ∈ modes j, rate j w = rate j z → w = z

open scoped Classical in
def squareHead (P : ℕ → Prop) (M : ℕ) := (Finset.Icc 2 M).filter P

def exceptional (m : ℕ) : Prop := ¬UniquePeak (m^2)

theorem mem_squareHead {P : ℕ → Prop} {m M : ℕ} :
    m ∈ squareHead P M ↔ (2 ≤ m ∧ m ≤ M) ∧ P m := by
  classical
  simp only [squareHead,Finset.mem_filter,Finset.mem_Icc]

theorem exceptional_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∃ N : ℕ, ∀ M : ℕ, ((squareHead exceptional M).card:ℝ) ≤
      N + rightInclusiveCount (2 * (M:ℝ)) (1/2+b) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_first hb hd)
  refine ⟨N, fun M => ?_⟩
  let S := squareHead exceptional M
  let F := S.filter (fun m => N ≤ m)
  let Z := (cutoff (2 * (M:ℝ))).filter (fun w : ℂ => 1 / 2 + b ≤ w.re)
  have spec (m : ℕ) (hm : m ∈ F) : 4 ≤ m^2 ∧ m^2 ≤ M^2 ∧ exceptional m ∧
      ∃ z, FirstLeader (m^2) z ∧ b < rate (m^2) z := by
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨⟨h₂,hM⟩,he⟩ := mem_squareHead.mp hi
    exact ⟨by nlinarith,Nat.pow_le_pow_left hM 2,he,hN _ (by nlinarith)⟩
  choose! z hz hp using fun (m : ℕ) (hm : m ∈ F) => (spec m hm).2.2.2
  have hmem (m : ℕ) (hm : m ∈ F) : z m ∈ Z := by
    have h4 := (spec m hm).1
    have h₁ := (hz m hm).1
    have h₂ := mode_height_of_pos_rate h4 (spec m hm).2.1 h₁ (hb.trans_lt (hp m hm))
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at h₂
    exact Finset.mem_filter.mpr ⟨h₂,by linarith only [hp m hm,rate_lt h4 h₁]⟩
  have diff (m n : ℕ) (hm : m ∈ F) (hn : n ∈ F) (hlt : m < n) : z m ≠ z n := by
    intro he
    have hn' := hz n hn
    rw [← he] at hn'
    have h4 := (spec m hm).1
    exact (spec m hm).2.2.1 ⟨z m,(hz m hm).1,hb.trans_lt (hp m hm),(hz m hm).2.1,
      fun _ hw heq => first_unique (by omega) (by nlinarith : m^2 < n^2) (hz m hm) hn' hw heq⟩
  have hF : F.card ≤ Z.card := by
    refine Finset.card_le_card_of_injOn z hmem ?_
    intro m hm n hn he
    exact le_antisymm (le_of_not_gt fun h => diff n m hn hm h he.symm)
      (le_of_not_gt fun h => diff m n hm hn h he)
  have hm : (Z.card : ℝ) ≤ rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
    have hm' : Z.card ≤ ∑ w ∈ Z, zeroMult w :=
      (Finset.card_eq_sum_ones _).le.trans (Finset.sum_le_sum fun _ hw =>
        multiplicity_pos (Finset.mem_filter.mp hw).1)
    refine (Nat.cast_le.mpr hm').trans_eq ?_
    rw [Nat.cast_sum, rightInclusiveCount, realSum]
    unfold Z
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp
  have hsub : S ⊆ Finset.range N ∪ F := by
    intro m hm'
    rcases lt_or_ge m N with hl | hu
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hl)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm',hu⟩)
  have hS : S.card ≤ N + Z.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_range _).le hF))
  have hr : (S.card:ℝ) ≤ (N:ℝ) + Z.card := by exact_mod_cast hS
  exact hr.trans (add_le_add_right hm _)

theorem exceptional_power {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1 / 2) (hs : 0 < s) (hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s) :
    Tendsto (fun M : ℕ => ((squareHead exceptional M).card:ℝ) / (2*(M:ℝ))^s)
      atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := exceptional_count hb hd
  let σ := 1 / 2 + b
  let q := 3 * (1 - σ) / (2 - σ)
  obtain ⟨C,hC,hI⟩ := exists_ingham_density_sharp_all_heights
  have hT : Tendsto (fun M : ℕ => 2 * (M:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have h₀ : Tendsto (fun M : ℕ => (N:ℝ)/(2*(M:ℝ))^s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hs).comp hT)
  have ht := h₀.add (((isLittleO_log_rpow_rpow_atTop (3+q)
    (show 0 < s-q from sub_pos.mpr hq)).tendsto_div_nhds_zero.comp hT).const_mul C)
  rw [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hT' : 2 ≤ 2*(M:ℝ) := by linarith
  have hpos : 0 < 2*(M:ℝ) := by linarith
  have hσ : σ ∈ Set.Icc (1/2:ℝ) 1 := by unfold σ; constructor <;> linarith
  have hbound : rightInclusiveCount (2*(M:ℝ)) σ ≤
      C * ((2*(M:ℝ))^q * (Real.log (2*M))^(3+q)) :=
    (hI _ hT' σ hσ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  apply (div_le_div_of_nonneg_right ((hN M).trans (add_le_add_right hbound _))
    (Real.rpow_nonneg hpos.le s)).trans_eq
  change ((N:ℝ)+C * ((2*(M:ℝ))^q * (Real.log (2*M))^(3+q))) / (2*(M:ℝ))^s =
    (N:ℝ)/(2*(M:ℝ))^s + C * ((Real.log (2*M))^(3+q) / (2*(M:ℝ))^(s-q))
  rw [Real.rpow_sub hpos s q, div_div_eq_mul_div]
  ring

theorem exceptional_exponents (h : ¬RiemannHypothesis) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (∀ᶠ m : ℕ in atTop, ((squareHead exceptional m).card:ℝ) ≤ (2*(m:ℝ))^s) ∧
      Tendsto (fun m : ℕ => ((squareHead exceptional m).card:ℝ) / (2*(m:ℝ))) atTop (𝓝 0) := by
  have hd := lt_of_le_of_ne maximalDisplacement_nonneg
    (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp h))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
  let σ := 1 / 2 + b
  let q := 3 * (1 - σ) / (2 - σ)
  have hq : q < 1 := by
    unfold q σ
    rw [div_lt_iff₀ (by linarith only [h₂] : 0 < 2 - (1 / 2 + b))]
    linarith only [hb]
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) hq)
  obtain ⟨hp,hqs⟩ := max_lt_iff.mp hs
  refine ⟨s,hp,hs',?_,?_⟩
  · filter_upwards [(exceptional_power hb.le h₁ h₂ hp hqs).eventually_le_const zero_lt_one,
      eventually_gt_atTop 0] with m hm hm'
    exact (div_le_one (by positivity : (0:ℝ) < (2*(m:ℝ))^s)).mp hm
  · simpa only [Real.rpow_one] using exceptional_power hb.le h₁ h₂ zero_lt_one hq

def harmonicMass (P : ℕ → Prop) (M : ℕ) :=
  ∑ m ∈ squareHead P M, 1/(m:ℝ)

theorem harmonicMass_bounded {P : ℕ → Prop} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : ∀ᶠ m : ℕ in atTop, ((squareHead P m).card : ℝ) ≤ (2 * (m : ℝ)) ^ s) :
    ∃ C : ℝ, ∀ M : ℕ, harmonicMass P M ≤ C := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let r := fun m => (squareHead P m).card
  let f := fun i : ℕ => 2 * (1/(i:ℝ)^(1/s))
  have hsum : Summable f :=
    (Real.summable_one_div_nat_rpow.mpr ((lt_div_iff₀ hs).mpr (by linarith))).mul_left 2
  refine ⟨harmonicMass P N + ∑' i, f i,fun M => ?_⟩
  let S := (squareHead P M).filter (fun m => N < m)
  have hsub : squareHead P M ⊆ squareHead P N ∪ S := by
    intro m hm
    obtain ⟨⟨hl,_⟩,hp⟩ := mem_squareHead.mp hm
    rcases le_or_gt m N with h'|h'
    · exact Finset.mem_union_left _ (mem_squareHead.mpr ⟨⟨hl,h'⟩,hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h'⟩)
  have hdis : Disjoint (squareHead P N) S :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_filter.mp hy).2.not_ge (mem_squareHead.mp hx).1.2
  have sm (m n : ℕ) (_hm : m ∈ S) (hn : n ∈ S) (hlt : m < n) : r m < r n := by
    apply Finset.card_lt_card
    constructor
    · intro i hi
      obtain ⟨⟨hl,hu⟩,hp⟩ := mem_squareHead.mp hi
      exact mem_squareHead.mpr ⟨⟨hl,hu.trans hlt.le⟩,hp⟩
    · intro h'
      obtain ⟨⟨hl,_⟩,hp⟩ := mem_squareHead.mp (Finset.mem_filter.mp hn).1
      exact hlt.not_ge (mem_squareHead.mp (h' (mem_squareHead.mpr ⟨⟨hl,le_rfl⟩,hp⟩))).1.2
  have inj : Set.InjOn r S := by
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h' => (sm j i hj hi h').ne he.symm)
      (le_of_not_gt fun h' => (sm i j hi hj h').ne he)
  unfold harmonicMass
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
  rw [Finset.sum_union hdis]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ m ∈ S, f (r m) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hm
      obtain ⟨⟨hl,_⟩,hp⟩ := mem_squareHead.mp hi
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hr : 0 < (r m:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨m,mem_squareHead.mpr ⟨⟨hl,le_rfl⟩,hp⟩⟩)
      have he := Real.rpow_le_rpow (Nat.cast_nonneg _) (hN m hn.le)
        (by positivity : (0:ℝ) ≤ 1/s)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hs.ne', Real.rpow_one] at he
      unfold f
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hm' (by positivity),one_mul]
      exact he
    _ = ∑ i ∈ S.image r, f i := (Finset.sum_image inj).symm
    _ ≤ _ := hsum.sum_le_tsum _ (fun i _ => by unfold f; positivity)

theorem exceptional_harmonic (h : ¬RiemannHypothesis) :
    ∃ C : ℝ, ∀ M : ℕ, harmonicMass exceptional M ≤ C := by
  obtain ⟨_,hp,hs,hh,_⟩ := exceptional_exponents h
  exact harmonicMass_bounded hp hs hh

end RiemannResearch.Analysis.PrimeRuns
