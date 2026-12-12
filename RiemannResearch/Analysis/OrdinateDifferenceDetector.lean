/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OccurrenceCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualInghamMovingBand
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.RH.HorizontalEnergyCriterion
import RiemannResearch.RH.RiemannHypothesisStrip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A horizontal detector using only real-part differences

On the occurrence multiset, take any symmetric stochastic matrix whose
entries depend only on ordinates. Reflection in the second coordinate
preserves every row. The pair test needs no critical-line coordinates.
A canonical choice averages over all copies at the same ordinate.

The proved Ingham profile supplies the exterior estimate. See Chourasiya
and Simonič, arXiv:2507.15184, for the density estimate used upstream.
The absolute threshold below is a criterion. The normalized estimate
does not establish the absolute threshold.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Symmetric stochastic averaging, with one column for each copy of a zero.
The row law is required only at ordinates present in the cutoff. -/
structure OrdinateAverager (T : ℝ) where
  weight : ℝ → ℝ → ℝ
  nonneg : ∀ x y, 0 ≤ weight x y
  symm : ∀ x y, weight x y = weight y x
  row : ∀ ρ ∈ cutoff T, realSum T (fun σ => weight ρ.im σ.im) = 1

namespace OrdinateAverager
open ActualZeroCollisionCertificate OrdinateCollisionCertificate
variable {T : ℝ}

/-- Uniform averaging among all occurrences sharing a height. -/
def sameHeight (T : ℝ) : OrdinateAverager T where
  weight x y := (if x = y then 1 else 0) * (actualOrdinateMultiplicity T x : ℝ)⁻¹
  nonneg x y := by split_ifs <;> positivity
  symm x y := by
    by_cases h : x = y
    · subst y
      rfl
    · simp [h,Ne.symm h]
  row ρ hρ := by
    let i : Copies T := ⟨⟨ρ,hρ⟩,⟨0,multiplicity_pos hρ⟩⟩
    have he : realSum T (fun σ => if ρ.im = σ.im then 1 else 0) =
        (actualOrdinateMultiplicity T ρ.im : ℝ) := by
      rw [realSum_eq_copies]
      change _ = (ordinateMultiplicity (copyOrdinate T) (copyOrdinate T i) : ℝ)
      rw [← collision_row_eq_ordinateMultiplicity,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : ρ.im = j.1.1.im <;> simp [copyOrdinate,i,h]
    have hp : 0 < actualOrdinateMultiplicity T ρ.im :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    rw [realSum_mul_const,he,mul_inv_cancel₀ (by positivity)]

/-- Both sums include analytic multiplicity. -/
def pair (K : OrdinateAverager T) (f : ℂ → ℂ → ℝ) : ℝ :=
  realSum T (fun ρ => realSum T (fun σ => K.weight ρ.im σ.im * f ρ σ))

theorem pair_mono (K : OrdinateAverager T) {f g : ℂ → ℂ → ℝ}
    (h : ∀ ρ σ, f ρ σ ≤ g ρ σ) : K.pair f ≤ K.pair g :=
  realSum_mono T _ _ fun ρ _ => realSum_mono T _ _ fun σ _ =>
    mul_le_mul_of_nonneg_left (h ρ σ) (K.nonneg _ _)

theorem pair_add (K : OrdinateAverager T) (f g : ℂ → ℂ → ℝ) :
    K.pair (fun ρ σ => f ρ σ + g ρ σ) = K.pair f + K.pair g := by
  simp only [pair,mul_add,realSum_add]

theorem pair_swap (K : OrdinateAverager T) (f : ℂ → ℂ → ℝ) :
    K.pair (fun ρ σ => f σ ρ) = K.pair f := by
  simp only [pair,realSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro σ _
  rw [K.symm σ.im ρ.im]
  ring

theorem pair_first (K : OrdinateAverager T) (f : ℂ → ℝ) :
    K.pair (fun ρ _ => f ρ) = realSum T f := by
  apply Finset.sum_congr rfl
  intro ρ hρ
  dsimp only
  rw [realSum_mul_const,K.row ρ hρ,one_mul]

theorem pair_second (K : OrdinateAverager T) (f : ℂ → ℝ) :
    K.pair (fun _ σ => f σ) = realSum T f :=
  (K.pair_swap (fun ρ _ => f ρ)).trans (K.pair_first f)

theorem pair_reflection (K : OrdinateAverager T) (f : ℂ → ℂ → ℝ) :
    K.pair (fun ρ σ => f ρ (reflect σ)) = K.pair f := by
  unfold pair
  apply congrArg (realSum T)
  funext ρ
  simpa only [reflect_im] using realSum_reflect T (fun σ => K.weight ρ.im σ.im * f ρ σ)

/-- Exact averaging with the reflected column, before any estimates. -/
theorem pair_symmetrize (K : OrdinateAverager T) (f : ℂ → ℂ → ℝ) :
    2 * K.pair f = K.pair (fun ρ σ => f ρ σ + f ρ (reflect σ)) := by
  rw [K.pair_add f (fun ρ σ => f ρ (reflect σ)),K.pair_reflection,two_mul]

/-- The energy of every reflection-odd mark is read from differences.
There is no contribution from copies of the same complex zero. -/
theorem pair_odd_square (K : OrdinateAverager T) (f : ℂ → ℝ)
    (hf : ∀ ρ, f (reflect ρ) = -f ρ) :
    K.pair (fun ρ σ => (f ρ - f σ)^2) = 2 * realSum T (fun ρ => (f ρ)^2) := by
  let F := fun ρ σ => (f ρ - f σ)^2
  let G := fun ρ => (f ρ)^2 + (f ρ)^2
  have he : (fun ρ σ => F ρ σ + F ρ (reflect σ)) = (fun ρ σ => G ρ + G σ) := by
    funext ρ σ
    dsimp only [F,G]
    rw [hf]
    ring
  have h := K.pair_symmetrize F
  rw [he,K.pair_add (fun ρ _ => G ρ) (fun _ σ => G σ), K.pair_first, K.pair_second] at h
  dsimp only [F,G] at h
  rw [realSum_add] at h
  linarith only [h]

theorem pair_horizontal_square (K : OrdinateAverager T) :
    K.pair (fun ρ σ => (ρ.re - σ.re)^2) = 2 * horizontalEnergy T := by
  have h := K.pair_odd_square (fun ρ => ρ.re - 1/2)
    (fun ρ => by rw [reflect_re]; ring)
  simpa only [sub_sub_sub_cancel_right,horizontalEnergy] using h

/-- The test compares two real parts without referencing the critical line. -/
def separated (K : OrdinateAverager T) (d : ℝ) : ℝ :=
  K.pair (fun ρ σ => if 2*d < |ρ.re - σ.re| then 1 else 0)

theorem separated_bounds (K : OrdinateAverager T) (d : ℝ) :
    strictTail T (2*d) ≤ 2 * K.separated d ∧ K.separated d ≤ 2 * strictTail T d := by
  let f := fun ρ σ : ℂ => if 2*d < |ρ.re - σ.re| then (1:ℝ) else 0
  let g := fun (r : ℝ) (ρ : ℂ) => if r < |ρ.re - 1/2| then (1:ℝ) else 0
  have hg (r : ℝ) : realSum T (g r) = strictTail T r := (strictTail_eq_realSum T r).symm
  constructor
  · change _ ≤ 2 * K.pair f
    rw [K.pair_symmetrize, ← hg, ← K.pair_first]
    apply K.pair_mono
    intro ρ σ
    dsimp only [f,g]
    rw [reflect_re]
    split_ifs <;> norm_num
    rename_i hx hy hz
    have h₁ := abs_le.mp (le_of_not_gt hy)
    have h₂ := abs_le.mp (le_of_not_gt hz)
    exact (hx.not_ge (abs_le.mpr ⟨by linarith only [h₁.1,h₂.1],by linarith only [h₁.2,h₂.2]⟩)).elim
  · change K.pair f ≤ _
    rw [two_mul, ← hg]
    calc
      _ ≤ K.pair (fun ρ σ => g d ρ + g d σ) := by
        apply K.pair_mono
        intro ρ σ
        dsimp only [f,g]
        split_ifs <;> norm_num
        rename_i hx hy hz
        have h₁ := abs_le.mp (le_of_not_gt hy)
        have h₂ := abs_le.mp (le_of_not_gt hz)
        exact (hx.not_ge (abs_le.mpr
          ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩)).elim
      _ = _ := by
        rw [K.pair_add (fun ρ _ => g d ρ) (fun _ σ => g d σ),K.pair_first,K.pair_second]

/-- One reflected pair already costs at least its analytic order. -/
theorem separated_floor (K : OrdinateAverager T) {d : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T)
    (hoff : ρ.re ≠ 1 / 2) (hd : 2 * d < |ρ.re - 1 / 2|) :
    (zeroMult ρ : ℝ) ≤ K.separated d := by
  classical
  have hn : ρ ≠ reflect ρ := by
    intro he
    have hh := congrArg Complex.re he
    rw [reflect_re] at hh
    exact hoff (by linarith)
  have hs : ({ρ, reflect ρ} : Finset ℂ) ⊆ cutoff T := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hρ (reflect_mem hρ)
  let w := fun z : ℂ => (zeroMult z : ℝ) * (if 2*d < |z.re - 1/2| then (1:ℝ) else 0)
  have hrow : 2 * (zeroMult ρ : ℝ) ≤ strictTail T (2*d) := by
    rw [strictTail_eq_realSum]
    calc
      _ = ∑ z ∈ ({ρ,reflect ρ} : Finset ℂ), w z := by
        rw [Finset.sum_pair hn]
        simp only [w,abs_displacement_reflect,zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1,
          if_pos hd,mul_one]
        rw [two_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => by
        unfold w
        split_ifs <;> positivity)
  linarith only [hrow,(K.separated_bounds d).1]

/-- The kernel may change with height. A single fixed off-line root
obstructs the strict absolute threshold along every cofinal sequence. -/
theorem frequently_separated_lt_one_iff_RH {t d : ℕ → ℝ} (K : ∀ j, OrdinateAverager (t j))
    (ht : Tendsto t atTop atTop) (hd : Tendsto d atTop (𝓝 0))
    (hd0 : ∀ᶠ j in atTop, 0 ≤ d j) :
    (∃ᶠ j in atTop, (K j).separated (d j) < 1) ↔ RiemannHypothesis := by
  constructor
  · intro hf
    apply RH.riemannHypothesis_iff_cofinal_horizontalEnergy_small.mpr
    intro ε hε B
    refine ⟨B,le_rfl,?_⟩
    apply lt_of_eq_of_lt _ hε
    apply (horizontalEnergy_eq_zero_iff B).mpr
    intro ρ hρ
    by_contra hoff
    have hx := abs_pos.mpr (sub_ne_zero.mpr hoff)
    obtain ⟨j,hj,hT,hj'⟩ := (hf.and_eventually ((ht.eventually_ge_atTop ρ.im).and
      ((hd.const_mul (2:ℝ)).eventually_lt_const
        (show (2:ℝ)*0 < |ρ.re - 1/2| by simpa using hx)))).exists
    obtain ⟨hz,hi,_⟩ := mem_cutoff.mp hρ
    have hfloor := (K j).separated_floor (mem_cutoff.mpr ⟨hz,hi,hT⟩) hoff hj'
    have hm : (1:ℝ) ≤ zeroMult ρ := by
      exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)
    exact hj.not_ge (hm.trans hfloor)
  · intro hRH
    apply Eventually.frequently
    filter_upwards [hd0] with j hj
    have hz : strictTail (t j) (d j) = 0 := by
      rw [strictTail_eq_realSum]
      apply Finset.sum_eq_zero
      intro ρ hρ
      have h := (mem_cutoff.mp hρ).1
      have he := RH.riemannHypothesis_iff_strip_zeros_on_line.mp hRH ρ h.1 h.2.1 h.2.2
      simp [he,not_lt.mpr hj]
    exact ((K j).separated_bounds (d j)).2.trans_lt (by rw [hz]; norm_num)

/-- Full Selberg exponent without a window-moment hypothesis. -/
theorem separated_selberg {a : ℝ} (hd : UniformSelbergDensity a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ (K : OrdinateAverager T) (d : ℝ),
      d ∈ Icc (0:ℝ) (1/2) → K.separated d / (Ncount 0 T : ℝ) ≤
        C * Real.exp (-(a * Real.log T) * d) := by
  obtain ⟨A,hA,ha⟩ := eventually_normalized_strictTail_of_uniformSelberg a hd
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [ha] with T h
  intro K d hm
  refine (div_le_div_of_nonneg_right (K.separated_bounds d).2 (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_assoc, mul_assoc 2 A]
  exact mul_le_mul_of_nonneg_left (h d hm) (by norm_num)

/-- Unconditional estimate at the narrower Ingham density edge.
The constant and height threshold are simultaneous for all kernels and g. -/
theorem separated_ingham :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ (K : OrdinateAverager T) (g : ℝ), 0 ≤ g →
      K.separated (inghamDensityBandEdge T g - 1/2) / (Ncount 0 T : ℝ) ≤
        C * Real.exp (-g) := by
  obtain ⟨C,hC,hb⟩ := ingham_movingBand_count_bound
  refine ⟨64 * Real.pi * C,by positivity,?_⟩
  filter_upwards [hb,eventually_count_ge_log,eventually_count_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hw hn hN hL
  intro K g hg
  have hl := zero_lt_one.trans_le hL
  have he : 1/2 ≤ inghamDensityBandEdge T g := by
    unfold inghamDensityBandEdge
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (mul_nonneg (by norm_num) hg)) hl.le)
  have hs : 3 * Real.log (Real.log T) + (g - Real.log (Real.log T)) =
      (4/3) * Real.log T * (inghamDensityBandEdge T g - 1/2) := by
    unfold inghamDensityBandEdge
    field_simp
    ring
  have hu := hw _ _ he hs.le
  rw [neg_sub, sub_eq_add_neg (Real.log (Real.log T)) g, Real.exp_add, Real.exp_log hl] at hu
  have hf := strictTail_le_twice_inclusive T _ (sub_nonneg.mpr he)
  rw [show 1/2 + (inghamDensityBandEdge T g - 1/2) = inghamDensityBandEdge T g by ring] at hf
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN : 0 < (Ncount 0 T : ℝ))).mpr
  apply (K.separated_bounds _).2.trans
  apply (mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  calc
    _ = (64*Real.pi*C*Real.exp (-g)) * ((1/(16*Real.pi))*T*Real.log T) := by
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

#print axioms sameHeight
#print axioms pair_horizontal_square
#print axioms separated_bounds
#print axioms frequently_separated_lt_one_iff_RH
#print axioms separated_ingham

end OrdinateAverager
end RiemannResearch.Analysis.ActualZeroOrdinate
