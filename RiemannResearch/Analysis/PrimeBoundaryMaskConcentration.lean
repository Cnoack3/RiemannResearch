import RiemannResearch.Analysis.PrimeBoundaryMaskCauchyBound
import RiemannResearch.Analysis.PrimeBoundaryMaskHorizontal

/-!
# Unconditional concentration on moving unit windows

The actual Cauchy density and total zero count provide a loglog-squared
rate for the normalized prime cutoff. Telescoping this raw mass over
consecutive regular unit windows produces arbitrarily small unnormalized
horizontal averages when the lower endpoint may move.
-/

noncomputable section
open Complex Zeta23 Set Filter MeasureTheory
open scoped BigOperators Topology
open RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimeBoundaryMask

/-- The complete signed average between arbitrary regular endpoints satisfies
the unconditional actual-zeta cubic-prime bound throughout the indicated band. -/
theorem eventually_horizontalAverage_le_actual_prime_band :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (u h A : ℝ),
      0 ≤ u → 0 < h → 6*u*h < Real.pi → 0 < A → A ≤ T →
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A) →
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) →
      8*u ≤ horizontalTailDecay T →
      (horizontalAverage u h A T).re ≤ 2048*K*Real.exp (3*u)*u^2*T*horizontalLogRate T := by
  obtain ⟨K,hK,hb⟩ := eventually_cutoffMass_le_actual_prime_band
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with T hT
  intro u h A hu hh hmask hA hAT hgoodA hgoodT hband
  rw [horizontalAverage_eq_cutoffMass_sub hu hh hmask hA hAT hgoodA hgoodT,Complex.ofReal_re]
  exact (sub_le_self _ (cutoffMass_nonneg _ _)).trans (hT u hu hband)

/-- Every finite family of unit windows can be translated by less than one
so that all its actual horizontal boundaries are regular. -/
theorem exists_regular_unit_shift {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ j ≤ n, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A + θ + (j : ℝ) := by
  let B := A + 1 + (n : ℝ)
  have hae : ∀ᵐ θ : ℝ ∂volume, ∀ ρ ∈ cutoff B, ∀ j ∈ Finset.range (n+1),
      θ ≠ ρ.im - A - (j : ℝ) := by
    apply (Filter.eventually_all_finset (cutoff B)).mpr
    intro ρ _
    apply (Filter.eventually_all_finset (Finset.range (n+1))).mpr
    intro j _
    exact (volume : Measure ℝ).ae_ne _
  have hv : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) ≠ 0 := by norm_num [Real.volume_Ioo]
  obtain ⟨θ, hθ, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv
    ((ae_restrict_iff' measurableSet_Ioo).mpr (hae.mono fun _ hx _ => hx))
  refine ⟨θ, hθ, ?_⟩
  intro j hj ρ hρ hg
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hm : ρ ∈ cutoff B := mem_cutoff.mpr
    ⟨hρ, by rw [hg]; linarith [hθ.1, Nat.cast_nonneg (α := ℝ) j],
      by rw [hg]; dsimp [B]; linarith [hθ.2]⟩
  exact he ρ hm j (Finset.mem_range.mpr (by omega)) (by linarith)

/-- Regular unit-window observables telescope exactly to the full raw charge increment. -/
theorem regular_unit_horizontal_sum_eq {u h A : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hh : 0 < h) (hband : 6*u*h < Real.pi) (hA : 0 < A)
    (hreg : ∀ j ≤ n, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A+(j:ℝ)) :
    (∑ j ∈ Finset.range n, (horizontalAverage u h (A+(j:ℝ)) (A+((j+1:ℕ):ℝ))).re) =
      cutoffMass (A+n) u - cutoffMass A u := by
  let F (j : ℕ) := (horizontalAverage u h (A + (j : ℝ)) (A + ((j+1 : ℕ) : ℝ))).re
  let M (j : ℕ) := cutoffMass (A + (j : ℝ)) u
  have he (j : ℕ) (hj : j < n) : F j = M (j+1) - M j := by
    change (horizontalAverage u h _ _).re = _
    rw [horizontalAverage_eq_cutoffMass_sub hu hh hband (by positivity)
      (by push_cast; linarith : A + (j : ℝ) ≤ A + ↑(j+1))
      (hreg j hj.le) (hreg (j+1) hj), Complex.ofReal_re]
  have hsum (m : ℕ) (hm : m ≤ n) : ∑ j ∈ Finset.range m, F j = M m - M 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_trans (Nat.le_succ _) hm), he m hm]
      ring
  simpa only [F,M,Nat.cast_zero,add_zero] using hsum n le_rfl

/-- The total charge bounds the number of unit windows above a fixed threshold. -/
theorem unit_horizontal_superlevel_card_mul_le {u h A : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hh : 0 < h) (hband : 6*u*h < Real.pi) (hA : 0 < A)
    (hreg : ∀ j ≤ n, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A+(j:ℝ)) (ε : ℝ) :
    (((Finset.range n).filter (fun j : ℕ =>
      ε ≤ (horizontalAverage u h (A+(j:ℝ)) (A+((j+1:ℕ):ℝ))).re)).card : ℝ) * ε ≤
        cutoffMass (A+n) u - cutoffMass A u := by
  classical
  let F (j : ℕ) := (horizontalAverage u h (A+(j:ℝ)) (A+((j+1:ℕ):ℝ))).re
  have hF (j : ℕ) (hj : j < n) : 0 ≤ F j :=
    (horizontalAverage_real_nonneg hu hh hband (by positivity)
      (by push_cast; linarith : A+(j:ℝ) ≤ A+↑(j+1)) (hreg _ hj.le) (hreg _ hj)).2
  have hsum : (∑ j ∈ Finset.range n, (if ε ≤ F j then ε else 0)) ≤ ∑ j ∈ Finset.range n, F j := by
    apply Finset.sum_le_sum
    intro j hj
    split_ifs with he
    · exact he
    · exact hF j (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  exact hsum.trans_eq (regular_unit_horizontal_sum_eq hu hh hband hA hreg)

/-- An arbitrary raw charge budget on a regular run bounds one unit-window average. -/
theorem exists_unit_window_le_of_mass_bound {u h A Q : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hh : 0 < h) (hband : 6*u*h < Real.pi) (hA : 0 < A) (hn : 0 < n)
    (hreg : ∀ j ≤ n, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A+(j:ℝ))
    (hall : cutoffMass (A+n) u - cutoffMass A u ≤ Q) :
    ∃ j < n, (horizontalAverage u h (A+(j:ℝ)) (A+((j+1:ℕ):ℝ))).re ≤ Q/(n:ℝ) := by
  let F (j : ℕ) := (horizontalAverage u h (A+(j:ℝ)) (A+((j+1:ℕ):ℝ))).re
  have htotal : ∑ j ∈ Finset.range n, F j ≤ Q :=
    (regular_unit_horizontal_sum_eq hu hh hband hA hreg).le.trans hall
  change ∃ j < n, F j ≤ Q / (n : ℝ)
  by_contra! bad
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : (∑ _j ∈ Finset.range n, Q / (n : ℝ)) < ∑ j ∈ Finset.range n, F j :=
    Finset.sum_lt_sum (fun j hj => (bad j (Finset.mem_range.mp hj)).le)
      ⟨0, Finset.mem_range.mpr hn, bad 0 hn⟩
  have hc : (∑ _j ∈ Finset.range n, Q / (n : ℝ)) = Q := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn'.ne']
  rw [hc] at hs
  exact hs.not_ge htotal

/-- The full unnormalized signed horizontal average becomes arbitrarily small
on genuinely moving regular unit windows, using the actual zeta density alone. -/
theorem cofinal_moving_unit_horizontal_small {u h : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hband : 6*u*h < Real.pi) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ x : ℝ, B ≤ x ∧ 0 < x ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ x) ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ x+1) ∧
      (horizontalAverage u h x (x+1)).re < ε := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((cutoffMass_div_height_tendsto_zero hu).eventually_lt_const (by positivity : 0 < ε/8))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (max B R))
  have hn₂ : (2:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnB : B < (n:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have hnR : R < (n:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn' : 0 < n := by exact_mod_cast hn0
  obtain ⟨θ,hθ,hreg⟩ := exists_regular_unit_shift (Nat.cast_nonneg (α := ℝ) n) n
  let A := (n:ℝ)+θ
  let T := A+(n:ℝ)
  have hA : 0 < A := by dsimp [A]; linarith [hθ.1]
  have hT : 0 < T := by dsimp [T]; linarith
  have hRT : R ≤ T := by dsimp [T,A]; linarith [hθ.1]
  have hthin : cutoffMass T u < (ε/8)*T := (div_lt_iff₀ hT).mp (hR T hRT)
  have hlen : T ≤ 3*(n:ℝ) := by dsimp [T,A]; linarith [hθ.2]
  have hbudget : cutoffMass T u - cutoffMass A u ≤ (ε/2)*(n:ℝ) := by
    nlinarith only [hthin,cutoffMass_nonneg A u,
      mul_le_mul_of_nonneg_left hlen hε.le,mul_nonneg hε.le hn0.le]
  obtain ⟨j,hj,hj'⟩ := exists_unit_window_le_of_mass_bound (A := A) hu hh hband hA hn' hreg hbudget
  have he : A+((j+1:ℕ):ℝ) = A+(j:ℝ)+1 := by push_cast; ring
  have hj0 := Nat.cast_nonneg (α := ℝ) j
  refine ⟨A+j, by dsimp [A]; linarith [hθ.1],by linarith,hreg _ hj.le,?_,?_⟩
  · rw [← he]
    exact hreg (j+1) hj
  · rw [he, mul_div_cancel_right₀ _ hn0.ne'] at hj'
    exact hj'.trans_lt (by linarith)

#print axioms eventually_horizontalAverage_le_actual_prime_band
#print axioms cofinal_moving_unit_horizontal_small

end RiemannResearch.Analysis.PrimeBoundaryMask
