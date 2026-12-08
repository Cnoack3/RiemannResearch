import RiemannResearch.RH.BurnolCubicRowCorrelations
import RiemannResearch.RH.CanonicalMobiusErrorEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Truncating the row cutoffs of the cubic trial

Only the parameter of the Möbius row is truncated. The norm of each row still
uses every physical site. The first moment of the cutoffs above R telescopes.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

def upperRows (N R : ℕ) : Finset ℕ := insert (N ^ 2) (Finset.Ico R (N ^ 2))

def upperResidual (N R : ℕ) : ThresholdHilbert :=
  ∑ y ∈ upperRows N R, weightedResidual N y

def lowerResidual (N R : ℕ) : ThresholdHilbert :=
  ∑ y ∈ Finset.Ico N R, weightedResidual N y

theorem residual_eq_lower_add_upper {N R : ℕ} (hN : 0 < N) (hl : N ≤ R)
    (hu : R ≤ N ^ 2) :
    hilbertOne - trial N = lowerResidual N R + upperResidual N R := by
  rw [← sum_weightedResidual hN, rowCutoffs, upperResidual, upperRows,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), lowerResidual]
  rw [← Finset.sum_Ico_consecutive (f := weightedResidual N) hl hu]
  abel

theorem upper_first_moment {N R : ℕ} (hR : 0 < R) (hu : R ≤ N ^ 2) :
    (∑ y ∈ upperRows N R, rowMass N y * (y : ℝ)) =
      2 * ((N : ℝ) * (N + 1)) / (R + 1) - ((N : ℝ) * (N + 1)) / ((N : ℝ)^2 + 1) := by
  let A := (N : ℝ) * (N + 1)
  let f := fun y : ℕ => 2 * A / ((y : ℝ) + 1)
  have hsum : (∑ y ∈ Finset.Ico R (N ^ 2), rowMass N y * (y : ℝ)) =
      f R - f (N ^ 2) := by
    calc
      _ = ∑ y ∈ Finset.Ico R (N ^ 2), (f y - f (y+1)) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [rowMass, if_neg (Finset.mem_Ico.mp hy).2.ne,
          weight_mul_index N y (hR.trans_le (Finset.mem_Ico.mp hy).1)]
        dsimp [f,A]
        push_cast
        field_simp
        ring
      _ = _ := by simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun y => -f y) hu
  rw [upperRows, Finset.sum_insert (by simp), hsum]
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu; omega)
  rw [show rowMass N (N^2) = survival N (N^2) by simp [rowMass]]
  simp only [survival, f, A, Nat.cast_pow]
  field_simp
  ring

theorem mem_rowCutoffs_and_ge_of_mem_upperRows {N R y : ℕ} (hl : N ≤ R) (hu : R ≤ N ^ 2)
    (hy : y ∈ upperRows N R) : y ∈ rowCutoffs N ∧ R ≤ y := by
  rcases Finset.mem_insert.mp hy with h | h
  · subst y; exact ⟨Finset.mem_insert_self ..,hu⟩
  · obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp h
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hl.trans h1,h2⟩), h1⟩

/-- First-moment control of the sum of individual weighted row norms. -/
theorem upperRows_sqrt_mul_sum_norm_le_moment {N R : ℕ} (hN : 0 < N)
    (hl : N ≤ R) (hu : R ≤ N ^ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ y ∈ upperRows N R, ‖hilbertOne - canonicalMobiusHilbert y‖ ^ 2 ≤ ε ^ 2 * y) :
    Real.sqrt R * (∑ y ∈ upperRows N R, ‖weightedResidual N y‖) ≤
      ε * ∑ y ∈ upperRows N R, rowMass N y * (y : ℝ) := by
  have hrow (y : ℕ) (hy : y ∈ upperRows N R) :
      Real.sqrt R * ‖weightedResidual N y‖ ≤ ε * (rowMass N y * y) := by
    obtain ⟨hyN,hyR⟩ := mem_rowCutoffs_and_ge_of_mem_upperRows hl hu hy
    have hmass := rowMass_nonneg hN hyN
    have hyr : (R:ℝ) ≤ y := by exact_mod_cast hyR
    have hnorm : ‖hilbertOne - canonicalMobiusHilbert y‖ ≤ ε * Real.sqrt y := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      exact he y hy
    have hprod := mul_le_mul (Real.sqrt_le_sqrt hyr) hnorm (norm_nonneg _) (Real.sqrt_nonneg _)
    have hprod' := mul_le_mul_of_nonneg_left hprod hmass
    rw [weightedResidual,norm_smul,Real.norm_eq_abs,abs_of_nonneg hmass]
    nlinarith only [hprod', Real.sq_sqrt (Nat.cast_nonneg y : (0:ℝ) ≤ y),
      show rowMass N y * (Real.sqrt y * (ε * Real.sqrt y)) =
        ε * (rowMass N y * y) by
          rw [show Real.sqrt y * (ε * Real.sqrt y) = ε * (Real.sqrt (y:ℝ))^2 by ring,
            Real.sq_sqrt (Nat.cast_nonneg _)]
          ring]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hrow

/-- Weighted norm estimate on all physical sites, before imposing any cutoff
growth condition. -/
theorem upperResidual_sqrt_mul_norm_le_moment {N R : ℕ} (hN : 0 < N)
    (hl : N ≤ R) (hu : R ≤ N ^ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ y ∈ upperRows N R, ‖hilbertOne - canonicalMobiusHilbert y‖ ^ 2 ≤ ε ^ 2 * y) :
    Real.sqrt R * ‖upperResidual N R‖ ≤ ε * ∑ y ∈ upperRows N R, rowMass N y * (y : ℝ) := by
  exact (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.sqrt_nonneg _)).trans
    (upperRows_sqrt_mul_sum_norm_le_moment hN hl hu hε he)

/-- At R³ ≥ N⁴ the entire discarded vector has norm at most four times the
uniform coefficient in the row bounds ‖e_y‖ ≤ ε√y. -/
theorem upperResidual_norm_le {N R : ℕ} (hN : 0 < N) (hl : N ≤ R) (hu : R ≤ N ^ 2)
    (hscale : N ^ 4 ≤ R ^ 3) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ y ∈ upperRows N R, ‖hilbertOne - canonicalMobiusHilbert y‖ ^ 2 ≤ ε ^ 2 * y) :
    ‖upperResidual N R‖ ≤ 4 * ε := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr (hN.trans_le hl)
  have hs : 0 < Real.sqrt (R:ℝ) := Real.sqrt_pos.mpr hr
  have hsq : (N:ℝ)^2 ≤ (R:ℝ) * Real.sqrt R := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hr.le]
    have h' : (N:ℝ)^4 ≤ (R:ℝ)^3 := by exact_mod_cast hscale
    nlinarith only [h']
  have hm : (∑ y ∈ upperRows N R, rowMass N y * (y:ℝ)) ≤ 4 * Real.sqrt R := by
    rw [upper_first_moment (hN.trans_le hl) hu]
    apply (sub_le_self _ (by positivity)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith only [hsq, mul_nonneg hn.le (sub_nonneg.mpr hn1), hs.le]
  have hh := (upperResidual_sqrt_mul_norm_le_moment hN hl hu hε he).trans
    (mul_le_mul_of_nonneg_left hm hε)
  exact (mul_le_mul_iff_right₀ hs).mp (by linarith only [hh] :
    Real.sqrt R * ‖upperResidual N R‖ ≤ Real.sqrt R * (4 * ε))

theorem upperResidual_tendsto_zero (N R : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hR : ∀ᶠ k in atTop, N k ≤ R k ∧ R k ≤ (N k) ^ 2 ∧ (N k) ^ 4 ≤ (R k) ^ 3) :
    Tendsto (fun k => upperResidual (N k) (R k)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp canonicalMobiusHilbert_error_sublinear
    ((ε/8)^2) (by positivity)
  filter_upwards [hN.eventually (eventually_ge_atTop (max 1 n)), hR] with k hk h
  have hpos : 0 < N k := (le_max_left 1 n).trans hk
  have hb := upperResidual_norm_le hpos h.1 h.2.1 h.2.2 (show 0 ≤ ε/8 by positivity) (fun y hy => by
    have hny := ((mem_rowCutoffs_and_ge_of_mem_upperRows h.1 h.2.1 hy).2)
    have hh := hn y ((((le_max_right 1 n).trans hk).trans h.1).trans hny)
    have hyr : (0:ℝ) < y := Nat.cast_pos.mpr ((hpos.trans_le h.1).trans_le hny)
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hyr.le)] at hh
    exact ((div_lt_iff₀ hyr).mp hh).le)
  rw [dist_zero_right]
  linarith only [hb,hε]

/-- For every permitted schedule the retained lower rows decide the original
zero-limit question. The omitted upper rows and the far physical sites vanish
without an arithmetic hypothesis. -/
theorem interior_tendsto_iff_lowerResidual (N R : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hR : ∀ᶠ k in atTop, N k ≤ R k ∧ R k ≤ (N k) ^ 2 ∧ (N k) ^ 4 ≤ (R k) ^ 3) :
    Tendsto (fun k => interior (N k)) atTop (𝓝 0) ↔
      Tendsto (fun k => lowerResidual (N k) (R k)) atTop (𝓝 0) := by
  have hu := upperResidual_tendsto_zero N R hN hR
  have hf := far_tendsto_zero.comp hN
  have hpos := hN.eventually (eventually_ge_atTop (1:ℕ))
  constructor
  · intro hi
    have he : Tendsto (fun k => ‖hilbertOne - trial (N k)‖^2) atTop (𝓝 0) := by
      apply (show Tendsto (fun k => interior (N k) + far (N k)) atTop (𝓝 0) by
        simpa using hi.add hf).congr'
      filter_upwards [hpos] with k hk using (error_split hk).symm
    have hn : Tendsto (fun k => hilbertOne - trial (N k)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp he
    apply (show Tendsto (fun k => hilbertOne - trial (N k) - upperResidual (N k) (R k))
      atTop (𝓝 0) by simpa using hn.sub hu).congr'
    filter_upwards [hpos,hR] with k hk h
    simp only [residual_eq_lower_add_upper hk h.1 h.2.1, add_sub_cancel_right]
  · intro hl
    have hn : Tendsto (fun k => hilbertOne - trial (N k)) atTop (𝓝 0) := by
      apply (show Tendsto (fun k => lowerResidual (N k) (R k) + upperResidual (N k) (R k))
        atTop (𝓝 0) by simpa using hl.add hu).congr'
      filter_upwards [hpos,hR] with k hk h using (residual_eq_lower_add_upper hk h.1 h.2.1).symm
    have he := (hn.norm.pow 2).sub hf
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
    apply he.congr'
    filter_upwards [hpos] with k hk
    change ‖hilbertOne - trial (N k)‖^2 - far (N k) = interior (N k)
    rw [error_split hk, add_sub_cancel_right]

/-- Actual full interior upper bound from the uniform single-row error over
the cutoffs entering this trial. -/
theorem interior_le_row_envelope {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ y ∈ upperRows N N, ‖hilbertOne - canonicalMobiusHilbert y‖ ^ 2 ≤ a ^ 2 * y) :
    interior N ≤ 4 * a ^ 2 * N := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnn : N ≤ N ^ 2 := by cases N <;> nlinarith
  have hm : (∑ y ∈ upperRows N N, rowMass N y * (y : ℝ)) ≤ 2 * N := by
    rw [upper_first_moment hN hnn]
    apply (sub_le_self _ (by positivity)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    ring_nf <;> rfl
  have hh := (upperResidual_sqrt_mul_norm_le_moment hN le_rfl hnn ha he).trans
    (mul_le_mul_of_nonneg_left hm ha)
  have heq : Real.sqrt N * (2 * a * Real.sqrt N) = a * (2 * N) := by
    rw [show Real.sqrt N * (2 * a * Real.sqrt N) = (2*a) * (Real.sqrt (N:ℝ))^2 by ring,
      Real.sq_sqrt hn.le]
    ring
  rw [← heq] at hh
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    ((mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hn)).mp hh)
  have htrial : hilbertOne - trial N = upperResidual N N := by
    simpa only [lowerResidual, Finset.Ico_self, Finset.sum_empty, zero_add] using
      residual_eq_lower_add_upper hN le_rfl hnn
  rw [← htrial, error_split hN, mul_pow, Real.sq_sqrt hn.le] at hsq
  have hf : 0 ≤ far N := tsum_nonneg fun k =>
    mul_nonneg (positiveWeight_nonneg _) (sq_nonneg _)
  nlinarith only [hsq,hf]

theorem interior_div_index_tendsto_zero :
    Tendsto (fun N : ℕ => interior N / N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let a : ℝ := Real.sqrt ε / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hasq : 4 * a^2 < ε := by dsimp [a]; nlinarith only [Real.sq_sqrt hε.le, hε]
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp canonicalMobiusHilbert_error_sublinear
    (a^2) (by positivity)
  refine ⟨max 1 n, fun N hN => ?_⟩
  have hp : 0 < N := (le_max_left 1 n).trans hN
  have hnr : (0:ℝ) < N := Nat.cast_pos.mpr hp
  have hnn : N ≤ N ^ 2 := by cases N <;> nlinarith
  have hb := interior_le_row_envelope hp ha.le (fun y hy => by
    have hNy := (mem_rowCutoffs_and_ge_of_mem_upperRows (le_refl N) hnn hy).2
    have hh := hn y (((le_max_right 1 n).trans hN).trans hNy)
    have hyr : (0:ℝ) < y := Nat.cast_pos.mpr (hp.trans_le hNy)
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hyr.le)] at hh
    exact ((div_lt_iff₀ hyr).mp hh).le)
  have hi : 0 ≤ interior N := Finset.sum_nonneg fun j _ =>
    mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hi hnr.le)]
  exact (div_lt_iff₀ hnr).mpr (hb.trans_lt (mul_lt_mul_of_pos_right hasq hnr))

/-- The signed sum admits every fixed relative tolerance along the full sequence. -/
theorem separatedSum_div_index_tendsto_zero :
    Tendsto (fun N : ℕ => separatedSum N (bandWidth N) / (N : ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := interior_div_index_tendsto_zero.sub (interior_sub_separated_tendsto_zero.mul hi)
  rw [zero_mul, sub_zero] at h
  exact h.congr' (Filter.Eventually.of_forall fun N => by dsimp only; ring)

private theorem cube_fourth_range (m : ℕ) (hm : 1 ≤ m) :
    m^3 ≤ m^4 ∧ m^4 ≤ (m^3)^2 ∧ (m^3)^4 ≤ (m^4)^3 := by
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  exact ⟨Nat.pow_le_pow_right hm (by decide), Nat.pow_le_pow_right hm (by decide), le_rfl⟩

theorem upperResidual_cube_fourth :
    Tendsto (fun m : ℕ => upperResidual (m^3) (m^4)) atTop (𝓝 0) := by
  apply upperResidual_tendsto_zero (fun m : ℕ => m^3) (fun m : ℕ => m^4)
  · apply tendsto_atTop_mono _ tendsto_id
    intro m
    change m ≤ m ^ 3
    cases m with
    | zero => decide
    | succ n =>
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 3 by decide)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm using cube_fourth_range m hm

end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.upper_first_moment'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.upper_first_moment

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.upperResidual_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.upperResidual_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.interior_tendsto_iff_lowerResidual'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.interior_tendsto_iff_lowerResidual

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.upperResidual_cube_fourth'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.upperResidual_cube_fourth

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.interior_div_index_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.interior_div_index_tendsto_zero
