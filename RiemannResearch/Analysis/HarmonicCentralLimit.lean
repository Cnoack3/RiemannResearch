import RiemannResearch.Analysis.HarmonicHeightBlocks
import RiemannResearch.Analysis.HarmonicCover
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.HarmonicCentralDiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# All real cutoffs for a central exponential sum

A power saving on the diagonal suffices. We construct the grid, both block
estimates, the height maximum and the cover. The common exceptional set
controls all integer harmonics up to the exact Bellotti frequency ceiling.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Zeta23
open scoped ENNReal NNReal Topology BigOperators

namespace RiemannResearch.Analysis.HorizontalBlocks
open HorizontalHarmonicCover HorizontalCellSquare HorizontalTransferDensity
open ActualZeroOrdinate MontgomeryLocalMass

def height (j : ℕ) := (2:ℝ)^(j+1)
def depth (j : ℕ) := 2*(j+1)

theorem height_pos (j : ℕ) : 1 ≤ height j := one_le_pow₀ (by norm_num)

theorem height_top : Tendsto height atTop atTop := by
  unfold height
  simpa only [pow_succ] using
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
      (by norm_num : (0:ℝ) < 2)

theorem shell {T : ℝ} (ht : 1 ≤ T) :
    T ∈ Icc (height (clock T) / 2) (height (clock T)) := by
  have hp : 0 < T := by linarith
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ha := (le_div_iff₀ h₂).mp (Nat.floor_le
    (div_nonneg (Real.log_nonneg ht) h₂.le))
  have hb := (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one (Real.log T / Real.log 2))
  constructor
  · rw [height,pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply (Real.log_le_log_iff (by positivity) hp).mp
    rw [Real.log_pow]
    exact ha
  · apply (Real.log_le_log_iff hp (by unfold height; positivity)).mp
    rw [height, Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact hb.le

/-- We use the least upper bound over the entire height shell. No
monotonicity of the corrected frequency ceiling is required. -/
def bandTop (X : ℝ) :=
  max 1 (sSup ((fun T => HorizontalHarmonicCover.cutoff T 0) '' Icc (X/2) X))

theorem top_bound (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, bandTop X ≤ (2+η)*Real.log X ∧
      ∀ T ∈ Icc (X/2) X, HorizontalHarmonicCover.cutoff T 0 ≤ bandTop X := by
  have h : ∀ᶠ T : ℝ in atTop, 0 < 1 - 2*(1-bellottiAbscissa T) ∧
      2 ≤ (2+η)*(1-2*(1-bellottiAbscissa T)) := by
    have hp : 0 < 2 + η := by linarith
    filter_upwards [tendsto_bellottiAbscissa.eventually
      (Ioi_mem_nhds (show 1-η/(2*(2+η)) < 1 from sub_lt_self _ (by positivity)))]
      with T hT
    have hs := mul_lt_mul_of_pos_right hT (show 0 < 2*(2+η) by positivity)
    rw [sub_mul,div_mul_cancel₀ _ (by positivity : 2*(2+η) ≠ 0)] at hs
    have hq : 2 ≤ (2+η)*(1-2*(1-bellottiAbscissa T)) := by linarith
    exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hq) hp.le,hq⟩
  obtain ⟨M,hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2*M),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℝ)] with X hx hl hx2
  let S := (fun T => HorizontalHarmonicCover.cutoff T 0) '' Icc (X/2) X
  have hb : (2+η)*Real.log X ∈ upperBounds S := by
    rintro _ ⟨T,ht,rfl⟩
    obtain ⟨ha,hb⟩ := hm T (by linarith only [hx,ht.1])
    apply (div_le_iff₀ ha).mpr
    have hlog := Real.log_le_log (show 0 < T by linarith [ht.1]) ht.2
    linarith only [hlog, mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ Real.log X)]
  have hne : S.Nonempty := ⟨_,mem_image_of_mem _ (show X ∈ Icc (X/2) X by constructor <;> linarith)⟩
  refine ⟨max_le (by nlinarith) (csSup_le hne hb),fun T ht => ?_⟩
  exact (le_csSup (show BddAbove S from ⟨_,hb⟩) (mem_image_of_mem _ ht)).trans (le_max_right _ _)

def columns (j : ℕ) := ⌊bandTop (height j)/radius j⌋₊ + 1
def endGrid (j : ℕ) := gridEdge (radius j) (columns j)

theorem grid_bounds (j : ℕ) :
    bandTop (height j) < endGrid j ∧ endGrid j ≤ bandTop (height j) + 1 := by
  have hh : 0 < radius j := by unfold radius; positivity
  have ht : 1 ≤ bandTop (height j) := le_max_left _ _
  have hr : radius j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold endGrid columns gridEdge
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _),by
    rw [add_mul,one_mul]
    exact add_le_add ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg
      (by linarith) hh.le))) hr⟩

theorem grid_extent : ∀ᶠ T : ℝ in atTop, HorizontalHarmonicCover.cutoff T 0 <
    endGrid (clock T) := by
  filter_upwards [(height_top.comp clock_atTop).eventually (top_bound 1 zero_lt_one),
    eventually_ge_atTop (1:ℝ)] with T h ht
  exact (h.2 T (shell ht)).trans_lt (grid_bounds _).1

theorem depth_bound : ∀ᶠ T : ℝ in atTop,
    (ActualZeroOrdinate.cutoff T).card ≤ 2 ^ depth (clock T) := by
  obtain ⟨A,ha,hcount⟩ := exists_count_le_height_log
  have hp := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
    (show 0 < 1/A by positivity)
  filter_upwards [eventually_ge_atTop (9:ℝ),hp] with T hT ht
  have h1 : 1 ≤ T := by linarith
  have hl := Real.log_nonneg h1
  have ht0 : 0 ≤ T := by linarith
  change ‖Real.log T ^ (1:ℝ)‖ ≤ 1/A * ‖T ^ (1:ℝ)‖ at ht
  rw [Real.rpow_one,Real.rpow_one,Real.norm_of_nonneg hl,Real.norm_of_nonneg ht0] at ht
  have hc : (ActualZeroOrdinate.cutoff T).card ≤ Ncount 0 T := by
    rw [count_eq_sum]
    simpa using (Finset.sum_le_sum (s:=ActualZeroOrdinate.cutoff T)
      (f:=fun _ => 1) (g:=zeroMult) fun _ h => multiplicity_pos h)
  refine hc.trans ?_
  suffices (Ncount 0 T : ℝ) ≤ 2 ^ depth (clock T) by exact_mod_cast this
  calc
    _ ≤ A*T*Real.log T := hcount T hT
    _ ≤ A*T*(1/A*T) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = T^2 := by field_simp
    _ ≤ (height (clock T))^2 := pow_le_pow_left₀ ht0 (shell h1).2 _
    _ = _ := by rw [height,depth,mul_comm 2 (clock T + 1), pow_mul]

def tilted (ρ : ℂ) : ℂ := ρ - 1/2
def projected (ρ : ℂ) : ℂ := ρ.im * Complex.I

def DiagonalSaving (b : ℝ) (z : ℂ → ℂ) (D : ℝ≥0) : Prop :=
  ∀ δ : ℝ, δ < 1-(D:ℝ) → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
    diagonal b z X (bandTop X + 2) / X^2 ≤ C * X ^ (-δ)

theorem grid_slope : ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop,
    bandTop X + 2 ≤ (2+η)*Real.log X := by
  intro η hη
  filter_upwards [top_bound (η/2) (by linarith),
    Real.tendsto_log_atTop.eventually_ge_atTop (4/η)] with X ht hL
  linarith only [ht.1,(div_le_iff₀ hη).mp hL]

theorem tilted_diagonal (X V : ℝ) :
    diagonal (13/60) tilted X V = centralDiagonal X V := by
  simp [diagonal,tilted,centralDiagonal]

theorem sharp_saving (H : CentralFixedAbscissaDensity) :
    DiagonalSaving (13/60) tilted (32447/56947) := by
  intro δ hδ
  norm_num at hδ
  simp_rw [tilted_diagonal]
  exact eventually_central_diagonal H _ grid_slope (by linarith)

theorem ingham_saving : DiagonalSaving (13/60) tilted (731/1095) := by
  intro δ hδ
  norm_num at hδ
  simp_rw [tilted_diagonal]
  exact central_diagonal_of_fixed_counts (fun y => 3*y/(1+y)) (364/1095)
    (fun _ hy => central_ingham_saving hy.1)
    (fun _ hy _ hη => fixed_radial_count_ingham hy hη) _ grid_slope (by linarith)

theorem projected_saving (b : ℝ) : DiagonalSaving b projected 0 := by
  intro δ hδ
  have hη : 0 < 1-δ := by norm_num at hδ; linarith
  obtain ⟨C,hC,h⟩ := exists_count_le_height_log
  refine ⟨C,hC.le,?_⟩
  filter_upwards [eventually_ge_atTop (9:ℝ),
    (isLittleO_log_rpow_rpow_atTop 1 hη).bound one_pos] with X hx hp
  have hx0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  change ‖Real.log X ^ (1:ℝ)‖ ≤ 1 * ‖X ^ (1-δ)‖ at hp
  rw [Real.rpow_one,Real.norm_of_nonneg hlog,one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hp
  have he : diagonal b projected X (bandTop X+2) ≤ realSum X (fun _ => 1) := by
    apply realSum_mono
    intro ρ _
    split <;> simp [projected]
  rw [realSum_one] at he
  apply (div_le_iff₀ (by positivity : 0 < X^2)).mpr
  calc
    _ ≤ C*X*Real.log X := he.trans (h X hx)
    _ ≤ C*X*X^(1-δ) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg,Real.rpow_add hx0,Real.rpow_one]; ring

private theorem pow_cost {D : ℝ≥0} {b : ℝ} {z : ℂ → ℂ}
    (h : DiagonalSaving b z D) (A : ℝ) (ha : 0 < A)
    {d : ℝ} (hd : (D : ℝ) < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      ((depth j:ℝ)+1)^2 * (endGrid j+2) * (A*Real.log (height j+3)) * 17 *
      (diagonal b z (height j) (endGrid j+1) / (height j)^2) ≤ C * ((2:ℝ)^(d-1))^j := by
  let η := (d-(D:ℝ))/2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨B,hB,hb⟩ := h (1-d+η) (by dsimp [η]; linarith)
  have hp := (isLittleO_log_rpow_rpow_atTop 4 hη).bound (by norm_num : (0:ℝ)<1)
  refine ⟨3400*A*B*((2:ℝ)^(d-1)),by positivity,?_⟩
  filter_upwards [height_top.eventually hb, height_top.eventually hp,
    height_top.eventually (grid_slope 1 zero_lt_one),height_top.eventually_ge_atTop 3,
    height_top.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)]
    with j hdiag hpoly hdg hx hl
  let X := height j
  let L := Real.log X
  have hx' : 3 ≤ X := hx
  have hl' : 1 ≤ L := hl
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < L := by linarith
  have hk : (depth j:ℝ)+1 ≤ 5*L := by
    have hlog : L = ((j:ℝ)+1)*Real.log 2 := by
      dsimp [L,X,height]; rw [Real.log_pow]; push_cast; rfl
    unfold depth
    push_cast
    nlinarith only [hlog,hl',Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) j,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) j)]
  have hg := (grid_bounds j).2
  have he : endGrid j+2 ≤ 4*L := by dsimp [L,X]; linarith only [hg,hdg,hl]
  have hv : 1 ≤ endGrid j := (le_max_left _ _).trans (grid_bounds j).1.le
  have hlog : Real.log (X+3) ≤ 2*L :=
    (Real.log_le_log (by positivity : 0 < X+3)
      (show X+3 ≤ X*X by nlinarith)).trans_eq (by rw [Real.log_mul hx0.ne' hx0.ne']; unfold L; ring)
  have hll : 0 ≤ Real.log (X+3) := Real.log_nonneg (by linarith)
  have hdi : diagonal b z X (endGrid j+1) ≤ diagonal b z X (bandTop X+2) := by
    apply realSum_mono
    intro ρ _
    split
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [X]; linarith only [hg])
        (abs_nonneg _))
    · exact le_rfl
  have hdi0 : 0 ≤ diagonal b z X (endGrid j+1) := by
    apply realSum_nonneg; intro ρ _; split <;> positivity
  have hdi' := (div_le_div_of_nonneg_right hdi (sq_nonneg X)).trans hdiag
  change ‖L ^ (4:ℝ)‖ ≤ 1 * ‖X ^ η‖ at hpoly
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0.le _),Real.norm_of_nonneg
    (Real.rpow_nonneg hx0.le _),one_mul,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hpoly
  calc
    _ ≤ (5*L)^2 * (4*L) * (A*(2*L)) * 17 * (B * X ^ (-(1-d+η))) := by
      change ((depth j:ℝ)+1)^2 * (endGrid j+2) * (A*Real.log (X+3)) * 17 *
        (diagonal b z X (endGrid j+1) / X^2) ≤ _
      gcongr
    _ = 3400*A*B*(L^4 * X ^ (-(1-d+η))) := by ring
    _ ≤ 3400*A*B*(X^η * X ^ (-(1-d+η))) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx0,show η + -(1-d+η) = d-1 by ring]
      unfold X height
      rw [← Real.rpow_pow_comm (by norm_num : (0:ℝ)≤2), pow_succ]
      ring

/-- The expectation for the central Gram is proved for the actual multiset.
This instance has no block-square hypothesis. -/
noncomputable def prefixBudget {D : ℝ≥0} {b : ℝ} {z : ℂ → ℂ}
    (H : DiagonalSaving b z D) (hz : Admissible z) : PrefixSquareBudget D := by
  let A := exists_actual_cauchy_row_bound.choose
  have ha : 0 < A := exists_actual_cauchy_row_bound.choose_spec.1
  have hrow := exists_actual_cauchy_row_bound.choose_spec.2
  have he (j : ℕ) : radius j = 2 / height j := by
    rw [radius,div_pow,one_pow,height,pow_succ]
    field_simp
  have hV (j : ℕ) : 1 ≤ endGrid j := (le_max_left _ _).trans (grid_bounds j).1.le
  have hr (j : ℕ) : 0 ≤ A*Real.log (height j+3) :=
    mul_nonneg ha.le (Real.log_nonneg (by linarith [height_pos j]))
  choose W hc hn hm hb using fun j => actual_maximal b hz (hV j) (height_pos j) (hr j)
    (hrow _ (zero_le_one.trans (height_pos j))) (he j) (depth j)
  refine { Prefix := fun j => {m : ℕ // m ≤ 2^depth j}
           f := fun j m t => blockSum (fun i => row b (height j) z (scale (height j)) i t) 0 m.1
           df := fun j m t => blockSum (fun i => row b (height j) z (speed (height j) z) i t) 0 m.1
           derivative := ?_, derivative_continuous := ?_, W := W, continuous_W := hc
           nonneg_W := hn, dominates := fun j m t => hm j m.1 m.2 t
           columns := columns, grid_extent := grid_extent, energy := ?_ }
  · intro j m t
    exact HasDerivAt.fun_sum (u := Finset.range m.1) fun i _ => row_deriv b _ _ (0+i) _
  · intro j m
    exact continuous_finsetSum (Finset.range m.1) fun i _ => row_cont b _ _ _ (0+i)
  · intro d hd
    obtain ⟨C,hC,h⟩ := pow_cost H A ha hd
    exact ⟨C,hC,h.mono fun j hj => (hb j).trans hj⟩

theorem central_limit {D : ℝ≥0} {b : ℝ} {z : ℂ → ℂ}
    (H : DiagonalSaving b z D) (hz : Admissible z) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ D ∧ ∀ α : ℝ, 0 < α → α ∉ E →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, k ≠ 0 →
        |2*Real.pi*(k:ℝ)*α| ≤ HorizontalHarmonicCover.cutoff T 0 →
        ‖central b T z |2*Real.pi*(k:ℝ)*α|‖ / T < ε := by
  obtain ⟨E,hE,hd,he⟩ := all_prefixes_at_cutoff (prefixBudget H hz)
  refine ⟨E,hE,hd,fun α ha hα ε hε => ?_⟩
  filter_upwards [depth_bound,eventually_ge_atTop (1:ℝ),
    he α ha hα (ε/2) (by linarith)] with T ht hT hx k hk hu
  have hv := hx k hk hu ⟨(ActualZeroOrdinate.cutoff T).card,ht⟩
  let X := height (clock T)
  let t := |2*Real.pi*(k:ℝ)*α|
  change ‖blockSum (fun m => row b X z (scale X) m t) 0 (ActualZeroOrdinate.cutoff T).card‖ <
    ε/2 at hv
  have hX : 0 < X := zero_lt_one.trans_le (height_pos _)
  rw [prefix_exact b (shell hT).2,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hX,div_lt_iff₀ hX] at hv
  apply (div_lt_iff₀ (by linarith : 0 < T)).mpr
  exact hv.trans_le (by linarith only [mul_le_mul_of_nonneg_left (shell hT).1 hε.le])

end RiemannResearch.Analysis.HorizontalBlocks
