import RiemannResearch.RH.BurnolTraceCubicWindow
import RiemannResearch.RH.CanonicalMobiusErrorEnergy
import RiemannResearch.Analysis.SparseGramSum
import Mathlib.Data.Nat.Find

/-!
# Signed row correlations for the cubic Möbius trial

The weighted Gram expansion keeps the cap atom at N². The unconditional PNT
estimate for a single canonical residual removes the whole diagonal in the
limit. All inner products below are in the original Pareto Hilbert space.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

def rowCutoffs (N : ℕ) : Finset ℕ := insert (N^2) (Finset.Ico N (N^2))

def rowMass (N y : ℕ) : ℝ := if y = N^2 then survival N y else weight N y

def weightedResidual (N y : ℕ) : ThresholdHilbert :=
  rowMass N y • (hilbertOne - canonicalMobiusHilbert y)

def diagonalEnergy (N : ℕ) : ℝ := ∑ y ∈ rowCutoffs N, ‖weightedResidual N y‖^2

private theorem cutoff_ge {N y : ℕ} (hy : y ∈ rowCutoffs N) : N ≤ y := by
  rcases Finset.mem_insert.mp hy with he | hm
  · subst y
    cases N <;> nlinarith
  · exact (Finset.mem_Ico.mp hm).1

theorem weight_mul_index (N y : ℕ) (hy : 0 < y) :
    weight N y * (y:ℝ) = 2*((N:ℝ)*((N:ℝ)+1))/(((y:ℝ)+1)*((y:ℝ)+2)) := by
  have hy' : (0:ℝ) < y := Nat.cast_pos.mpr hy
  unfold weight survival
  push_cast
  field_simp
  ring

theorem rowMass_nonneg {N y : ℕ} (hN : 0 < N) (hy : y ∈ rowCutoffs N) :
    0 ≤ rowMass N y := by
  unfold rowMass
  split
  · unfold survival
    positivity
  · have hy' := hN.trans_le (cutoff_ge hy)
    have h : 0 ≤ weight N y * (y:ℝ) := by rw [weight_mul_index N y hy']; positivity
    by_contra! hh
    exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hh (Nat.cast_pos.mpr hy'))

theorem rowMass_mul_index_le {N y : ℕ} (hN : 0 < N) (hy : y ∈ rowCutoffs N) :
    rowMass N y * (y:ℝ) ≤ 2 := by
  have hnr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  unfold rowMass
  split
  · rename_i he
    subst y
    unfold survival
    push_cast
    field_simp
    nlinarith [sq_nonneg ((N:ℝ)-1), sq_nonneg (N:ℝ)]
  · rw [weight_mul_index N y (hN.trans_le (cutoff_ge hy))]
    apply (div_le_iff₀ (by positivity)).mpr
    have hy' : (N:ℝ) ≤ y := by exact_mod_cast cutoff_ge hy
    have hh := mul_le_mul hy' (show (N:ℝ)+1 ≤ (y:ℝ)+1 by linarith)
      (by positivity : 0 ≤ (N:ℝ)+1) (Nat.cast_nonneg y)
    nlinarith [hh, Nat.cast_nonneg (α := ℝ) y]

theorem sum_rowMass {N : ℕ} (hN : 0 < N) :
    ∑ y ∈ rowCutoffs N, rowMass N y = 1 := by
  have he : (∑ y ∈ rowCutoffs N, rowMass N y) = avg N (fun _ => 1) := by
    rw [rowCutoffs, Finset.sum_insert (by simp)]
    simp only [rowMass, avg,mul_one]
    congr 1
    exact Finset.sum_congr rfl fun y hy => if_neg (Finset.mem_Ico.mp hy).2.ne
  exact he.trans (avg_one hN)

theorem sum_weightedResidual {N : ℕ} (hN : 0 < N) :
    ∑ y ∈ rowCutoffs N, weightedResidual N y = hilbertOne-trial N := by
  have ht : (∑ y ∈ rowCutoffs N, rowMass N y • canonicalMobiusHilbert y) = trial N := by
    rw [rowCutoffs, Finset.sum_insert (by simp)]
    simp only [rowMass, trial]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    rw [if_neg (Finset.mem_Ico.mp hy).2.ne]
  simp only [weightedResidual, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sum_rowMass hN, one_smul, ht]

theorem diagonalEnergy_le {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ y ∈ rowCutoffs N, ‖hilbertOne - canonicalMobiusHilbert y‖ ^ 2 ≤ δ * y) :
    diagonalEnergy N ≤ 2*δ := by
  calc
    diagonalEnergy N ≤ ∑ y ∈ rowCutoffs N, rowMass N y * (2*δ) := by
      apply Finset.sum_le_sum
      intro y hy
      have ha := rowMass_nonneg hN hy
      rw [weightedResidual, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_pow]
      calc
        _ ≤ (rowMass N y)^2 * (δ*y) := mul_le_mul_of_nonneg_left (he y hy) (sq_nonneg _)
        _ = rowMass N y * ((rowMass N y*y)*δ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (rowMass_mul_index_le hN hy) hδ) ha
    _ = _ := by rw [← Finset.sum_mul, sum_rowMass hN, one_mul]

theorem diagonalEnergy_nonneg (N : ℕ) : 0 ≤ diagonalEnergy N :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem diagonalEnergy_tendsto_zero : Tendsto diagonalEnergy atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (Metric.tendsto_atTop.mp canonicalMobiusHilbert_error_sublinear)
    (ε/4) (by positivity)
  refine ⟨max n 1, fun N h => ?_⟩
  have hN : 0 < N := (le_max_right n 1).trans h
  have hb := diagonalEnergy_le hN (show 0 ≤ ε/4 by positivity) (fun y hy => by
    have hyN := cutoff_ge hy
    have hh := hn y (((le_max_left n 1).trans h).trans hyN)
    have hyr : (0:ℝ) < y := Nat.cast_pos.mpr (hN.trans_le hyN)
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hyr.le)] at hh
    exact ((div_lt_iff₀ hyr).mp hh).le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (diagonalEnergy_nonneg N)]
  linarith only [hb,hε]


/-- Absolute sum over ordered pairs of cutoffs at distance at most h. -/
def bandMass (N h : ℕ) : ℝ :=
  ∑ y ∈ rowCutoffs N, ∑ z ∈ rowCutoffs N, if y ≤ z+h ∧ z ≤ y+h then
    |inner ℝ (weightedResidual N y) (weightedResidual N z)| else 0

/-- Signed sum over the complementary ordered pairs. -/
def separatedSum (N h : ℕ) : ℝ :=
  ∑ y ∈ rowCutoffs N, ∑ z ∈ rowCutoffs N, if y ≤ z+h ∧ z ≤ y+h then
    0 else inner ℝ (weightedResidual N y) (weightedResidual N z)

def bandSum (N h : ℕ) : ℝ :=
  ∑ y ∈ rowCutoffs N, ∑ z ∈ rowCutoffs N, if y ≤ z+h ∧ z ≤ y+h then
    inner ℝ (weightedResidual N y) (weightedResidual N z) else 0

theorem energy_eq_band_add_separated {N : ℕ} (hN : 0 < N) (h : ℕ) :
    interior N + far N = bandSum N h + separatedSum N h := by
  calc
    _ = inner ℝ (∑ y ∈ rowCutoffs N, weightedResidual N y)
        (∑ z ∈ rowCutoffs N, weightedResidual N z) := by
      rw [sum_weightedResidual hN, real_inner_self_eq_norm_sq, error_split hN]
    _ = _ := by
      simp only [sum_inner, inner_sum, bandSum, separatedSum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      split <;> simpa only [add_zero, zero_add] using
        (real_inner_comm (weightedResidual N y) (weightedResidual N z))

theorem bandMass_le (N h : ℕ) : bandMass N h ≤ ((2*h+1:ℕ):ℝ) * diagonalEnergy N := by
  apply RiemannResearch.Analysis.abs_gram_sum_le_degree (rowCutoffs N) (weightedResidual N)
    (fun y z => y ≤ z+h ∧ z ≤ y+h) (fun _ _ => and_comm)
  intro y _
  have hs : (rowCutoffs N).filter (fun z => y ≤ z+h ∧ z ≤ y+h) ⊆ Finset.Icc (y-h) (y+h) := by
    intro z hz
    obtain ⟨_,hl,hu⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  omega

theorem abs_bandSum_le (N h : ℕ) : |bandSum N h| ≤ bandMass N h := by
  unfold bandSum bandMass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z _
  split <;> simp

private def admissibleBand (N h : ℕ) : Prop :=
  ((2*h+1:ℕ):ℝ) * diagonalEnergy N ≤ 1/((h:ℝ)+1)

/-- Chosen from the diagonal alone, before inspecting any off-diagonal sign. -/
noncomputable def bandWidth (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (admissibleBand N) N

private theorem eventually_admissible (h : ℕ) :
    ∀ᶠ N in atTop, admissibleBand N h := by
  have ht : Tendsto (fun N => ((2*h+1:ℕ):ℝ) * diagonalEnergy N) atTop (𝓝 0) := by
    simpa only [mul_zero] using diagonalEnergy_tendsto_zero.const_mul ((2*h+1:ℕ):ℝ)
  exact ht.eventually_le_const (by positivity : (0:ℝ) < 1/((h:ℝ)+1))

theorem bandWidth_tendsto_atTop : Tendsto bandWidth atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro h
  filter_upwards [eventually_ge_atTop h, eventually_admissible h] with N hNh ha
  exact Nat.le_findGreatest hNh ha

theorem bandMass_tendsto_zero :
    Tendsto (fun N => bandMass N (bandWidth N)) atTop (𝓝 0) := by
  classical
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp bandWidth_tendsto_atTop
  apply squeeze_zero' _ _ hlim
  · exact Filter.Eventually.of_forall fun N => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split <;> positivity
  · filter_upwards [eventually_admissible 0] with N hN
    have hb : admissibleBand N (bandWidth N) := Nat.findGreatest_spec (Nat.zero_le N) hN
    exact (bandMass_le N (bandWidth N)).trans hb

theorem interior_sub_separated_tendsto_zero :
    Tendsto (fun N => interior N - separatedSum N (bandWidth N)) atTop (𝓝 0) := by
  have hband : Tendsto (fun N => bandSum N (bandWidth N)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using
      squeeze_zero (fun N => abs_nonneg (bandSum N (bandWidth N)))
        (fun N => abs_bandSum_le N (bandWidth N)) bandMass_tendsto_zero
  have ht := hband.sub far_tendsto_zero
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have he := energy_eq_band_add_separated hN (bandWidth N)
  change bandSum N (bandWidth N) - far N = interior N - separatedSum N (bandWidth N)
  linarith only [he]

theorem interior_subsequence_iff_separated (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop) :
    Tendsto (fun k => interior (ν k)) atTop (𝓝 0) ↔
      Tendsto (fun k => separatedSum (ν k) (bandWidth (ν k))) atTop (𝓝 0) := by
  have he := interior_sub_separated_tendsto_zero.comp hν
  constructor
  · intro hi
    simpa [Function.comp_def,sub_sub_cancel] using hi.sub he
  · intro hs
    simpa [Function.comp_def] using he.add hs


/-- Cofinal existence for a statistic approximating the cubic energy gives a
strictly increasing schedule satisfying its prescribed tolerance at every step. -/
theorem exists_strictMono_interior_schedule_of_cofinal_upper {S : ℕ → ℝ}
    (happrox : Tendsto (fun N => interior N - S N) atTop (𝓝 0))
    (h : ∀ k : ℕ, ∃ N ≥ k, S N ≤ 1 / ((k : ℝ) + 1)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ (∀ k, S (ν k) ≤ 1 / ((k : ℝ) + 1)) ∧
      Tendsto (fun k => interior (ν k)) atTop (𝓝 0) := by
  choose pick hlarge hbound using h
  let ν : ℕ → ℕ := Nat.rec (pick 0) (fun k prev => pick (max (k + 1) (prev + 1)))
  have hmono : StrictMono ν := strictMono_nat_of_lt_succ fun k => by
    change ν k < pick (max (k + 1) (ν k + 1))
    exact (Nat.lt_succ_self (ν k)).trans_le ((le_max_right _ _).trans (hlarge _))
  have hgood (k : ℕ) : S (ν k) ≤ 1 / ((k : ℝ) + 1) := by
    cases k with
    | zero => exact hbound 0
    | succ n =>
      change S (pick (max (n + 1) (ν n + 1))) ≤ _
      apply (hbound _).trans
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add (Nat.cast_le.mpr (le_max_left (n + 1) (ν n + 1))) (le_refl (1 : ℝ))
  refine ⟨ν, hmono, hgood, ?_⟩
  have ht : Tendsto ν atTop atTop := hmono.tendsto_atTop
  have he := happrox.comp ht
  have hb := he.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [zero_add] at hb
  apply squeeze_zero (fun k => Finset.sum_nonneg fun j _ =>
    mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _)) _ hb
  intro k
  change interior (ν k) ≤ interior (ν k) - S (ν k) +
    1 / ((k : ℝ) + 1)
  linarith only [hgood k]

/-- A finite statistic that approximates the interior with vanishing absolute error
can be used for the one-sided cofinal cutoff test. -/
theorem exists_interior_subsequence_iff_cofinal_upper_of_approx {S : ℕ → ℝ}
    (happrox : Tendsto (fun N => interior N - S N) atTop (𝓝 0)) :
    (∃ ν : ℕ → ℕ, Tendsto ν atTop atTop ∧
      Tendsto (fun k => interior (ν k)) atTop (𝓝 0)) ↔
      ∀ k : ℕ, ∃ N ≥ k, S N ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨ν,hν,hi⟩ k
    have hs : Tendsto (fun k => S (ν k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using hi.sub (happrox.comp hν)
    have hh := (hν.eventually (eventually_ge_atTop k)).and
      (hs.eventually_le_const (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    obtain ⟨j,hj⟩ := hh.exists
    exact ⟨ν j,hj⟩
  · intro h
    obtain ⟨ν, hmono, _, hlim⟩ := exists_strictMono_interior_schedule_of_cofinal_upper happrox h
    exact ⟨ν, hmono.tendsto_atTop, hlim⟩

/-- For accuracy indexed by `k`, a qualifying cutoff must be at least `k`. -/
theorem exists_interior_subsequence_iff_cofinal_upper :
    (∃ ν : ℕ → ℕ, Tendsto ν atTop atTop ∧
      Tendsto (fun k => interior (ν k)) atTop (𝓝 0)) ↔
      ∀ k : ℕ, ∃ N ≥ k, separatedSum N (bandWidth N) ≤ 1 / ((k : ℝ) + 1) :=
  exists_interior_subsequence_iff_cofinal_upper_of_approx interior_sub_separated_tendsto_zero

end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.diagonalEnergy_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.diagonalEnergy_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.energy_eq_band_add_separated'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.energy_eq_band_add_separated

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.bandWidth_tendsto_atTop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.bandWidth_tendsto_atTop

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.bandMass_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.bandMass_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.interior_sub_separated_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.interior_sub_separated_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.exists_interior_subsequence_iff_cofinal_upper'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.exists_interior_subsequence_iff_cofinal_upper
