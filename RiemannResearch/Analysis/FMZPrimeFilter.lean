import RiemannResearch.Analysis.FMZPrimeBlocks
import RiemannResearch.Analysis.FMZPairedArcTail
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Wider filter on actual prime pairs

The growing-modulus hypotheses are kept separate from the fixed-arc limit.
The finite Euler products converge without an assumed interchange of series.
-/

noncomputable section
set_option autoImplicit false
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.FMZPrimeBlocks
open RiemannResearch.Analysis.FMZArcMargin

def level (k n : ℕ) := W k (2*n+5)

theorem level_increases (j : ℕ) : Monotone (fun k => W k j) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hp : Nat.Prime (2*k+3)
  · rw [W_step k j hp]
    apply le_add_of_nonneg_right
    exact div_nonneg (ite_nonneg (W_pos _ _) le_rfl)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
  · simp [W,factors,sieve,hp]

theorem level_stable (n : ℕ) : ∀ᶠ k in atTop, level k n = arithmetic n :=
  (eventually_ge_atTop (n+2)).mono
    (fun k hk => stable (2*n+5) (n+2) (by omega) (by omega) k hk)

theorem level_le (k n : ℕ) : level k n ≤ arithmetic n := by
  rcases le_total k (n+2) with h|h
  · exact level_increases _ h
  exact (stable (2*n+5) (n+2) (by omega) (by omega) k h).le

theorem arith_sum : Summable arithmetic :=
  summable_of_sum_range_le (fun _ => W_pos _ _) partial_estimate

/-- Euler-product limit after normalization by the gap-two local product. -/
theorem euler_limit (a b : ℕ) :
    Tendsto (fun k => constantTerm a b (level k)) atTop (𝓝 (constantTerm a b arithmetic)) := by
  have ht : Tendsto (fun k => ∑' n, level k n * retained a b n) atTop
      (𝓝 (∑' n, arithmetic n * retained a b n)) := by
    refine tendsto_tsum_of_dominated_convergence arith_sum ?_ ?_
    · intro n
      exact tendsto_const_nhds.congr' ((level_stable n).mono fun k hk => by simp only [hk])
    · apply Eventually.of_forall
      intro k n
      have hl : 0 ≤ level k n := W_pos _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (retained_bounds a b n).1)]
      exact (mul_le_of_le_one_right hl (retained_bounds a b n).2).trans (level_le k n)
  exact tendsto_const_nhds.sub (ht.div_const _)

def denom := 8 * base 19 100 ^ 4
def ell (n : ℕ) := retained 19 100 n / (2*(n:ℝ)+5)^2 / denom
def g (n : ℕ) := arithmetic n * (2*(n:ℝ)+5)^2
def d (n : ℕ) := ell n * g n

theorem denom_pos : 0 < denom := by unfold denom base; positivity
theorem ell_nonneg (n : ℕ) : 0 ≤ ell n :=
  div_nonneg (div_nonneg (retained_bounds 19 100 n).1 (sq_nonneg _)) denom_pos.le

theorem d_nonneg (n : ℕ) : 0 ≤ d n :=
  mul_nonneg (ell_nonneg _) (mul_nonneg (W_pos _ _) (sq_nonneg _))

theorem d_sum : HasSum d (penalty 19 100) := by
  have hs : Summable (fun n => arithmetic n * retained 19 100 n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (W_pos _ _) (retained_bounds 19 100 n).1)
      (fun n => mul_le_of_le_one_right (W_pos _ _) (retained_bounds 19 100 n).2) arith_sum
  have he : d = fun n => arithmetic n * retained 19 100 n / denom := by
    funext n
    unfold d ell g
    have := denom_pos
    field_simp
  rw [he]
  exact hs.hasSum.div_const _

def normFactor (S : ℝ) (X : ℕ) := Real.log X / S * scale X
def bPair (S : ℝ) (X h : ℕ) := normFactor S X * ((shiftSet X h).card:ℝ)
def gap (n : ℕ) := 2 * (2*n+5)
def cost (S : ℝ) (X n : ℕ) := ell n * bPair S X (gap n)

theorem norm_nonneg {S : ℝ} (hS : 0 < S) (X : ℕ) : 0 ≤ normFactor S X := by
  rcases X with _|X
  · simp [normFactor]
  exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos X)) hS.le)
    (scale_nonneg _)

theorem cost_summable (S : ℝ) (X : ℕ) : Summable (cost S X) := by
  apply summable_of_ne_finset_zero (s := range (X+1))
  intro n hn
  have he : shiftSet X (gap n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have := (mem_filter.mp hp).2.2
    simp only [mem_range] at hn
    unfold gap at this
    omega
  simp [cost,bPair,he]


theorem pair_le (X h : ℕ) : pairMass X h ≤ mass X (fun _ => 1) := by
  unfold pairMass mass
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (scale_nonneg _)

theorem ell_le (n : ℕ) : ell n ≤ arithmetic n / denom := by
  apply div_le_div_of_nonneg_right _ denom_pos.le
  exact (div_le_div_of_nonneg_right (retained_bounds 19 100 n).2
    (sq_nonneg _)).trans (arithmetic_floor _)

/-- Even all competing modes together have vanishing mass on the scale of
the primes. This conclusion uses no growing-modulus distribution estimate. -/
theorem sparse_filter :
    Tendsto (fun X => ∑' n, ell n * pairMass X (gap n)) atTop (𝓝 0) := by
  have hb := (arith_sum.div_const denom).mul_right 2
  have ht : Tendsto (fun X => ∑' n, ell n * pairMass X (gap n)) atTop
      (𝓝 (∑' _n : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hb ?_ ?_
    · intro n
      simpa using (sparse_pairs (h := gap n) (by unfold gap; omega)).const_mul (ell n)
    · filter_upwards [mass_one.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))]
        with X hx n
      have hp : 0 ≤ pairMass X (gap n) := mul_nonneg (scale_nonneg X) (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ell_nonneg _) hp)]
      exact mul_le_mul (ell_le n) ((pair_le X _).trans hx.le) hp
        ((ell_nonneg _).trans (ell_le n))
  simpa using ht

/-- Main term and two signed discrepancies of a linear upper sieve. -/
def mainPart (X : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (Y : ℕ → ℝ) :=
  (Y (2*X) - Y X) * ∑ q ∈ D, w q * density q

def errorPart (x h : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (Y : ℕ → ℝ) :=
  ∑ q ∈ D, w q * remainder x h q Y

/-- A sufficient family of distribution estimates, indexed by fixed gap.
The majorant can depend on X. Its weights must be identical at both endpoints. -/
def LinearInput (S : ℝ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop,
    ∃ (D : Finset ℕ) (w Y : ℕ → ℝ), 1 ∈ D ∧ w 1 = 1 ∧ (∀ q ∈ D, q ≤ X) ∧
    (∀ p ∈ P X, 0 ≤ ∑ q ∈ D, w q * hit (gap n) q p) ∧
    normFactor S X * mainPart X D w Y ≤ 24/7 * g n + ε ∧
    |normFactor S X * errorPart X (gap n) D w Y| ≤ ε ∧
    |normFactor S X * errorPart (2*X) (gap n) D w Y| ≤ ε

theorem fixed_upper {S : ℝ} (hS : 0 < S) {n : ℕ} (hi : LinearInput S n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, bPair S X (gap n) ≤ 24/7 * g n + ε := by
  filter_upwards [hi (ε/3) (by positivity)] with X hx
  obtain ⟨D,w,Y,h1,hw,hD,hp,hm,hlo,hhi⟩ := hx
  have hu := mul_le_mul_of_nonneg_left (sieve_linear D w Y h1 hw hD hp) (norm_nonneg hS X)
  simp only [mul_sub, sum_sub_distrib] at hu
  unfold mainPart at hm
  unfold errorPart at hlo hhi
  unfold bPair
  linarith only [hu,hm,(abs_le.mp hlo).1,(abs_le.mp hhi).2]

theorem fixed_excess {S : ℝ} (hS : 0 < S) {n : ℕ} (hi : LinearInput S n) :
    Tendsto (fun X => max (cost S X n - 24/7 * d n) 0) atTop (𝓝 0) := by
  have ht : Tendsto (fun X => max (bPair S X (gap n) - 24/7 * g n) 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [fixed_upper hS hi (show 0 < ε/2 by positivity)] with X hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right _ _)]
    exact max_lt (by linarith) hε
  have hu := ht.const_mul (ell n)
  rw [mul_zero] at hu
  refine hu.congr fun X => ?_
  rw [mul_max_of_nonneg _ _ (ell_nonneg n),mul_zero]
  unfold cost d
  congr 1
  ring

def majorant (S : ℝ) (n : ℕ) : ℝ :=
  5 * d n + (2 / S / denom) * (1 / ((n:ℝ)+1)^(3/2:ℝ))

theorem majorant_sum (S : ℝ) : Summable (majorant S) := by
  have hs : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^(3/2:ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  exact (d_sum.summable.mul_left 5).add (hs.mul_left _)

theorem tail_cost {S : ℝ} (hS : 0 < S) {X n : ℕ} (hx : 1 ≤ X)
    (hp : mass X (fun _ => 1) ≤ 2) (ht : Real.log X ≤ ((n:ℝ)+1)^(1/2:ℝ)) :
    cost S X n ≤ (2 / S / denom) * (1 / ((n:ℝ)+1)^(3/2:ℝ)) := by
  have hlog := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hx)
  have h0 := denom_pos
  have hel : ell n ≤ 1 / ((n:ℝ)+1)^2 / denom := by
    unfold ell
    gcongr
    · exact (retained_bounds 19 100 n).2
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · norm_num
  have hb : bPair S X (gap n) ≤ ((n:ℝ)+1)^(1/2:ℝ) / S * 2 := by
    unfold bPair normFactor
    rw [mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right ht hS.le)
      ((pair_le X _).trans hp) (mul_nonneg (scale_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  unfold cost
  refine (mul_le_mul hel hb (mul_nonneg (norm_nonneg hS _) (Nat.cast_nonneg _))
    (by positivity)).trans (le_of_eq ?_)
  have hz : ((n:ℝ)+1)^(1/2:ℝ) * ((n:ℝ)+1)^(3/2:ℝ) = ((n:ℝ)+1)^2 := by
    rw [← Real.rpow_add (by positivity),show (1/2:ℝ)+3/2 = (2:ℕ) by norm_num,Real.rpow_natCast]
  field_simp
  nlinarith

/-- Uniformity is needed only for n+1 < (log X)^2. -/
def SmallShiftInput (S : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, ((n:ℝ)+1)^(1/2:ℝ) < Real.log X →
    bPair S X (gap n) ≤ 5 * g n

theorem dominate {S : ℝ} (hS : 0 < S) (hs : SmallShiftInput S) :
    ∀ᶠ X in atTop, ∀ n, max (cost S X n - 24/7 * d n) 0 ≤ majorant S n := by
  unfold SmallShiftInput at hs
  filter_upwards [hs, eventually_ge_atTop 1,
    mass_one.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with X hx hX hp n
  have hd := d_nonneg n
  have h0 := denom_pos
  unfold majorant
  apply max_le _ (by positivity)
  rcases lt_or_ge (((n:ℝ)+1)^(1/2:ℝ)) (Real.log X) with h|h
  · have hb : cost S X n ≤ 5 * d n := by
      unfold cost d
      linarith [mul_le_mul_of_nonneg_left (hx n h) (ell_nonneg n)]
    exact le_trans (by linarith : cost S X n - 24/7*d n ≤ 5*d n)
      (le_add_of_nonneg_right (by positivity))
  linarith [tail_cost hS hX hp.le h]

/-- A conditional statement about actual prime counts. The comparison
with the Euler model, the fixed-shift linear sieve and the uniform bound on
small shifts are separate inputs. -/
theorem actual_floor {S : ℝ} (hS : 0 < S) (hi : ∀ n, LinearInput S n)
    (hs : SmallShiftInput S) {major minor : ℕ → ℝ}
    (bal : ∀ X, minor X + major X =
      mainGain 19 100 * bPair S X 2 - ∑' n, cost S X n)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun X => major X - constantTerm 19 100 (level (r X))) atTop (𝓝 0)) :
    ∀ᶠ X in atTop, -89304/100000 < minor X := by
  have hl : Tendsto major atTop (𝓝 (constantTerm 19 100 arithmetic)) := by
    simpa [Function.comp_def] using hm.add ((euler_limit 19 100).comp hr)
  exact paired_every_block d_sum (majorant_sum S) (cost_summable S)
    (fun n => fixed_excess hS (hi n)) (dominate hS hs)
    (fun X => mul_nonneg (norm_nonneg hS X) (Nat.cast_nonneg _)) bal hl

end RiemannResearch.Analysis.FMZPrimeBlocks
