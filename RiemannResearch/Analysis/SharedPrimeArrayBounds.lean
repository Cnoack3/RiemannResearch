import RiemannResearch.Analysis.ActualZeroInghamHorizontalEnergy
import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import RiemannResearch.Analysis.ActualZeroLoglogRate
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.GCongr

/-!
# Three observations of one prime passage array

The common-array construction in THEOREM_CATALOG_PRIME_PHASE_PASSAGE_20261201.md
uses one zero copy, one ordering of primes, and one partition simplex. Its
reference field is the Compact Orbit field of PrimePhaseDirectedPassage.
The compact-uniform Brownian sheet identification is the analytic input
of Dauvergne–Ortmann–Virág, Theorem 1.3, https://arxiv.org/abs/1812.00309.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus ActualZeroOrdinate PrimeOrbitCosine

inductive View where
  | pareto | orbit | ingham

def View.amplitude : View → ℝ → ℝ
  | .pareto, t => Real.cosh t
  | .orbit, _ => 1
  | .ingham, t => Real.exp t

def logCell (m j r : ℕ) : ℝ := Real.log ((orderedPrime (j*(3 * m)+r) : ℕ) : ℝ)

def step (v : View) (m j r : ℕ) (d γ : ℝ) : ℝ :=
  v.amplitude (d * logCell m j r) * primeStep m j r γ

theorem step_difference (v w : View) (m j r : ℕ) (d γ H : ℝ)
    (hH : logCell m j r ≤ H) :
    |step v m j r d γ - step w m j r d γ| ≤ Real.sqrt 2 * (Real.exp (|d| * H)-1) := by
  let t := d * logCell m j r
  have hp := (orderedPrime (j*(3 * m)+r)).property.one_le
  have hlog : 0 ≤ logCell m j r := Real.log_nonneg (by exact_mod_cast hp)
  have ht : |t| ≤ |d| * H := by
    dsimp [t]; rw [abs_mul,abs_of_nonneg hlog]; gcongr
  have he := Real.exp_le_exp.mpr ((le_abs_self t).trans ht)
  have hn := Real.exp_le_exp.mpr ((neg_le_abs t).trans ht)
  have hc := Real.one_le_cosh t
  rw [Real.cosh_eq] at hc
  have ha : |v.amplitude t - w.amplitude t| ≤ Real.exp (|d| * H) - 1 := by
    cases v <;> cases w <;> simp only [View.amplitude, Real.cosh_eq, abs_le] <;>
      constructor <;> linarith
  have hx : |primeStep m j r γ| ≤ Real.sqrt 2 := by
    unfold primeStep
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)
  unfold step
  rw [← sub_mul, abs_mul, mul_comm (Real.sqrt 2)]
  exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)

private def ramp (r : ℕ) (s : ℝ) := max 0 (min 1 (s - r))

private theorem ramp_mono (r : ℕ) : Monotone (ramp r) := by
  intro x y h
  unfold ramp
  gcongr

private theorem sum_ramp (N : ℕ) (s : ℝ) :
    ∑ r ∈ Finset.range N, ramp r s = max 0 s - max 0 (s-N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_succ, ramp]
    grind

/-- The sum of the clipped cell overlaps over a forward interval is bounded
by its length in mesh units. This bound is independent of the number of rows. -/
theorem sum_clipped_increment_le (N : ℕ) {u z : ℝ} (huz : u ≤ z) :
    (∑ r ∈ Finset.range N, (max 0 (min 1 (z-r)) - max 0 (min 1 (u-r)))) ≤ z-u := by
  change (∑ r ∈ Finset.range N, (ramp r z - ramp r u)) ≤ z-u
  rw [Finset.sum_sub_distrib, sum_ramp, sum_ramp]
  have h₁ : max 0 z - max 0 u ≤ z-u := by grind
  have h₂ : max 0 (u-(N:ℝ)) ≤ max 0 (z-(N:ℝ)) := by gcongr
  linarith

/-- The signed discrepancy uses the fractional overlap with each mesh cell. -/
def row (v : View) (m : ℕ) (d γ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (∑ r ∈ Finset.range (3 * m), step v m j r d γ * ramp r ((m:ℝ)*(x+1))) / Real.sqrt m

theorem row_increment_difference (v w : View) (m j : ℕ) (d γ u z : ℝ) :
    (row v m d γ j z - row v m d γ j u) - (row w m d γ j z - row w m d γ j u) =
    (∑ r ∈ Finset.range (3 * m), (step v m j r d γ - step w m j r d γ) *
      (ramp r ((m:ℝ)*(z+1)) - ramp r ((m:ℝ)*(u+1)))) / Real.sqrt m := by
  unfold row
  simp only [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem row_increment_le (v w : View) (m j : ℕ) (d γ u z H : ℝ)
    (huz : u ≤ z) (hH : ∀ r < 3 * m, logCell m j r ≤ H) (hH0 : 0 ≤ H) :
    |(row v m d γ j z - row v m d γ j u) - (row w m d γ j z - row w m d γ j u)| ≤
    Real.sqrt m * (Real.sqrt 2 * (Real.exp (|d| * H)-1)) * (z-u) := by
  let D := Real.sqrt 2 * (Real.exp (|d| * H)-1)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg (abs_nonneg _) hH0)))
  let U := (m:ℝ)*(u+1)
  let Z := (m:ℝ)*(z+1)
  have hUZ : U ≤ Z := by dsimp [U,Z]; gcongr
  have hmass : ∑ r ∈ Finset.range (3 * m), (ramp r Z - ramp r U) ≤ (m:ℝ)*(z-u) := by
    calc
      _ ≤ Z-U := sum_clipped_increment_le _ hUZ
      _ = _ := by dsimp [Z,U]; ring
  rw [row_increment_difference,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hm : m = 0
  · subst m; simp
  have hs : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm)
  apply (div_le_iff₀ hs).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ Finset.range (3 * m), D * (ramp r Z - ramp r U) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ramp_mono r hUZ))]
      exact mul_le_mul_of_nonneg_right
        (step_difference v w m j r d γ H (hH r (Finset.mem_range.mp hr)))
        (sub_nonneg.mpr (ramp_mono r hUZ))
    _ ≤ D * ((m:ℝ)*(z-u)) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by
      change _ = Real.sqrt m * D * (z-u) * Real.sqrt m
      linear_combination (D*(z-u)) * (Real.sq_sqrt (Nat.cast_nonneg m)).symm

def left (n : ℕ) (x : ℝ) := 2*x*(n:ℝ)^(-1/3:ℝ)
def right (n : ℕ) (y : ℝ) := 1+2*y*(n:ℝ)^(-1/3:ℝ)

def field (v : View) (order : RowOrder) (n m : ℕ) (d γ x y : ℝ) : ℝ :=
  (n:ℝ)^(1/6:ℝ) * (passage (fun j : Fin n => row v m d γ (order.index j))
    (left n x) (right n y) - 2*Real.sqrt n - 2*(y-x)*(n:ℝ)^(1/6:ℝ))

theorem field_orbit (order : RowOrder) (n m : ℕ) (d γ x y : ℝ) :
    field .orbit order n m d γ x y = edgeField n m γ x y order := by
  have he (j : ℕ) : row .orbit m d γ j = primeRow m γ j := by
    funext u
    simp only [row,step,View.amplitude,one_mul,primeRow,ramp]
  simp only [field,edgeField,left,right,he]

theorem field_difference (v w : View) (order : RowOrder) {n m : ℕ} (hn : 0 < n)
    (d γ x y H : ℝ) (hab : left n x ≤ right n y) (hH0 : 0 ≤ H)
    (hH : ∀ j : Fin n, ∀ r < 3 * m, logCell m j r ≤ H) :
    |field v order n m d γ x y - field w order n m d γ x y| ≤
      (n:ℝ)^(1/6:ℝ) * Real.sqrt m * (Real.sqrt 2 * (Real.exp (|d| * H)-1)) *
        (right n y-left n x) := by
  have hr (k : View) (j : Fin n) : Continuous (row k m d γ (order.index j)) := by
    unfold row ramp; fun_prop
  have h := passage_stability_of_increment_bound hn _ _ (hr v) (hr w) hab
    (fun i u z _ huz _ => row_increment_le v w m (order.index i) d γ u z H huz (hH _) hH0)
  unfold field
  rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (Nat.cast_nonneg n) (1/6:ℝ))


/-- Original cubic mesh in the three-track note. -/
abbrev rows (T : ℝ) := rowCount (1/5) T
abbrev mesh (T : ℝ) := (rows T)^3

def observation (K : Set (ℝ × ℝ)) (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) : C(K, ℝ) :=
  ⟨fun z => field v order (rows T) (mesh T) (ρ.re-1/2) ρ.im z.val.1 z.val.2, by
    let n := rows T
    let m := mesh T
    have hp := continuous_passage (X := K)
      (fun _ (i : Fin n) => row v m (ρ.re-1/2) ρ.im (order.index i))
      (fun i => by unfold row ramp; fun_prop)
      (fun z => left n z.val.1) (fun z => right n z.val.2)
      (by unfold left; fun_prop) (by unfold right; fun_prop)
    exact continuous_const.mul ((hp.sub continuous_const).sub (by fun_prop))⟩

theorem observation_orbit (K : Set (ℝ × ℝ)) (order : RowOrder) (T : ℝ) (ρ : ℂ) :
    observation K .orbit order T ρ = restrictedField K (rows T) (mesh T) ρ.im order := by
  ext z
  exact field_orbit _ _ _ _ _ _ _

theorem compact_duration (K : Set (ℝ × ℝ)) [CompactSpace K] :
    ∀ᶠ T : ℝ in atTop, ∀ z : K, left (rows T) z.val.1 ≤ right (rows T) z.val.2 ∧
      right (rows T) z.val.2 - left (rows T) z.val.1 ≤ 3 := by
  let Δ := fun z : K => |2*(z.val.2-z.val.1)|
  have hc : Continuous Δ := by dsimp [Δ]; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_range hc).bddAbove
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (rowCount_tendsto (by norm_num : (0:ℝ)<1/5))
  have hs := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hn).const_mul M
  filter_upwards [hs.eventually_le_const (by simp : M*0 < 1)] with T h z
  have hh : |2*(z.val.2-z.val.1)*(rows T:ℝ)^(-1/3:ℝ)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (mul_le_mul_of_nonneg_right (hM (Set.mem_range_self z))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      (by simpa only [Function.comp_apply, neg_div] using h)
  unfold left right
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

def markCut (T : ℝ) := 8*(Real.log (Real.log T))^2 / Real.log T
def fieldBudget (T : ℝ) :=
  (72*Real.sqrt 2*Real.exp 1)*((Real.log (Real.log T))^9 / Real.log T)

theorem loglog_power_over_log (k : ℕ) :
    Tendsto (fun T : ℝ => (Real.log (Real.log T))^k / Real.log T) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
  simp only [Function.comp_def, Real.exp_neg, Real.exp_log hT, div_eq_mul_inv]

theorem fieldBudget_tendsto : Tendsto fieldBudget atTop (𝓝 0) := by
  change Tendsto (fun T : ℝ => (72 * Real.sqrt 2 * Real.exp 1) *
    (Real.log (Real.log T)^9 / Real.log T)) atTop (𝓝 0)
  simpa only [mul_zero] using (loglog_power_over_log 9).const_mul (72*Real.sqrt 2*Real.exp 1)

/-- The weaker kernel-checked log-log density tail already removes the marked copies
on this mesh. The classical Selberg tail can only improve the exceptional count. -/
theorem exceptional_fraction :
    Tendsto (fun T => strictTail T (markCut T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,htail⟩ := eventually_rightStrictTail_loglog_bound
  let A := 32*Real.pi*C
  have hz := (tendsto_const_nhds (x := A)).div_atTop Real.tendsto_log_atTop
  have hcut := (loglog_power_over_log 2).const_mul 8
  apply squeeze_zero' (Eventually.of_forall fun T =>
    div_nonneg (strictTail_nonneg _ _) (Nat.cast_nonneg _)) _ hz
  filter_upwards [htail,eventually_count_ge_log,eventually_gt_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    hcut.eventually_le_const (by norm_num : (8:ℝ)*0 < 1/2)] with T ht hN hT hX hsmall
  have hL := Real.log_pos hT
  have hTp : 0 < T := by linarith
  have hN0 : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hc0 : 0 ≤ markCut T := by unfold markCut; positivity
  have hc1 : markCut T ≤ 1/2 := by simpa [markCut,mul_div_assoc] using hsmall
  have ht' := ht (markCut T) ⟨hc0,hc1⟩
  have he : -(horizontalTailDecay T)*markCut T = -Real.log (Real.log T) := by
    unfold horizontalTailDecay markCut
    field_simp [hL.ne',hX.ne']
  rw [he, Real.exp_neg,Real.exp_log hL] at ht'
  rw [strictTail_eq_twice_right T _ hc0, div_le_div_iff₀ hN0 hL]
  dsimp [A]
  have hh := hN
  have h1 : rightStrictTail T (markCut T) ≤ C*T := by
    simpa [mul_assoc,hL.ne'] using ht'
  have h2 := mul_le_mul_of_nonneg_right h1 hL.le
  field_simp at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh hC.le,h2]

theorem logCell_le_dimension {n m : ℕ} (j : Fin n) {r : ℕ} (hr : r < 3 * m) :
    logCell m j r ≤ (dimension n m : ℝ) := by
  apply ((firstPrimes_spec (dimension n m)).2 _ ?_).2
  apply Finset.mem_image.mpr
  refine ⟨j.val*(3 * m)+r,Finset.mem_range.mpr ?_,rfl⟩
  calc
    _ < j.val*(3 * m)+(3 * m) := Nat.add_lt_add_left hr _
    _ = (j.val+1)*(3 * m) := by ring
    _ ≤ n*(3 * m) := Nat.mul_le_mul_right _ j.isLt
    _ = _ := by unfold dimension; ring

theorem good_field_bound (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, |ρ.re-1/2| ≤ markCut T → ∀ v w : View,
      dist (observation K v order T ρ) (observation K w order T ρ) ≤ fieldBudget T := by
  have hq := (loglog_power_over_log 6).const_mul 24
  filter_upwards [compact_duration K,(rowCount_tendsto (by norm_num : (0:ℝ)<1/5)).eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    hq.eventually_le_const (by norm_num : (24:ℝ)*0 < 1)] with T htime hn hX hL hqT ρ hd v w
  let X := Real.log (Real.log T)
  let n := rows T
  let m := mesh T
  have hx : 1 ≤ X := hX
  have hx0 := zero_lt_one.trans_le hx
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnX : (n:ℝ) ≤ X := (Nat.floor_le (Real.rpow_nonneg hx0.le (1/5:ℝ))).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (1/5:ℝ) ≤ 1 by norm_num))
  have hB1 : (n:ℝ)^(1/6:ℝ) ≤ X := by
    apply le_trans _ hnX
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (show (1/6:ℝ) ≤ 1 by norm_num)
  have hm : (m:ℝ) = (n:ℝ)^3 := by simp [m,mesh,n]
  have hB2 : Real.sqrt m ≤ X^2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨sq_nonneg _,?_⟩
    rw [hm]
    calc
      (n:ℝ)^3 ≤ X^3 := by gcongr
      _ ≤ X^4 := pow_le_pow_right₀ hx (by decide)
      _ = _ := by ring
  let H := (dimension n m:ℝ)
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  have hH : H ≤ 3*X^4 := by
    simp only [H,dimension,Nat.cast_mul,Nat.cast_ofNat,hm]
    calc
      _ ≤ 3*X*X^3 := by gcongr
      _ = _ := by ring
  let t := |ρ.re-1/2| * H
  let q := 24*(X^6/Real.log T)
  have ht0 : 0 ≤ t := mul_nonneg (abs_nonneg _) hH0
  have ht : t ≤ q := calc
    _ ≤ markCut T * (3*X^4) := mul_le_mul hd hH hH0 ((abs_nonneg _).trans hd)
    _ = _ := by dsimp [markCut,q,X]; ring
  have ht1 : t ≤ 1 := ht.trans hqT
  have he : Real.exp t - 1 ≤ q * Real.exp 1 := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
    calc
      _ ≤ t * Real.exp t := by linarith
      _ ≤ _ := mul_le_mul ht (Real.exp_le_exp.mpr ht1) (Real.exp_pos t).le (ht0.trans ht)
  have hbudget : 0 ≤ fieldBudget T := by unfold fieldBudget; positivity
  apply (ContinuousMap.dist_le hbudget).2
  intro z
  rw [Real.dist_eq]
  have h := field_difference v w order (n := n) (m := m) hn (ρ.re-1/2) ρ.im _ _ H
    (htime z).1 hH0 (fun j _ hr => logCell_le_dimension j hr)
  apply h.trans
  have he0 : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht0)
  change (n:ℝ)^(1/6:ℝ) * Real.sqrt m * (Real.sqrt 2 * (Real.exp t-1)) * _ ≤ _
  calc
    _ ≤ X * X^2 * (Real.sqrt 2 * (q*Real.exp 1)) * 3 := by
      gcongr <;> first | exact (htime z).2 | exact sub_nonneg.mpr (htime z).1 | positivity
    _ = _ := by dsimp [q,X,fieldBudget]; ring

abbrev Triple (K : Set (ℝ × ℝ)) := C(K, ℝ) × C(K, ℝ) × C(K, ℝ)
def diagonal {E : Type*} (x : E) : E × E × E := (x,x,x)

def three (K : Set (ℝ × ℝ)) (order : RowOrder) (T : ℝ) (ρ : ℂ) : Triple K :=
  (observation K .pareto order T ρ, observation K .orbit order T ρ, observation K .ingham order T ρ)

/-- The probability of a uniform discrepancy larger than ε is the fraction of
occurrence labels in this finite sum. Both marked coordinates use the same label. -/
theorem discrepancy_vanishes (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T => (∑ c : Copies T,
      if ε < dist (three K order T c.1.1) (diagonal (observation K .orbit order T c.1.1))
      then (1:ℝ) else 0) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun T => div_nonneg
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _))
    _ exceptional_fraction
  filter_upwards [good_field_bound K order,fieldBudget_tendsto.eventually_le_const hε] with T h hb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [strictTail_eq_realSum,realSum_eq_copies]
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : |c.1.1.re-1/2| ≤ markCut T
  · have hh := h c.1.1 hc
    have h0 : 0 ≤ fieldBudget T := (dist_nonneg.trans (hh .orbit .orbit))
    have hd : dist (three K order T c.1.1) (diagonal (observation K .orbit order T c.1.1)) ≤ ε := by
      simp only [three,diagonal,Prod.dist_eq,max_le_iff,dist_self]
      exact ⟨(hh _ _).trans hb,h0.trans hb,(hh _ _).trans hb⟩
    rw [if_neg (not_lt.mpr hd)]
    split_ifs <;> norm_num
  · simp only [if_pos (lt_of_not_ge hc)]; split_ifs <;> norm_num

/-!
## Mean-square comparison using the Ingham counting profile

The arithmetic input is the checked all-height Ingham tail in
`ActualZeroInghamHorizontalEnergy`, derived there from Chourasiya and Simonič,
Theorem 1, https://arxiv.org/abs/2507.15184. Here the full zero sample and its
multiplicities are retained in the mean-square cost of the marked edge field.
-/

/-- The Ingham count profile suffices at a strip only three log-logs wide. -/
def inghamMarkCut (T : ℝ) : ℝ := 3 * Real.log (Real.log T) / Real.log T

/-- Multiplicity-weighted probability at every nonnegative sampling margin.
This is the cumulative estimate for the single occurrence shared by all views. -/
theorem exceptional_fraction_ingham_margin :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      strictTail T (((3 / 2) * Real.log (Real.log T) + (3 / 4) * g) / Real.log T) /
        (Ncount 0 T : ℝ) ≤ C * Real.exp (-g) := by
  obtain ⟨A, hA, htail⟩ := exists_strictTail_ingham_exponential
  refine ⟨16 * Real.pi * A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1) : ℝ), eventually_count_ge_log,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T hT hcount hx g hg
  let L := Real.log T
  let X := Real.log L
  let δ := ((3 / 2) * X + (3 / 4) * g) / L
  have hT₁ : 1 < T := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_left _ _).trans hT)
  have hL : 0 < L := Real.log_pos hT₁
  have hX : 0 ≤ X := zero_le_one.trans hx
  have hTp := zero_lt_one.trans hT₁
  have hN : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  have hnorm : T * L ≤ (16 * Real.pi) * (Ncount 0 T : ℝ) := calc
    T * L = (16 * Real.pi) * (1 / (16 * Real.pi) * T * L) := by field_simp [Real.pi_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hc := htail T hT δ hδ
  have hid : -((4 / 3 * L) * δ) = -(2 * X) + (-g) := by
    dsimp [δ]
    field_simp [hL.ne']
    all_goals ring
  have hpow : Real.exp (2 * X) = L ^ 2 := by
    rw [show (2 : ℝ) * X = (2 : ℕ) * X by norm_num, Real.exp_nat_mul, Real.exp_log hL]
  change strictTail T δ ≤ A * T * L ^ 3 * Real.exp (-((4 / 3 * L) * δ)) at hc
  rw [hid, Real.exp_add, Real.exp_neg (2*X), hpow] at hc
  change strictTail T δ / (Ncount 0 T : ℝ) ≤ (16 * Real.pi * A) * Real.exp (-g)
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ _ := hc
    _ = (A * Real.exp (-g)) * (T * L) := by field_simp [hL.ne']
    _ ≤ (A * Real.exp (-g)) * ((16 * Real.pi) * (Ncount 0 T : ℝ)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

/-- Outside the sharper strip, the empirical fraction of actual copies is
at most a constant times the inverse square of the log height. -/
theorem exceptional_fraction_ingham :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      strictTail T (inghamMarkCut T) / (Ncount 0 T : ℝ) ≤ C / (Real.log T)^2 := by
  obtain ⟨C, hC, hc⟩ := exceptional_fraction_ingham_margin
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ht hL
  let L := Real.log T
  let X := Real.log L
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hX : 0 ≤ X := Real.log_nonneg hL
  have h := ht (2 * X) (by positivity)
  have he : ((3 / 2) * X + (3 / 4) * (2 * X)) / L = inghamMarkCut T := by
    dsimp [inghamMarkCut, X, L]
    ring
  have h2 : Real.exp (2 * X) = L ^ 2 := by
    rw [show (2 : ℝ) * X = (2 : ℕ) * X by norm_num, Real.exp_nat_mul, Real.exp_log hp]
  change strictTail T (((3 / 2) * X + (3 / 4) * (2 * X)) / L) /
      (Ncount 0 T : ℝ) ≤ C * Real.exp (-(2*X)) at h
  rw [he, Real.exp_neg, h2] at h
  simpa only [div_eq_mul_inv] using h

/-- Only the estimate of the second moment uses this slightly wider mark
cutoff. The sampled occurrence, prime array and all three fields stay fixed. -/
def cubicTailMarkCut (T : ℝ) : ℝ := (15 / 4) * Real.log (Real.log T) / Real.log T

theorem exceptional_fraction_ingham_cubic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      strictTail T (cubicTailMarkCut T) / (Ncount 0 T : ℝ) ≤ C / (Real.log T)^3 := by
  obtain ⟨C, hC, hc⟩ := exceptional_fraction_ingham_margin
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ht hL
  let L := Real.log T
  let X := Real.log L
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hX : 0 ≤ X := Real.log_nonneg hL
  have h := ht (3 * X) (by positivity)
  have he : ((3 / 2) * X + (3 / 4) * (3 * X)) / L = cubicTailMarkCut T := by
    dsimp [cubicTailMarkCut, X, L]
    ring
  have h3 : Real.exp (3 * X) = L ^ 3 := by
    rw [show (3 : ℝ) * X = (3 : ℕ) * X by norm_num, Real.exp_nat_mul, Real.exp_log hp]
  change strictTail T (((3 / 2) * X + (3 / 4) * (3 * X)) / L) /
      (Ncount 0 T : ℝ) ≤ C * Real.exp (-(3*X)) at h
  rw [he, Real.exp_neg, h3] at h
  simpa only [div_eq_mul_inv] using h

/-- On the cubic schedule, both the prime log-height and the passage
prefactor are at most log log T. In the first bound, the fifth power of
the floor row count absorbs its four powers in the prime dimension. -/
private theorem eventually_ingham_envelope (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, ∀ v w : View,
      dist (observation K v order T ρ) (observation K w order T ρ) ≤
        3 * Real.sqrt 2 * Real.log (Real.log T) *
          (Real.exp (|ρ.re-1/2| * Real.log (Real.log T)) - 1) := by
  filter_upwards [compact_duration K,
    (rowCount_tendsto (by norm_num : (0:ℝ)<1/5)).eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T htime hn hx ρ v w
  let X := Real.log (Real.log T)
  let n := rows T
  let m := mesh T
  have hX : 0 ≤ X := (by norm_num : (0:ℝ)≤1).trans hx
  have hn3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hn0 : 0 < n := by change 3 ≤ n at hn; omega
  have hpow : (n:ℝ)^5 ≤ X := calc
    _ ≤ (X^(1/5:ℝ))^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (Real.rpow_nonneg hX (1/5:ℝ))) _
    _ = X := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
  have hm : (m:ℝ) = (n:ℝ)^3 := by simp [m,mesh,n]
  have hdim : (dimension n m:ℝ) ≤ X := calc
    _ = 3*(n:ℝ)^4 := by simp only [dimension,Nat.cast_mul,Nat.cast_ofNat,hm]; ring
    _ ≤ (n:ℝ)^5 := by
      nlinarith only [mul_le_mul_of_nonneg_right hn3 (show 0 ≤ (n:ℝ)^4 by positivity)]
    _ ≤ _ := hpow
  have hn16 : (n:ℝ)^(1/6:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (show (1/6:ℝ) ≤ 1 by norm_num)
  have hsqrt : Real.sqrt (m:ℝ) ≤ (n:ℝ)^2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨sq_nonneg _, ?_⟩
    rw [hm]
    calc
      (n:ℝ)^3 ≤ (n:ℝ)^4 := pow_le_pow_right₀ hn1 (by decide)
      _ = _ := by ring
  have hpf : (n:ℝ)^(1/6:ℝ) * Real.sqrt m ≤ X := calc
    _ ≤ (n:ℝ) * (n:ℝ)^2 :=
      mul_le_mul hn16 hsqrt (Real.sqrt_nonneg _) (Nat.cast_nonneg n)
    _ = (n:ℝ)^3 := by ring
    _ ≤ (n:ℝ)^5 := pow_le_pow_right₀ hn1 (by decide)
    _ ≤ X := hpow
  let A := Real.exp (|ρ.re-1/2| * X) - 1
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (abs_nonneg _) hX))
  apply (ContinuousMap.dist_le (show 0 ≤ 3 * Real.sqrt 2 * X * A by positivity)).2
  intro z
  rw [Real.dist_eq]
  have hb := field_difference v w order (n := n) (m := m) hn0 (ρ.re-1/2) ρ.im _ _ X
    (htime z).1 hX (fun j _ hr => (logCell_le_dimension j hr).trans hdim)
  apply hb.trans
  calc
    (n:ℝ)^(1/6:ℝ) * Real.sqrt m * (Real.sqrt 2 * A) * (right n z.val.2-left n z.val.1)
      ≤ X * (Real.sqrt 2 * A) * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpf (by positivity)) (htime z).2
        (sub_nonneg.mpr (htime z).1) (by positivity)
    _ = _ := by ring

/-- Uniform good-copy error on the narrower Ingham strip. -/
def inghamFieldBudget (T : ℝ) : ℝ :=
  9 * Real.sqrt 2 * Real.exp 1 * ((Real.log (Real.log T))^3 / Real.log T)

private theorem good_field_bound_mark_width (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) (k : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, |ρ.re - 1 / 2| ≤ k * Real.log (Real.log T) / Real.log T →
      ∀ v w : View, dist (observation K v order T ρ) (observation K w order T ρ) ≤
        (3 * k) * Real.sqrt 2 * Real.exp 1 * ((Real.log (Real.log T))^3 / Real.log T) := by
  have hs := (loglog_power_over_log 2).const_mul k
  filter_upwards [eventually_ingham_envelope K order, eventually_gt_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    hs.eventually_le_const (by simp : k*0 < 1)] with T henv hT hx hsmall ρ hd v w
  let X := Real.log (Real.log T)
  let L := Real.log T
  have hX : 0 ≤ X := (by norm_num : (0:ℝ)≤1).trans hx
  let t := |ρ.re-1/2| * X
  let b := k*(X^2/L)
  have ht0 : 0 ≤ t := mul_nonneg (abs_nonneg _) hX
  have htb : t ≤ b := calc
    _ ≤ (k * Real.log (Real.log T) / Real.log T) * X := mul_le_mul_of_nonneg_right hd hX
    _ = _ := by dsimp [b,X,L]; ring
  have ht1 : t ≤ 1 := htb.trans hsmall
  have he : Real.exp t - 1 ≤ b * Real.exp 1 := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
    calc
      _ ≤ t * Real.exp t := by linarith
      _ ≤ _ := mul_le_mul htb (Real.exp_le_exp.mpr ht1) (Real.exp_pos _).le (ht0.trans htb)
  calc
    _ ≤ 3 * Real.sqrt 2 * X * (Real.exp t - 1) := henv ρ v w
    _ ≤ 3 * Real.sqrt 2 * X * (b * Real.exp 1) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by dsimp [b,X,L]; ring

theorem good_field_bound_ingham (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, |ρ.re-1/2| ≤ inghamMarkCut T → ∀ v w : View,
      dist (observation K v order T ρ) (observation K w order T ρ) ≤ inghamFieldBudget T := by
  simpa only [inghamMarkCut, inghamFieldBudget, show (3 : ℝ)*3 = 9 by norm_num] using
    good_field_bound_mark_width K order 3

/-- Retain full control even for copies outside the thin Ingham strip. -/
private theorem eventually_field_bound_all_copies (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ c : Copies T, ∀ v w : View,
      dist (observation K v order T c.1.1) (observation K w order T c.1.1) ≤
        3 * Real.sqrt 2 * Real.log (Real.log T) * Real.exp ((1/2) * Real.log (Real.log T)) := by
  filter_upwards [eventually_ingham_envelope K order,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T h hx c v w
  let X := Real.log (Real.log T)
  have hX : 0 ≤ X := (by norm_num : (0:ℝ) ≤ 1).trans hx
  apply (h c.1.1 v w).trans
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 3 * Real.sqrt 2 * X by positivity)
  exact (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (displacement_lt_half c.1.2).le hX))

private theorem three_dist_le_of_pair {K : Set (ℝ × ℝ)} [CompactSpace K]
    {order : RowOrder} {T : ℝ} {ρ : ℂ} {B : ℝ}
    (h : ∀ v w : View, dist (observation K v order T ρ) (observation K w order T ρ) ≤ B) :
    dist (three K order T ρ) (diagonal (observation K .orbit order T ρ)) ≤ B := by
  simp only [three,diagonal,Prod.dist_eq,max_le_iff,dist_self]
  exact ⟨h _ _, (dist_nonneg.trans (h .orbit .orbit)), h _ _⟩

/-- Empirical mean of the squared compact-field distance to the diagonal orbit observation. -/
def meanSquareDiscrepancy (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder) (T : ℝ) : ℝ :=
  (∑ c : Copies T,
    dist (three K order T c.1.1) (diagonal (observation K .orbit order T c.1.1)) ^ 2) /
    (Ncount 0 T : ℝ)

private theorem mean_square_le_split {K : Set (ℝ × ℝ)} [CompactSpace K] {order : RowOrder}
    {T cut B : ℝ} (hT : 1 < T) (hNp : 0 < Ncount 0 T)
    (hgood : ∀ ρ : ℂ, |ρ.re - 1 / 2| ≤ cut → ∀ v w : View,
      dist (observation K v order T ρ) (observation K w order T ρ) ≤ B)
    (hall : ∀ c : Copies T, ∀ v w : View,
      dist (observation K v order T c.1.1) (observation K w order T c.1.1) ≤
        3 * Real.sqrt 2 * Real.log (Real.log T) * Real.exp ((1 / 2) * Real.log (Real.log T))) :
    meanSquareDiscrepancy K order T ≤ B^2 + (strictTail T cut / (Ncount 0 T : ℝ)) *
      (18 * (Real.log (Real.log T))^2 * Real.log T) := by
  let L := Real.log T
  let X := Real.log L
  let E := fun c : Copies T =>
    dist (three K order T c.1.1) (diagonal (observation K .orbit order T c.1.1))
  let W := 18 * X^2 * L
  have hL : 0 < L := Real.log_pos hT
  have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hNp
  have hbad (c : Copies T) : (E c)^2 ≤ W := by
    have h := three_dist_le_of_pair (hall c)
    have hsq := pow_le_pow_left₀ (dist_nonneg) h 2
    change (E c)^2 ≤ (3 * Real.sqrt 2 * X * Real.exp ((1/2)*X))^2 at hsq
    apply hsq.trans_eq
    calc
      (3 * Real.sqrt 2 * X * Real.exp ((1/2)*X))^2 =
        9 * (Real.sqrt 2)^2 * X^2 *
          (Real.exp ((1/2)*X) * Real.exp ((1/2)*X)) := by ring
      _ = W := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),← Real.exp_add,
        show (1/2)*X+(1/2)*X=X by ring, Real.exp_log hL]; dsimp [W]; ring
  have hsum : (∑ c : Copies T, (E c)^2) ≤ (Ncount 0 T : ℝ) * B^2 +
      strictTail T cut * W := by
    rw [strictTail_eq_realSum,realSum_eq_copies]
    calc
      _ ≤ ∑ c : Copies T, (B^2 +
          (if cut < |c.1.1.re-1/2| then (1:ℝ) else 0) * W) := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : |c.1.1.re-1/2| ≤ cut
        · rw [if_neg (not_lt.mpr hc),zero_mul,add_zero]
          exact pow_le_pow_left₀ dist_nonneg (three_dist_le_of_pair (hgood c.1.1 hc)) 2
        · rw [if_pos (lt_of_not_ge hc),one_mul]
          exact (hbad c).trans (le_add_of_nonneg_left (sq_nonneg _))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          card_copies, nsmul_eq_mul]
  change (∑ c : Copies T, (E c)^2) / (Ncount 0 T : ℝ) ≤ B^2 + (strictTail T cut / (Ncount 0 T : ℝ)) * W
  calc
    _ ≤ ((Ncount 0 T : ℝ)*B^2 + strictTail T cut*W) / (Ncount 0 T : ℝ) :=
      div_le_div_of_nonneg_right hsum hN.le
    _ = B^2 + (strictTail T cut/(Ncount 0 T : ℝ))*W := by
      field_simp [hN.ne']

/-- Every occurrence is retained. The first term controls the good strip;
the second absorbs its complementary fraction, including the exponential mark. -/
theorem eventually_mean_square_discrepancy_ingham (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, meanSquareDiscrepancy K order T ≤
      (inghamFieldBudget T)^2 + C*((Real.log (Real.log T))^2/Real.log T) := by
  obtain ⟨C,hC,hex⟩ := exceptional_fraction_ingham
  refine ⟨18*C, by positivity, ?_⟩
  filter_upwards [hex,good_field_bound_ingham K order,eventually_field_bound_all_copies K order,
    eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T htail hgood hall hT hNp
  let L := Real.log T
  let X := Real.log L
  have hL : 0 < L := Real.log_pos hT
  have hW : 0 ≤ 18 * X^2 * L := by positivity
  calc
    _ ≤ _ := mean_square_le_split hT hNp hgood hall
    _ ≤ (inghamFieldBudget T)^2 + (C / L^2) * (18 * X^2 * L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right htail hW)
    _ = _ := by change _ = _ + (18*C)*(X^2 / L); field_simp [hL.ne']

/-- Balancing the good-copy estimate with the cubic exceptional probability
gives O((log log T)^6/(log T)^2) for the actual joint field, using Ingham alone.
The three observations use the same zero and the same primes throughout. -/
theorem eventually_mean_square_discrepancy_ingham_rate (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, meanSquareDiscrepancy K order T ≤
      C * ((Real.log (Real.log T))^6 / (Real.log T)^2) := by
  obtain ⟨C, hC, hex⟩ := exceptional_fraction_ingham_cubic
  let P : ℝ := (3 * (15 / 4)) * Real.sqrt 2 * Real.exp 1
  refine ⟨P^2 + 18*C, by positivity, ?_⟩
  filter_upwards [hex, good_field_bound_mark_width K order (15 / 4),
    eventually_field_bound_all_copies K order, eventually_gt_atTop (1 : ℝ), eventually_count_pos,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T htail hgood hall hT hNp hx
  let L := Real.log T
  let X := Real.log L
  have hL : 0 < L := Real.log_pos hT
  have hX : 1 ≤ X := hx
  have hW : 0 ≤ 18 * X^2 * L := by positivity
  have hs := mean_square_le_split (cut := cubicTailMarkCut T) hT hNp hgood hall
  change meanSquareDiscrepancy K order T ≤ (P * (X^3/L))^2 +
    (strictTail T (cubicTailMarkCut T) / (Ncount 0 T : ℝ)) * (18 * X^2 * L) at hs
  change meanSquareDiscrepancy K order T ≤ (P^2 + 18*C) * (X^6 / L^2)
  apply hs.trans
  calc
    _ ≤ (P * (X^3/L))^2 + (C / L^3) * (18 * X^2 * L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right htail hW)
    _ = P^2 * (X^6/L^2) + (18*C/L^2) * X^2 := by field_simp [hL.ne']
    _ ≤ P^2 * (X^6/L^2) + (18*C/L^2) * X^6 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide : 2 ≤ 6))
        (by positivity))
    _ = _ := by ring

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eventually_mean_square_discrepancy_ingham_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_mean_square_discrepancy_ingham_rate

/-- The empirical convergence on the same prime cells holds in mean square
on every fixed compact for all three views of an actual zero occurrence. -/
theorem mean_square_discrepancy_tendsto (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) : Tendsto (meanSquareDiscrepancy K order) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := eventually_mean_square_discrepancy_ingham K order
  have hgood : Tendsto inghamFieldBudget atTop (𝓝 0) := by
    change Tendsto (fun T : ℝ => (9 * Real.sqrt 2 * Real.exp 1) *
      (Real.log (Real.log T)^3 / Real.log T)) atTop (𝓝 0)
    simpa only [mul_zero] using
      (loglog_power_over_log 3).const_mul (9 * Real.sqrt 2 * Real.exp 1)
  exact squeeze_zero' (Eventually.of_forall fun T => div_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) h
    (by simpa using (hgood.pow 2).add ((loglog_power_over_log 2).const_mul C))

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
