import RiemannResearch.Analysis.GapCenter
import RiemannResearch.Analysis.TwinDivisorLiminf
import RiemannResearch.Analysis.TwinDivisorCenter
import RiemannResearch.Analysis.TwinDivisorLimits
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Exact limsup transfer for gap and center sums

Source: user-provided "Prime powers, zeta ordinates and the twin-prime surplus",
pp. 17–19, 30, (J)–(N). The fixed-block rational-frequency filter needs no
analytic comparison hypothesis. For the manuscript's different smooth test,
the per-row error and normalized diagonal limit are explicit inputs.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.GapCenter
open TwinPowerTransfer TwinDivisorProgressions LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

def density (q X : ℕ) := recovered q X / X

/-- All prime powers are retained before taking the scale limit. -/
theorem error_zero {q : ℕ} (hq : 2 < q) :
    Tendsto (density q - pairDensity) atTop (𝓝 0) := by
  have h := leakage_zero.add weights_vanish
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop q] with X hx
  simp only [Pi.sub_apply, density, recovered_eq hq hx, leakage, sub_div]
  ring

/-- Use actual upper and lower bounds so the real limsup is meaningful. -/
theorem exact_limsup {Y : ℕ → ℝ} {b : ℝ}
    (h : Tendsto (Y - pairDensity) atTop (𝓝 b)) :
    limsup Y atTop = b + limsup pairDensity atTop := by
  obtain ⟨K,_,hk⟩ := density_bound
  have pn : IsBoundedUnder (· ≥ ·) atTop pairDensity :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall density_nonneg)
  have pu : IsBoundedUnder (· ≤ ·) atTop pairDensity := isBoundedUnder_of_eventually_le hk
  have eu : IsBoundedUnder (· ≤ ·) atTop (Y - pairDensity) :=
    isBoundedUnder_of_eventually_le ((tendsto_order.mp h).2 (b+1) (lt_add_one b) |>.mono
      fun _ hx => hx.le)
  have en : IsBoundedUnder (· ≥ ·) atTop (Y - pairDensity) :=
    isBoundedUnder_of_eventually_ge ((tendsto_order.mp h).1 (b-1)
      (sub_lt_self _ zero_lt_one) |>.mono fun _ hx => hx.le)
  have yu : IsBoundedUnder (· ≤ ·) atTop Y := by
    refine isBoundedUnder_of_eventually_le (a := b+1+K) ?_
    filter_upwards [hk, (tendsto_order.mp h).2 (b+1) (lt_add_one b)] with X hp hx
    rw [Pi.sub_apply] at hx
    linarith only [hp,hx]
  have yn : IsBoundedUnder (· ≥ ·) atTop Y := by
    refine isBoundedUnder_of_eventually_ge (a := b-1) ?_
    filter_upwards [(tendsto_order.mp h).1 (b-1) (sub_lt_self _ zero_lt_one)] with X hx
    rw [Pi.sub_apply] at hx
    linarith only [density_nonneg X,hx]
  have h' : Tendsto (pairDensity - Y) atTop (𝓝 (-b)) := by
    exact h.neg.congr fun X => by simp only [Pi.sub_apply, neg_sub]
  have du : IsBoundedUnder (· ≤ ·) atTop (pairDensity - Y) :=
    isBoundedUnder_of_eventually_le ((tendsto_order.mp h').2 (-b+1) (lt_add_one _) |>.mono
      fun _ hx => hx.le)
  have dn : IsBoundedUnder (· ≥ ·) atTop (pairDensity - Y) :=
    isBoundedUnder_of_eventually_ge ((tendsto_order.mp h').1 (-b-1)
      (sub_lt_self _ zero_lt_one) |>.mono fun _ hx => hx.le)
  have h₁ := le_limsup_add pu pn.isCoboundedUnder_le eu en
  have h₂ := le_limsup_add yu yn.isCoboundedUnder_le du dn
  have eq (f g : ℕ → ℝ) : f + (g - f) = g := by
    funext X
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [h.liminf_eq, eq] at h₁
  rw [h'.liminf_eq, eq] at h₂
  linarith only [h₁,h₂]

theorem recovered_limsup {q : ℕ} (hq : 2 < q) :
    limsup (density q) atTop = limsup pairDensity atTop := by
  rw [exact_limsup (error_zero hq), zero_add]

theorem recovered_floor {q : ℕ} (hq : 2 < q) :
    0 ≤ limsup (density q) atTop := by
  rw [recovered_limsup hq]
  exact density_limsup_nonneg

theorem many_iff {q : ℕ} (hq : 2 < q) :
    0 < limsup (density q) atTop ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ X : ℕ in atTop, c ≤ pairDensity X := by
  rw [recovered_limsup hq, positive_density_iff]

/-- The smooth test is extended by zero to excluded perfect-power rows.
D is the negative of the index diagonal. -/
def average (O : ℕ → ℕ → ℝ) (X : ℕ) := (∑ n ∈ block X, O X n) / X

def target (n : ℕ) : ℝ :=
  if n.Prime ∧ (n+2).Prime then Λ n * Λ (n+2) else 0

def RowControl (O D : ℕ → ℕ → ℝ) (ε : ℕ → ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ n ∈ block X, |O X n - D X n - target n| ≤ ε X

theorem smooth_transfer {O D : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {b : ℝ}
    (hr : RowControl O D ε) (he : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (average D) atTop (𝓝 b)) :
    Tendsto (average O - pairDensity) atTop (𝓝 b) := by
  have err : Tendsto (fun X : ℕ => average O X - average D X -
      primeOnlyBlock X (2*X) 2 / X) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hr, eventually_gt_atTop (0:ℕ)] with X h hx
    have hp : (0:ℝ) < X := by exact_mod_cast hx
    change ‖(∑ n ∈ block X, O X n) / X - (∑ n ∈ block X, D X n) / X -
      (∑ n ∈ block X, target n) / X‖ ≤ ε X
    rw [← sub_div, ← sub_div, ← sum_sub_distrib, ← sum_sub_distrib,
      Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
    rw [sum_const, nsmul_eq_mul, block, Nat.card_Ioc, show 2*X-X=X by omega, mul_comm]
  have h := (err.add hd).add weights_vanish
  rw [zero_add, add_zero] at h
  refine h.congr fun X => ?_
  rw [Pi.sub_apply]
  ring

theorem smooth_limsup {O D : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {b : ℝ}
    (hr : RowControl O D ε) (he : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (average D) atTop (𝓝 b)) :
    limsup (average O) atTop = b + limsup (density 4) atTop := by
  rw [recovered_limsup (by decide : 2 < (4:ℕ))]
  exact exact_limsup (smooth_transfer hr he hd)

theorem smooth_floor {O D : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {b : ℝ}
    (hr : RowControl O D ε) (he : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (average D) atTop (𝓝 b)) :
    b ≤ limsup (average O) atTop := by
  rw [smooth_limsup hr he hd]
  exact le_add_of_nonneg_right (recovered_floor (by decide))

theorem grh_balance (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C)
    {O D : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {b : ℝ}
    (hr : RowControl O D ε) (he : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (average D) atTop (𝓝 b)) :
    limsup (average O) atTop + liminf (comparison C properMass) atTop =
      b + (2 * Real.log 2 - 1) := by
  rw [smooth_limsup hr he hd, recovered_limsup (by decide : 2 < (4:ℕ)),
    exact_liminf grh hc (Or.inl rfl)]
  ring

theorem strict_twins (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C)
    {O D : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {b : ℝ}
    (hr : RowControl O D ε) (he : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (average D) atTop (𝓝 b))
    (hs : b < limsup (average O) atTop) :
    ∀ B : ℕ, ∃ p > B, p.Prime ∧ (p+2).Prime := by
  have h := grh_balance grh hc hr he hd
  exact twins_of_strict grh hc (by linarith only [h,hs])

/-- A one-site error gives the product estimate before summing over the block. -/
theorem product_error {a b y z L e : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L)
    (hy : |y - a| ≤ e) (hz : |z - b| ≤ e) :
    |y*z - a*b| ≤ 2*L*e + e^2 := by
  have he := le_trans (abs_nonneg _) hy
  have h₁ : |a*(z-b)| ≤ L*e := by
    rw [abs_mul]
    exact mul_le_mul ha hz (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₂ : |b*(y-a)| ≤ L*e := by
    rw [abs_mul]
    exact mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb)
  have h₃ : |(y-a)*(z-b)| ≤ e*e := by
    rw [abs_mul]
    exact mul_le_mul hy hz (abs_nonneg _) he
  rw [show y*z-a*b = a*(z-b)+b*(y-a)+(y-a)*(z-b) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans (by linarith))

/-- The strict margin and the arithmetic count have exactly the same limsup gap. -/
theorem smooth_many_iff {O D : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {b : ℝ}
    (hr : RowControl O D ε) (he : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (average D) atTop (𝓝 b)) :
    b < limsup (average O) atTop ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ X : ℕ in atTop,
        c ≤ (Real.log X)^2 / X * (CalibratedTwins.count (block X) : ℝ) := by
  change _ ↔ ∃ c : ℝ, 0 < c ∧ ∃ᶠ X : ℕ in atTop, c ≤ pairDensity X
  rw [smooth_limsup hr he hd, lt_add_iff_pos_right, many_iff (by decide : 2 < (4:ℕ))]

/-- In the absence of the fixed margin, the whole smooth statistic
converges to its floor, even if isolated blocks still have twin pairs. -/
theorem floor_iff_convergence (grh : Goldbach.GRH)
    {O D : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {b : ℝ}
    (hr : RowControl O D ε) (he : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (average D) atTop (𝓝 b)) :
    limsup (average O) atTop = b ↔ Tendsto (average O) atTop (𝓝 b) := by
  constructor
  · intro h
    have hbal := grh_balance grh (le_refl (0 : ℝ)) hr he hd
    have hp := (no_margin_iff grh (le_refl (0 : ℝ))).mp (by linarith only [hbal,h])
    have hs := (smooth_transfer hr he hd).add hp
    simpa only [Pi.sub_apply, sub_add_cancel, add_zero] using hs
  · exact fun h => h.limsup_eq

run_cmd do
  for decl in [``error_zero, ``exact_limsup, ``recovered_limsup, ``recovered_floor,
      ``many_iff, ``smooth_transfer, ``smooth_limsup, ``smooth_floor, ``grh_balance,
      ``strict_twins, ``product_error, ``smooth_many_iff, ``floor_iff_convergence] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.GapCenter
