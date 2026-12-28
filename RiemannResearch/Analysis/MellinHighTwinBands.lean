import RiemannResearch.Analysis.MellinTwinBands
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.FMZFixedRationalSynthesis
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Arbitrarily high disjoint Mellin bands

Source: user's high-ordinate question and Twin Primes From Zeta Bands.
This second realization uses sharp cutoffs and a fixed-window limit.
It requires no uniform asymptotic in the window length. The threshold
for height is allowed to depend on the window and precision.
-/
noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ComplexConjugate ArithmeticFunction
namespace RiemannResearch.Analysis.MellinHighTwinBands
open ActualZeroOrdinate TwinPowerTransfer MellinTwinBands
open UnifiedPrimeOrdinate (coeff channel)
open TwinDelta (delta)
open CalibratedTwins (Twins count_iff)

theorem channel_target {n : ℕ} (hn : 1 < n) :
    Tendsto (fun T : ℝ => channel T n) atTop (𝓝 (target n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := tendsto_rational_ordinate_div_vonMangoldt (n:=n) (m:=1) le_rfl hn
  simp only [Nat.cast_one, div_one, one_dvd, if_true, Nat.div_one] at h
  have e : coeff n * (-(Λ n / (2*Real.pi*Real.sqrt n))) = Λ n / Real.log n := by
    have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    unfold coeff
    field_simp
  have h' := h.const_mul (coeff n : ℂ)
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, e] at h'
  exact h'

def strip (a b T : ℝ) (n : ℕ) :=
  (coeff n : ℂ) * ((ordinateSum (b * T) (Real.log n) -
    ordinateSum (a * T) (Real.log n)) / (T : ℂ))

theorem strip_limit {n : ℕ} (hn : 1 < n) {a b : ℝ} (ha : 0 < a) (hb : b = a + 1) :
    Tendsto (fun T : ℝ => strip a b T n) atTop (𝓝 (target n)) := by
  have hm (v : ℝ) (hv : 0 < v) : Tendsto (fun T : ℝ => v * T) atTop atTop :=
    tendsto_atTop.2 fun r => by
      filter_upwards [eventually_ge_atTop (r/v)] with T ht
      rwa [div_le_iff₀' hv] at ht
  have hbp : 0 < b := by linarith
  have h := (((channel_target hn).comp (hm b hbp)).const_mul (b:ℂ)).sub
    (((channel_target hn).comp (hm a ha)).const_mul (a:ℂ))
  rw [show (b:ℂ) * target n - (a:ℂ) * target n = target n by
    rw [hb]; push_cast; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  have h1 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h2 := Complex.ofReal_ne_zero.mpr hbp.ne'
  have h3 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [Function.comp_apply,channel,strip,Complex.ofReal_mul]
  field_simp
  <;> ring

def tall (X : ℕ) (T : ℝ) := score X (strip 1 2 T) (strip 3 4 T)

theorem tall_limit {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (tall X) atTop (𝓝 (delta X : ℝ)) := by
  rw [← score_exact]
  let F (l r : ℕ → ℂ) := ∑ n ∈ block X, mask n * l n * conj (mask (n+2) * r (n+2))
  suffices hh : Tendsto (fun T => F (strip 1 2 T) (strip 3 4 T)) atTop (𝓝 (F target target)) from
    (Complex.continuous_re.tendsto _).comp hh
  unfold F
  apply tendsto_finsetSum
  intro n hn
  have h := (mem_Ioc.mp hn).1
  have h1 := strip_limit (n:=n) (a:=1) (b:=2) (by omega) (by norm_num) (by norm_num)
  have h2 := strip_limit (n:=n+2) (a:=3) (b:=4) (by omega) (by norm_num) (by norm_num)
  exact (h1.const_mul (mask n)).mul (h2.const_mul (mask (n+2))).star

/-- The lower bounds and tolerances may vary arbitrarily with X.
The threshold can be chosen strictly increasing and governs all larger T. -/
theorem schedule (A ε : ℕ → ℝ) (hε : ∀ X, 0 < ε X) :
    ∃ H : ℕ → ℝ, StrictMono H ∧ ∀ X : ℕ, A X < H X ∧
      (1 ≤ X → ∀ T ≥ H X, |tall X T - delta X| < ε X) := by
  have h (X : ℕ) : ∃ u : ℝ, 1 ≤ X → ∀ T ≥ u, |tall X T - delta X| < ε X := by
    by_cases hx : 1 ≤ X
    · obtain ⟨u,hu⟩ := eventually_atTop.1
        ((tall_limit hx).eventually (Metric.ball_mem_nhds _ (hε X)))
      exact ⟨u,fun _ T ht => by simpa only [Real.dist_eq] using hu T ht⟩
    · exact ⟨0,fun hx' => (hx hx').elim⟩
  choose u hu using h
  let H : ℕ → ℝ := Nat.rec (max (A 0 + 1) (u 0))
    (fun k v => max (v + 1) (max (A (k + 1) + 1) (u (k + 1))))
  refine ⟨H,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro k
    exact (lt_add_one (H k)).trans_le (le_max_left _ _)
  · intro X
    have he : max (A X + 1) (u X) ≤ H X := by
      cases X with
      | zero => exact le_rfl
      | succ k => exact le_max_right (H k + 1) _
    exact ⟨(lt_add_one _).trans_le ((le_max_left _ _).trans he),
      fun hx T ht => hu X hx T ((le_max_right _ _).trans (he.trans ht))⟩

theorem high_iff :
    Twins ↔ ∃ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop, 1/2 < tall X T := by
  rw [← count_iff block_covers]
  constructor
  · intro h
    apply (h.and_eventually (eventually_ge_atTop 1)).mono
    rintro X ⟨hc,hx⟩
    have hd : (1:ℝ) ≤ delta X := by exact_mod_cast (show 1 ≤ delta X from hc)
    exact (tall_limit hx).eventually (lt_mem_nhds (by linarith : (1:ℝ)/2 < delta X))
  · intro h
    apply (h.and_eventually (eventually_ge_atTop 1)).mono
    rintro X ⟨hc,hx⟩
    change 0 < delta X
    by_contra! hz
    have hh := tall_limit hx
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero] at hh
    obtain ⟨T,h1,h2⟩ := (hc.and
      (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
    exact (not_lt_of_ge (le_of_lt h1)) h2

run_cmd do
  for decl in [``channel_target,
      ``strip_limit,
      ``tall_limit,
      ``schedule,
      ``high_iff] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.MellinHighTwinBands
end
