import RiemannResearch.Analysis.DyadicMovingPrimePeak
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# A Bertrand schedule for actual dyadic rare-frequency peaks

The first coordinate runs over every prime in order. The second is the least
Bertrand witness above the ceiling of the prescribed exponential scale.
The logarithmic height is within an absolute constant of the first prime.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder.BertrandPeak

def firstPrime (j : ℕ) : ℕ := Nat.nth Nat.Prime j

def seed (p : ℕ) : ℕ := ⌈Real.exp ((p:ℝ)/2)⌉₊

private theorem seed_ne_zero (p : ℕ) : seed p ≠ 0 := by
  intro h
  have he : Real.exp ((p:ℝ)/2) ≤ (seed p:ℝ) := Nat.le_ceil _
  rw [h,Nat.cast_zero] at he
  exact (Real.exp_pos _).not_ge he

private theorem exists_second (p : ℕ) :
    ∃ q : ℕ, q.Prime ∧ seed p < q ∧ q ≤ 2*seed p :=
  Nat.exists_prime_lt_and_le_two_mul _ (seed_ne_zero p)

def secondPrime (p : ℕ) : ℕ := Nat.find (exists_second p)

theorem second_spec (p : ℕ) :
    (secondPrime p).Prime ∧ seed p < secondPrime p ∧ secondPrime p ≤ 2*seed p :=
  Nat.find_spec (exists_second p)

def height (j : ℕ) : ℝ := ((secondPrime (firstPrime j):ℕ):ℝ)^2

theorem first_is_prime (j : ℕ) : (firstPrime j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

theorem first_tendsto : Tendsto (fun j => (firstPrime j:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

theorem height_pos (j : ℕ) : 0 < height j :=
  sq_pos_of_pos (by exact_mod_cast (second_spec (firstPrime j)).1.pos)

/-- The error is uniform, even before passing to the limit. -/
theorem log_height_bounds (j : ℕ) :
    (firstPrime j:ℝ) ≤ Real.log (height j) ∧ Real.log (height j) ≤ (firstPrime j:ℝ)+2*Real.log 4 := by
  let p := firstPrime j
  let q := secondPrime p
  let e := Real.exp ((p:ℝ)/2)
  have he : 0 < e := Real.exp_pos _
  have he1 : 1 ≤ e := Real.one_le_exp_iff.mpr (by positivity)
  have hs : (seed p:ℝ) ≤ e+1 := (Nat.ceil_lt_add_one he.le).le
  have hl : e ≤ (q:ℝ) := (Nat.le_ceil _).trans (by
    change (seed p:ℝ) ≤ (secondPrime p:ℝ)
    exact_mod_cast (second_spec p).2.1.le)
  have hq2 : (q:ℝ) ≤ 2*(seed p:ℝ) := by
    change (secondPrime p:ℝ) ≤ 2*(seed p:ℝ)
    exact_mod_cast (second_spec p).2.2
  have hu : (q:ℝ) ≤ 4*e := by linarith
  have hlog := Real.log_le_log he hl
  have hupper := Real.log_le_log (he.trans_le hl) hu
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) he.ne'] at hupper
  have hloge : Real.log e = (p:ℝ)/2 := Real.log_exp _
  rw [hloge] at hlog hupper
  change (p:ℝ) ≤ Real.log ((q:ℝ)^2) ∧ Real.log ((q:ℝ)^2) ≤ (p:ℝ)+2*Real.log 4
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

theorem height_tendsto : Tendsto height atTop atTop := by
  have hL : Tendsto (fun j => Real.log (height j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (log_height_bounds j).1) first_tendsto
  simpa only [Function.comp_def,Real.exp_log (height_pos _)] using Real.tendsto_exp_atTop.comp hL

theorem log_height_ratio : Tendsto (fun j => Real.log (height j)/(firstPrime j:ℝ)) atTop (𝓝 1) := by
  have hz : Tendsto (fun j => (2*Real.log 4)/(firstPrime j:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop first_tendsto
  have he : Tendsto (fun j => (Real.log (height j)-(firstPrime j:ℝ))/(firstPrime j:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero _ _ hz
    · intro j
      exact div_nonneg (sub_nonneg.mpr (log_height_bounds j).1) (Nat.cast_nonneg _)
    · intro j
      exact div_le_div_of_nonneg_right (by linarith [(log_height_bounds j).2]) (Nat.cast_nonneg _)
  apply (show Tendsto (fun j => (Real.log (height j)-(firstPrime j:ℝ))/(firstPrime j:ℝ)+1) atTop (𝓝 1)
    by simpa using he.add (tendsto_const_nhds (x := (1:ℝ)))).congr
  intro j
  have h : (firstPrime j:ℝ) ≠ 0 := by exact_mod_cast (first_is_prime j).ne_zero
  rw [sub_div,div_self h,sub_add_cancel]

theorem first_frequency_pos (j : ℕ) : 0 < Real.log (firstPrime j:ℝ)/Real.log (height j) := by
  have hp : 1 < (firstPrime j:ℝ) := by exact_mod_cast (first_is_prime j).one_lt
  exact div_pos (Real.log_pos hp) ((zero_lt_one.trans hp).trans_le (log_height_bounds j).1)

theorem first_frequency_tendsto :
    Tendsto (fun j => Real.log (firstPrime j:ℝ)/Real.log (height j)) atTop (𝓝 0) := by
  have hp : ∀ j, (1:ℝ) < firstPrime j := fun j => by exact_mod_cast (first_is_prime j).one_lt
  have hbase : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : 0 < (1:ℝ))).tendsto_div_nhds_zero
  apply squeeze_zero (fun j => (first_frequency_pos j).le) _ (by simpa only [Function.comp_def] using hbase.comp first_tendsto)
  intro j
  exact div_le_div₀ (Real.log_nonneg (hp j).le) le_rfl (zero_lt_one.trans (hp j)) (log_height_bounds j).1

theorem second_frequency (j : ℕ) : Real.log (secondPrime (firstPrime j):ℝ)/Real.log (height j) = 1/2 := by
  let q := secondPrime (firstPrime j)
  have hq : 1 < (q:ℝ) := by dsimp [q]; exact_mod_cast (second_spec (firstPrime j)).1.one_lt
  change Real.log (q:ℝ)/Real.log ((q:ℝ)^2) = 1/2
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  field_simp [(Real.log_pos hq).ne']
  <;> ring

/-- The explicit heights give the paper's asymptotic normalizer involving p². -/
theorem scaled_power_limit :
    Tendsto (fun j => (firstPrime j:ℝ)^2/(height j*(Real.log (firstPrime j:ℝ))^2) *
      (rawPower (height j) (Real.log (firstPrime j:ℝ)/Real.log (height j)) -
        complexPower (height j) (Real.log (firstPrime j:ℝ)/Real.log (height j))).re)
      atTop (𝓝 (1/(2*Real.pi))) := by
  have hcap : ∀ᶠ j in atTop, (firstPrime j:ℝ) ≤ (Real.log (height j))^((2:ℝ)-1) := by
    filter_upwards [] with j
    simpa only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one] using (log_height_bounds j).1
  have ha := polylog_prime_axis_power_limit (η := (1:ℝ)) zero_lt_one height_tendsto
    (Eventually.of_forall first_is_prime) hcap
  have hr := log_height_ratio.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  apply (show Tendsto _ atTop (𝓝 (1/(2*Real.pi))) by
    simpa only [inv_one,one_mul] using hr.mul ha).congr
  intro j
  have hp : 1 < (firstPrime j:ℝ) := by exact_mod_cast (first_is_prime j).one_lt
  have hL : 0 < Real.log (height j) := (zero_lt_one.trans hp).trans_le (log_height_bounds j).1
  dsimp only [primePowerNormalization]
  field_simp [hL.ne',(height_pos j).ne',(Real.log_pos hp).ne',(zero_lt_one.trans hp).ne']
  <;> ring

end RiemannResearch.Analysis.DyadicSignedPairRemainder.BertrandPeak
