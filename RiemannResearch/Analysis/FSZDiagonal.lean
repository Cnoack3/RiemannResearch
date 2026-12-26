import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A finite-energy obstruction to the Selberg-class form factor

The two weights are the squares in A. Perelli, A survey of the Selberg
class of L-functions, II, Proposition 7.1 (Murty–Perelli), pp. 110–111.
This tests Conjecture 10 of Ford, Soundararajan and Zaharescu,
arXiv:0805.2745v3. A candidate application is Gu–Iskander,
hexagon:2612.02573v5, Theorem 11.1 and (98). Neither that construction nor
the analytic transfer is asserted here. For applications a n = ‖Λ_F(n)‖.
-/

noncomputable section
namespace FSZSelberg
open Filter Topology

/-- Squared coefficient after applying the two Murty–Perelli weights. -/
def mpTerm (a : ℕ → ℝ) (X : ℝ) (n : ℕ) : ℝ :=
  (a n) ^ 2 * (if (n : ℝ) ≤ X then (n : ℝ) / X else (X / n) ^ 3)

theorem mpTerm_le (a : ℕ → ℝ) {X : ℝ} (hx : 0 < X) (n : ℕ) :
    mpTerm a X n ≤ X * ((a n) ^ 2 / n) := by
  by_cases hn : n = 0
  · simp [mpTerm, hn, hx.le]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold mpTerm
  rw [show X * ((a n) ^ 2 / n) = (a n) ^ 2 * (X / n) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split
  · next h => exact ((div_le_one hx).2 h).trans ((one_le_div hn').2 h)
  · next h =>
    have ht := (div_le_one hn').mpr (le_of_not_ge h)
    have hp : 0 ≤ X / n := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hp (show 0 ≤ 1 + X / n by positivity))]

theorem mpTerm_nonneg (a : ℕ → ℝ) {X : ℝ} (hx : 0 < X) (n : ℕ) :
    0 ≤ mpTerm a X n := by
  unfold mpTerm
  split <;> positivity

theorem mpMass_bound {a : ℕ → ℝ}
    (h : Summable (fun n : ℕ => (a n) ^ 2 / n)) {X : ℝ} (hx : 0 < X) :
    (∑' n, mpTerm a X n) ≤ X * (∑' n : ℕ, (a n) ^ 2 / n) := by
  have hs := h.mul_left X
  have hs' := Summable.of_nonneg_of_le (mpTerm_nonneg a hx) (mpTerm_le a hx) hs
  rw [← tsum_mul_left]
  exact hs'.tsum_le_tsum (mpTerm_le a hx) hs

/-- The main term tends to zero for *every* positive choice of X(T),
even without X(T) tending to infinity. -/
theorem mpMain_zero {a : ℕ → ℝ} (h : Summable (fun n : ℕ => (a n) ^ 2 / n))
    {d : ℝ} (hd : 0 < d) {X : ℝ → ℝ} (hX : ∀ᶠ T in atTop, 0 < X T) :
    Tendsto (fun T : ℝ => (∑' n, mpTerm a (X T) n) / (d * X T * Real.log T))
      atTop (𝓝 0) := by
  let E := ∑' n : ℕ, (a n) ^ 2 / n
  have h0 : Tendsto (fun T : ℝ => E / d / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' _ _ h0
  · filter_upwards [hX, eventually_gt_atTop (1 : ℝ)] with T hT h1
    exact div_nonneg (tsum_nonneg (mpTerm_nonneg a hT))
      (mul_nonneg (mul_pos hd hT).le (Real.log_pos h1).le)
  · filter_upwards [hX, eventually_gt_atTop (1 : ℝ)] with T hT h1
    have hlog := Real.log_pos h1
    apply le_trans (div_le_div_of_nonneg_right (mpMass_bound h hT)
      (show 0 ≤ d * X T * Real.log T by positivity))
    change X T * E / (d * X T * Real.log T) ≤ E / d / Real.log T
    rw [mul_comm (X T) E, ← div_div, mul_div_mul_right _ _ hT.ne']

/-- A vanishing Murty–Perelli remainder and finite energy exclude every
positive limiting slope, in particular θ for 0 < θ < 1/d. -/
theorem no_positive_slope {a : ℕ → ℝ} (h : Summable (fun n : ℕ => (a n) ^ 2 / n))
    {d : ℝ} (hd : 0 < d) {X : ℝ → ℝ} (hX : ∀ᶠ T in atTop, 0 < X T)
    {D : ℝ → ℝ}
    (hMP : Tendsto (fun T : ℝ =>
      D T - (∑' n, mpTerm a (X T) n) / (d * X T * Real.log T)) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) : ¬ Tendsto D atTop (𝓝 θ) := by
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [sub_add_cancel, add_zero] using hMP.add (mpMain_zero h hd hX)
  exact fun hlim => hθ.ne (tendsto_nhds_unique hD hlim)

end FSZSelberg

end

/-!
# Testing the small-frequency law with logarithmic square summability

See FSZ, arXiv:0805.2745v3, Conjecture 10 and A. Perelli, A survey of
the Selberg class of L-functions, II, Proposition 7.1. For n ≥ 2 put
u(n) = log n and b(n) = |Λ_F(n)|² / (n (log n)²). At X = exp(k+1)
the sample below, multiplied by b(n), is the n-th summand of
Ψ(X) / (X (log X)²). The prime part of summability of b is precisely the
condition in Gu–Iskander, hexagon:2612.02573v5, Theorem 11.1.
External analytic estimates enter only as explicit hypotheses.
-/

noncomputable section
namespace FSZSelberg

open Real Finset Filter Topology

private def primitiveExp (t : ℝ) := if t ≤ 0 then exp t else 2 - exp (-t)

private theorem primitiveExp_mem (t : ℝ) : 0 ≤ primitiveExp t ∧ primitiveExp t ≤ 2 := by
  unfold primitiveExp
  split
  · next ht => constructor <;> linarith [exp_pos t, exp_le_one_iff.mpr ht]
  · next ht =>
    have hp := exp_le_one_iff.mpr (show -t ≤ 0 by linarith)
    constructor <;> linarith [exp_pos (-t)]

private theorem primitiveExp_step (t : ℝ) :
    exp (-|t|) ≤ 2 * (primitiveExp (t + 1) - primitiveExp t) := by
  have he : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
  unfold primitiveExp
  by_cases h : t ≤ 0
  · rw [if_pos h, abs_of_nonpos h, neg_neg]
    by_cases h' : t + 1 ≤ 0
    · rw [if_pos h', exp_add]
      nlinarith [add_one_le_exp (1 : ℝ), exp_pos t]
    · rw [if_neg h']
      have h₀ := exp_le_one_iff.mpr h
      have h₁ := exp_le_one_iff.mpr (show -(t + 1) ≤ 0 by linarith)
      have hh : exp t * exp (-(t + 1)) = exp (-1) := by rw [← exp_add, show t + -(t + 1) = -1 by ring]
      nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)]
  · rw [if_neg h, if_neg (show ¬ t + 1 ≤ 0 by linarith), abs_of_pos (lt_of_not_ge h),
        show -(t + 1) = -t + -1 by ring, exp_add]
    nlinarith [exp_pos (-t)]

/-- The weighted sample at log X = k+1 for a coefficient with log index u. -/
def logSample (u : ℝ) (k : ℕ) : ℝ :=
  (u / ((k : ℝ) + 1)) ^ 2 * exp (-2 * |((k : ℝ) + 1) - u|)

private theorem logSample_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    logSample u k ≤ 4 * exp (-|((k : ℝ) + 1) - u|) := by
  let x := (k : ℝ) + 1
  let r := |x - u|
  have hx : 1 ≤ x := by unfold x; simp
  have hp : 0 < x := by linarith
  have hr : 0 ≤ r := abs_nonneg _
  have h₁ : u / x ≤ 2 * exp (r / 2) := by
    apply le_trans (b := 1 + r)
    · rw [div_le_iff₀ hp]
      have ht : -(x - u) ≤ r := neg_le_abs _
      nlinarith [mul_nonneg hr (sub_nonneg.mpr hx)]
    · linarith [add_one_le_exp (r / 2)]
  calc
    logSample u k ≤ (2 * exp (r / 2)) ^ 2 * exp (-2 * r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hu hp.le) h₁ 2) (exp_pos _).le
    _ = 4 * exp (-r) := by
      rw [mul_pow, sq (exp _), ← exp_add, mul_assoc, ← exp_add]
      ring_nf

theorem logSample_sum {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    ∑ k ∈ range m, logSample u k ≤ 16 := by
  let F (k : ℕ) := primitiveExp (((k : ℝ) + 1) - u)
  calc
    _ ≤ ∑ k ∈ range m, 8 * (F (k + 1) - F k) := by
      apply sum_le_sum
      intro k _
      have eq : F (k + 1) = primitiveExp (((k : ℝ) + 1) - u + 1) := by
        unfold F
        push_cast
        congr 1
        ring
      rw [eq]
      unfold F
      linarith [logSample_le hu k, primitiveExp_step (((k : ℝ) + 1) - u)]
    _ = 8 * (F m - F 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ 16 := by
      have hm : F m ≤ 2 := (primitiveExp_mem _).2
      have hz : 0 ≤ F 0 := (primitiveExp_mem _).1
      linarith

theorem summable_samples {ι : Type*} {b u : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ i, 0 ≤ u i) (hs : Summable b) :
    Summable (fun k : ℕ => ∑' i, b i * logSample (u i) k) := by
  let f (p : ι × ℕ) := b p.1 * logSample (u p.1) p.2
  have hp : 0 ≤ f := by
    intro p
    exact mul_nonneg (hb _) (by unfold logSample; positivity)
  have hw (i : ι) (m : ℕ) : ∑ k ∈ range m, f (i,k) ≤ b i * 16 := by
    simp only [f, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (logSample_sum (hu i) m) (hb i)
  have hprod : Summable f := by
    refine (summable_prod_of_nonneg hp).2 ⟨fun i =>
      summable_of_sum_range_le (fun k => hp (i,k)) (hw i), ?_⟩
    exact Summable.of_nonneg_of_le (fun i => tsum_nonneg fun k => hp (i,k))
      (fun i => Real.tsum_le_of_sum_range_le (fun k => hp (i,k)) (hw i)) (hs.mul_right 16)
  exact ((summable_prod_of_nonneg (f := fun p : ℕ × ι => f p.swap)
    (fun p => hp p.swap)).1 hprod.prod_symm).2

/-- The diagonal cannot have Ψ(X)/(X log X) → 1, even on X = exp(k+1). -/
theorem no_unit_limit {ι : Type*} {b u : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ i, 0 ≤ u i) (hs : Summable b) :
    ¬ Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ∑' i, b i * logSample (u i) k)
      atTop (𝓝 1) := by
  intro ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) / 2 < 1)))
  have hdiv : ¬ Summable (fun i : ℕ => 1 / ((i : ℝ) + 1)) :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)).2
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  apply hdiv
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_nat_add_iff N).2 ((summable_samples hb hu hs).mul_left 2))
  intro n
  have hh : (1 : ℝ) / 2 < (((n + N : ℕ) : ℝ) + 1) * (∑' i, b i * logSample (u i) (n + N)) :=
    hN _ (by omega)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end FSZSelberg

end

noncomputable section
namespace FSZSelberg

open Real Filter Topology

/-- Coefficient mass after removing the square of the logarithm. -/
def logMass (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (a n) ^ 2 / ((n : ℝ) * log (n : ℝ) ^ 2)

theorem sample_eq_mpTerm (a : ℕ → ℝ) (ha : a 1 = 0) (k n : ℕ) :
    logMass a n * logSample (log n) k =
      mpTerm a (exp ((k : ℝ) + 1)) n / (exp ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) := by
  let t := (k : ℝ) + 1
  have ht : 0 < t := by unfold t; positivity
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [logMass, mpTerm, (exp_pos ((k : ℝ) + 1)).le]
  by_cases ho : n = 1
  · simp [ho, logMass, ha, mpTerm]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := log_pos (show 1 < (n : ℝ) by exact_mod_cast (show 1 < n by omega))
  change a n ^ 2 / ((n : ℝ) * log (n : ℝ) ^ 2) * ((log n / t) ^ 2 * exp (-2 * |t - log n|)) =
    mpTerm a (exp t) n / (exp t * t ^ 2)
  unfold mpTerm
  split
  · next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr ((log_le_iff_le_exp hn').mpr h)),
      show -2 * (t - log n) = (log n - t) + (log n - t) by ring,
      exp_add, exp_sub, exp_log hn']
    field_simp
  · next h =>
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ((log_le_iff_le_exp hn').not.mpr h))),
      show -2 * -(t - log n) = (t - log n) + (t - log n) by ring,
      exp_add, exp_sub, exp_log hn']
    field_simp

/-- The actual weighted diagonal with a summable logarithmic mass cannot have
the predicted limit. The obstruction is already visible at exp(k+1). -/
theorem no_mp_diagonal {a : ℕ → ℝ} (ha : a 1 = 0) (hs : Summable (logMass a)) :
    ¬ Tendsto (fun k : ℕ => (∑' n, mpTerm a (exp ((k : ℝ) + 1)) n) /
      (exp ((k : ℝ) + 1) * ((k : ℝ) + 1))) atTop (𝓝 1) := by
  have hl : ∀ n : ℕ, 0 ≤ log (n : ℝ) := by
    intro n
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hb : ∀ n, 0 ≤ logMass a n := by intro n; unfold logMass; positivity
  intro h
  apply no_unit_limit hb hl hs
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp_rw [sample_eq_mpTerm a ha]
  rw [tsum_div_const]
  field_simp

end FSZSelberg

end

noncomputable section
namespace FSZSelberg
open Real ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- Euler parameters bounded by one give |Λ_F(n)| ≤ d Λ(n).
Thus only the first powers need a summability assumption. -/
theorem summable_logMass {a : ℕ → ℝ} {d : ℝ} (h : ∀ n, |a n| ≤ d * vonMangoldt n)
    (hp : Summable (fun p : Nat.Primes => logMass a p)) : Summable (logMass a) := by
  have hlog : 0 < Real.log 2 := log_pos (by norm_num)
  have cmp (n : ℕ) : logMass a n ≤ d ^ 2 / Real.log 2 * (vonMangoldt n / n) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [logMass]
    by_cases he : n = 1
    · simp [he, logMass]
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hl := log_le_log (by norm_num : (0 : ℝ) < 2) hn₂
    have hl' := hlog.trans_le hl
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hh : Real.log 2 * (vonMangoldt n) ^ 2 ≤ vonMangoldt n * (Real.log n) ^ 2 := by
      rw [sq, ← mul_assoc, mul_comm (Real.log 2 * vonMangoldt n) (vonMangoldt n), sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hl vonMangoldt_le_log hΛ hl'.le) hΛ
    calc
      _ ≤ (d * vonMangoldt n) ^ 2 / ((n : ℝ) * Real.log (n : ℝ) ^ 2) := by
        unfold logMass
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h n) 2
      _ = d ^ 2 / Real.log 2 * (Real.log 2 * (vonMangoldt n) ^ 2 / (Real.log n) ^ 2 / n) := by
        field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 hh) hn'.le) (by positivity)
  have hs : Summable ({n : ℕ | n.Prime}.indicator (logMass a)) :=
    (summable_subtype_iff_indicator (s := {n : ℕ | n.Prime})).mp hp
  have hr := (summable_residueClass_non_primes_div (0 : ZMod 1)).mul_left (d ^ 2 / Real.log 2)
  refine Summable.of_nonneg_of_le (fun n => by unfold logMass; positivity) ?_ (hs.add hr)
  intro n
  by_cases hn : n.Prime
  · simp [hn]
  · have he : residueClass (0 : ZMod 1) n = vonMangoldt n :=
      Set.indicator_of_mem (show n ∈ {i : ℕ | (i : ZMod 1) = 0} from Subsingleton.elim _ _) _
    simpa [hn, he] using cmp n

theorem no_prime_diagonal {a : ℕ → ℝ} {d : ℝ} (h : ∀ n, |a n| ≤ d * vonMangoldt n)
    (hp : Summable (fun p : Nat.Primes => logMass a p)) :
    ¬ Filter.Tendsto (fun k : ℕ => (∑' n, mpTerm a (exp ((k : ℝ) + 1)) n) /
      (exp ((k : ℝ) + 1) * ((k : ℝ) + 1))) Filter.atTop (nhds 1) := by
  have h1 := h 1
  rw [vonMangoldt_apply_one, mul_zero, abs_nonpos_iff] at h1
  exact no_mp_diagonal h1 (summable_logMass h hp)
end FSZSelberg

end

noncomputable section
namespace FSZSelberg
open Real ArithmeticFunction Filter Topology

/-- If a positive-band Murty–Perelli asymptotic is available, the FSZ slope
forces divergence of the prime sum. No uniformity in θ is needed. -/
theorem slope_forces_divergence {a : ℕ → ℝ} {θ d : ℝ}
    (hd : 0 < d) (hθ : 0 < θ) (h : ∀ n, |a n| ≤ d * vonMangoldt n)
    {D : ℝ → ℝ}
    (hMP : Tendsto (fun T : ℝ =>
      D T - (∑' n, mpTerm a (T ^ (θ * d)) n) / (d * T ^ (θ * d) * Real.log T)) atTop (𝓝 0))
    (hD : Tendsto D atTop (𝓝 θ)) :
    ¬ Summable (fun p : Nat.Primes => logMass a p) := by
  intro hp
  apply no_prime_diagonal h hp
  let T (k : ℕ) := exp (((k : ℝ) + 1) / (θ * d))
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht : Tendsto T atTop atTop :=
    tendsto_exp_atTop.comp (hnat.atTop_div_const (mul_pos hθ hd))
  have hs := ((hD.sub hMP).div_const θ).comp ht
  rw [sub_zero, div_self hθ.ne'] at hs
  refine hs.congr' (Eventually.of_forall fun k => ?_)
  have hpow : (T k) ^ (θ * d) = exp ((k : ℝ) + 1) := by
    unfold T
    rw [rpow_def_of_pos (exp_pos _), log_exp, div_mul_cancel₀ _ (mul_pos hθ hd).ne']
  simp only [Function.comp_apply, sub_sub_cancel, hpow]
  unfold T
  rw [log_exp]
  field_simp

end FSZSelberg

end
