import RiemannResearch.RH.NymanRationalPeriod
import RiemannResearch.RH.BurnolNymanHardyRange
import RiemannResearch.RH.NymanPrimeInteractions

/-!
# Two reciprocal generators with small jump energy and large physical energy

The coefficients have zero parameter-weighted sum. Their jumps at integer
sites have bounded reciprocal-square energy, but a constant physical value
persists throughout an interval whose reciprocal length grows with p.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- All integer jumps of a slope-zero perturbation supported at 1/p and 1/q.
The totalized zero-index term has weight zero. -/
theorem coprime_pair_jump_sum {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (a : ℝ) :
    HasSum (fun k : ℕ => (a * ((if p ∣ k then (p : ℝ) else 0) -
        (if q ∣ k then (q : ℝ) else 0))) ^ 2 / (k : ℝ) ^ 2)
      (a ^ 2 * jumpZeta * (2 - 2 / ((p : ℝ) * q))) := by
  have ind (m : ℕ) (hm : 0 < m) :=
    multiples_hasSum hm (f := fun _ => (1 : ℝ)) jumpZeta_sum (fun _ => rfl)
  have h := (((ind p hp).mul_left ((p : ℝ)^2)).add
    ((ind q hq).mul_left ((q : ℝ)^2))).sub
    ((ind (p*q) (Nat.mul_pos hp hq)).mul_left (2 * (p : ℝ) * q))
  have h' := h.mul_left (a^2)
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have value : a^2 * ((p : ℝ)^2 * (jumpZeta / (p : ℝ)^2) +
      (q : ℝ)^2 * (jumpZeta / (q : ℝ)^2) -
      2 * (p : ℝ) * q * (jumpZeta / ((↑(p*q) : ℝ)^2))) =
      a^2 * jumpZeta * (2 - 2/((p : ℝ)*q)) := by
    push_cast
    field_simp
    <;> ring
  rw [value] at h'
  apply h'.congr_fun
  intro k
  have eq : p*q ∣ k ↔ p ∣ k ∧ q ∣ k :=
    ⟨fun he => ⟨dvd_trans (dvd_mul_right p q) he, dvd_trans (dvd_mul_left q p) he⟩,
     fun he => hc.mul_dvd_of_dvd_of_dvd he.1 he.2⟩
  simp only [eq]
  by_cases h1 : p ∣ k <;> by_cases h2 : q ∣ k <;> simp [h1, h2] <;> ring

/-- Physical squared error on the first interval where only the smaller
denominator has jumped. No primality or coprimality enters this estimate. -/
theorem separated_pair_physical_lower {p q : ℕ} (hp : 1 < p) (hpq : 2*p ≤ q)
    (a : ℝ) :
    (1 + a * p)^2 / (2 * p) ≤
      ‖unitVector - (((a * p : ℝ) : ℂ) • generator (1 / (p : ℝ)) -
        ((a * q : ℝ) : ℂ) • generator (1 / (q : ℝ)))‖ ^ 2 := by
  let s : Finset Bool := {false, true}
  let x (j : Bool) : ℝ := if j then 1/(q : ℝ) else 1/(p : ℝ)
  let c (j : Bool) : ℂ := if j then -((a * q : ℝ) : ℂ) else ((a * p : ℝ) : ℂ)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have sep : 2*(p : ℝ) ≤ q := by exact_mod_cast hpq
  have hs : Ioo (p : ℝ) (2*p) ⊆ Ici (1:ℝ) := by
    intro u hu
    exact le_trans (show (1:ℝ) ≤ p by exact_mod_cast hp.le) hu.1.le
  have constant (u : ℝ) (hu : u ∈ Ioo (p : ℝ) (2*p)) :
      reciprocalTrialLoss s x c u = (1+a*p)^2 := by
    have fp : ⌊1/(p : ℝ)*u⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      rw [show 1/(p : ℝ)*u = u/p by ring]
      simp only [Int.cast_one]
      exact ⟨(one_le_div hp').2 hu.1.le, (div_lt_iff₀ hp').2 (by linarith [hu.2])⟩
    have fq : ⌊1/(q : ℝ)*u⌋ = 0 := by
      apply Int.floor_eq_zero_iff.mpr
      rw [show 1/(q : ℝ)*u = u/q by ring]
      exact ⟨div_nonneg (hp'.trans hu.1).le hq'.le, (div_lt_one hq').2 (hu.2.trans_le sep)⟩
    simp only [reciprocalTrialLoss, s, Finset.sum_insert (by decide : false ∉ ({true}:Finset Bool)),
      Finset.sum_singleton, x, c, Bool.false_eq_true, if_false, if_true, fp, fq,
      Int.cast_zero, Int.cast_one, sub_zero]
    have e : (1 : ℂ) - (((a*(p : ℝ) : ℝ) : ℂ) * ((1/(p:ℝ)*⌊u⌋-1 : ℝ) : ℂ) +
        -((a*(q : ℝ) : ℝ) : ℂ) * ((1/(q:ℝ)*⌊u⌋ : ℝ) : ℂ)) = ((1+a*p : ℝ) : ℂ) := by
      push_cast
      field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp'.ne',
        show (q : ℂ) ≠ 0 by exact_mod_cast hq'.ne'] <;> ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have two := reciprocalTrial_full_integral s x c
  have lower := setIntegral_mono_set two.2
    (ae_of_all _ (fun u => (div_nonneg (sq_nonneg _) (sq_nonneg _) :
      0 ≤ reciprocalTrialLoss s x c u / u^2))) (ae_of_all _ hs)
  have val : (∫ u in Ioo (p:ℝ) (2*p), reciprocalTrialLoss s x c u / u^2) =
      (1+a*p)^2 / (2*p) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu =>
      show reciprocalTrialLoss s x c u / u^2 = (1+a*p)^2 * (1/u^2) by rw [constant u hu]; ring),
      integral_const_mul, ← integral_Icc_eq_integral_Ioo]
    have v := Zeta23.MV.Adm.integral_inv_sq_Icc (a := (p:ℝ)) (b := 2*p) (c := 0)
      (by linarith) (Or.inl hp')
    simp only [sub_zero] at v
    simp only [one_div] at v ⊢
    rw [v]
    field_simp <;> ring
  have eq := finiteTrialResidual_norm_sq_eq_integral s c x
  change _ = ∫ t in Ioc (0:ℝ) 1, ‖1 - ∑ i ∈ s, c i * generatorFunction (x i) t‖^2 at eq
  rw [two.1] at eq
  change (∫ u in Ioo (p:ℝ) (2*p), reciprocalTrialLoss s x c u / u^2) ≤ _ at lower
  rw [val, ← eq] at lower
  simpa [s, c, x, sub_eq_add_neg] using lower

open RiemannResearch.RH.Burnol.Volterra.NymanRange
open Filter Topology

/-- A two-reciprocal perturbation is exactly a rescaled generator at the
ratio of its denominators. This equality measures its full physical norm. -/
theorem reciprocal_pair_norm_sq {p q : ℝ} (hp : 1 ≤ p) (hlt : p < q) :
    ‖(p : ℂ) • generator (1/p) - (q : ℂ) • generator (1/q)‖^2 / p =
      ‖generator (p/q)‖^2 / (p/q)^2 := by
  have hp0 : 0 < p := by linarith
  have hq0 := hp0.trans hlt
  have ha : p/q ∈ Ioo (0:ℝ) 1 := ⟨div_pos hp0 hq0, (div_lt_one hq0).2 hlt⟩
  have hb : 1/p ∈ Ioc (0:ℝ) 1 := ⟨by positivity, (div_le_one hp0).2 hp⟩
  have d := dilation_generator ha hb
  rw [show p/q*(1/p)=1/q by field_simp] at d
  have eq : (p : ℂ) • generator (1/p) - (q : ℂ) • generator (1/q) =
      -(q : ℂ) • dilation (1/p) hb (generator (p/q)) := by
    rw [d, smul_sub, smul_smul, show -(q : ℂ) * ((p / q : ℝ) : ℂ) = -(p : ℂ) by
      push_cast; field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq0.ne']]
    simp [neg_smul, sub_eq_add_neg, add_comm]
  rw [eq, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0,
    norm_dilation, mul_pow, mul_pow, Real.sq_sqrt hb.1.le]
  field_simp
  <;> ring

/-- Stability of the exact normalized energy as the denominator ratio tends to
an interior parameter. No rate assumption on either denominator is needed. -/
theorem reciprocal_pair_norm_limit {p q : ℕ → ℝ} {r : ℝ}
    (hr : r ≠ 0) (hp : ∀ᶠ n in atTop, 1 ≤ p n ∧ p n < q n)
    (hl : Tendsto (fun n => p n / q n) atTop (𝓝 r)) :
    Tendsto (fun n => ‖(p n : ℂ) • generator (1/p n) -
      (q n : ℂ) • generator (1/q n)‖^2 / p n) atTop (𝓝 (‖generator r‖^2 / r^2)) := by
  apply Tendsto.congr' _ ((((continuousAt_generator hr).tendsto.comp hl).norm.pow 2).div
    (hl.pow 2) (pow_ne_zero 2 hr))
  filter_upwards [hp] with n hn
  exact (reciprocal_pair_norm_sq hn.1 hn.2).symm

/-- An explicit coprime sequence with vanishing jump energy and divergent
affine physical error. Both inequalities concern the same coefficients. -/
theorem coprime_pair_separation (n : ℕ) (hn : 2 ≤ n) :
    let p := n^4
    let q := 2*p+1
    let a := 1 / (n : ℝ)
    (∑' k : ℕ, (a * ((if p ∣ k then (p : ℝ) else 0) -
      (if q ∣ k then (q : ℝ) else 0)))^2 / (k : ℝ)^2) ≤ 2*jumpZeta/(n : ℝ)^2 ∧
      (n : ℝ)^2/2 ≤ ‖unitVector - (((a * p : ℝ) : ℂ) • generator (1 / (p : ℝ)) -
        ((a * q : ℝ) : ℂ) • generator (1 / (q : ℝ)))‖ ^ 2 := by
  intro p q a
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hp : 1 < p := one_lt_pow₀ (by omega : 1 < n) (by decide : (4 : ℕ) ≠ 0)
  have hq : 0 < q := by dsimp [q]; omega
  have hc : p.Coprime q := by
    have hd := Nat.dvd_sub (Nat.gcd_dvd_right p q)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left p q) 2 : Nat.gcd p q ∣ 2*p)
    have h1 : q - 2*p = 1 := by dsimp [q]; omega
    exact Nat.dvd_one.mp (h1 ▸ hd)
  constructor
  · rw [(coprime_pair_jump_sum (by omega : 0 < p) hq hc a).tsum_eq]
    have z : 0 ≤ jumpZeta := tsum_nonneg fun k => div_nonneg zero_le_one (sq_nonneg (k : ℝ))
    have le : 2 - 2 / ((p : ℝ)*q) ≤ 2 := sub_le_self _ (by positivity)
    calc
      _ ≤ a^2 * jumpZeta * 2 := mul_le_mul_of_nonneg_left le (mul_nonneg (sq_nonneg _) z)
      _ = _ := by dsimp [a]; ring
  · apply le_trans _ (separated_pair_physical_lower hp (by dsimp [q]; omega) a)
    dsimp [p, a]
    push_cast
    apply (le_div_iff₀ (by positivity)).2
    field_simp
    nlinarith only [show 0 ≤ (n : ℝ)^3 by positivity]

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.coprime_pair_jump_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coprime_pair_jump_sum

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.separated_pair_physical_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms separated_pair_physical_lower

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.reciprocal_pair_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_pair_norm_sq

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.reciprocal_pair_norm_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_pair_norm_limit

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.coprime_pair_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coprime_pair_separation

end RiemannResearch.RH.Burnol.ContinuousNyman
