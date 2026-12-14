import RiemannResearch.Analysis.FZResonantPrimitive
import RiemannResearch.Analysis.FZLowerEnvelope
import RiemannResearch.Analysis.ActualUniformRationalLandau
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Resonant circle scales, including the sharp star constant
Ford–Zaharescu, https://arxiv.org/abs/math/0405459, (1.10), Theorem 4,
Conjecture A and Corollary 6. The profile, its sharp norm and lower
envelope do not require RH. The AC upper-bound premise is explicit.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

open scoped ComplexConjugate

def scale (p a q : ℕ) := a * Real.log p / (2*Real.pi*q)
def radius (p a : ℕ) := (Real.sqrt ((p : ℝ)^a))⁻¹
def amplitude (p q : ℕ) := Real.log p / (2*Real.pi^2*q)
def resonant (p a q : ℕ) := bias (amplitude p q) (radius p a) q

theorem scale_pos {p a q : ℕ} (hp : p.Prime) (ha : 0 < a) (hq : 0 < q) :
    0 < scale p a q := by
  have := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  unfold scale
  positivity

theorem radius_mem {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    0 ≤ radius p a ∧ radius p a < 1 := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h := one_lt_pow₀ hp' ha.ne'
  have h1 : 1 < Real.sqrt ((p : ℝ)^a) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one h
  exact ⟨by unfold radius; positivity,inv_lt_one_of_one_lt₀ h1⟩

theorem amp_pos {p q : ℕ} (hp : p.Prime) (hq : 0 < q) : 0 < amplitude p q := by
  have := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  unfold amplitude
  positivity

theorem omega_pos {α : ℝ} (ha : 0 < α) {n : ℕ} (hn : 0 < n) :
    0 < omega α n := by unfold omega; positivity

theorem log_forces_dvd {p a q n m : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) (hn : 0 < n)
    (he : omega (scale p a q) n = Real.log m) : q ∣ n := by
  have ht := omega_pos (scale_pos hp ha hq) hn
  have hm : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega] at he
    simp at he
    linarith
  have hw : (m : ℝ)^q = (p : ℝ)^(a*n) := by
    have hp0 := hp.pos
    apply Real.strictMonoOn_log.injOn (by exact Set.mem_Ioi.mpr (by positivity))
      (by exact Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow,Real.log_pow,← he,omega,scale]
    push_cast
    field_simp
  have hw' : m^q = p^(a*n) := by exact_mod_cast hw
  have hz := congrArg (fun t : ℕ => t.factorization p) hw'
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,
    mul_one] at hz
  exact hc.symm.dvd_of_dvd_mul_left ⟨_,hz.symm⟩

theorem main_log {m : ℕ} (hm : 1 < m) :
    positiveMain (Real.log (m : ℝ)) =
    -(ArithmeticFunction.vonMangoldt m / (2 * Real.pi * Real.sqrt m)) := by
  have he := positiveMain_limit (Real.log_pos (show 1 < (m : ℝ) by exact_mod_cast hm))
  have hx := tendsto_centeredRationalOrdinate_div (n:=m) (m:=1) (by omega) le_rfl
  simp only [centeredRationalOrdinate,if_neg hm.ne',Nat.cast_one,div_one,rationalFMZMain,
    if_pos hm,rationalLandauMain_eq_vonMangoldt_div_sqrt le_rfl hm,one_dvd, if_true,
    Nat.div_one,sub_zero] at hx
  exact_mod_cast tendsto_nhds_unique he hx

theorem main_mul {p a q j : ℕ} (hp : p.Prime) (ha : 0 < a) (hq : 0 < q)
    (hj : 0 < j) :
    -mainMode (omega (scale p a q) ((j : ℤ)*q)) =
      ((Real.pi * q * amplitude p q * radius p a ^ j : ℝ) : ℂ) := by
  have hn : 0 < omega (scale p a q) ((j : ℤ)*q) := by
    have := scale_pos hp ha hq
    unfold omega
    positivity
  have he : omega (scale p a q) ((j : ℤ)*q) = Real.log ((p^(a*j) : ℕ) : ℝ) := by
    rw [omega,scale,Nat.cast_pow,Real.log_pow]
    push_cast
    field_simp
  have haj : 0 < a*j := by positivity
  have hm := one_lt_pow₀ hp.one_lt haj.ne'
  rw [mainMode,orient,if_neg hn.ne',if_pos hn,abs_of_pos hn,he,main_log hm,
    ArithmeticFunction.vonMangoldt_apply_pow haj.ne',ArithmeticFunction.vonMangoldt_apply_prime hp,
    Complex.ofReal_neg,neg_neg]
  congr 1
  rw [amplitude,radius,Nat.cast_pow,pow_mul]
  have hs : Real.sqrt (((p : ℝ)^a)^j) = (Real.sqrt ((p : ℝ)^a))^j := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),pow_right_comm (Real.sqrt ((p:ℝ)^a)) j 2,
      Real.sq_sqrt (by positivity)]
  rw [hs,inv_pow]
  have hp0 := hp.pos
  field_simp

theorem mode_pos {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) {n : ℕ} (hn : 0 < n) :
    rate n * pair (resonant p a q) (wave n) = -mainMode (omega (scale p a q) n) := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  by_cases hd : q ∣ n
  · obtain ⟨j,rfl⟩ := hd
    have hj : 0 < j := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    rw [mul_comm q j,Nat.cast_mul,resonant,bias_mode_mul hr hl _ hq hj,
      main_mul hp ha hq hj]
  · have hm : ¬∃ m : ℕ, omega (scale p a q) n = Real.log m :=
      fun ⟨m,he⟩ => hd (log_forces_dvd hp ha hq hc hn he)
    have ho := omega_pos (scale_pos hp ha hq) hn
    rw [resonant,bias_mode_miss hr hl _ hq hn hd,mul_zero,mainMode,orient,
      if_neg ho.ne',if_pos ho,abs_of_pos ho,positiveMain,dif_neg hm]
    simp


theorem of_positive {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Continuous G)
    (hm : ∀ n : ℕ, 0 < n →
      rate n * pair G (wave n) = -mainMode (omega α n)) : Profile α G := by
  refine ⟨hg,fun n hn => ?_⟩
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨j,rfl⟩ := Int.exists_eq_neg_ofNat h.le
    have hj : 0 < j := by omega
    have ho := omega_pos ha hj
    have hp : pair G (wave (-(j : ℤ))) = conj (pair G (wave j)) := by
      rw [pair,pair,← integral_conj]
      have he (n : ℤ) (y : ℝ) : wave (-n) y = conj (wave n y) := by simp [wave]
      simp only [he,map_mul,Complex.conj_ofReal]
    have hf : rate (-(j : ℤ)) = conj (rate j) := by
      simp [rate,map_ofNat]
    rw [hf,hp,← map_mul,hm _ hj,map_neg]
    have ha' : omega α (-(j : ℤ)) = -omega α j := by simp [omega]
    rw [ha']
    simp [mainMode,orient,ho,ho.ne']
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    exact hm j (by omega)

theorem prime_profile {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) : Profile (scale p a q) (resonant p a q) := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  exact of_positive (scale_pos hp ha hq) (smooth_bias hr hl _ _).continuous
    (fun _ hn => mode_pos hp ha hq hc hn)

def Nonresonant (α : ℝ) : Prop :=
  ∀ n m : ℕ, 0 < n → IsPrimePow m → omega α n ≠ Real.log m

theorem flat_profile {α : ℝ} (ha : 0 < α) (hn : Nonresonant α) :
    Profile α (fun _ => 0) := by
  apply of_positive ha continuous_const
  intro n hj
  have h := omega_pos ha hj
  have hh : positiveMain (omega α n) = 0 := by
    by_cases he : ∃ m : ℕ, omega α n = Real.log m
    · obtain ⟨m,hm⟩ := he
      have hm' : 1 < m := by
        by_contra! hle
        interval_cases m <;> simp at hm <;> linarith
      rw [hm,main_log hm',ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        (fun hpp => hn n m hj hpp hm)]
      simp
    · rw [positiveMain,dif_neg he]
  simp [pair,mainMode,orient,h,h.ne',abs_of_pos h,hh]

theorem prime_smooth {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (q : ℕ) :
    ContDiff ℝ 1 (resonant p a q) :=
  smooth_bias (radius_mem hp ha).1 (radius_mem hp ha).2 _ _

theorem prime_ends {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (q : ℕ) :
    resonant p a q 0 = 0 ∧ resonant p a q 1 = 0 := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  have hz := bias_zero hr hl (amplitude p q) q
  exact ⟨hz, by simpa [hz,resonant] using bias_odd hr hl (amplitude p q) q 0⟩

theorem prime_ac {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) {C : ℝ}
    (hs : ∀ᶠ T : ℝ in atTop, starD (scale p a q) T ≤ C / Real.log T)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading (scale p a q) T f) atTop
      (𝓝 (∫ x, (↑(deriv (resonant p a q) x : ℝ) : ℂ) * f x ∂unitMeasure)) :=
  ford_zaharescu_four (scale_pos hp ha hq) (prime_profile hp ha hq hc)
    (prime_smooth hp ha q).contDiffOn.absolutelyContinuousOnInterval
    (prime_ends hp ha q).1 (prime_ends hp ha q).2 hs hf he

theorem flat_ac {α C : ℝ} (ha : 0 < α) (hn : Nonresonant α)
    (hs : ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop (𝓝 0) := by
  simpa using ford_zaharescu_four ha (flat_profile ha hn)
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    rfl rfl hs hf he

theorem prime_lp_lower {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) {s : ℝ} (hs : 1 ≤ s)
    {b : ℝ} (hb : b < moment s (resonant p a q) ^ (1 / s : ℝ)) :
    ∀ᶠ T : ℝ in atTop, b < moment s (M (scale p a q) T) ^ (1 / s : ℝ) :=
  lp_lower (scale_pos hp ha hq) (prime_profile hp ha hq hc)
    (prime_ends hp ha q).1 (prime_ends hp ha q).2
    (bias_odd (radius_mem hp ha).1 (radius_mem hp ha).2 _ _) hs hb

def sharpConstant (p a q : ℕ) :=
  Real.log p / (Real.pi*q) * Real.arcsin (radius p a)

theorem sharp_identity {p a q : ℕ} (hq : 0 < q) :
    sharpConstant p a q =
      2*Real.pi * (amplitude p q * Real.arcsin (radius p a)) := by
  unfold sharpConstant amplitude
  field_simp

theorem prime_star_lower {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) {b : ℝ} (hb : b < sharpConstant p a q) :
    ∀ᶠ T : ℝ in atTop, b < Real.log T * starD (scale p a q) T := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  obtain ⟨y,hy,he⟩ := bias_attained hr hl (amp_pos hp hq).le hq
  rw [sharp_identity hq,← he] at hb
  exact scaled_star_lower (scale_pos hp ha hq) (prime_profile hp ha hq hc)
    (prime_ends hp ha q).1 (prime_ends hp ha q).2 (bias_odd hr hl _ _) hy hb

#print axioms prime_star_lower
#print axioms prime_lp_lower
#print axioms prime_ac
#print axioms flat_ac

end RiemannResearch.Analysis.FZInterval
