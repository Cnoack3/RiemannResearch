import RiemannResearch.Analysis.ShortDivisorGRH
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannResearch.RH.MertensPowerReciprocal
import RiemannResearch.NumberTheory.MobiusReciprocalSum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# The reciprocal Möbius convolution in the short divisor main term

Source: user-provided Euler factor argument. The signed identity is exact.
The estimate retains the ordinary Mertens bound and the weighted absolute
coefficient sum as visible inputs. See ShortDivisorGRH.md for their use.
-/

noncomputable section
open Finset ArithmeticFunction Filter
open scoped Topology
open RiemannResearch.NumberTheory.GRHProgressions
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.ShortDivisorConvolution
open ShortDivisorGRH RiemannResearch.RH.Pareto
open RiemannResearch.NumberTheory.PrimeNumberTheorem

def row : ArithmeticFunction ℝ where
  toFun n := if Odd n then (μ n : ℝ) / n.totient * n else 0
  map_zero' := by simp

def scale : ArithmeticFunction ℝ :=
  row * (↑(↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

def h (r : ℕ) := scale r / (r : ℝ)

theorem cancel : scale * (↑μ : ArithmeticFunction ℝ) = row := by
  unfold scale
  rw [mul_assoc, ← ArithmeticFunction.intCoe_mul, coe_zeta_mul_moebius]
  simp

theorem factor (n : ℕ) (hn : 0 < n) :
    (if Odd n then (μ n : ℝ) / n.totient else 0) =
      ∑ a ∈ n.divisorsAntidiagonal, h a.1 * ((μ a.2 : ℝ) / a.2) := by
  calc
    _ = row n / (n : ℝ) := by
      change _ = (if Odd n then (μ n : ℝ) / n.totient * n else 0) / (n : ℝ)
      split
      · rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
      · simp
    _ = _ := by
      rw [← cancel, ArithmeticFunction.mul_apply, sum_div]
      refine sum_congr rfl fun a ha => ?_
      have he := (Nat.mem_divisorsAntidiagonal.mp ha).1
      rw [ArithmeticFunction.intCoe_apply, ← he, Nat.cast_mul, h, div_mul_div_comm]

theorem hyperbola (D : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 D, ∑ a ∈ n.divisorsAntidiagonal, f a.1 a.2) =
      ∑ r ∈ Icc 1 D, ∑ m ∈ Icc 1 (D/r), f r m := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2.1,x.2.2⟩) (fun y => ⟨y.1*y.2,(y.1,y.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,r,m⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨_,hu⟩,he,hz⟩ := h
    have hr : 0 < r := Nat.pos_of_dvd_of_pos ⟨m,he.symm⟩ (Nat.pos_of_ne_zero hz)
    have hm : 0 < m := Nat.pos_of_dvd_of_pos ⟨r,by rw [mul_comm,he]⟩ (Nat.pos_of_ne_zero hz)
    exact ⟨⟨hr,(Nat.le_mul_of_pos_right r hm).trans (by rw [he]; exact hu)⟩,hm,
      (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm,he]; exact hu)⟩
  · rintro ⟨r,m⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hr,_⟩,hm,hu⟩ := h
    have hp : 0 < r*m := Nat.mul_pos hr hm
    exact ⟨⟨hp,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr).mp hu⟩,trivial,hp.ne'⟩
  · rintro ⟨n,r,m⟩ h
    have he := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    change r*m = n at he
    subst n
    rfl
  · intro y _
    rfl
  · intro x _
    rfl

theorem zeroth_convolution (D : ℕ) :
    zeroth D = ∑ r ∈ Icc 1 D, h r * mobiusReciprocalSum (D/r) := by
  rw [zeroth,moduli,sum_filter]
  simp only [mobiusReciprocalSum,mul_sum]
  rw [← hyperbola D (fun r m => h r * ((μ m : ℝ) / m))]
  exact sum_congr rfl fun n hn => factor n (mem_Icc.mp hn).1

theorem weighted_bound (s C : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) (hC : 0 ≤ C)
    (hM : ∀ t : ℕ, 0 < t → |M (t : ℝ)| ≤ C * (t : ℝ)^s) (D : ℕ) :
    ((D+1 : ℕ) : ℝ) ^ (1-s) * |zeroth D| ≤
      ((2 + 1/(1-s)) * C) * ∑ r ∈ Icc 1 D, |h r| * (2 * (r : ℝ)) ^ (1-s) := by
  have hs' : 0 < 1-s := sub_pos.mpr hs1
  rw [zeroth_convolution]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
  have hr0 : 0 < r := hr₁
  have hk : 0 < D/r := Nat.div_pos hr₂ hr0
  have hd : D+1 ≤ 2*r*(D/r) := by
    have h₁ := Nat.lt_div_mul_add (a := D) hr0
    have h₂ := Nat.le_mul_of_pos_left r hk
    rw [mul_assoc,mul_comm r]
    omega
  have hd' : ((D+1 : ℕ) : ℝ) ^ (1-s) ≤ (2*(r : ℝ)) ^ (1-s) * ((D/r : ℕ) : ℝ) ^ (1-s) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd) hs'.le
  have hm := mobiusReciprocalSum_le_of_M_nat_power s C hs hs1 hC hM (D/r) hk
  rw [abs_mul]
  refine (mul_le_mul hd' (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
    (by positivity) (by positivity)).trans ?_
  rw [show s-1 = -(1-s) by ring,Real.rpow_neg (by positivity)]
  have hk' : 0 < ((D/r : ℕ) : ℝ) ^ (1-s) := by positivity
  exact le_of_eq (by field_simp)

/-- Centered cutoff. Its step is a multiple of the signed zeroth moment. -/
def centered (n : ℕ) : ℝ := zeroth n * Real.log n - first n

theorem centered_step (n : ℕ) :
    centered (n+1) - centered n =
      zeroth n * (Real.log (n+1 : ℕ) - Real.log n) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  simp only [centered,zeroth,first,moduli,sum_filter,h,
    sum_insert (show n+1 ∉ Icc 1 n by simp)]
  by_cases ho : Odd (n+1) <;> simp only [ho,if_true,if_false] <;> ring

theorem log_step (b : ℝ) {n : ℕ} (hn : 0 < n) :
    b * (Real.log (n+1 : ℕ) - Real.log n) ≤
      ((n+1 : ℕ) : ℝ)^b / (n : ℝ)^b - 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hn'' : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div hn''.ne' hn'.ne', ← Real.log_rpow (by positivity),
    ← Real.div_rpow hn''.le hn'.le]
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem centered_tail {b K : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (hA : ∀ n : ℕ, ((n+1 : ℕ) : ℝ)^b * |zeroth n| ≤ K)
    {D : ℕ} (hd : 0 < D) {N : ℕ} (hn : D ≤ N) :
    |centered N - centered D| ≤ K / b / (D : ℝ)^b - K / b / (N : ℝ)^b := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hn := hd.trans_le h
    have h₀ : 0 < (n : ℝ)^b := by positivity
    have h₁ : 0 < ((n+1 : ℕ) : ℝ)^b := by positivity
    have hl : 0 ≤ Real.log (n+1 : ℕ) - Real.log n :=
      sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
    have ha : |zeroth n| ≤ K / ((n+1 : ℕ) : ℝ)^b :=
      (le_div_iff₀ h₁).mpr (by rw [mul_comm]; exact hA n)
    have he : |centered (n+1) - centered n| ≤
        K / b / (n : ℝ)^b - K / b / ((n+1 : ℕ) : ℝ)^b := by
      rw [centered_step, abs_mul, abs_of_nonneg hl]
      refine (mul_le_mul_of_nonneg_right ha hl).trans ?_
      have hlog : Real.log (n+1 : ℕ) - Real.log n ≤
          (((n+1 : ℕ) : ℝ)^b / (n : ℝ)^b - 1) / b :=
        (le_div_iff₀ hb).mpr (by rw [mul_comm]; exact log_step b hn)
      refine (mul_le_mul_of_nonneg_left hlog (div_nonneg hk h₁.le)).trans ?_
      exact le_of_eq (by field_simp)
    refine (abs_sub_le _ (centered n) _).trans ?_
    linarith only [he,ih]

theorem centered_bound {b K c : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (hA : ∀ n : ℕ, ((n+1 : ℕ) : ℝ)^b * |zeroth n| ≤ K)
    (hc : Tendsto centered atTop (𝓝 c)) {D : ℕ} (hd : 0 < D) :
    |centered D - c| ≤ K / b / (D : ℝ)^b := by
  rw [abs_sub_comm]
  refine le_of_tendsto (hc.sub (tendsto_const_nhds (x := centered D))).abs ?_
  filter_upwards [eventually_ge_atTop D] with n hn
  exact (centered_tail hb hk hA hd hn).trans (sub_le_self _ (by positivity))

theorem main_bound {b K c : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (hA : ∀ n : ℕ, ((n+1 : ℕ) : ℝ)^b * |zeroth n| ≤ K)
    (hc : Tendsto centered atTop (𝓝 c)) {X Y D : ℕ} (hd : 0 < D) (hx : D ≤ X) :
    |model X Y D - ((Y-X : ℕ) : ℝ) * c| ≤
      ((Y-X : ℕ) : ℝ) * (K / (D : ℝ)^b * weight D Y + K / b / (D : ℝ)^b) := by
  have ha : |zeroth D| ≤ K / (D : ℝ)^b := by
    apply (le_div_iff₀ (by positivity : 0 < (D : ℝ)^b)).mpr
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_succ D) hb.le) (abs_nonneg _)) (hA D)
  have he (z : ℝ) : ((Y-X : ℕ) : ℝ) * z = ∑ _n ∈ Ioc X Y, z := by
    rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
  rw [model_exact, he c, he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  have hdn : D ≤ n+2 := by have := (mem_Ioc.mp hn).1; omega
  have hw : 0 ≤ weight D n :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hdn))
  rw [show zeroth D * Real.log (n+2 : ℕ) - first D - c =
    zeroth D * weight D n + (centered D - c) by unfold weight centered; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (centered_bound hb hk hA hc hd))
  rw [abs_mul,abs_of_nonneg hw]
  exact mul_le_mul ha (weight_mono D (mem_Ioc.mp hn).2) hw (by positivity)

/-- The progression and logarithmic moment estimates combined. The three
analytic inputs beyond Dirichlet GRH are explicit in the type. -/
theorem short_estimate (grh : Goldbach.GRH) {s C H c : ℝ}
    (hs : 0 ≤ s) (hs1 : s < 1) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hM : ∀ t : ℕ, 0 < t → |M (t : ℝ)| ≤ C * (t : ℝ)^s)
    (hh : ∀ D : ℕ, (∑ r ∈ Icc 1 D, |h r| * (2 * (r : ℝ)) ^ (1-s)) ≤ H)
    (hc : Tendsto centered atTop (𝓝 c)) :
    ∃ G K : ℝ, 0 < G ∧ 0 ≤ K ∧ ∀ X Y D : ℕ, 2 ≤ X → X ≤ Y → 0 < D → D ≤ X →
      |small X Y D - ((Y-X : ℕ) : ℝ) * c| ≤
        D * (2 * Real.log (Y+2 : ℕ) * budget G Y D) +
        ((Y-X : ℕ) : ℝ) *
          (K / (D : ℝ)^(1-s) * weight D Y + K / (1-s) / (D : ℝ)^(1-s)) := by
  obtain ⟨G,hG,he⟩ := calibration_of_GRH grh
  have hb : 0 < 1-s := sub_pos.mpr hs1
  let K := (2 + 1/(1-s)) * C * H
  have hk : 0 ≤ K := by unfold K; positivity
  have ha (D : ℕ) : ((D+1 : ℕ) : ℝ)^(1-s) * |zeroth D| ≤ K :=
    (weighted_bound s C hs hs1 hC hM D).trans
      (mul_le_mul_of_nonneg_left (hh D) (by positivity))
  refine ⟨G,K,hG,hk,?_⟩
  intro X Y D hx hxy hd hdx
  exact (abs_sub_le _ (model X Y D) _).trans
    (add_le_add (he X Y D hx hxy hdx) (main_bound hb hk ha hc hd hdx))

#print axioms cancel
#print axioms factor
#print axioms hyperbola
#print axioms zeroth_convolution
#print axioms weighted_bound
#print axioms centered_step
#print axioms log_step
#print axioms centered_tail
#print axioms centered_bound
#print axioms main_bound
#print axioms short_estimate

run_cmd do
  for decl in [``cancel,
      ``factor,
      ``hyperbola,
      ``zeroth_convolution,
      ``weighted_bound,
      ``centered_step,
      ``log_step,
      ``centered_tail,
      ``centered_bound,
      ``main_bound,
      ``short_estimate] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.ShortDivisorConvolution
