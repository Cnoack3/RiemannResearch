import RiemannResearch.Analysis.ActualFixedFrequencyLandau
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.ActualZeroFixedStripConcentration
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjectionRate
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Mixed square and cube frequencies on a shift-two row

Source: user-provided square–cube proposal and Mixed paper 4712.
The frequencies are the logarithms of the powers divided by their
exponents. The prime modulus 2 is included in the full sieve. Only the
small-modulus lower bound uses Dirichlet GRH.
-/
noncomputable section
open Filter Finset Zeta23 ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.SquareCubeMass
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer CalibratedTwins

private theorem large {X n : ℕ} (_hX : 3 ≤ X) (hn : n ∈ block X) :
    (1 : ℝ) < n := by
  have hl := (mem_Ioc.mp hn).1
  exact_mod_cast (show 1 < n from lt_trans (show 1 < X by omega) hl)

private theorem log_id {p q : ℕ} (hp : (1 : ℝ) < p) (hq : (1 : ℝ) < q)
    (h : Real.log p = Real.log q) : p = q := by
  have he := congrArg Real.exp h
  rw [Real.exp_log (by linarith : (0 : ℝ) < p),Real.exp_log (by linarith : (0 : ℝ) < q)] at he
  exact_mod_cast he

private theorem single (u : ℝ) :
    Tendsto (fun T : ℝ => ordinateSum T u / (Ncount 0 T : ℂ)) atTop
      (𝓝 (if u = 0 then 1 else 0)) := by
  by_cases hu : u = 0
  · rw [if_pos hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_count_pos] with T ht
    have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp [hu,ordinateSum_zero,hn]
  rw [if_neg hu]
  have hE : Tendsto (fun T : ℝ => horizontalEnergy T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    simpa only [show 1+1 = (2 : ℕ) by decide, displacementMoment_two] using
      tendsto_displacementMoment 1
  have hs := fixedStrip_of_relativeEnergy_tendsto_zero hE
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · simpa [ordinateSum_neg] using
      (tendsto_ordinate_div_count_of_pos (neg_pos.mpr hneg) hs).star
  · exact tendsto_ordinate_div_count_of_pos hpos hs

def amp (n : ℕ) : ℂ := Real.sqrt (Λ n)

def mixed (X : ℕ) (w : ℕ → ℕ → ℂ) (h t : ℝ) :=
  ∑ n ∈ block X, ∑ m ∈ block X,
    w (n^3) (m^2) * amp n * amp m *
    (phase (Real.log ((n : ℝ)^3) / 3) (t+h) * star (phase (Real.log ((m : ℝ)^2) / 2) t))

def sample (X : ℕ) (w : ℕ → ℕ → ℂ) (h T : ℝ) :=
  average T (fun ρ => mixed X w h ρ.im)

def coeff (w : ℕ → ℕ → ℂ) (h : ℝ) (n m : ℕ) : ℂ :=
  w (n^3) (m^2) * amp n * amp m * phase (Real.log n) h

def spectrum (X : ℕ) (w : ℕ → ℕ → ℂ) (h : ℝ) : ℂ :=
  ∑ n ∈ block X, w (n^3) (n^2) * (Λ n : ℂ) * phase (Real.log n) h

theorem expansion (X : ℕ) (w : ℕ → ℕ → ℂ) (h T : ℝ) :
    sample X w h T = ∑ n ∈ block X, ∑ m ∈ block X, coeff w h n m *
      (ordinateSum T (Real.log n - Real.log m) / (Ncount 0 T : ℂ)) := by
  have e (t : ℝ) : mixed X w h t = ∑ n ∈ block X, ∑ m ∈ block X,
      coeff w h n m * phase (Real.log n - Real.log m) t := by
    unfold mixed coeff
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    have he : phase (Real.log n) (t+h) = phase (Real.log n) h * phase (Real.log n) t := by
      unfold phase
      rw [add_comm t h,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    rw [Real.log_pow,Real.log_pow,
      show ((3 : ℕ) : ℝ) * Real.log n / 3 = Real.log n by push_cast; ring,
      show ((2 : ℕ) : ℝ) * Real.log m / 2 = Real.log m by push_cast; ring,he,phase_sub]
    ring
  unfold sample average ordinateSum ActualZeroOrdinate.sum
  simp only [e,Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm,Finset.sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun ρ _ => ?_
  ring

theorem actual_limit {X : ℕ} (hx : 3 ≤ X) (w : ℕ → ℕ → ℂ) (h : ℝ) :
    Tendsto (sample X w h) atTop (𝓝 (spectrum X w h)) := by
  have he : spectrum X w h = ∑ n ∈ block X, ∑ m ∈ block X, coeff w h n m *
      (if Real.log n - Real.log m = 0 then 1 else 0) := by
    refine sum_congr rfl fun n hn => ?_
    rw [sum_eq_single_of_mem n hn]
    · have ha : amp n * amp n = (Λ n : ℂ) := by
        unfold amp
        rw [← Complex.ofReal_mul,Real.mul_self_sqrt vonMangoldt_nonneg]
      simp only [coeff,sub_self,if_true,mul_one]
      rw [mul_assoc (w _ _) (amp n),ha]
    · intro m hm hmn
      have hne : Real.log n - Real.log m ≠ 0 := fun h0 =>
        hmn (log_id (large hx hn) (large hx hm) (sub_eq_zero.mp h0)).symm
      rw [if_neg hne,mul_zero]
  rw [he,show sample X w h = _ from funext (expansion X w h)]
  refine tendsto_finsetSum _ fun n _ => tendsto_finsetSum _ fun m _ => ?_
  exact tendsto_const_nhds.mul (single _)

def gate (q a b : ℕ) : ℂ := if (a + 2*b).Coprime q then 1 else 0

def mass (X q : ℕ) : ℝ :=
  ∑ n ∈ block X, if (n^3 + 2*n^2).Coprime q then Λ n else 0

theorem mass_limit {X : ℕ} (hx : 3 ≤ X) (q : ℕ) :
    Tendsto (sample X (gate q) 0) atTop (𝓝 (mass X q : ℂ)) := by
  have he : spectrum X (gate q) 0 = (mass X q : ℂ) := by
    unfold spectrum mass
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold gate
    split_ifs <;> simp [phase]
  rw [← he]
  exact actual_limit hx _ _

theorem gate_iff (n q : ℕ) :
    (n^3 + 2*n^2).Coprime q ↔ n.Coprime q ∧ (n+2).Coprime q := by
  rw [show n^3 + 2*n^2 = n*n*(n+2) by ring]
  simp [Nat.coprime_mul_iff_left]

def characterWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℕ) : ℂ :=
  χ a * star (χ b)

theorem orientation {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    characterWeight χ (n^3) (n^2) = χ n := by
  simp only [characterWeight,Nat.cast_pow,map_pow,star_pow]
  by_cases h : IsUnit (n : ZMod q)
  · have hu : ‖χ n‖ = 1 := χ.unit_norm_eq_one h.unit
    have he : χ n * star (χ n) = 1 := by
      change χ n * (starRingEnd ℂ) (χ n) = 1
      rw [Complex.mul_conj,← Complex.sq_norm,hu]
      norm_num
    calc
      _ = χ n * (χ n * star (χ n))^2 := by ring
      _ = χ n := by rw [he,one_pow,mul_one]
  · rw [χ.map_nonunit h]
    simp

theorem character_limit {X q : ℕ} (hx : 3 ≤ X)
    (χ : DirichletCharacter ℂ q) (h : ℝ) :
    Tendsto (sample X (characterWeight χ) h) atTop
      (𝓝 (∑ n ∈ block X, χ n * (Λ n : ℂ) * phase (Real.log n) h)) := by
  simpa only [spectrum,orientation] using actual_limit hx (characterWeight χ) h

/-- This product includes 2. -/
def modulus (y : ℕ) : ℕ := ∏ p ∈ (range (y+1)).filter Nat.Prime, p

def full (X : ℕ) : ℕ := modulus (Nat.sqrt (2*X+2))

theorem coprime_iff (n y : ℕ) :
    n.Coprime (modulus y) ↔ ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ n := by
  rw [modulus,Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hy
    exact hp.coprime_iff_not_dvd.mp
      (h p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)).symm
  · intro h p hp
    obtain ⟨hl,hp⟩ := mem_filter.mp hp
    exact (hp.coprime_iff_not_dvd.mpr (h p hp (Nat.le_of_lt_succ (mem_range.mp hl)))).symm

private theorem trial {X n : ℕ} (hx : 3 ≤ X) (hl : X < n) (hu : n ≤ 2 * X + 2) :
    n.Coprime (full X) ↔ n.Prime := by
  rw [full,coprime_iff]
  constructor
  · intro h
    by_contra hn
    exact h n.minFac (Nat.minFac_prime (by omega))
      (Nat.le_sqrt.mpr (by rw [← sq]; exact (Nat.minFac_sq_le_self (by omega) hn).trans hu))
      (Nat.minFac_dvd n)
  · intro hn p hp hy hd
    have he := of_not_not (fun hne : p ≠ n =>
      hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hn).mpr hne) hd)
    have hle := Nat.le_sqrt.mp hy
    subst p
    nlinarith

theorem full_gate {X n : ℕ} (hx : 3 ≤ X) (hn : n ∈ block X) :
    (n^3 + 2*n^2).Coprime (full X) ↔ n.Prime ∧ (n+2).Prime := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  rw [gate_iff, trial hx hl (by omega),trial hx (show X < n+2 by omega) (by omega)]

def twinsIn (X : ℕ) := (block X).filter (fun n => n.Prime ∧ (n+2).Prime)

theorem full_mass {X : ℕ} (hx : 3 ≤ X) :
    mass X (full X) = ∑ n ∈ twinsIn X, Real.log n := by
  unfold mass twinsIn
  rw [sum_filter]
  refine sum_congr rfl fun n hn => ?_
  by_cases h : n.Prime ∧ (n+2).Prime
  · rw [if_pos ((full_gate hx hn).mpr h),if_pos h,vonMangoldt_apply_prime h.1]
  · rw [if_neg (mt (full_gate hx hn).mp h),if_neg h]

theorem full_pos {X : ℕ} (hx : 3 ≤ X) :
    0 < mass X (full X) ↔ 0 < count (block X) := by
  rw [full_mass hx]
  change _ ↔ 0 < (twinsIn X).card
  rw [card_pos]
  constructor
  · intro h
    by_contra ha
    simp [not_nonempty_iff_eq_empty.mp ha] at h
  · intro h
    exact sum_pos (fun n hn => Real.log_pos (large hx (mem_filter.mp hn).1)) h

theorem full_iff :
    (∃ᶠ X : ℕ in atTop, 0 < mass X (full X)) ↔ Twins := by
  rw [← count_iff block_covers]
  constructor
  · intro h
    exact (h.and_eventually (eventually_ge_atTop 3)).mono fun X hx => (full_pos hx.2).mp hx.1
  · intro h
    exact (h.and_eventually (eventually_ge_atTop 3)).mono fun X hx => (full_pos hx.2).mpr hx.1

open PrimorialProjection
open RiemannResearch.NumberTheory.GRHProgressions

open Classical in
def good (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter (fun a => IsUnit a ∧ IsUnit (a+2))

theorem good_nonempty (q : ℕ) [NeZero q] : (good q).Nonempty := by
  classical
  refine ⟨-1,mem_filter.mpr ⟨mem_univ _,isUnit_one.neg,?_⟩⟩
  rw [show (-1:ZMod q) + 2 = 1 by ring]
  exact isUnit_one

theorem residue_split (X q : ℕ) [NeZero q] :
    mass X q = ∑ a ∈ good q, ∑ n ∈ fiber X q a, Λ n := by
  classical
  unfold mass
  rw [← total X q,good,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have hg (n : ℕ) (hn : n ∈ fiber X q a) :
      (n^3 + 2*n^2).Coprime q ↔ IsUnit a ∧ IsUnit (a+2) := by
    have he : (n : ZMod q) = a := (mem_filter.mp hn).2
    rw [gate_iff,← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,
      Nat.cast_add,Nat.cast_ofNat,he]
  split
  · next h => exact sum_congr rfl fun n hn => if_pos ((hg n hn).mpr h)
  · next h => exact sum_eq_zero fun n hn => if_neg (mt (hg n hn).mp h)

theorem mass_estimate (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q], 2 ≤ X →
      |mass X q - (good q).card * ((X : ℝ) / q.totient)| ≤
        (good q).card * progressionBudget C X q := by
  classical
  obtain ⟨C,hC,h⟩ := both_AP_of_GRH grh
  refine ⟨C,hC,?_⟩
  intro X q inst hx
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [residue_split,← nsmul_eq_mul,← sum_const,← sum_sub_distrib,
      ← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  have hu : IsUnit a := (mem_filter.mp ha).2.1
  have he := (h X q hx).1 a
  rw [add_zero,profile,if_pos hu,← mul_div_assoc,div_mul_cancel₀ _ hq] at he
  exact he

def primeMass (X q : ℕ) : ℝ :=
  ∑ n ∈ block X, if (n^3+2*n^2).Coprime q ∧ n.Prime then Λ n else 0

theorem prime_error (X q : ℕ) :
    0 ≤ mass X q - primeMass X q ∧
    mass X q - primeMass X q ≤ Chebyshev.psi (2*X : ℕ) - Chebyshev.theta (2*X : ℕ) := by
  rw [mass,primeMass,← sum_sub_distrib,Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast,
    sum_filter,← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun n _ => ?_
    by_cases hc : (n^3+2*n^2).Coprime q
    · rw [if_pos hc]
      split
      · exact sub_nonneg.mpr le_rfl
      · rw [sub_zero]; exact vonMangoldt_nonneg
    · rw [if_neg hc,if_neg (fun h => hc h.1),sub_zero]
  · refine le_trans (b := ∑ n ∈ block X, (Λ n - if n.Prime then Real.log n else 0))
      (sum_le_sum fun n _ => ?_) (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · by_cases hp : n.Prime
      · simp [hp,vonMangoldt_apply_prime hp]
      · simp only [hp,and_false,if_false,sub_zero]
        split
        · exact le_rfl
        · exact vonMangoldt_nonneg
    · intro n hn
      exact mem_Ioc.mpr ⟨(Nat.zero_le X).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
    · intro n _ _
      by_cases hp : n.Prime
      · simp [hp,vonMangoldt_apply_prime hp]
      · simp [hp,vonMangoldt_nonneg]

private theorem upper {X q : ℕ} [NeZero q] {C : ℝ} (hc : 0 < C)
    (hx : 6 ≤ X) (hl : 1 ≤ Real.log X) (hq : q ≤ X) :
    progressionBudget C X q ≤ (36*C+3) * (Real.sqrt X * Real.log X ^ 2) := by
  have hx' : (6 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have hqx : (q : ℝ) ≤ X := by exact_mod_cast hq
  have ht : 1 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  have hx0 : (0 : ℝ) < X := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hbig : (3 : ℝ)*X ≤ 6*(q : ℝ)*X := by gcongr; linarith
  have hj : 0 ≤ Real.log (3*(X : ℝ)) := Real.log_nonneg (by linarith)
  have hlt := Real.log_le_log (by positivity) hbig
  have hu : Real.log (6*(q : ℝ)*X) ≤ 3 * Real.log X := by
    have hi : 6*(q : ℝ)*X ≤ (X : ℝ)^3 := by rw [pow_succ, sq]; gcongr
    have hi' := Real.log_le_log (by positivity) hi
    rw [Real.log_pow] at hi'
    norm_num at hi'
    exact hi'
  have hs : Real.log (6*(q : ℝ)*X)^2 ≤ 9 * Real.log X ^ 2 :=
    (pow_le_pow_left₀ (hj.trans hlt) hu 2).trans (le_of_eq (by ring))
  have hr : Real.log X ≤ Real.sqrt X * Real.log X ^ 2 :=
    le_trans (by nlinarith : Real.log X ≤ Real.log X ^ 2)
      (le_mul_of_one_le_left (sq_nonneg _) ht)
  unfold progressionBudget
  linarith only [mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 4*C*Real.sqrt X by positivity), hlt, hu, hr]

/-- Prime starts alone suffice for the lower bound at every small modulus.
The condition is on the whole modulus, not the maximum sieving prime. -/
theorem small_moduli (grh : Goldbach.GRH) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
      q ≤ X → A * ((q : ℝ) * envelope 2 X) ≤ 1 →
      (good q).card * ((X : ℝ) / q.totient) / 2 ≤ primeMass X q := by
  obtain ⟨C,hC,h⟩ := mass_estimate grh
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := 36*C+3+2 * |D|
  have ha : 0 < A := by unfold A; positivity
  refine ⟨2*A, by positivity, ?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (6 : ℕ),
    ht.eventually (eventually_ge_atTop (1 : ℝ))] with X hx hl
  change 1 ≤ Real.log X at hl
  intro q inst hq hsmall
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : (1 : ℝ) ≤ (good q).card := by
    exact_mod_cast (show 1 ≤ (good q).card from card_pos.mpr (good_nonempty q))
  let R := Real.sqrt X * Real.log X ^ 2
  have hR : 0 ≤ R := by unfold R; positivity
  have hr : Real.sqrt X ≤ R :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (by nlinarith)
  have hs : 2 * (A * R) ≤ (X : ℝ) / q.totient := by
    apply (le_div_iff₀ hp).mpr
    have hle : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (A * R))).trans ?_
    change 2*A*((q : ℝ)*(R / X)) ≤ 1 at hsmall
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hx0] at hsmall
    linarith only [hsmall]
  have hd : mass X q - primeMass X q ≤ (good q).card * (2*|D| * R) := by
    refine (prime_error X q).2.trans ((hD _).trans ?_)
    have hsq : Real.sqrt ((↑(2*X : ℕ)) : ℝ) ≤ 2*Real.sqrt X := by
      apply (Real.sqrt_le_iff).mpr
      push_cast
      exact ⟨by positivity,by nlinarith [Real.sq_sqrt hx0.le]⟩
    calc
      _ ≤ |D| * (2*Real.sqrt X) :=
        mul_le_mul (le_abs_self _) hsq (Real.sqrt_nonneg _) (abs_nonneg _)
      _ ≤ |D| * (2*R) := by gcongr
      _ = 2*|D| * R := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hc
  have hm := (abs_le.mp (h X q (by omega))).1
  have hg := mul_le_mul_of_nonneg_left (upper hC hx hl hq)
    (Nat.cast_nonneg (α := ℝ) (good q).card)
  have hb := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (good q).card)
  unfold A R at hb
  unfold R at hd
  linarith only [hg,hd,hm,hb]

theorem quarter_positive (grh : Goldbach.GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q^4 ≤ X →
      0 < primeMass X q ∧ 0 < mass X q := by
  obtain ⟨A,hA,h⟩ := small_moduli grh
  filter_upwards [eventually_ge_atTop (1 : ℕ),h,
    uniform_decay 2 (show 0 < 1/A by positivity)] with X hx hX hd
  intro q inst hq
  have hle : q ≤ X :=
    (show q ≤ q^4 by simpa using
      (pow_le_pow_right₀ (show 1 ≤ q from NeZero.pos q) (by decide : 1 ≤ (4 : ℕ)))).trans hq
  have hs := (lt_div_iff₀ hA).mp (hd q hq)
  rw [mul_comm] at hs
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have hc := card_pos.mpr (good_nonempty q)
  have hpos : 0 < primeMass X q := lt_of_lt_of_le (by positivity) (hX q hle hs.le)
  exact ⟨hpos,hpos.trans_le (sub_nonneg.mp (prime_error X q).1)⟩

/-- Omit just one local test from the full modulus. -/
def withoutTest (X r : ℕ) : ℕ :=
  ∏ p ∈ (range (Nat.sqrt (2*X+2) + 1)).filter (fun p => p.Prime ∧ p ≠ r), p

theorem omit_iff (n X r : ℕ) :
    n.Coprime (withoutTest X r) ↔
      ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt (2*X+2) → p ≠ r → ¬p ∣ n := by
  rw [withoutTest,Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hy hne
    exact hp.coprime_iff_not_dvd.mp
      (h p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hne⟩)).symm
  · intro h p hp
    obtain ⟨hl,hp,hne⟩ := mem_filter.mp hp
    exact (hp.coprime_iff_not_dvd.mpr
      (h p hp (Nat.le_of_lt_succ (mem_range.mp hl)) hne)).symm

/-- Two different omissions have exactly the full support in common. -/
theorem overlap {X a b n : ℕ} (hx : 3 ≤ X) (hn : n ∈ block X) (hab : a ≠ b) :
    (n^3+2*n^2).Coprime (withoutTest X a) ∧ (n^3+2*n^2).Coprime (withoutTest X b) ↔
    n.Prime ∧ (n+2).Prime := by
  rw [← full_gate hx hn,full,coprime_iff,omit_iff,omit_iff]
  constructor
  · rintro ⟨ha,hb⟩ p hp hy
    by_cases h : p = a
    · exact hb p hp hy (fun hpb => hab (h.symm.trans hpb))
    · exact ha p hp hy h
  · intro h
    exact ⟨fun p hp hy _ => h p hp hy,fun p hp hy _ => h p hp hy⟩

private theorem witness {X q p : ℕ} (hp : p.Prime) (hm : p ∈ block X)
    (hc : (p ^ 3 + 2 * p ^ 2).Coprime q) : 0 < primeMass X q := by
  unfold primeMass
  refine sum_pos' (fun n _ => ?_) ⟨p,hm,?_⟩
  · split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  · rw [if_pos ⟨hc,hp⟩,vonMangoldt_apply_prime hp]
    exact Real.log_pos (by exact_mod_cast hp.one_lt)

/-- A qualitative consequence of Chen's theorem with rough factors.
See Green and Tao, Restriction theory of the Selberg sieve, Thm. 6.1
(https://arxiv.org/abs/math/0405581). The input is explicit, not proved here. -/
def ChenInput : Prop := ∀ B : ℕ, ∃ p > B, p.Prime ∧
  ((p+2).Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ B < a ∧ a ≤ b ∧ p+2 = a*b)

/-- Choose X just large enough that p is in the block. Then at most
one distinct prime factor of a semiprime companion is tested. -/
theorem one_deletion (hc : ChenInput) (B : ℕ) :
    ∃ X > B, 0 < primeMass X (full X) ∨
      ∃ a > B, a.Prime ∧ a ≤ Nat.sqrt (2*X+2) ∧ 0 < primeMass X (withoutTest X a) := by
  obtain ⟨p,hl,hp,he⟩ := hc (2*B+6)
  let X := (p+1)/2
  have hx : 3 ≤ X := by unfold X; omega
  have hu : 2*X ≤ p+1 := by unfold X; omega
  have hmem : p ∈ block X := mem_Ioc.mpr (by unfold X; omega)
  refine ⟨X,by unfold X; omega,?_⟩
  rcases he with ht | ⟨a,b,ha,hb,hA,hab,hprod⟩
  · exact Or.inl (witness hp hmem ((full_gate hx hmem).mpr ⟨hp,ht⟩))
  right
  have hlo := (mem_Ioc.mp hmem).1
  have hhi := (mem_Ioc.mp hmem).2
  refine ⟨a,by omega,ha,Nat.le_sqrt.mpr (by nlinarith),witness hp hmem ?_⟩
  rw [gate_iff,omit_iff,omit_iff]
  constructor
  · intro r hr hy _
    exact (coprime_iff p _).mp ((trial hx hlo (by omega)).mpr hp) r hr hy
  · intro r hr hy hne
    rw [hprod]
    have hne' : r ≠ b := by
      intro heq
      subst r
      have hm := Nat.le_sqrt.mp hy
      have hg : a+1 ≤ b := by omega
      have hk := Nat.mul_le_mul_right b hg
      nlinarith only [hk,hm,hu,hprod,hb.two_le]
    exact hr.coprime_iff_not_dvd.mp ((Nat.coprime_mul_iff_right).mpr
      ⟨(Nat.coprime_primes hr ha).mpr hne,(Nat.coprime_primes hr hb).mpr hne'⟩)

/-- A single atom cannot stay in the same unit cell across a fixed
relative interval of dilations. This tests the direct use of the
hypothesis on dilations in OpenAI, The extended Riemann hypothesis
for Dedekind zeta functions (11 December 2026), Theorem 3.1.
The statement concerns a fixed label, not aggregate cancellation. -/
theorem dilation_bound {s t d : ℝ} {p : ℕ} (hd : 0 < d)
    (h : (1+d)*s ≤ t) (hs : |s*p - p| ≤ 1/2) (ht : |t*p - p| ≤ 1/2) :
    2 * (p : ℝ) * d ≤ 2 + d := by
  have h1 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) p)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 (by positivity : 0 ≤ 1+d)
  linarith only [h1,h2,(abs_le.mp ht).2]

theorem no_fixed_dilation {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ block X, ∀ s t : ℝ, (1+d)*s ≤ t →
      ¬ (|s*p - p| ≤ 1/2 ∧ |t*p - p| ≤ 1/2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2+d)/(2*d))
  filter_upwards [eventually_ge_atTop N] with X hx
  intro p hp s t h ht
  have he : (2+d)/(2*d) < (p : ℝ) := hN.trans_le
    (by exact_mod_cast (hx.trans (mem_Ioc.mp hp).1.le))
  have hb := dilation_bound (p := p) hd h ht.1 ht.2
  linarith only [hb,(div_lt_iff₀ (by positivity : 0 < 2*d)).mp he]

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expansion

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.actual_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_limit

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.mass_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_limit

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.gate_iff' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gate_iff

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.orientation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orientation

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.character_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms character_limit

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.coprime_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coprime_iff

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.full_gate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_gate

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.full_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_mass

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.full_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_pos

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.full_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_iff

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.good_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms good_nonempty

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.residue_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residue_split

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.mass_estimate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_estimate

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.prime_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_error

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.small_moduli' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_moduli

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.quarter_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_positive

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.omit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms omit_iff

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms overlap

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.one_deletion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_deletion

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.dilation_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dilation_bound

/-- info: 'RiemannResearch.Analysis.SquareCubeMass.no_fixed_dilation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_fixed_dilation

end RiemannResearch.Analysis.SquareCubeMass
