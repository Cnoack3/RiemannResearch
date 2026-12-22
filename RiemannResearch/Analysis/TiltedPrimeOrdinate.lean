import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.GallagherEulerTail
import RiemannResearch.Analysis.PrimeTupleCountLaws
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A tilted sinc energy on actual prime and ordinate tuples

The sine convention and leave-one-out FMZ rows are those of UnifiedPrimeOrdinate.
The local factors are those of PrimeTupleCountLaws and GallagherEulerTail.
The two opposite tilts are at the **same** bandwidth. The bound on their maximum
is open even with RH and Dirichlet GRH as inputs.
The sine-kernel convention follows Arias de Reyna and Rodgers, Conjecture 1,
https://arxiv.org/abs/2311.13441. The rooted form is discussed in the catalog.
See THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md for the scope and sources.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open UnifiedPrimeOrdinate CalibratedTwins PrimeTupleCountLaws

section Energy
variable {ι : Type*} [Fintype ι]

/-- The arguments u are dimensionless exponents, one per labelled occurrence. -/
def pair (y u : ι → ℝ) (R : ℝ) (i j : ι) : ℝ :=
  sincSquared R (y i - y j) * Real.exp ((u i + u j) / 2)

def energy (y u : ι → ℝ) (R : ℝ) := ∑ i, ∑ j, pair y u R i j

open scoped Classical in
def remainder (y u : ι → ℝ) (R : ℝ) :=
  ∑ i, ((Real.exp (u i) - (1 + u i)) +
    ∑ j ∈ (univ : Finset ι).erase i, pair y u R i j)

theorem energy_exact (y u : ι → ℝ) (R : ℝ) :
    energy y u R = (Fintype.card ι : ℝ) + ∑ i, u i + remainder y u R := by
  classical
  have he (i : ι) : pair y u R i i = Real.exp (u i) := by
    rw [pair, sub_self, sincSquared_zero, one_mul, add_self_div_two]
  have hc : (Fintype.card ι : ℝ) = ∑ _i : ι, (1:ℝ) := by simp
  rw [energy, remainder, hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_erase_add _ _ (mem_univ i), he]
  ring

theorem remainder_nonneg (y u : ι → ℝ) (R : ℝ) : 0 ≤ remainder y u R := by
  classical
  refine sum_nonneg fun i _ => add_nonneg (sub_nonneg.mpr ?_) (sum_nonneg fun j _ => ?_)
  · rw [add_comm]
    exact Real.add_one_le_exp _
  · exact mul_nonneg (sincSquared_nonneg _ _) (Real.exp_pos _).le

/-- Opposite tilts cannot hide even one collision. -/
theorem two_sinc_le (y u : ι → ℝ) (R : ℝ) :
    2 * sincEnergy y R ≤ energy y u R + energy y (-u) R := by
  unfold energy sincEnergy kernelEnergy
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [pair, pair, ← mul_add, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sincSquared_nonneg _ _)
  simp only [Pi.neg_apply]
  linarith [Real.add_one_le_exp ((u i + u j) / 2),
    Real.add_one_le_exp ((-u i + -u j) / 2)]

/-- A finite consequence with the absolute threshold two, independently of any
moment, sign or size bound on the marked observable. -/
theorem extract {y u : ι → ℝ} {R : ℝ}
    (h : max (energy y u R) (energy y (-u) R) < (Fintype.card ι : ℝ) + 2) :
    Function.Injective y ∧ |∑ i, u i| < 2 := by
  obtain ⟨hp, hm⟩ := max_lt_iff.mp h
  constructor
  · apply sinc_certificate y R
    linarith [two_sinc_le y u R]
  · rw [energy_exact] at hp hm
    simp only [Pi.neg_apply, sum_neg_distrib] at hm
    exact abs_lt.mpr ⟨by linarith [remainder_nonneg y (-u) R],
      by linarith [remainder_nonneg y u R]⟩
end Energy

/-- Positive offsets. Offset one denotes the anchor, so {1,3} denotes h = 2. -/
def actual (D : Finset ℕ) (X : ℕ) :=
  (Ioc X (2*X)).filter fun n => ∀ d ∈ D, (n + (d-1)).Prime

def scale (D : Finset ℕ) (X : ℕ) : ℝ := (Real.log X)^D.card / X

def rate (D : Finset ℕ) (X : ℕ) : ℝ := scale D X * (actual D X).card

def HardyLittlewood (D : Finset ℕ) :=
  Tendsto (rate D) atTop (𝓝 (tupleSingularSeries D))

open scoped Classical in
/-- Columns at proper prime powers are suppressed explicitly. -/
def column (T y : ℝ) (m : ℕ) := if Valid m then row T y m else 0

theorem column_limit {m : ℕ} (hm : 1 < m) (y : ℝ → ℝ) :
    Tendsto (fun T => column T (y T) m) atTop (𝓝 (indicator m)) := by
  classical
  by_cases hv : Valid m
  · simpa only [column, if_pos hv] using row_limit hv y
  · have hp : ¬ m.Prime := fun h => hv ⟨hm, fun _ => h⟩
    simp only [column, if_neg hv, indicator, if_neg hp]
    exact tendsto_const_nhds

def signal (D : Finset ℕ) (X : ℕ) (T y : ℝ) : ℝ :=
  scale D X * ∑ n ∈ Ioc X (2*X), ∏ d ∈ D, column T y (n + (d-1))

theorem indicator_prod (D : Finset ℕ) (n : ℕ) :
    ∏ d ∈ D, indicator (n + (d-1)) =
      if ∀ d ∈ D, (n + (d-1)).Prime then (1:ℝ) else 0 := by
  split
  · next h => exact prod_eq_one fun d hd => if_pos (h d hd)
  · next h =>
      push Not at h
      obtain ⟨d,hd,hp⟩ := h
      exact prod_eq_zero hd (if_neg hp)

theorem signal_limit (D : Finset ℕ) {X : ℕ} (hx : 1 ≤ X) (y : ℝ → ℝ) :
    Tendsto (fun T => signal D X T (y T)) atTop (𝓝 (rate D X)) := by
  have h : Tendsto (fun T => ∑ n ∈ Ioc X (2*X), ∏ d ∈ D, column T (y T) (n+(d-1)))
      atTop (𝓝 (∑ n ∈ Ioc X (2*X), ∏ d ∈ D, indicator (n+(d-1)))) := by
    refine tendsto_finsetSum _ fun n hn => tendsto_finsetProd _ fun d _ => ?_
    have := (mem_Ioc.mp hn).1
    exact column_limit (by omega) y
  simp_rw [indicator_prod] at h
  simpa only [signal, rate, actual, Finset.sum_boole] using h.const_mul (scale D X)

theorem uniform_signal (D : Finset ℕ) {X : ℕ} (hx : 1 ≤ X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, |signal D X T y - rate D X| < ε := by
  classical
  by_contra! h
  let y (T : ℝ) := if hex : ∃ z, ε ≤ |signal D X T z - rate D X|
    then Classical.choose hex else 0
  obtain ⟨T,⟨z,hz⟩,ht⟩ := (h.and_eventually
    ((Metric.tendsto_nhds.mp (signal_limit D hx y)) ε he)).exists
  have hex : ∃ a, ε ≤ |signal D X T a - rate D X| := ⟨z,hz⟩
  rw [Real.dist_eq, show y T = Classical.choose hex from dif_pos hex] at ht
  exact (not_le_of_gt ht) (Classical.choose_spec hex)

open scoped Classical in
/-- Add a unit at the root to the whole incident tuple statistic. -/
def response (p : Probe) (T : ℝ) (i : Copies T) : ℝ :=
  1 + ∑ v ∈ (tuples p T).filter (fun v => v 0 = i), test p T v

theorem response_nonneg (p : Probe) (T : ℝ) (i : Copies T) : 0 ≤ response p T i :=
  add_nonneg zero_le_one (sum_nonneg fun _ _ => p.positive _)

theorem response_sum (p : Probe) (T : ℝ) :
    ∑ i, response p T i = (Ncount 0 T : ℝ) + ∑ v ∈ tuples p T, test p T v := by
  classical
  unfold response
  rw [sum_add_distrib]
  simp only [sum_const, card_univ, card_copies, nsmul_eq_mul, mul_one]
  exact congrArg ((Ncount 0 T : ℝ) + ·) (sum_fiberwise (tuples p T) (fun v => v 0) (test p T))

def moment (D : Finset ℕ) (X : ℕ) (p : Probe) (T : ℝ) :=
  (∑ i, signal D X T (copyOrdinate T i) * response p T i) / (Ncount 0 T : ℝ)

def model (D : Finset ℕ) (p : Probe) := tupleSingularSeries D * (1 + target p)

def tilt (D : Finset ℕ) (X : ℕ) (p : Probe) (b T : ℝ) (i : Copies T) :=
  b * (signal D X T (copyOrdinate T i) * response p T i - model D p) / (Ncount 0 T : ℝ)

theorem tilt_sum (D : Finset ℕ) (X : ℕ) (p : Probe) (b : ℝ)
    {T : ℝ} (hn : 0 < Ncount 0 T) :
    ∑ i, tilt D X p b T i = b * (moment D X p T - model D p) := by
  have hn' : (Ncount 0 T : ℝ) ≠ 0 := by positivity
  unfold tilt moment
  rw [← sum_div, ← mul_sum, sum_sub_distrib, sum_const, card_univ, card_copies, nsmul_eq_mul]
  field_simp

/-- Finite transfer with no upper bound on a local tuple count. -/
theorem transfer_error {D : Finset ℕ} {X : ℕ} (p : Probe) {T ε : ℝ}
    (hn : 0 < Ncount 0 T) (h : ∀ y : ℝ, |signal D X T y - rate D X| < ε) :
    |moment D X p T - rate D X * (1 + bulk p T)| ≤ ε * (1 + bulk p T) := by
  have hn' : (Ncount 0 T : ℝ) ≠ 0 := by positivity
  have e : 1 + bulk p T = (∑ i, response p T i) / (Ncount 0 T : ℝ) := by
    rw [response_sum, add_div, div_self hn', bulk]
  rw [e, moment, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < Ncount 0 T)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (response_nonneg p T i)]
  exact mul_le_mul_of_nonneg_right (h _).le (response_nonneg p T i)

/-- One two-sided frequency test, expressed as a one-sided bound on the maximum.
No count, collision count or unmarked correlation occurs as a hypothesis. -/
def Bound (D : Finset ℕ) : Prop :=
  ∀ p : Probe, ∀ b : ℝ, 0 < b → ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
    ∃ R : ℝ, 0 < R ∧
      max (energy (copyOrdinate T) (tilt D X p b T) R)
          (energy (copyOrdinate T) (-(tilt D X p b T)) R) < (Ncount 0 T : ℝ) + 2

theorem bound_effect {D : Finset ℕ} (h : Bound D) (p : Probe) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      Function.Injective (copyOrdinate T) ∧ |moment D X p T - model D p| < ε := by
  filter_upwards [h p (2/ε) (by positivity)] with X hX
  filter_upwards [hX, eventually_count_pos] with T hT hn
  obtain ⟨R,_,hr⟩ := hT
  rw [← card_copies] at hr
  obtain ⟨hi,hsmall⟩ := extract hr
  rw [tilt_sum _ _ _ _ hn, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2/ε),
    div_mul_eq_mul_div, div_lt_iff₀ he] at hsmall
  exact ⟨hi, by linarith⟩

theorem simple_of_bound {D : Finset ℕ} (h : Bound D) :
    ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  suffices hcrit : ∀ T : ℝ, ∀ ρ ∈ cutoff T, ρ.re = 1/2 ∧ zeroMult ρ = 1 from
    (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp hcrit).2
  intro H ρ hρ
  obtain ⟨X,hX⟩ := (bound_effect h silent zero_lt_one).exists
  obtain ⟨T, ⟨hi,_⟩,ht⟩ := (hX.and (eventually_ge_atTop H)).exists
  obtain ⟨hz,hp,hH⟩ := mem_cutoff.mp hρ
  exact (copyOrdinate_injective_iff T).mp hi ρ (mem_cutoff.mpr ⟨hz,hp,hH.trans ht⟩)

theorem silent_bulk (T : ℝ) : bulk silent T = 0 := by
  simp [bulk, test, silent]

theorem silent_target : target silent = 0 := by
  have hz (x : Fin silent.k → ℝ) : silent.f x = 0 := rfl
  simp only [target, hz, zero_mul, MeasureTheory.integral_zero]

theorem hl_of_bound {D : Finset ℕ} (h : Bound D) : HardyLittlewood D := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε / 2 := half_pos he
  filter_upwards [bound_effect h silent he', eventually_ge_atTop 1] with X hX hx
  obtain ⟨T,⟨_,hm⟩,hn,hs⟩ := (hX.and
    (eventually_count_pos.and (uniform_signal D hx he'))).exists
  have hq := transfer_error silent hn hs
  rw [silent_bulk, add_zero, mul_one, mul_one] at hq
  rw [model, silent_target, add_zero, mul_one] at hm
  rw [Real.dist_eq]
  have ha := abs_sub_le (rate D X) (moment D X silent T) (tupleSingularSeries D)
  rw [abs_sub_comm (rate D X) (moment D X silent T)] at ha
  linarith

private theorem unweight {B I s r m ε δ : ℝ}
    (hs : 0 < s) (hd : 0 < δ)
    (hd₁ : δ ≤ s / 4) (hd₂ : δ * (3 + 2 * |I|) ≤ s * ε / 2)
    (hB : 0 ≤ B) (hr : |r - s| < δ) (hm : |m - s * (1 + I)| < δ)
    (hf : |m - r * (1 + B)| ≤ δ * (1 + B)) :
    |B-I| < ε := by
  have ht : |s * (B-I)| < δ * (1 + B) + δ * (1 + B) + δ := by
    rw [show s * (B-I) = (s-r)*(1+B) + (r*(1+B)-m) + (m-s*(1+I)) by ring]
    apply lt_of_le_of_lt (abs_add_le _ _)
    refine add_lt_add_of_le_of_lt ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hm
    · rw [abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1+B)]
      exact mul_le_mul_of_nonneg_right hr.le (by linarith)
    · rwa [abs_sub_comm]
  rw [abs_mul, abs_of_pos hs] at ht
  have hu : B ≤ |B-I| + |I| := by linarith [le_abs_self (B-I), le_abs_self I]
  by_contra! hc
  nlinarith [mul_le_mul_of_nonneg_left hu hd.le,
    mul_le_mul_of_nonneg_right hd₁ (abs_nonneg (B-I)), mul_le_mul_of_nonneg_left hc hs.le,
    mul_nonneg hd.le (abs_nonneg I)]

theorem gue_of_bound {D : Finset ℕ} (h : Bound D) (hs : 0 < tupleSingularSeries D) :
    GUE := by
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let s := tupleSingularSeries D
  have hden : 0 < 3 + 2 * |target p| := by positivity
  let δ := min (s/4) (s*ε/2 / (3+2*|target p|))
  have hd : 0 < δ := by unfold δ s; positivity
  have h₁ : δ ≤ s / 4 := min_le_left _ _
  have h₂ : δ * (3+2*|target p|) ≤ s * ε / 2 := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hl : Tendsto (rate D) atTop (𝓝 s) := hl_of_bound h
  obtain ⟨X,hX,hx,hr⟩ := ((bound_effect h p hd).and
    ((eventually_ge_atTop 1).and ((Metric.tendsto_nhds.mp hl) δ hd))).exists
  rw [Real.dist_eq] at hr
  filter_upwards [hX, eventually_count_pos, uniform_signal D hx hd] with T ht hn hsig
  have hB : 0 ≤ bulk p T :=
    div_nonneg (sum_nonneg fun _ _ => p.positive _) (Nat.cast_nonneg _)
  rw [Real.dist_eq]
  exact unweight hs hd h₁ h₂ hB hr ht.2 (transfer_error p hn hsig)

/-- The twin pattern has strictly positive singular series. Use the existing
Euler-tail theorem, so this does not infer positivity of an infinite product
merely from positivity of each factor. -/
def twin : Finset ℕ := {1,3}

theorem twin_series_pos : 0 < tupleSingularSeries twin := by
  have hc : twin.card = 2 := by simp [twin]
  have hsub : twin ⊆ Ioc 0 3 := by decide
  rw [(Gallagher.euler_product_split (D:=twin) (H:=3) (y:=4) (by decide)
    hsub (by decide) (by omega)).1]
  refine mul_pos (prod_pos fun p _ => ?_) (Real.exp_pos _)
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hr : (Gallagher.residues twin p).card < p.val := by
    by_cases h : p.val = 2
    · simp [Gallagher.residues, twin, h]
    · have h₁ := p.property.one_lt
      have h₂ : (Gallagher.residues twin p).card ≤ twin.card := card_image_le
      omega
  have hpos : 0 < (p.val : ℝ) := by linarith
  exact div_pos (sub_pos.mpr ((div_lt_one hpos).mpr (by exact_mod_cast hr)))
    (pow_pos (sub_pos.mpr ((div_lt_one hpos).mpr hp)) _)

theorem twin_rate (X : ℕ) :
    rate twin X = (Real.log X)^2 / X *
      (((Ioc X (2*X)).filter (fun n => n.Prime ∧ (n+2).Prime)).card : ℝ) := by
  simp [rate, scale, actual, twin]

theorem twins_of_hl (h : HardyLittlewood twin) : Twins := by
  intro N
  obtain ⟨X,hp,hx⟩ := (((show Tendsto (rate twin) atTop _ from h).eventually
    (lt_mem_nhds twin_series_pos)).and (eventually_ge_atTop N)).exists
  rw [twin_rate] at hp
  have hcard : 0 < ((Ioc X (2*X)).filter fun n => n.Prime ∧ (n+2).Prime).card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hp
  obtain ⟨n,hn⟩ := card_pos.mp hcard
  obtain ⟨hn, hp', hq'⟩ := mem_filter.mp hn
  exact ⟨n,hx.trans_lt (mem_Ioc.mp hn).1,hp',hq'⟩

/-- The single shift already suffices for global simplicity, all rooted
correlations and the gap-two Hardy–Littlewood asymptotic. -/
theorem mixed_two (h : Bound twin) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ∧ GUE ∧
      HardyLittlewood twin ∧ Twins :=
  ⟨simple_of_bound h, gue_of_bound h twin_series_pos, hl_of_bound h,
    twins_of_hl (hl_of_bound h)⟩

/-- All fixed patterns, with no uniformity in the pattern requested. -/
theorem mixed_all (h : ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Bound D) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ∧ GUE ∧ Twins ∧
      ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → HardyLittlewood D := by
  obtain ⟨hs,hg,_,ht⟩ := mixed_two (h twin (by simp [twin]) (by simp [twin]))
  exact ⟨hs,hg,ht,fun D hd h0 => hl_of_bound (h D hd h0)⟩

/-! ## Exact arithmetic obstruction for the gap-two component -/

/-- Ordered gap two. Only the left endpoint is restricted to the block. -/
def corr (X : ℕ) (a b : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Ioc X (2*X), a n * b (n+2)) / X

def primeWeight (X n : ℕ) : ℝ := Real.log X * indicator n

theorem prime_corr (X : ℕ) : corr X (primeWeight X) (primeWeight X) = rate twin X := by
  rw [twin_rate]
  change _ = _ * (count (Ioc X (2*X)) : ℝ)
  rw [← score_exact, corr, score, div_mul_eq_mul_div, mul_sum]
  congr 1
  exact sum_congr rfl fun n _ => by unfold primeWeight; ring

/-- No stochastic independence or sign assertion is used. -/
theorem residual_exact (X : ℕ) (g : ℕ → ℝ) :
    corr X (primeWeight X - g) (primeWeight X - g) =
      rate twin X - corr X (primeWeight X) g - corr X g (primeWeight X) + corr X g g := by
  rw [← prime_corr]
  unfold corr
  rw [← sub_div, ← sub_div, ← add_div, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun n _ => by simp only [Pi.sub_apply]; ring

/-- After the three one-body comparisons the remaining signed correlation
is precisely the open cancellation needed for the pair asymptotic. -/
theorem hl_iff_residual (g : ℕ → ℕ → ℝ)
    (h₁ : Tendsto (fun X => corr X (primeWeight X) (g X)) atTop (𝓝 (tupleSingularSeries twin)))
    (h₂ : Tendsto (fun X => corr X (g X) (primeWeight X)) atTop (𝓝 (tupleSingularSeries twin)))
    (h₀ : Tendsto (fun X => corr X (g X) (g X)) atTop (𝓝 (tupleSingularSeries twin))) :
    HardyLittlewood twin ↔
      Tendsto (fun X => corr X (primeWeight X - g X) (primeWeight X - g X))
        atTop (𝓝 0) := by
  unfold HardyLittlewood
  constructor
  · intro h
    simpa only [residual_exact, sub_self, zero_sub, neg_add_cancel] using
      (((h.sub h₁).sub h₂).add h₀)
  · intro h
    have hl := (((h.sub h₀).add h₂).add h₁)
    simp only [zero_sub, neg_add_cancel, zero_add] at hl
    apply hl.congr'
    filter_upwards with X
    rw [residual_exact]
    ring

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.mixed_all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_all

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.mixed_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_two

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.hl_iff_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hl_iff_residual

end RiemannResearch.Analysis.TiltedPrimeOrdinate
