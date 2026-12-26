import RiemannResearch.Analysis.TwinCRTTopology
import RiemannResearch.Analysis.TwinCRTFourier
import RiemannResearch.Analysis.TwinCRTConstant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first-character estimate and actual twins

Source: user-provided argument, *Twin primes and the infinite CRT* (pp. 2–6).
The nonzero-lift estimate and the one-sided signed bound are separate
hypotheses. None of the theorems here derives them from zero locations.
-/

noncomputable section
open Finset Filter Asymptotics
namespace RiemannResearch.TwinCRT

def primesIn (X : ℕ) := (Ioc X (2 * X)).filter Nat.Prime
def wt (n : ℕ) := Real.log n
def T (X : ℕ) := mass (primesIn X) wt / X
def M (X : ℕ) := (starts (primesIn X)).card
def K (X : ℕ) := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
def W (X : ℕ) := (Nat.findGreatest (fun n => n.factorial ≤ ⌊Real.log X⌋₊) X).factorial

def moduli (X : ℕ) : Finset ℕ :=
  let l := ((X : ℝ) + 2) / K X
  (Ioc ⌊l⌋₊ ⌊l + (X : ℝ) / (K X : ℝ) ^ 2⌋₊).filter (fun q => W X ∣ q)

def R (X : ℕ) := sample (K X) (moduli X) (primesIn X) wt / X
def offZero (X : ℕ) := tail (K X) (moduli X) (primesIn X) wt / X

theorem R_exact {X : ℕ} (h : (moduli X).Nonempty) :
    R X = T X + offZero X := by
  have hp : ∀ q ∈ moduli X, 0 < q :=
    fun q hq => lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [R, split_sample _ h hp, add_div]
  rfl

theorem T_sandwich {X : ℕ} (hx : 1 ≤ X) :
    Real.log X ^ 2 * M X / X ≤ T X ∧
    T X ≤ Real.log (2 * X) ^ 2 * M X / X := by
  have hl : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hb (p : ℕ) (h : p ∈ primesIn X) :
      Real.log X ≤ wt p ∧ wt p ≤ Real.log (2 * X) := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp h).1
    have hp : (X : ℝ) ≤ p := by exact_mod_cast h1.le
    exact ⟨Real.log_le_log (by linarith) hp, Real.log_le_log (by linarith)
      (by exact_mod_cast h2)⟩
  have hn := Real.log_nonneg hl
  unfold M T mass
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p h => ?_
    obtain ⟨hp,hr⟩ := mem_filter.mp h
    rw [sq]
    exact mul_le_mul (hb p hp).1 (hb _ hr).1 hn (hn.trans (hb p hp).1)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm (Real.log _ ^ 2), ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p h => ?_
    obtain ⟨hp,hr⟩ := mem_filter.mp h
    rw [sq]
    exact mul_le_mul (hb p hp).2 (hb _ hr).2 (hn.trans (hb _ hr).1)
      (hn.trans ((hb p hp).1.trans (hb p hp).2))

theorem factorial_cofinal (m : ℕ) (hm : 0 < m) :
    ∀ᶠ X : ℕ in atTop, m ∣ W X := by
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop m, hl.eventually (eventually_ge_atTop (m.factorial : ℝ))]
    with X hx h
  exact Nat.dvd_factorial hm (Nat.le_findGreatest hx (Nat.le_floor h))

private theorem contains_multiple (a H : ℝ) (w : ℕ) (ha : 0 ≤ a) (hw : 0 < w)
    (hh : (w : ℝ) ≤ H) :
    ((Ioc ⌊a⌋₊ ⌊a + H⌋₊).filter (fun q => w ∣ q)).Nonempty := by
  have hw' : 0 < (w : ℝ) := by positivity
  refine ⟨w * (⌊a / w⌋₊ + 1), mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩⟩
  · rw [Nat.floor_lt ha]
    push_cast
    rw [mul_comm]
    exact (div_lt_iff₀ hw').mp (Nat.lt_floor_add_one _)
  · apply Nat.le_floor
    push_cast
    rw [mul_comm, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hw').mp (Nat.floor_le (div_nonneg ha hw'.le))) hh

theorem moduli_eventually : ∀ᶠ X : ℕ in atTop, (moduli X).Nonempty := by
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def zero_lt_one
  filter_upwards [hl.eventually (eventually_ge_atTop 1), hb, eventually_ge_atTop 1]
    with X hlog hupper hX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hW : W X ≤ ⌊Real.log X⌋₊ := by
    apply Nat.findGreatest_spec (P := fun n => n.factorial ≤ ⌊Real.log X⌋₊) (Nat.zero_le X)
    apply Nat.le_floor
    simpa using hlog
  have hk : 1 ≤ K X := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx (by norm_num))
  have hk' : 0 < (K X : ℝ) := by exact_mod_cast hk
  unfold moduli
  dsimp only
  refine contains_multiple _ _ (W X) (by positivity) (Nat.factorial_pos _) ?_
  calc
    (W X : ℝ) ≤ (⌊Real.log X⌋₊ : ℝ) := by exact_mod_cast hW
    _ ≤ Real.log X := Nat.floor_le (zero_le_one.trans hlog)
    _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hlog),
        one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] using hupper
    _ ≤ (X : ℝ) / (K X : ℝ) ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < (K X : ℝ) ^ 2)).mpr
      have hK : (K X : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk'.le hK 2) (by positivity)).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X),
        ← Real.rpow_add (by linarith : 0 < (X : ℝ))]
      norm_num

/-- Page 5 at ε = 1/40. This concerns only distinct nonzero lifts. -/
def LiftEstimate : Prop :=
  (fun X : ℕ => offZero X + S) =O[atTop] (fun X => (X : ℝ) ^ (-9 / 40 : ℝ))

def saving (X : ℕ) := (X : ℝ) ^ (-1 / 5 : ℝ)

theorem half_error (h : LiftEstimate) :
    ∀ᶠ X : ℕ in atTop, |offZero X + S| ≤ saving X / 2 := by
  unfold LiftEstimate at h
  obtain ⟨C, hC⟩ := h.bound
  have hg : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 40 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, hg.eventually (eventually_ge_atTop (2 * C)), eventually_ge_atTop 1]
    with X hX hL hx
  have hx' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hp : 0 < (X : ℝ) ^ (-9 / 40 : ℝ) := Real.rpow_pos_of_pos hx' _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hX
  unfold saving
  rw [show (-1 / 5 : ℝ) = 1 / 40 + -9 / 40 by norm_num, Real.rpow_add hx']
  linarith [mul_le_mul_of_nonneg_right hL hp.le]

theorem lower_bound (h : LiftEstimate) :
    ∀ᶠ X : ℕ in atTop, -S - saving X / 2 ≤ R X := by
  filter_upwards [half_error h, moduli_eventually, eventually_ge_atTop 1] with X he hq hx
  have ht : 0 ≤ T X := le_trans (by positivity) (T_sandwich hx).1
  rw [R_exact hq]
  linarith [(abs_le.mp he).1]

theorem margin_forces_count (h : LiftEstimate) :
    ∀ᶠ X : ℕ in atTop, -S + saving X ≤ R X →
      saving X / 2 ≤ T X ∧ (X : ℝ) ^ (4 / 5 : ℝ) / (2 * Real.log (2 * X) ^ 2) ≤ M X := by
  filter_upwards [half_error h, moduli_eventually, eventually_ge_atTop 1] with X he hq hx
  intro hr
  have ht : saving X / 2 ≤ T X := by
    rw [R_exact hq] at hr
    linarith [(abs_le.mp he).2]
  refine ⟨ht, ?_⟩
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hl : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hu := (le_div_iff₀ hx0).mp (ht.trans (T_sandwich hx).2)
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.log (2 * X) ^ 2)).mpr
  rw [show (4 / 5 : ℝ) = -1 / 5 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  unfold saving at hu
  linarith

theorem infinite_iff_strict :
    twins.Infinite ↔ ∃ᶠ X : ℕ in atTop, offZero X < R X := by
  constructor
  · intro h
    rw [frequently_atTop]
    intro B
    obtain ⟨N, hN⟩ := eventually_atTop.1 moduli_eventually
    obtain ⟨p,hp,hgt⟩ := h.exists_notMem_finite (Set.finite_le_nat (N+B+4))
    change ¬ p ≤ N+B+4 at hgt
    let X := p - 1
    have hlo : X < p := by unfold X; omega
    have hhi : p + 2 ≤ 2 * X := by unfold X; omega
    have hX : 1 ≤ X := by unfold X; omega
    refine ⟨X, by unfold X; omega, ?_⟩
    rw [R_exact (hN X (by unfold X; omega))]
    apply lt_add_of_pos_left
    have hpair : p ∈ starts (primesIn X) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, by omega⟩, hp.1⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hhi⟩, hp.2⟩⟩
    have hc : 0 < M X := card_pos.mpr ⟨p,hpair⟩
    have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    exact lt_of_lt_of_le (by positivity) (T_sandwich hX).1
  · intro hs
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨X, hr, hq, hx⟩ := (hs.and_eventually
      (moduli_eventually.and (eventually_gt_atTop B))).exists
    rw [R_exact hq] at hr
    have ht : 0 < T X := by linarith
    have hn : (starts (primesIn X)).Nonempty := by
      by_contra h0
      simp [T, mass, not_nonempty_iff_eq_empty.mp h0] at ht
    obtain ⟨p,hp⟩ := hn
    obtain ⟨hl,hu⟩ := mem_filter.mp hp
    exact ⟨p, ⟨(mem_filter.mp hl).2, (mem_filter.mp hu).2⟩,
      hx.trans (mem_Ioc.mp (mem_filter.mp hl).1).1⟩

theorem infinite_of_margin (h : LiftEstimate)
    (hs : ∃ᶠ X : ℕ in atTop, -S + saving X ≤ R X) :
    twins.Infinite := by
  apply infinite_iff_strict.mpr
  refine (hs.and_eventually ((half_error h).and (eventually_gt_atTop 0))).mono ?_
  rintro X ⟨hr, he, hx⟩
  have hp : 0 < saving X := by unfold saving; positivity
  linarith [(abs_le.mp he).2]

theorem compatible_of_margin (h : LiftEstimate)
    (hs : ∃ᶠ X : ℕ in atTop, -S + saving X ≤ R X) :
    ∃ x ∈ admissible, ∀ m : ℕ+, ∃ a ∈ twins, (a : ZMod (m : ℕ)) = x m :=
  infinite_iff_compatible_lifts.mp (infinite_of_margin h hs)

open scoped Topology

def normalizedCount (X : ℕ) := Real.log X ^ 2 * M X / X

theorem count_iff_weighted :
    Tendsto normalizedCount atTop (𝓝 S) ↔ Tendsto T atTop (𝓝 S) := by
  let g (X : ℕ) := (1 + Real.log 2 / Real.log X) ^ 2
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto g atTop (𝓝 1) := by
    have ht : Tendsto (fun X : ℕ => Real.log 2 / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    simpa [g] using ((tendsto_const_nhds (x := (1 : ℝ))).add ht).pow 2
  have hb : ∀ᶠ X : ℕ in atTop, normalizedCount X ≤ T X ∧
      T X ≤ normalizedCount X * g X ∧ 0 < g X := by
    filter_upwards [eventually_gt_atTop 1] with X hx
    have hp : (1 : ℝ) < X := by exact_mod_cast hx
    have hn := Real.log_pos hp
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hz : (X : ℝ) ≠ 0 := by linarith
    refine ⟨(T_sandwich hx.le).1, (T_sandwich hx.le).2.trans_eq ?_, by unfold g; positivity⟩
    unfold normalizedCount g
    rw [Real.log_mul (by norm_num) hz]
    field_simp
    <;> ring
  constructor
  · intro hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc
      (show Tendsto (fun X => normalizedCount X * g X) atTop (𝓝 S) by
        simpa using hc.mul hg) (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1)
  · intro ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun X => T X / g X) atTop (𝓝 S) by
        have hh := ht.div hg one_ne_zero
        rw [div_one] at hh
        exact hh) ht
      (hb.mono fun _ h => (div_le_iff₀ h.2.2).mpr h.2.1) (hb.mono fun _ h => h.1)

/-- Under the nonzero-lift estimate, the stronger limit of the signed
spectrum is equivalent to the dyadic Hardy–Littlewood prediction. -/
theorem count_iff_signed (h : LiftEstimate) :
    Tendsto normalizedCount atTop (𝓝 S) ↔ Tendsto R atTop (𝓝 0) := by
  rw [count_iff_weighted]
  unfold LiftEstimate at h
  have hz := h.trans_tendsto
    (by
      simpa only [neg_div, Function.comp_def] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 40)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
  constructor
  · intro ht
    have he := (ht.add hz).sub (tendsto_const_nhds (x := S))
    rw [add_zero, sub_self] at he
    refine he.congr' (moduli_eventually.mono fun X hx => ?_)
    rw [R_exact hx]
    ring
  · intro hr
    have he := (hr.sub hz).add (tendsto_const_nhds (x := S))
    rw [sub_zero, zero_add] at he
    refine he.congr' (moduli_eventually.mono fun X hx => ?_)
    rw [R_exact hx]
    ring

end RiemannResearch.TwinCRT
