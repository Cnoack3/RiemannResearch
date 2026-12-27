import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Progression sums for proper divisors of a shifted companion

Source: user-provided TP-06 argument using the GRH progression theorem
and the corrected band of PrimorialParseval. The complementary proper
divisors and both prime-power errors are retained.
-/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open PrimorialProjection TwinPowerTransfer CalibratedTwins LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

def row (X d : ℕ) : ℝ :=
  ∑ n ∈ block X, if d ∣ n + 2 then Λ n else 0

def model (X d : ℕ) : ℝ :=
  if hd : d = 0 then 0 else
    letI : NeZero d := ⟨hd⟩
    (X : ℝ) / d * profile d (-2)

def charge (X : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ d ∈ I, Λ d * row X d

def total (X : ℕ) : ℝ :=
  ∑ n ∈ block X, Λ n * Real.log (n + 2 : ℕ)

def large (X D : ℕ) := total X - charge X (Icc 1 D)

def mainTerm (X D : ℕ) : ℝ := ∑ d ∈ Icc 1 D, Λ d * model X d

def signedError (X D : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, Λ d * (row X d - model X d)

def cost (C : ℝ) (X D : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, Λ d * progressionBudget C X d

def lower (C : ℝ) (X D : ℕ) :=
  ((X : ℝ) - progressionBudget C X 1) * Real.log X - mainTerm X D - cost C X D

theorem row_eq (X d : ℕ) [NeZero d] :
    row X d = ∑ n ∈ fiber X d (-2), left n := by
  rw [row,fiber,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  have he : (n : ZMod d) = -2 ↔ d ∣ n + 2 := by
    rw [eq_neg_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_ofNat]
  simp only [he,left]

theorem mass_one (X : ℕ) : row X 1 = ∑ n ∈ block X, Λ n := by
  simp [row]

theorem model_one (X : ℕ) : model X 1 = X := by
  have hu : IsUnit (-(2 : ZMod 1)) := by
    rw [show -(2 : ZMod 1) = 1 from Subsingleton.elim _ _]
    exact isUnit_one
  rw [model,dif_neg (by decide : (1:ℕ) ≠ 0)]
  change (X:ℝ) / (1:ℕ) * profile 1 (-2) = X
  rw [profile,if_pos hu]
  simp

theorem row_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X d : ℕ, 2 ≤ X → 0 < d →
      |row X d - model X d| ≤ progressionBudget C X d := by
  obtain ⟨C,hC,h⟩ := both_AP_of_GRH grh
  refine ⟨C,hC,?_⟩
  intro X d hx hd
  let _ : NeZero d := ⟨hd.ne'⟩
  simpa only [row_eq,model,dif_neg hd.ne',add_zero] using (h X d hx).1 (-2)

theorem divisor_partition {X n : ℕ} (hn : n ∈ block X) :
    (n + 2).divisors = insert (n + 2) ((Icc 1 (X + 1)).filter (fun d => d ∣ n + 2)) := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  ext d
  rw [Nat.mem_divisors,mem_insert,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hd,_⟩
    by_cases he : d = n + 2
    · exact Or.inl he
    right
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    refine ⟨⟨hpos,?_⟩,hd⟩
    obtain ⟨k,hk⟩ := hd
    have h2 : 2 ≤ k := by
      by_contra h
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [mul_zero] at hk
        omega
      · rw [mul_one] at hk
        omega
    have hh := Nat.mul_le_mul_left d h2
    omega
  · rintro (rfl | ⟨_,hd⟩)
    · exact ⟨dvd_refl _, by omega⟩
    · exact ⟨hd,by omega⟩

theorem log_split {X n : ℕ} (hn : n ∈ block X) :
    Real.log (n + 2 : ℕ) = Λ (n + 2) +
      ∑ d ∈ Icc 1 (X + 1), if d ∣ n + 2 then Λ d else 0 := by
  have hx := (mem_Ioc.mp hn).1
  have ho : n + 2 ∉ ((Icc 1 (X + 1)).filter fun d => d ∣ n + 2) := by
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,← sum_insert ho,← divisor_partition hn]
  exact ArithmeticFunction.vonMangoldt_sum.symm

theorem total_exact (X : ℕ) :
    total X = raw X + charge X (Icc 1 (X + 1)) := by
  unfold total raw charge row
  simp only [mul_sum]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [log_split hn,mul_add,mul_sum]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  split <;> ring

theorem charge_split {X D : ℕ} (hd : D ≤ X + 1) :
    charge X (Icc 1 (X + 1)) = charge X (Icc 1 D) + charge X (Ioc D (X + 1)) := by
  have he : Icc 1 (X + 1) = Icc 1 D ∪ Ioc D (X + 1) := by
    ext d
    simp only [mem_union, mem_Icc,mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 D) (Ioc D (X + 1)) := by
    rw [disjoint_left]
    intro n hn hm
    exact (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hm).1
  rw [charge,he,sum_union hdis]
  rfl

theorem large_exact {X D : ℕ} (hd : D ≤ X + 1) :
    large X D = primeOnlyBlock X (2 * X) 2 + leakage X + charge X (Ioc D (X + 1)) := by
  rw [large,total_exact,charge_split hd,leakage]
  ring

theorem large_signed (X D : ℕ) :
    large X D = total X - mainTerm X D - signedError X D := by
  unfold large charge mainTerm signedError
  simp only [mul_sub,sum_sub_distrib]
  ring

theorem lower_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℕ, 2 ≤ X →
      |signedError X D| ≤ cost C X D ∧ lower C X D ≤ large X D := by
  obtain ⟨C,hC,h⟩ := row_of_GRH grh
  refine ⟨C,hC,?_⟩
  intro X D hx
  have hs : |signedError X D| ≤ cost C X D := by
    unfold signedError cost
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
    have hv : 0 ≤ Λ d := vonMangoldt_nonneg
    rw [abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left (h X d hx (mem_Icc.mp hd).1) hv
  have h1 := (abs_le.mp (h X 1 hx zero_lt_one)).1
  rw [mass_one,model_one] at h1
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have ht : ((X:ℝ) - progressionBudget C X 1) * Real.log X ≤ total X := by
    refine (mul_le_mul_of_nonneg_right
      (show (X:ℝ) - progressionBudget C X 1 ≤ ∑ n ∈ block X, Λ n by linarith only [h1])
      hlog).trans ?_
    rw [sum_mul,total]
    refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    have hh := (mem_Ioc.mp hn).1
    exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
      (by exact_mod_cast (show X ≤ n + 2 by omega))
  refine ⟨hs,?_⟩
  rw [large_signed,lower]
  linarith only [ht,(abs_le.mp hs).2]

def contribution (D n : ℕ) : ℝ :=
  Λ n * (Real.log (n + 2 : ℕ) -
    ∑ d ∈ Icc 1 D, if d ∣ n + 2 then Λ d else 0)

def compositeLarge (X D : ℕ) : ℝ :=
  ∑ n ∈ block X, if (n + 2).Prime then 0 else contribution D n

open scoped Classical in
def rejected (C : ℝ) (X q : ℕ) [NeZero q] : ℝ :=
  ∑ a : ZMod q, if IsUnit (a + 2) then
    (X:ℝ) / q * profile q a + progressionBudget C X q else 0

theorem large_sum (X D : ℕ) : large X D = ∑ n ∈ block X, contribution D n := by
  unfold large total charge row contribution
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun n _ => sum_congr rfl fun d _ => ?_
  split <;> ring

theorem large_dominates_composite (X D : ℕ) : compositeLarge X D ≤ large X D := by
  rw [compositeLarge,large_sum]
  apply sum_le_sum
  intro n _
  split
  · rw [contribution,← sum_filter]
    apply mul_nonneg vonMangoldt_nonneg
    apply sub_nonneg.mpr
    have he : ∑ d ∈ (n + 2).divisors, Λ d = Real.log (n + 2 : ℕ) :=
      ArithmeticFunction.vonMangoldt_sum
    rw [← he]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,by omega⟩
    · exact fun _ _ _ => vonMangoldt_nonneg
  · exact le_rfl

theorem deleted_exact {X D : ℕ} (hd : D ≤ X + 1) :
    large X D - compositeLarge X D =
      ∑ n ∈ block X, if (n + 2).Prime then Λ n * Λ (n + 2) else 0 := by
  rw [large_sum,compositeLarge,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hx := (mem_Ioc.mp hn).1
  by_cases hp : (n + 2).Prime
  · have he : (∑ d ∈ Icc 1 D, if d ∣ n + 2 then Λ d else 0) = 0 := by
      apply sum_eq_zero
      intro d h
      have hh := (mem_Icc.mp h).2
      split
      · rename_i hdiv
        have hone := (Nat.dvd_prime hp).mp hdiv
        rw [show d = 1 by omega]
        simp
      · exact rfl
    rw [if_pos hp,if_pos hp,sub_zero,contribution,he,sub_zero,vonMangoldt_apply_prime hp]
  · rw [if_neg hp,if_neg hp,sub_self]

theorem excluded_prime {X q n : ℕ} [NeZero q] (hq : q ≤ X) (hn : n ∈ block X)
    (hp : (n + 2).Prime) : IsUnit ((n : ZMod q)+2) := by
  have hl := (mem_Ioc.mp hn).1
  have hd : ¬ n + 2 ∣ q := by
    intro h
    have hh := Nat.le_of_dvd (NeZero.pos q) h
    omega
  have hu := (ZMod.isUnit_iff_coprime (n + 2) q).mpr (hp.coprime_iff_not_dvd.mpr hd)
  simpa only [Nat.cast_add,Nat.cast_ofNat] using hu

theorem rejected_upper {X q : ℕ} [NeZero q] {C : ℝ} (hq : q ≤ X)
    (ha : AP X q left 0 (progressionBudget C X q)) :
    (∑ n ∈ block X, if (n + 2).Prime then Λ n else 0) ≤ rejected C X q := by
  classical
  rw [← sum_fiberwise (block X) (fun n => (n : ZMod q))
    (fun n => if (n + 2).Prime then Λ n else 0)]
  unfold rejected
  apply sum_le_sum
  intro a _
  split
  · have h := (abs_le.mp (ha a)).2
    rw [add_zero] at h
    have he : (∑ n ∈ fiber X q a, left n) ≤
        (X:ℝ) / q * profile q a + progressionBudget C X q := by linarith only [h]
    refine le_trans ?_ he
    refine sum_le_sum fun n _ => ?_
    change (if (n + 2).Prime then Λ n else 0) ≤ Λ n
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg
  · rename_i h
    refine le_of_eq (sum_eq_zero fun n hn => ?_)
    apply if_neg
    intro hp
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    have hu := excluded_prime hq hn hp
    rw [he] at hu
    exact h hu

theorem deletion_bound {X q : ℕ} [NeZero q] {C : ℝ} (hq : q ≤ X)
    (ha : AP X q left 0 (progressionBudget C X q)) (D : ℕ) :
    large X D - Real.log (2 * X + 2 : ℕ) * rejected C X q ≤ compositeLarge X D := by
  have hu : 0 ≤ Real.log (2 * X + 2 : ℕ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 2 * X + 2 by omega))
  rw [sub_le_comm,large_sum,compositeLarge,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rejected_upper hq ha) hu)
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases hp : (n + 2).Prime
  · rw [if_pos hp,if_pos hp,sub_zero,mul_comm (Real.log _),contribution]
    apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
    have hh := (mem_Ioc.mp hn).2
    have hb : 0 ≤ ∑ d ∈ Icc 1 D, if d ∣ n + 2 then Λ d else 0 := by
      apply sum_nonneg
      intro d _
      split
      · exact vonMangoldt_nonneg
      · exact le_rfl
    exact (sub_le_self _ hb).trans (Real.log_le_log
      (by exact_mod_cast (show 0 < n + 2 by omega))
      (by exact_mod_cast (show n + 2 ≤ 2 * X + 2 by omega)))
  · rw [if_neg hp,if_neg hp,sub_self,mul_zero]

/-- The lower bound survives deletion of every prime companion, up to a
cost controlled by any auxiliary wheel q. -/
theorem composite_lower_of_GRH (grh : Goldbach.GRH) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (X D q : ℕ) [NeZero q], 2 ≤ X → q ≤ X →
      lower C X D - Real.log (2 * X + 2 : ℕ) * rejected K X q ≤ compositeLarge X D := by
  obtain ⟨C,hC,h⟩ := lower_of_GRH grh
  obtain ⟨K,hK,hk⟩ := both_AP_of_GRH grh
  refine ⟨C,K,hC,hK,?_⟩
  intro X D q inst hx hq
  refine le_trans ?_ (deletion_bound hq (hk X q hx).1 D)
  linarith only [(h X D hx).2]

/-- A positive excess over the long proper divisors, after subtracting the
exact prime-power leakage, forces the corrected half-pair test. -/
theorem charge_hit {X D : ℕ} (hx : 2 ≤ X) (hd : D ≤ X + 1) :
    leakage X + charge X (Ioc D (X + 1)) < large X D ↔ 0 < count (block X) := by
  rw [large_exact hd]
  obtain ⟨hl,hu⟩ := primeOnly_count_squeeze (show 1 < X from hx)
  have hpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  constructor
  · intro h
    by_contra! he
    have h0 := Nat.eq_zero_of_le_zero he
    rw [h0,Nat.cast_zero,mul_zero,mul_zero] at hu
    have hle := (div_le_iff₀ hpos).mp hu
    linarith only [hle,h]
  · intro h
    have hp := (mul_pos (onePair_pos (show 1 < X from hx))
      (show (0 : ℝ) < count (block X) by exact_mod_cast h)).trans_le hl
    have h' := (lt_div_iff₀ hpos).mp hp
    linarith only [h']

theorem charge_band :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, D ≤ X + 1 → ∀ (q : ℕ) [NeZero q],
      (leakage X + charge X (Ioc D (X + 1)) < large X D ↔
        onePair X / 2 < corrected X q (band X)) := by
  filter_upwards [band_hit_eventually,eventually_ge_atTop 2] with X hb hx
  intro D hd q inst
  exact (charge_hit hx hd).trans (hb q).symm

theorem tp06_iff_charge (D : ℕ → ℕ) (hd : ∀ X, D X ≤ X + 1) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, leakage X + charge X (Ioc (D X) (X + 1)) < large X (D X) := by
  rw [← count_iff block_covers]
  constructor
  · intro h
    exact (h.and_eventually (eventually_ge_atTop 2)).mono fun X hX =>
      (charge_hit hX.2 (hd X)).mpr hX.1
  · intro h
    exact (h.and_eventually (eventually_ge_atTop 2)).mono fun X hX =>
      (charge_hit hX.2 (hd X)).mp hX.1

theorem tp06_of_GRH_and_surplus (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ (∀ X D : ℕ, 2 ≤ X → lower C X D ≤ large X D) ∧
      ∀ D : ℕ → ℕ, (∀ X, D X ≤ X + 1) →
        (∃ᶠ X : ℕ in atTop, leakage X + charge X (Ioc (D X) (X + 1)) < lower C X (D X)) →
          Twins := by
  obtain ⟨C,hC,h⟩ := lower_of_GRH grh
  refine ⟨C,hC,fun X D hx => (h X D hx).2,?_⟩
  intro D hd he
  apply (tp06_iff_charge D hd).mpr
  exact (he.and_eventually (eventually_ge_atTop 2)).mono fun X hX =>
    hX.1.trans_le (h X (D X) hX.2).2

end RiemannResearch.Analysis.TwinDivisorProgressions
