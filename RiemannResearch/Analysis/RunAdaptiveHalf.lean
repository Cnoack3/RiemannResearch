/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSingleFifth
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

import RiemannResearch.Analysis.RunFifthRise
import RiemannResearch.Analysis.RunWave
import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.RunPhaseSigns
import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.ActualZeroDensityWindow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

import RiemannResearch.Analysis.RunObservationDensity
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import RiemannResearch.Analysis.RunHalfFrequency
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Choose
import RiemannResearch.Analysis.ActualInghamSharpDensity

/-!
# Independent progressions in the half-frequency test

Rational rotations give a projective relation between slopes and grid points.
Comparing powers of two in this relation confines all but the two outermost
rational slopes to an interval of logarithmic length within a quadratic band.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def rationalStep (j : ℕ) (z : ℂ) : Prop :=
  ∃ k : ℕ, ¬ Irrational (stride (testValuation j k) * freq j z / (2 * Real.pi))

def gridPoint (j k : ℕ) : ℤ := (testValuation j k : ℤ) + 1

private theorem step_coeff {k j : ℕ} {z : ℂ} (hj : 4 ≤ j)
    (hr : ¬ Irrational (stride (testValuation j k) * freq j z / (2 * Real.pi))) :
    ∃ q : ℚ, (q : ℝ) * (((gridPoint j k : ℝ) + 1) - Real.sqrt 2) =
      z.im / Real.pi * j + (z.im / Real.pi * z.re / 2) := by
  let v := testValuation j k
  unfold Irrational at hr
  obtain ⟨m,hm⟩ := not_not.mp hr
  have heq : stride v * freq j z = (2*(m:ℝ)) * Real.pi := by
    have h' := (eq_div_iff (by positivity : (2:ℝ)*Real.pi ≠ 0)).mp hm
    unfold v
    linarith only [h']
  let N : ℚ := (v:ℚ)+2
  have hN : 2 ≤ (N:ℝ) := by unfold N; push_cast; simp
  have hn : (N:ℝ) ≠ 0 := by linarith
  have hd : 0 < (N:ℝ)^2-2 := by nlinarith
  have ht : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hx : 2^(v+1) * ((N:ℝ)+Real.sqrt 2) * freq j z = (2*(m:ℝ)) * Real.pi * N := by
    rw [stride,show (v:ℝ)+2 = (N:ℝ) by unfold N; push_cast; rfl] at heq
    field_simp at heq
    linarith only [heq]
  refine ⟨(j:ℚ)*(2*m)*N / (2^(v+1)*(N^2-2)),?_⟩
  rw [show (gridPoint j k : ℝ) + 1 = (N:ℝ) by unfold gridPoint N v; push_cast; ring]
  push_cast
  have he : z.im / Real.pi * j + z.im / Real.pi * z.re / 2 =
      (j:ℝ) * freq j z / Real.pi := by
    unfold freq
    field_simp
  rw [he, div_mul_eq_mul_div,div_eq_div_iff (by positivity) Real.pi_ne_zero]
  linear_combination -(j:ℝ)*((N:ℝ)-Real.sqrt 2) * hx -
    (j:ℝ)*2^(v+1)*freq j z * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

private theorem projective_three {a b c : ℕ} {u v w : ℤ} {x y t : ℚ} {A B : ℝ}
    (hx : (x:ℝ) * ((u:ℝ)+1-Real.sqrt 2) = A*a+B)
    (hy : (y:ℝ) * ((v:ℝ)+1-Real.sqrt 2) = A*b+B)
    (ht : (t:ℝ) * ((w:ℝ)+1-Real.sqrt 2) = A*c+B) :
    ((b:ℝ)-a)*((w:ℝ)-u)*t = ((c:ℝ)-a)*((v:ℝ)-u)*y := by
  let L : ℚ := ((c:ℚ)-b)*x + ((b:ℚ)-a)*t - ((c:ℚ)-a)*y
  let R : ℚ := ((c:ℚ)-b)*x*(u+1) + ((b:ℚ)-a)*t*(w+1) - ((c:ℚ)-a)*y*(v+1)
  have he : (R:ℝ) = (L:ℝ)*Real.sqrt 2 := by
    unfold R L
    push_cast
    linear_combination ((c:ℝ)-b)*hx + ((b:ℝ)-a)*ht - ((c:ℝ)-a)*hy
  have hl : (L:ℝ) = 0 := by
    by_contra hn
    apply irrational_sqrt_two
    refine ⟨R/L,?_⟩
    rw [Rat.cast_div,div_eq_iff hn,mul_comm,he]
  rw [hl,zero_mul] at he
  unfold L at hl
  unfold R at he
  push_cast at hl he
  linear_combination he - ((u:ℝ)+1)*hl

/-- The progression indices need not agree or be ordered. -/
theorem rationalStep_cross {a b c d i j k l : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hc : 4 ≤ c) (hd : 4 ≤ d) {z : ℂ} (hz : 0 < z.im) (hβ : 0 ≤ z.re)
    (h₁ : ¬ Irrational (stride (testValuation a i) * freq a z / (2 * Real.pi)))
    (h₂ : ¬ Irrational (stride (testValuation b j) * freq b z / (2 * Real.pi)))
    (h₃ : ¬ Irrational (stride (testValuation c k) * freq c z / (2 * Real.pi)))
    (h₄ : ¬ Irrational (stride (testValuation d l) * freq d z / (2 * Real.pi))) :
    ((b:ℤ)-a)*((d:ℤ)-c)*(gridPoint c k-gridPoint a i)*(gridPoint d l-gridPoint b j) =
      ((c:ℤ)-a)*((d:ℤ)-b)*(gridPoint b j-gridPoint a i)*(gridPoint d l-gridPoint c k) := by
  obtain ⟨x,hx⟩ := step_coeff ha h₁
  obtain ⟨y,hy⟩ := step_coeff hb h₂
  obtain ⟨t,ht⟩ := step_coeff hc h₃
  obtain ⟨r,hr⟩ := step_coeff hd h₄
  have hn : (t:ℝ) ≠ 0 := by
    intro he
    rw [he,zero_mul] at ht
    have hc' : 0 < (c:ℝ) := by exact_mod_cast (by omega : 0 < c)
    exact (show 0 < z.im / Real.pi * c + z.im / Real.pi * z.re / 2 by positivity).ne ht
  have e₁ := projective_three hx hy ht
  have e₂ := projective_three hr hy ht
  have e : ((b:ℝ)-a)*((d:ℝ)-c)*((gridPoint c k:ℝ)-gridPoint a i)*
      ((gridPoint d l:ℝ)-gridPoint b j) =
      ((c:ℝ)-a)*((d:ℝ)-b)*((gridPoint b j:ℝ)-gridPoint a i)*
      ((gridPoint d l:ℝ)-gridPoint c k) := by
    apply mul_right_cancel₀ hn
    linear_combination ((d:ℝ)-c)*((gridPoint d l:ℝ)-gridPoint b j)*e₁ -
      ((c:ℝ)-a)*((gridPoint b j:ℝ)-gridPoint a i)*e₂
  exact_mod_cast e

/-- On the critical line even two different slopes cannot both have rational
steps at one positive ordinate, including independently chosen progressions. -/
theorem rationalStep_line_unique {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) {z : ℂ}
    (hz : 0 < z.im) (hβ : z.re = 1 / 2) (hx : rationalStep a z) (hy : rationalStep b z) :
    a = b := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨k, hk⟩ := hy
  obtain ⟨x, hx⟩ := step_coeff ha hi
  obtain ⟨y, hy⟩ := step_coeff hb hk
  rw [hβ] at hx hy
  let L : ℚ := (4 * (b:ℚ) + 1) * x - (4 * (a:ℚ) + 1) * y
  let R : ℚ := (4 * (b:ℚ) + 1) * x * (gridPoint a i + 1) - (4 * (a:ℚ) + 1) * y * (gridPoint b k + 1)
  have he : (R : ℝ) = (L : ℝ) * Real.sqrt 2 := by
    unfold R L
    push_cast
    linear_combination (4 * (b : ℝ) + 1) * hx - (4 * (a : ℝ) + 1) * hy
  have hl : (L : ℝ) = 0 := by
    by_contra hn
    apply irrational_sqrt_two
    refine ⟨R / L, ?_⟩
    rw [Rat.cast_div, div_eq_iff hn, mul_comm, he]
  rw [hl, zero_mul] at he
  unfold L at hl
  unfold R at he
  push_cast at hl he
  have hn : (x : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hx
    exact (show 0 < z.im / Real.pi * a + z.im / Real.pi * (1 / 2) / 2 by positivity).ne hx
  have heq : (gridPoint a i : ℝ) = gridPoint b k := by
    apply mul_left_cancel₀ (show (4 * (b : ℝ) + 1) * x ≠ 0 from
      mul_ne_zero (by positivity) hn)
    linear_combination he - ((gridPoint b k : ℝ) + 1) * hl
  have hg : gridPoint a i = gridPoint b k := by exact_mod_cast heq
  unfold gridPoint at hg
  have hv : testValuation a i = testValuation b k := by omega
  rw [← (testValuation_spec ha i).2, ← (testValuation_spec hb k).2, hv]

private theorem grid_formula (a i : ℕ) :
    gridPoint a i = 2^(a-4)*(2*((i:ℤ)+1)+1) := by
  have he : testValuation a i + 1 = runIndex (a-4) (i+1) := by
    have := runIndex_lower (a-4) (i+1)
    unfold testValuation
    omega
  unfold gridPoint
  unfold runIndex at he
  exact_mod_cast he

private theorem grid_diff {a b : ℕ} (ha : 4 ≤ a) (hab : a < b) (i j : ℕ) :
    ∃ x : ℤ, Odd x ∧ gridPoint b j - gridPoint a i = 2^(a-4)*x := by
  let q := (2:ℤ)^(b-a-1)*(2*((j:ℤ)+1)+1)
  refine ⟨2*q-(2*((i:ℤ)+1)+1),⟨q-i-2,by ring⟩,?_⟩
  unfold q
  rw [grid_formula,grid_formula,show b-4 = a-4+(b-a-1+1) by omega,pow_add,pow_succ]
  ring

private theorem cancel_odd_factor (n : ℕ) (y : ℤ) (hy : Odd y) (x : ℤ)
    (h : (2:ℤ)^n ∣ x*y) : (2:ℤ)^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hx : Even x := by
      obtain ⟨k,hk⟩ := h
      obtain ⟨m,hm⟩ := hy
      refine ⟨2^n*k-x*m,?_⟩
      rw [hm] at hk
      linear_combination hk
    obtain ⟨l,rfl⟩ := hx
    rw [← two_mul,mul_assoc] at h
    rw [← two_mul]
    exact mul_dvd_mul_left 2 (ih l ((mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp h))

theorem rationalStep_gap {a b c d : ℕ} (ha : 4 ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) {z : ℂ} (hz : 0 < z.im) (hβ : 0 ≤ z.re)
    (h₁ : rationalStep a z) (h₂ : rationalStep b z)
    (h₃ : rationalStep c z) (h₄ : rationalStep d z) :
    2^(c-b) ∣ (b-a)*(d-c) ∧ 2^(c-b) ≤ (b-a)*(d-c) := by
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  obtain ⟨k,hk⟩ := h₃
  obtain ⟨l,hl⟩ := h₄
  have he := rationalStep_cross ha (by omega) (by omega) (by omega) hz hβ hi hj hk hl
  obtain ⟨x,hx,ex⟩ := grid_diff ha (hab.trans hbc) i k
  obtain ⟨y,hy,ey⟩ := grid_diff (by omega : 4 ≤ b) (hbc.trans hcd) j l
  obtain ⟨u,_,eu⟩ := grid_diff ha hab i j
  obtain ⟨v,_,ev⟩ := grid_diff (by omega : 4 ≤ c) hcd k l
  rw [ex,ey,eu,ev,show c-4 = b-4+(c-b) by omega,pow_add] at he
  have hd : (2:ℤ)^(c-b) ∣ ((b:ℤ)-a)*((d:ℤ)-c) := by
    apply cancel_odd_factor _ (x*y) (hx.mul hy)
    refine ⟨((c:ℤ)-a)*((d:ℤ)-b)*u*v,?_⟩
    apply mul_left_cancel₀ (show (2:ℤ)^(a-4)*2^(b-4) ≠ 0 by positivity)
    linear_combination he
  rw [← Nat.cast_sub hab.le,← Nat.cast_sub hcd.le] at hd
  have hn : 2^(c-b) ∣ (b-a)*(d-c) := by exact_mod_cast hd
  exact ⟨hn,Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hab) (Nat.sub_pos_of_lt hcd)) hn⟩

private theorem last_of_set (S : Finset ℕ) (hs : 0 < S.card) :
    ∃ n ∈ S, ∀ m ∈ S.erase n, m < n := by
  have hn := Finset.card_pos.mp hs
  refine ⟨S.max' hn,S.max'_mem hn,?_⟩
  intro m hm
  obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hm
  exact lt_of_le_of_ne (Finset.le_max' S m hh) hne

private theorem charge_limit {M : ℕ} (hM : 16 ≤ M) (S : Finset ℕ)
    (hs : ∀ j ∈ S, M ≤ j ∧ j ≤ M^2)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S,
      a < b → b < c → c < d → d < e → 2^(c-b) ≤ (b-a)*(d-c)) :
    (S.card:ℝ) ≤ (8 / Real.log 2) * Real.log (2*(M:ℝ)) := by
  have hp : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ 2*(M:ℝ))
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  by_cases hS : S.card ≤ 4
  · have hS' : (S.card:ℝ) ≤ 4 := by exact_mod_cast hS
    linarith only [mul_le_mul_of_nonneg_right hS' ht.le,hl,ht]
  obtain ⟨e,he,he'⟩ := last_of_set S (by omega)
  have h₁ := Finset.card_erase_of_mem he
  obtain ⟨d,hd,hd'⟩ := last_of_set (S.erase e) (by omega)
  have h₂ := Finset.card_erase_of_mem hd
  let U := (S.erase e).erase d
  have hu : U.Nonempty := Finset.card_pos.mp (by unfold U; omega)
  let a := U.min' hu
  have ha : a ∈ U := U.min'_mem hu
  let V := U.erase a
  have h₃ : V.card = S.card-3 := by
    unfold V
    rw [Finset.card_erase_of_mem ha]
    unfold U
    omega
  have hv : V.Nonempty := Finset.card_pos.mp (by omega)
  let b := V.min' hv
  let c := V.max' hv
  have hb : b ∈ V := V.min'_mem hv
  have hc : c ∈ V := V.max'_mem hv
  have sub (i) (hi : i ∈ U) : i ∈ S :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hb' : b ∈ U := Finset.mem_of_mem_erase hb
  have hc' : c ∈ U := Finset.mem_of_mem_erase hc
  have hdS := Finset.mem_of_mem_erase hd
  have hab := lt_of_le_of_ne (Finset.min'_le U b hb') (Ne.symm (Finset.mem_erase.mp hb).1)
  have hbc : b < c := by
    have hcard := Finset.card_le_card (show V ⊆ Finset.Icc b c from
      fun i hi => Finset.mem_Icc.mpr ⟨V.min'_le i hi,V.le_max' i hi⟩)
    rw [Nat.card_Icc] at hcard
    omega
  have hg := h a (sub a ha) b (sub b hb') c (sub c hc') d hdS e he hab hbc
    (hd' c hc') (he' d hd)
  have hh : 2^(c-b) ≤ M^4 := by
    refine hg.trans ?_
    rw [show M^4 = M^2*M^2 by ring]
    exact Nat.mul_le_mul ((Nat.sub_le _ _).trans (hs b (sub b hb')).2)
      ((Nat.sub_le _ _).trans (hs d hdS).2)
  have hr : (2:ℝ)^(c-b) ≤ (M:ℝ)^4 := by exact_mod_cast hh
  have hr' := Real.log_le_log (by positivity : (0:ℝ) < 2^(c-b))
    (hr.trans (pow_le_pow_left₀ (by positivity) (by linarith : (M:ℝ) ≤ 2*(M:ℝ)) 4))
  rw [Real.log_pow,Real.log_pow] at hr'
  norm_num only [Nat.cast_ofNat] at hr'
  have hcard := Finset.card_le_card (show V ⊆ Finset.Icc b c from
    fun i hi => Finset.mem_Icc.mpr ⟨V.min'_le i hi,V.le_max' i hi⟩)
  rw [Nat.card_Icc] at hcard
  have hn : S.card ≤ c-b+4 := by omega
  have hn' : (S.card:ℝ) ≤ ((c-b:ℕ):ℝ)+4 := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hn' ht.le,hr',hl]

def adaptiveMiss (j : ℕ) := ∃ k : ℕ, halfMiss k j

open scoped Classical in
def adaptiveMissBand (M : ℕ) := (Finset.Icc M (M^2)).filter adaptiveMiss

open scoped Classical in
/-- The counting argument applies to any test forcing a rational rotation
whenever the selected leader recurs. -/
theorem aliasBand_count {P : ℕ → Prop}
    (ha : ∀ {j i : ℕ}, 4 ≤ j → P j → j < i → ∀ {z : ℂ},
      FirstLeader j z → FirstLeader i z → rationalStep j z)
    {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, (((Finset.Icc M (M^2)).filter P).card : ℝ) ≤
      (8 / Real.log 2 * Real.log (2*(M:ℝ))) * rightInclusiveCount (2 * (M : ℝ)) (1/2+b) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_first hb hd)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (16 : ℕ)] with M hA' hM
  have bounds (j) (hj : j ∈ (Finset.Icc M (M^2)).filter P) : M ≤ j ∧ j ≤ M^2 :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  let F := (Finset.Icc M (M^2)).filter P
  let T := 2*(M:ℝ)
  have spec : ∀ j ∈ F, ∃ z, FirstLeader j z ∧ z ∈ cutoff T ∧ 1/2+b ≤ z.re ∧
      ∀ n ∈ F, j < n → FirstLeader n z → 0 < z.im ∧ 0 ≤ z.re ∧ rationalStep j z := by
    intro j hj
    obtain ⟨hl,hu⟩ := bounds j hj
    obtain ⟨z,hz,hr⟩ := hA j (hA'.trans hl)
    have h4 : 4 ≤ j := by omega
    have ht := mode_height_of_pos_rate h4 hu hz.1 (hb.trans_lt hr)
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at ht
    refine ⟨z,hz,ht,by linarith only [hr,rate_lt h4 hz.1],?_⟩
    intro d _ hjd hz'
    obtain ⟨⟨_,hβ,_⟩,hy,_⟩ := mem_cutoff.mp hz.1
    exact ⟨hy,hβ.le,ha h4 (Finset.mem_filter.mp hj).2 hjd hz hz'⟩
  let Z := (cutoff T).filter (fun w : ℂ => 1 / 2 + b ≤ w.re)
  choose! z hz hp using spec
  have hmem (m : ℕ) (hm : m ∈ F) : z m ∈ Z :=
    Finset.mem_filter.mpr ⟨(hp m hm).1, (hp m hm).2.1⟩
  let L := 8 / Real.log 2 * Real.log (2*(M:ℝ))
  have hF : (F.card:ℝ) ≤ L * Z.card := by
    calc
      _ = ∑ w ∈ Z, ((F.filter (fun m => z m = w)).card:ℝ) := by
        simpa using (Finset.sum_fiberwise_of_maps_to (s := F) (t := Z) (g := z)
          hmem (fun _ => (1:ℝ))).symm
      _ ≤ ∑ _w ∈ Z, L := by
        apply Finset.sum_le_sum
        intro w _
        apply charge_limit hM _ (fun i hi => bounds i (Finset.mem_filter.mp hi).1)
        intro a ha c hc f hf d hd' e he hac hcf hfd hde
        obtain ⟨he',heq⟩ := Finset.mem_filter.mp he
        have hu (n : ℕ) (hn : n ∈ F.filter (fun m => z m = w)) (hlt : n < e) :
            0 < w.im ∧ 0 ≤ w.re ∧ rationalStep n w := by
          obtain ⟨hn',he''⟩ := Finset.mem_filter.mp hn
          have h := (hp n hn').2.2 e he' hlt
          have h' := hz e he'
          rw [he''] at h
          rw [heq] at h'
          exact h h'
        obtain ⟨hy,hβ,hr⟩ := hu a ha (by omega)
        have ha' := (bounds a (Finset.mem_filter.mp ha).1).1
        exact (rationalStep_gap (by omega : 4 ≤ a) hac hcf hfd hy hβ hr
          (hu c hc (by omega)).2.2 (hu f hf (by omega)).2.2 (hu d hd' hde).2.2).2
      _ = _ := by simp [mul_comm]
  have hm : (Z.card : ℝ) ≤ rightInclusiveCount T (1 / 2 + b) := by
    have hm' : Z.card ≤ ∑ w ∈ Z, zeroMult w :=
      (Finset.card_eq_sum_ones _).le.trans (Finset.sum_le_sum fun _ hw =>
        multiplicity_pos (Finset.mem_filter.mp hw).1)
    refine (Nat.cast_le.mpr hm').trans_eq ?_
    rw [Nat.cast_sum, rightInclusiveCount, realSum]
    unfold Z
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hl : 0 ≤ L := mul_nonneg (div_nonneg (by norm_num)
    (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by linarith))
  exact hF.trans (mul_le_mul_of_nonneg_left hm hl)

open scoped Classical in
theorem aliasBand_power_zero {P : ℕ → Prop}
    (ha : ∀ {j i : ℕ}, 4 ≤ j → P j → j < i → ∀ {z : ℂ},
      FirstLeader j z → FirstLeader i z → rationalStep j z)
    {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1 / 2) (hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s) :
    Tendsto (fun M : ℕ => (((Finset.Icc M (M^2)).filter P).card : ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) :=
by
  have hc := aliasBand_count ha hb hd
  let σ := 1 / 2 + b
  let q := 3 * (1 - σ) / (2 - σ)
  obtain ⟨C,hC,hI⟩ := exists_ingham_density_sharp_all_heights
  have hT : Tendsto (fun M : ℕ => 2 * (M:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have ht := ((isLittleO_log_rpow_rpow_atTop (3+q+1)
    (show 0 < s-q from sub_pos.mpr hq)).tendsto_div_nhds_zero.comp hT).const_mul (8 / Real.log 2 * C)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hc, eventually_ge_atTop (1:ℕ)] with M hc hM
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hT' : 2 ≤ 2*(M:ℝ) := by linarith
  have hpos : 0 < 2*(M:ℝ) := by linarith
  have hσ : σ ∈ Set.Icc (1/2:ℝ) 1 := by unfold σ; constructor <;> linarith
  have hbound : rightInclusiveCount (2*(M:ℝ)) σ ≤
      C * ((2*(M:ℝ))^q * (Real.log (2*M))^(3+q)) :=
    (hI _ hT' σ hσ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hl : 0 ≤ 8 / Real.log 2 * Real.log (2*(M:ℝ)) :=
    mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by linarith))
  have hh := hc.trans (mul_le_mul_of_nonneg_left hbound hl)
  apply (div_le_div_of_nonneg_right hh (Real.rpow_nonneg hpos.le s)).trans_eq
  change 8 / Real.log 2 * Real.log (2*(M:ℝ)) * (C * ((2*(M:ℝ))^q * (Real.log (2*M))^(3+q))) / (2*(M:ℝ))^s =
    8 / Real.log 2 * C * ((Real.log (2*M))^(3+q+1) / (2*(M:ℝ))^(s-q))
  rw [Real.rpow_add (Real.log_pos (by linarith : (1:ℝ) < 2*M)) (3+q) 1, Real.rpow_one,
    Real.rpow_sub hpos s q, div_div_eq_mul_div]
  ring

private theorem adaptiveMiss_step {j i : ℕ} (hj : 4 ≤ j) (h : adaptiveMiss j) (hi : j < i)
    {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader i z) : rationalStep j z := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,halfMiss_alias hj hk hi hz hz'⟩

theorem adaptiveMissBand_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((adaptiveMissBand M).card : ℝ) ≤
      (8 / Real.log 2 * Real.log (2*(M:ℝ))) * rightInclusiveCount (2 * (M : ℝ)) (1/2+b) :=
  aliasBand_count (P := adaptiveMiss) adaptiveMiss_step hb hd

theorem adaptiveMissBand_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1 / 2) (hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s) :
    Tendsto (fun M : ℕ => ((adaptiveMissBand M).card : ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) :=
  aliasBand_power_zero (P := adaptiveMiss) adaptiveMiss_step hb hd hu hq

/-- Select one progression per slope, before choosing arbitrarily long blocks. -/
def adaptiveHalf (d : ℕ → ℝ) (j : ℕ) : Prop := ∃ k, halfPass k d j

private theorem adaptive_bound {P : ℕ → Prop} {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1 / 2)
    (hd : u < maximalDisplacement) (h : ∀ᶠ j in atTop, P j → adaptiveMiss j) :
    ∃ C : ℝ, ∀ J, slopeMass P (3*(1/2-u)/(3/2-u)/2) J ≤ C := by
  have hden : 0 < 3/2-u := by linarith
  have hp : 0 < 3*(1/2-u)/(3/2-u)/2 := by
    have := sub_pos.mpr hu
    positivity
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd hu)
  obtain ⟨hd',hu'⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < 3*(1/2-u)/(3/2-u) := by
    rw [div_lt_div_iff₀ (by linarith : 0 < 2 - (1/2 + b)) hden]
    linarith only [hb]
  obtain ⟨s,hs,hs'⟩ := exists_between hq
  refine slopeMass_bound_of_band (Q := adaptiveMiss) (s := s) hp (by linarith only [hs']) h ?_
  filter_upwards [(adaptiveMissBand_power_zero (h₀.trans hb.le) hd' hu' hs).eventually_le_const
    zero_lt_one, eventually_gt_atTop (0 : ℕ)] with M hm hm'
  exact (div_le_one (by positivity : (0:ℝ) < (2*(M:ℝ))^s)).mp hm

theorem adaptiveHalf_iff_strip {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1 / 2)
    {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 u))
    (hl : ∀ᶠ j : ℕ in atTop, max 0 (u - (1012174 / 10000) / (j : ℝ)) ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (adaptiveHalf d) (3*(1/2-u)/(3/2-u)/2) J) ↔
      maximalDisplacement ≤ u := by
  constructor
  · intro hm
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between hd
    have h : ∀ᶠ j in atTop, adaptiveHalf d j → adaptiveMiss j := by
      filter_upwards [hl,ht.eventually_lt_const hb,slopeRate_tendsto.eventually_const_lt hb']
        with j hj hu' hv
      rintro ⟨k,h'⟩
      exact ⟨k,d j,(le_max_left _ _).trans hj,hu'.trans hv,h'⟩
    obtain ⟨C,hC⟩ := adaptive_bound h₀ hu hd h
    obtain ⟨J,hJ⟩ := hm C
    exact hJ.not_ge (hC J)
  · intro hd
    have hden : 0 < 3/2-u := by linarith
    have hp : 0 < 3*(1/2-u)/(3/2-u) :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) hden
    have hq : 3*(1/2-u)/(3/2-u) ≤ 1 := by
      rw [div_le_iff₀ hden]
      linarith
    refine slopeMass_unbounded_of_eventually (by positivity) (by linarith) ?_
    filter_upwards [hl,eventually_ge_atTop (4:ℕ)] with j hj hj'
    have hg (k : ℕ) : belowHalf (testValuation j k) (d j) := by
      let v := testValuation j k
      obtain ⟨hv,hs⟩ := testValuation_spec hj' k
      refine ⟨0,by norm_num,?_⟩
      have hm : ∀ z ∈ modes j, rate j z < d j := by
        intro z hz
        exact (rate_lt_clipped hj' hz).trans_le
          ((max_le_max le_rfl (by linarith only [hd])).trans hj)
      obtain ⟨R,hR⟩ := eventually_atTop.mp
        ((rise_small_of_rates hv hs ((le_max_left _ _).trans hj) hm).eventually_lt_const
          zero_lt_one)
      intro K
      refine ⟨R,K+1,by omega,?_⟩
      have he : (∑ i ∈ Finset.range (K+1), jumpFlag v (d j) (R+i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hh := hR (R+i) (by omega)
        rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _),one_mul] at hh
        rw [jumpFlag, if_neg (not_lt.mpr hh.le)]
      rw [he,zero_mul]
    exact ⟨0,hg 0⟩

theorem adaptiveHalf_iff_RH {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 0))
    (hl : ∀ᶠ j in atTop, 0 ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (adaptiveHalf d) (1/2) J) ↔ RiemannHypothesis := by
  have h := adaptiveHalf_iff_strip le_rfl (by norm_num) ht (by
    filter_upwards [hl] with j hj
    refine max_le hj ?_
    have : 0 ≤ (1012174/10000) / (j:ℝ) := by positivity
    linarith)
  have he : maximalDisplacement ≤ 0 ↔ RiemannHypothesis :=
    ⟨fun h' => maximalDisplacement_eq_zero_iff_RH.mp (le_antisymm h' maximalDisplacement_nonneg),
      fun h' => (maximalDisplacement_eq_zero_iff_RH.mpr h').le⟩
  norm_num at h
  exact h.trans he

theorem unit_adaptiveHalf_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass (adaptiveHalf (fun _ => 0)) (1/2) J) ↔ RiemannHypothesis :=
  adaptiveHalf_iff_RH tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)

#print axioms rationalStep_cross
#print axioms rationalStep_gap
#print axioms adaptiveMissBand_count
#print axioms adaptiveHalf_iff_strip
#print axioms unit_adaptiveHalf_iff_RH

end RiemannResearch.Analysis.PrimeRuns
