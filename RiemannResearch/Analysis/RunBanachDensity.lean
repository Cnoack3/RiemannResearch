/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunWeightedHalf
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
/-!
# Interval minima and lower Banach density for finite windows

Source: user-provided argument on RunWeightedHalf. Averaging the exact
shift range gives both the finite error and a direct proof of convergence
of the superadditive minima. Tests take values in [0,1]. At n = 0 the
totalized quotient is zero and does not affect the supremum.

Write A(n) for the least mean in the sense of infima and B(ε) for the
constrained infimum. For n,m > 0 and 1/m ≤ ε the finite comparison reads

    A(n) - (n-1) ε / 2 ≤ B(ε) ≤ A(m) ≤ lowerDensity g.

The left inequality comes from averaging shifts 0 through n-1 at fixed
n. Taking the supremum after ε tends to zero proves convergence. Using
ε = 1/m then squeezes the interval minima. The example at the end shows
why the interval length alone gives no uniform convergence rate.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

namespace JumpWindow

def blockMin (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨅ a : ℕ, ∑ i ∈ Finset.range n, g (a+i)

def minFreq (g : ℕ → ℝ) (n : ℕ) : ℝ := blockMin g n / n

def lowerDensity (g : ℕ → ℝ) : ℝ := ⨆ n : ℕ, minFreq g n

def budgetMin (g : ℕ → ℝ) (ε : ℝ) : ℝ :=
  sInf {x | ∃ W : JumpWindow, W.loss ≤ ε ∧ W.avg g = x}

variable {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)

include hg in
theorem blockMin_le (a n : ℕ) : blockMin g n ≤ ∑ i ∈ Finset.range n, g (a+i) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => Finset.sum_nonneg fun _ _ => (hg _).1⟩ a

include hg in
theorem minFreq_nonneg (n : ℕ) : 0 ≤ minFreq g n :=
  div_nonneg (le_ciInf fun _ => Finset.sum_nonneg fun _ _ => (hg _).1) (Nat.cast_nonneg n)

include hg in
theorem blockMin_superadd (m n : ℕ) : blockMin g m + blockMin g n ≤ blockMin g (m+n) := by
  apply le_ciInf
  intro a
  rw [Finset.sum_range_add]
  simpa only [Nat.add_assoc] using add_le_add (blockMin_le hg a m) (blockMin_le hg (a+m) n)

include hg in
theorem minFreq_le_one (n : ℕ) : minFreq g n ≤ 1 := by
  by_cases h : n = 0
  · simp [h, minFreq]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
  refine (blockMin_le hg 0 n).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.range n)
    (f := fun i => g (0+i)) (g := fun _ => (1:ℝ)) fun _ _ => (hg _).2)

include hg in
theorem minFreq_le_density (n : ℕ) : minFreq g n ≤ lowerDensity g :=
  le_ciSup ⟨1, Set.forall_mem_range.mpr (minFreq_le_one hg)⟩ n

include hg in
theorem density_nonneg : 0 ≤ lowerDensity g :=
  (minFreq_nonneg hg 1).trans (minFreq_le_density hg 1)

include hg in
theorem density_le_one : lowerDensity g ≤ 1 := ciSup_le (minFreq_le_one hg)

def uniform (a n : ℕ) (hn : 0 < n) : JumpWindow where
  start := a
  len := n
  w i := if i < n then 1 / (n : ℝ) else 0
  nonneg := by intro i; split <;> positivity
  mass := by
    calc
      _ = ∑ _i ∈ Finset.range n, 1 / (n : ℝ) := Finset.sum_congr rfl fun _ hi =>
        if_pos (Finset.mem_range.mp hi)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,one_div,mul_inv_cancel₀ (by positivity)]
  edge := by simp

theorem uniform_avg (a n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    (uniform a n hn).avg f = (∑ i ∈ Finset.range n, f (a+i)) / n := by
  rw [avg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  simp [uniform, hi', div_eq_mul_inv, mul_comm]

theorem uniform_loss (a n : ℕ) (hn : 0 < n) : (uniform a n hn).loss = 1 / (n : ℝ) := by
  let w := (uniform a n hn).w
  have ht := Finset.sum_range_sub w n
  rw [show w n = 0 from (uniform a n hn).edge, show w 0 = 1 / (n : ℝ) from if_pos hn] at ht
  have heq : (uniform a n hn).loss = ∑ i ∈ Finset.range n, (w i - w (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply max_eq_left
    apply sub_nonneg.mpr
    change w (i+1) ≤ w i
    have hi' : i < n := Finset.mem_range.mp hi
    simp only [w, uniform, if_pos hi']
    split <;> first | exact le_rfl | positivity
  rw [heq, Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib] at ht
  linarith only [ht]

private theorem half_triangle (n : ℕ) :
    (∑ i ∈ Finset.range n, (i:ℝ)) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

include hg in
theorem transfer_sharp (W : JumpWindow) {n : ℕ} (hn : 0 < n) :
    minFreq g n ≤ W.avg g + ((n:ℝ)-1)/2 * W.loss := by
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  calc
    blockMin g n = ∑ r ∈ Finset.range W.len, W.w r * blockMin g n := by
      rw [← Finset.sum_mul,W.mass,one_mul]
    _ ≤ ∑ r ∈ Finset.range W.len, W.w r * ∑ i ∈ Finset.range n, g (W.start+r+i) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (blockMin_le hg _ n) (W.nonneg r)
    _ = ∑ i ∈ Finset.range n, W.avg (fun r => g (r+i)) := by
      simp only [Finset.mul_sum,avg]
      rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ Finset.range n, (W.avg g + i*W.loss) :=
      Finset.sum_le_sum fun i _ => W.translate_le hg i
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,half_triangle,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul]
      ring

include hg in
theorem budget_le_avg {ε : ℝ} {W : JumpWindow} (hw : W.loss ≤ ε) :
    budgetMin g ε ≤ W.avg g := by
  apply csInf_le _ (show W.avg g ∈ {x | ∃ V : JumpWindow, V.loss ≤ ε ∧ V.avg g = x} from
    ⟨W,hw,rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨V,_,rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (V.nonneg i) (hg _).1

theorem feasible_length {ε : ℝ} (he : 0 < ε) : ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  refine ⟨n,by exact_mod_cast hp,?_⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact ((div_lt_iff₀ he).mp hn).le

include hg in
theorem budget_le_minFreq {ε : ℝ} {n : ℕ} (hn : 0 < n) (he : 1 / (n : ℝ) ≤ ε) :
    budgetMin g ε ≤ minFreq g n := by
  have hp : 0 < (n:ℝ) := by positivity
  apply (le_div_iff₀ hp).mpr
  apply le_ciInf
  intro a
  apply (le_div_iff₀ hp).mp
  rw [← uniform_avg a n hn]
  exact budget_le_avg hg ((uniform_loss a n hn).trans_le he)

include hg in
theorem budget_lower {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 0 < n) :
    minFreq g n - ((n:ℝ)-1)/2 * ε ≤ budgetMin g ε := by
  obtain ⟨m,hm,hε⟩ := feasible_length he
  refine le_csInf ⟨_, uniform 0 m hm,(uniform_loss 0 m hm).trans_le hε,rfl⟩ ?_
  rintro _ ⟨W,hw,rfl⟩
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact sub_le_iff_le_add.mpr ((transfer_sharp hg W hn).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hw (by linarith)) _))

include hg in
theorem budget_tendsto : Tendsto (budgetMin g) (𝓝[>] (0:ℝ)) (𝓝 (lowerDensity g)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro p hp
    obtain ⟨m,hm⟩ := exists_lt_of_lt_ciSup hp
    obtain ⟨n,hn,hp'⟩ : ∃ n : ℕ, 0 < n ∧ p < minFreq g n := by
      by_cases h : m = 0
      · have hneg : p < 0 := by simpa [h,minFreq] using hm
        exact ⟨1,by decide,hneg.trans_le (minFreq_nonneg hg _)⟩
      exact ⟨m,Nat.pos_of_ne_zero h,hm⟩
    have ht : Tendsto (fun ε : ℝ => minFreq g n - ((n:ℝ)-1)/2 * ε)
        (𝓝[>] (0:ℝ)) (𝓝 (minFreq g n)) := by
      simpa using (tendsto_const_nhds (x := minFreq g n)).sub
        ((tendsto_const_nhds (x := ((n:ℝ)-1)/2)).mul
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0)))
    filter_upwards [ht.eventually_const_lt hp', self_mem_nhdsWithin] with ε h hε
    exact h.trans_le (budget_lower hg hε hn)
  · intro p hp
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨m,hm,he⟩ := feasible_length (show 0 < ε from hε)
    exact ((budget_le_minFreq hg hm he).trans (minFreq_le_density hg m)).trans_lt hp

include hg in
theorem minFreq_tendsto : Tendsto (minFreq g) atTop (𝓝 (lowerDensity g)) := by
  have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_inf.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat,tendsto_principal.mpr ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact show (0:ℝ) < 1 / (n : ℝ) by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((budget_tendsto hg).comp h)
    tendsto_const_nhds _ (Eventually.of_forall (minFreq_le_density hg))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact budget_le_minFreq hg hn le_rfl

/-- A finite initial discrepancy costs at most R/n, without knowing any
rate of convergence of interval minima. -/
theorem minFreq_tail_le {g f : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {R : ℕ} (h : ∀ i ≥ R, g i ≤ f i)
    {n : ℕ} (hn : 0 < n) :
    minFreq g n ≤ minFreq f n + R * (1 / (n : ℝ)) := by
  have hp : (0:ℝ) < n := by positivity
  rw [← sub_le_iff_le_add]
  apply (le_div_iff₀ hp).mpr
  apply le_ciInf
  intro a
  rw [← le_div_iff₀ hp,sub_le_iff_le_add,← uniform_avg a n hn,← uniform_loss a n hn]
  apply le_trans _ ((uniform a n hn).translate_le hf R)
  rw [uniform_avg]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (blockMin_le hg (a+R) n).trans
  apply Finset.sum_le_sum
  intro i _
  rw [show a+R+i = a+i+R by omega]
  exact h _ (by omega)

theorem density_tail_le {g f : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (h : ∀ᶠ i in atTop, g i ≤ f i) :
    lowerDensity g ≤ lowerDensity f := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  have ht : Tendsto (fun n => minFreq f n + R * (1 / (n : ℝ))) atTop
      (𝓝 (lowerDensity f)) := by
    simpa using (minFreq_tendsto hf).add
      (tendsto_const_nhds (x := (R:ℝ)) |>.mul tendsto_one_div_atTop_nhds_zero_nat)
  apply le_of_tendsto_of_tendsto (minFreq_tendsto hg) ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact minFreq_tail_le hg hf hR hn

theorem density_eventually_zero {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (h : ∀ᶠ i in atTop, g i = 0) : lowerDensity g = 0 := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  refine le_antisymm (ciSup_le fun n => ?_) (density_nonneg hg)
  have h0 : (∑ i ∈ Finset.range n, g (R+i)) = 0 :=
    Finset.sum_eq_zero fun i _ => hR _ (by omega)
  exact div_nonpos_of_nonpos_of_nonneg
    ((blockMin_le hg R n).trans_eq h0) (Nat.cast_nonneg n)

/-- A length cap for a fixed budget cannot by itself give a uniform
modulus of convergence to lower density. The worst gap is already one
for an indicator with a single initial block of zeros. -/
theorem density_gap (n : ℕ) (hn : 0 < n) :
    ∃ g : ℕ → ℝ, (∀ i, g i = 0 ∨ g i = 1) ∧ minFreq g n = 0 ∧
      budgetMin g (1 / (n : ℝ)) = 0 ∧ lowerDensity g = 1 := by
  let g (i : ℕ) : ℝ := if i < n then 0 else 1
  have hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by intro i; unfold g; split <;> norm_num
  have h0 : minFreq g n = 0 := by
    refine le_antisymm (div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg n))
      (minFreq_nonneg hg n)
    apply (blockMin_le hg 0 n).trans
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by simp [g,Finset.mem_range.mp hi])
  refine ⟨g,by intro i; unfold g; split <;> simp,h0,?_,le_antisymm (density_le_one hg) ?_⟩
  · apply le_antisymm ((budget_le_minFreq hg hn le_rfl).trans_eq h0)
    exact (minFreq_nonneg hg 1).trans
      (show minFreq g 1 ≤ budgetMin g (1 / (n : ℝ)) by
        simpa using budget_lower hg (show 0 < 1 / (n : ℝ) by positivity) (n := 1) (by decide))
  · have h1 : ∀ _ : ℕ, (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 := fun _ => ⟨zero_le_one,le_rfl⟩
    have hle : (1:ℝ) ≤ minFreq (fun _ => 1) 1 := by simp [minFreq,blockMin]
    refine hle.trans ((minFreq_le_density h1 1).trans (density_tail_le h1 hg ?_))
    filter_upwards [eventually_ge_atTop n] with i hi
    simp [g,not_lt.mpr hi]

end JumpWindow

#print axioms JumpWindow.blockMin_superadd
#print axioms JumpWindow.transfer_sharp
#print axioms JumpWindow.budget_tendsto
#print axioms JumpWindow.minFreq_tendsto
#print axioms JumpWindow.minFreq_tail_le
#print axioms JumpWindow.density_gap

end RiemannResearch.Analysis.PrimeRuns
