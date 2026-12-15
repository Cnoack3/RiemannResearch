import RiemannResearch.Analysis.FZEndpointBudget
import RiemannResearch.Analysis.ActualZeroAbelPairing
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Mu
import RiemannResearch.RH.WeilExplicitFormula.RvM.GammaSide
import Mathlib.Tactic

/-!
# Sharp intervals for moving circle scales

The normalization and the uniformity in intervals come from Ford, Soundararajan
and Zaharescu, arXiv:0805.2745, Conjecture 1. Here the scale can vary with T.
The proof uses the actual gamma density, its monotonicity, and the unconditional
Backlund bound in ActualZeroDiscrepancy. No harmonic estimate is assumed.

Use the negative frequency first. On a complete period the half-open prefix
then matches the open-left, closed-right convention of Ncount exactly.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate ActualZeroAbelPairing ActualZeroDiscrepancy

def raw (α t u : ℝ) := starCount α t u - u * (Ncount 0 t:ℝ)

theorem star_steps {s t : ℝ} (hst : s ≤ t) (α u : ℝ) :
    starCount α s u = ∑ ρ ∈ cutoff t, if ρ.im ≤ s then
      (zeroMult ρ:ℝ) * (if Int.fract (α*ρ.im) < u then (1:ℝ) else 0) else 0 := by
  have he := realSum_eq_copies s (fun ρ => if Int.fract (α*ρ.im) < u then (1:ℝ) else 0)
  rw [show starCount α s u = realSum s (fun ρ =>
      if Int.fract (α*ρ.im) < u then (1:ℝ) else 0) from he.symm,
    realSum, cutoff_eq_filter hst, Finset.sum_filter]

theorem count_steps {s t : ℝ} (hst : s ≤ t) :
    (Ncount 0 s:ℝ) = ∑ ρ ∈ cutoff t, if ρ.im ≤ s then (zeroMult ρ:ℝ) else 0 := by
  rw [count_eq_sum,cutoff_eq_filter hst,Nat.cast_sum,Finset.sum_filter]

theorem raw_increment {s t : ℝ} (hst : s ≤ t) (α : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |raw α t u - raw α s u| ≤ (Ncount 0 t:ℝ) - Ncount 0 s := by
  unfold raw
  rw [star_steps (le_refl t),star_steps hst,count_steps (le_refl t),count_steps hst,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  have ht := (mem_cutoff.mp hρ).2.2
  have h0 : 0 ≤ u * (zeroMult ρ:ℝ) := mul_nonneg hu.1 (by positivity)
  have h1 := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (zeroMult ρ)) hu.2
  simp only [if_pos ht]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem period_identity {h u : ℝ} (hh : 0 < h) (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let a := (n:ℝ)*h
    let b := ((n : ℝ) + 1) * h
    raw (-(1/h)) b u - raw (-(1/h)) a u =
      ((Ncount 0 b:ℝ)-Ncount 0 (b-u*h)) - u*((Ncount 0 b:ℝ)-Ncount 0 a) := by
  intro a b
  have hab : a ≤ b := by unfold a b; linarith
  have hax : a ≤ b-u*h := by unfold a b; nlinarith [hu.2]
  have hxb : b-u*h ≤ b := sub_le_self _ (mul_nonneg hu.1 hh.le)
  have he : starCount (-(1/h)) b u - starCount (-(1/h)) a u =
      (Ncount 0 b:ℝ) - Ncount 0 (b-u*h) := by
    rw [star_steps (le_refl b),star_steps hab,count_steps (le_refl b),count_steps hxb,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have ht := (mem_cutoff.mp hρ).2.2
    rw [if_pos ht,if_pos ht]
    by_cases hx : ρ.im ≤ a
    · rw [if_pos hx,if_pos (hx.trans hax),sub_self,sub_self]
    rw [if_neg hx]
    have heq : Int.fract (-(1/h)*ρ.im) = ((n:ℝ)+1)-ρ.im/h := by
      have h0 : 0 ≤ ((n:ℝ)+1)-ρ.im/h := sub_nonneg.mpr ((div_le_iff₀ hh).mpr ht)
      have h1 : ((n:ℝ)+1)-ρ.im/h < 1 := by
        have : (n:ℝ) < ρ.im/h := (lt_div_iff₀ hh).mpr (not_le.mp hx)
        linarith
      rw [show -(1/h)*ρ.im = (((n:ℝ)+1)-ρ.im/h) - ((↑(n+1:ℕ):ℤ):ℝ) by push_cast; ring,
        Int.fract_sub_intCast,Int.fract_eq_self.mpr ⟨h0,h1⟩]
    rw [heq]
    have hi : ((n:ℝ)+1)-ρ.im/h < u ↔ ¬ρ.im ≤ b-u*h := by
      rw [sub_lt_comm,lt_div_iff₀ hh,not_le]
      unfold b
      constructor <;> intro h <;> linarith
    by_cases hc : ρ.im ≤ b-u*h
    · simp [hc,mt hi.mp (not_not.mpr hc)]
    · simp [hc,hi.mpr hc]
  unfold raw
  linarith

theorem smooth_squeeze {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b-a)*mu a ≤ smoothCount b - smoothCount a ∧
    smoothCount b - smoothCount a ≤ (b-a)*mu b := by
  have hc := (RvM.mu_continuous gammaFacts).intervalIntegrable (μ:=volume) a b
  rw [smoothCount_sub]
  have hl := intervalIntegral.integral_mono_on (μ:=volume) hab
    (f:=fun _ => mu a) intervalIntegrable_const hc
    (fun t ht => MuFields.mu_monotoneOn ha (ha.trans ht.1) ht.1)
  have hu := intervalIntegral.integral_mono_on (μ:=volume) hab
    (g:=fun _ => mu b) hc intervalIntegrable_const
    (fun t ht => MuFields.mu_monotoneOn (ha.trans ht.1) (ha.trans hab) ht.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using And.intro hl hu

theorem period_bound {h u E : ℝ} (hh : 0 < h) (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (he : ∀ t ∈ Icc (0 : ℝ) (((n : ℝ) + 1) * h), |discrepancy t| ≤ E) :
    |raw (-(1/h)) (((n : ℝ) + 1) * h) u - raw (-(1/h)) (n*h) u| ≤
      u*h*(mu (((n : ℝ) + 1) * h)-mu (n*h)) + 2*E := by
  let a := (n:ℝ)*h
  let b := ((n : ℝ) + 1) * h
  let x := b-u*h
  have ha : 0 ≤ a := by unfold a; positivity
  have hba : b-a = h := by unfold a b; ring
  have hax : a ≤ x := by unfold x; nlinarith [hu.2]
  have hxb : x ≤ b := sub_le_self _ (mul_nonneg hu.1 hh.le)
  have hab := hax.trans hxb
  have h0 := (smooth_squeeze ha hab)
  have h1 := smooth_squeeze (ha.trans hax) hxb
  have h2 := MuFields.mu_monotoneOn ha (ha.trans hax) hax
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hu.1 hh.le)
  have hba' : b-x = u*h := by unfold x; ring
  rw [hba] at h0
  rw [hba'] at h1
  have h4 := mul_le_mul_of_nonneg_left h0.1 hu.1
  have h5 := mul_le_mul_of_nonneg_left h0.2 hu.1
  have h6 := abs_le.mp (he x ⟨ha.trans hax,hxb⟩)
  have h7 := abs_le.mp (he a ⟨ha,hab⟩)
  have h8 := abs_le.mp (he b ⟨ha.trans hab,le_rfl⟩)
  have h9 := sub_nonneg.mpr hu.2
  rw [period_identity hh hu,abs_le]
  change - (u*h*(mu b-mu a)+2*E) ≤
    ((Ncount 0 b:ℝ)-Ncount 0 x)-u*((Ncount 0 b:ℝ)-Ncount 0 a) ∧
    ((Ncount 0 b:ℝ)-Ncount 0 x)-u*((Ncount 0 b:ℝ)-Ncount 0 a) ≤ u*h*(mu b-mu a)+2*E
  unfold discrepancy at h6 h7 h8
  constructor <;> linarith only [h1.1,h1.2,h3,h4,h5,h6.1,h6.2,
    mul_le_mul_of_nonneg_left h7.1 hu.1, mul_le_mul_of_nonneg_left h7.2 hu.1,
    mul_le_mul_of_nonneg_left h8.1 h9, mul_le_mul_of_nonneg_left h8.2 h9]

theorem whole_periods {h u E : ℝ} (hh : 0 < h) (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (he : ∀ t ∈ Icc (0 : ℝ) ((n:ℝ)*h), |discrepancy t| ≤ E) :
    |raw (-(1/h)) (n*h) u| ≤ u*h*(mu (n*h)-mu 0) + 2*n*E := by
  induction n with
  | zero =>
    have hz : cutoff 0 = ∅ := by
      ext ρ
      simp only [mem_cutoff,Finset.notMem_empty,iff_false]
      intro ht
      exact (not_lt.mpr ht.2.2) ht.2.1
    have heq : starCount (-(1/h)) 0 u = 0 := by
      rw [star_steps (le_refl 0),hz,Finset.sum_empty]
    simp only [one_div] at heq
    simp [raw,heq,count_eq_sum,hz]
  | succ n ih =>
    rw [Nat.cast_succ] at he ⊢
    have hlo : (n:ℝ)*h ≤ ((n : ℝ) + 1) * h := by linarith
    have hprev := ih (fun t ht => he t ⟨ht.1,ht.2.trans hlo⟩)
    have hstep := period_bound hh hu n he
    have ha := abs_sub_le (raw (-(1/h)) (((n : ℝ) + 1) * h) u)
      (raw (-(1/h)) (n*h) u) 0
    rw [sub_zero,sub_zero] at ha
    linarith

theorem grid_bound {h u T E K : ℝ} (hh : 0 < h) (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ T) (hk : 0 ≤ K) (he0 : 0 ≤ E)
    (he : ∀ t ∈ Icc (0 : ℝ) T, |discrepancy t| ≤ E)
    (hmu : mu T ≤ K) :
    |raw (-(1/h)) T u| ≤ h*(2*K+1) + 2*(T/h+1)*E := by
  let n := ⌊T/h⌋₊
  let s := (n:ℝ)*h
  have hn : (n:ℝ) ≤ T/h := Nat.floor_le (div_nonneg ht hh.le)
  have hs : s ≤ T := (le_div_iff₀ hh).mp hn
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hs' : T-s ≤ h := by
    have h1 := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (T/h))
    unfold s n
    linarith
  have hd := (smooth_squeeze hs0 hs).2
  have hc := mul_le_mul_of_nonneg_left hmu (sub_nonneg.mpr hs)
  have hce := mul_le_mul_of_nonneg_right hs' hk
  have hd1 := abs_le.mp (he T ⟨ht,le_rfl⟩)
  have hd0 := abs_le.mp (he s ⟨hs0,hs⟩)
  unfold discrepancy at hd0 hd1
  have ht' : (Ncount 0 T:ℝ)-Ncount 0 s ≤ h*K + 2*E := by linarith
  have hm := (MuFields.mu_monotoneOn hs0 ht hs).trans hmu
  have hv : u*h*(mu s-mu 0) ≤ h*(K+1) :=
    (mul_le_mul_of_nonneg_left (show mu s-mu 0 ≤ K+1 by
      linarith [MuFields.neg_one_lt_mu_zero]) (mul_nonneg hu.1 hh.le)).trans
       (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hh.le hu.2) (by linarith))
  have hw := whole_periods hh hu n (fun t ht => he t ⟨ht.1,ht.2.trans hs⟩)
  have ha := abs_sub_le (raw (-(1/h)) T u) (raw (-(1/h)) s u) 0
  rw [sub_zero,sub_zero] at ha
  change |raw (-(1/h)) s u| ≤ u*h*(mu s-mu 0)+2*(n:ℝ)*E at hw
  linarith [raw_increment hs (-(1/h)) hu,mul_le_mul_of_nonneg_right hn he0]

theorem negative_grid :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ h : ℝ, 0 < h →
      ∀ u ∈ Icc (0 : ℝ) 1, |raw (-(1/h)) T u| ≤
        C * (1+Real.log (T+4)) * (h+T/h+1) := by
  obtain ⟨A,hA,ha⟩ := exists_abs_discrepancy_le_log
  obtain ⟨B,hB,hb⟩ := RvM.mu_le_log gammaFacts
  refine ⟨2*B+1+2*A,by positivity,?_⟩
  intro T ht h hh u hu
  let L := 1+Real.log (T+4)
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hl' : 0 < L := by linarith
  have he (t) (ht' : t ∈ Icc (0 : ℝ) T) : |discrepancy t| ≤ A*L := by
    refine (ha t ht'.1).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    exact add_le_add_right (Real.log_le_log (by linarith [ht'.1]) (by linarith [ht'.2])) _
  have hm : mu T ≤ B*L := by
    refine (le_abs_self _).trans ((hb T ht).trans (mul_le_mul_of_nonneg_left ?_ hB.le))
    unfold L
    linarith [Real.log_le_log (show 0 < T+3 by linarith) (show T+3 ≤ T+4 by linarith)]
  refine (grid_bound hh hu (by linarith) (by positivity) (by positivity) he hm).trans ?_
  change h*(2*(B*L)+1)+2*(T/h+1)*(A*L) ≤ (2*B+1+2*A)*L*(h+T/h+1)
  have ht' : 0 < T := by linarith
  linarith only [mul_le_mul_of_nonneg_left hl hh.le,
    show 0 ≤ 2*A*L*h by positivity,show 0 ≤ (2*B+1)*L*(T/h+1) by positivity]
