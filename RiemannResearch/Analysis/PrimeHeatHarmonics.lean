import RiemannResearch.Analysis.PrimeHeatBranch
import RiemannResearch.Analysis.PrimeLogResolvent
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local normal convergence of the harmonic tail
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Sections 5 and 6.
The logarithmic variable is used on the whole right half-plane.
The same argument permits arbitrary complex weights of norm at most one.
-/

noncomputable section
open Filter ArithmeticFunction LSeries
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeRuns

private theorem resolvent_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
      (∑' n, ‖term primeLog s n‖) * (s.re-2)^4 ≤ C := by
  let F := fun n : ℕ => ‖term primeLog 2 n‖
  have hF : Summable F := Summable.norm (primeLogResolvent_eq (s := 2) (by norm_num)).1
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨(∑' n, F n) * 24 / (Real.log 2)^4,
    div_nonneg (mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (by norm_num))
      (by positivity), ?_⟩
  intro s hs
  have h := (primeLogResolvent_eq (s := s) (by linarith)).1
  have h0 : 0 ≤ s.re - 2 := by linarith
  have hb : (∑' n, ‖term primeLog s n‖) * (2:ℝ)^(s.re-2) ≤ ∑' n, F n := by
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun n => ?_) ((Summable.norm h).mul_right _) hF
    simp only [F,norm_term_eq,show (2:ℂ).re = 2 by norm_num]
    by_cases hp : n.Prime
    · have hn : (2:ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hpos : 0 < (n:ℝ) := by linarith
      rw [if_neg hp.ne_zero,if_neg hp.ne_zero]
      apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hn h0)
        (by positivity))
      rw [Real.rpow_sub hpos,div_mul_div_comm,mul_comm ((n:ℝ)^s.re) ((n:ℝ)^(2:ℝ)),
        mul_div_mul_right _ _ (by positivity : (n:ℝ)^s.re ≠ 0)]
    · simp [primeLog,hp]
  have hk := Real.pow_div_factorial_le_exp _ (mul_nonneg hl.le h0) 4
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at hk
  have ht := (mul_le_mul_of_nonneg_left hk (tsum_nonneg (fun n => norm_nonneg (term primeLog s n)))).trans hb
  norm_num [Nat.factorial,mul_pow] at ht
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht]

def heatHarmonic (j : ℝ) (w : ℂ) :=
  deriv (inverseHeat j) w * primeLogResolvent (inverseHeat j w)

def shiftedHeat (j δ : ℝ) (c : ℤ → ℂ) (l : ℤ) (w : ℂ) :=
  c l * heatHarmonic j (w + ((δ*(l:ℝ) : ℝ) : ℂ) * Complex.I)


def heatNode (δ : ℝ) (w : ℂ) (l : ℤ) := w + ((δ*(l:ℝ) : ℝ) : ℂ) * Complex.I

@[simp] theorem heatNode_re (δ : ℝ) (w : ℂ) (l : ℤ) :
    (heatNode δ w l).re = w.re := by simp [heatNode]

def primeMass (j : ℝ) (z : ℂ) := ∑' n, ‖term primeLog (inverseHeat j z) n‖

private theorem heat_mass_bound {j δ : ℝ} (hj : 0 < j) (hd : 0 < δ) (M : ℝ)
    (F : ℂ → ℝ) (hf : ∀ s, 0 ≤ F s)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re → F s * (s.re - 2)^4 ≤ C) :
    ∃ B K : ℝ, 0 ≤ K ∧ ∀ l : ℤ, B < |(l:ℝ)| → ∀ w : ℂ, 0 < w.re → |w.im| < M →
      1 < (inverseHeat j (heatNode δ w l)).re ∧
      F (inverseHeat j (heatNode δ w l)) ≤ K / (l:ℝ)^2 := by
  obtain ⟨C,hC,he⟩ := hdec
  refine ⟨max (2*M/δ) ((2*j+4+2*j)^2/(j*δ)), 16*C/(j*δ)^2, by positivity, ?_⟩
  intro l hl w hw him
  let z := w + ((δ*(l:ℝ) : ℝ) : ℂ) * Complex.I
  have hz : 0 < z.re := by simpa [z] using hw
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hl
  rw [div_lt_iff₀ hd] at ha
  rw [div_lt_iff₀ (mul_pos hj hd)] at hb
  have hn : 0 < |(l:ℝ)| := pos_of_mul_pos_left (lt_of_le_of_lt (sq_nonneg _) hb)
    (mul_pos hj hd).le
  have hi : j*δ*|(l:ℝ)| ≤ 2*j*|z.im| := by
    have htri := abs_sub (z.im) w.im
    rw [show z.im - w.im = δ*(l:ℝ) by simp [z],abs_mul,abs_of_pos hd] at htri
    have hδ : δ*|(l:ℝ)| ≤ 2*|z.im| := by linarith
    linarith only [mul_le_mul_of_nonneg_left hδ hj.le]
  have hg : 2*j+4 < (inverseHeat j z).re := inverseHeat_right_of_high hj hz
    (by linarith only [hb,hi])
  refine ⟨by change 1 < (inverseHeat j z).re; linarith, ?_⟩
  change F (inverseHeat j z) ≤ _
  have hsq : (j*δ)^2 * (l:ℝ)^2 ≤ 16*((inverseHeat j z).re - 2)^4 := by
    have hx := hi.trans (inverseHeat_growth hj hz)
    have hy : j*δ*|(l:ℝ)| ≤ 4*((inverseHeat j z).re - 2)^2 :=
      hx.trans (by
        have ht : 0 ≤ 3*(inverseHeat j z).re + 2*j - 4 := by linarith
        nlinarith only [mul_nonneg (sub_nonneg.mpr hg.le) ht])
    have hsq' := pow_le_pow_left₀ (by positivity) hy 2
    rw [mul_pow,sq_abs] at hsq'
    linarith only [hsq']
  have hl' := abs_pos.mp hn
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  have hF := he (inverseHeat j z) (by linarith)
  linarith only [hF, mul_le_mul_of_nonneg_left hsq (hf (inverseHeat j z))]

theorem summable_heat_mass {j δ : ℝ} (hj : 0 < j) (hd : 0 < δ)
    {w : ℂ} (hw : 0 < w.re) (F : ℂ → ℝ) (hf : ∀ s, 0 ≤ F s)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re → F s * (s.re - 2)^4 ≤ C) :
    Summable (fun l => F (inverseHeat j (heatNode δ w l))) := by
  obtain ⟨B,K,_,hb⟩ := heat_mass_bound hj hd (|w.im|+1) F hf hdec
  have hs : Summable (fun l : ℤ => K / (l:ℝ)^2) := by
    simpa only [mul_one_div] using (Real.summable_one_div_int_pow.mpr
      (show 1 < (2:ℕ) by decide)).mul_left K
  apply Summable.of_norm_bounded_eventually hs
  have he : ∀ᶠ x : ℝ in Filter.cocompact ℝ, B < |x| := by
    filter_upwards [(isCompact_Icc (a := -B) (b := B)).compl_mem_cocompact] with x hx
    by_contra! hh
    exact hx (abs_le.mp hh)
  filter_upwards [Int.tendsto_coe_cofinite.eventually he] with l hl
  rw [Real.norm_of_nonneg (hf _)]
  exact (hb l hl w hw (lt_add_one _)).2

theorem summable_primeMass {j δ : ℝ} (hj : 0 < j) (hd : 0 < δ)
    {w : ℂ} (hw : 0 < w.re) :
    Summable (fun l => primeMass j (heatNode δ w l)) :=
  summable_heat_mass hj hd hw (fun s => ∑' n, ‖term primeLog s n‖)
    (fun _ => tsum_nonneg fun _ => norm_nonneg _) resolvent_decay

private theorem high_index_bound {j δ : ℝ} (hj : 0 < j) (hd : 0 < δ)
    {c : ℤ → ℂ} (hc : ∀ l, ‖c l‖ ≤ 1) (M : ℝ) :
    ∃ B K : ℝ, 0 ≤ K ∧ ∀ l : ℤ, B < |(l:ℝ)| → ∀ w : ℂ, 0 < w.re → |w.im| < M →
      AnalyticAt ℂ (shiftedHeat j δ c l) w ∧ ‖shiftedHeat j δ c l w‖ ≤ K / (l:ℝ)^2 := by
  obtain ⟨B,K,hK,hb⟩ := heat_mass_bound hj hd M
    (fun s => ∑' n, ‖term primeLog s n‖) (fun _ => tsum_nonneg fun _ => norm_nonneg _)
    resolvent_decay
  refine ⟨B,K,hK,?_⟩
  intro l hl w hw him
  let z := heatNode δ w l
  have hz : 0 < z.re := by simpa [z] using hw
  obtain ⟨hg,hm⟩ := hb l hl w hw him
  have hshift : AnalyticAt ℂ (fun x : ℂ => x + ((δ*(l:ℝ):ℝ):ℂ)*Complex.I) w :=
    analyticAt_id.add analyticAt_const
  have ht : AnalyticAt ℂ (heatHarmonic j) z := heatHarmonic_analytic hj hz hg
  refine ⟨analyticAt_const.mul (ht.comp
    (f := fun x : ℂ => x + ((δ*(l:ℝ):ℝ):ℂ)*Complex.I) (x := w) hshift),?_⟩
  have hnorm : ‖shiftedHeat j δ c l w‖ ≤ ‖primeLogResolvent (inverseHeat j z)‖ := by
    rw [shiftedHeat,heatHarmonic,norm_mul,norm_mul]
    apply le_trans (mul_le_of_le_one_left (by positivity) (hc l))
    exact mul_le_of_le_one_left (norm_nonneg _) (inverseHeat_deriv_le hj hz)
  refine hnorm.trans (le_trans ?_ hm)
  obtain ⟨hs,he⟩ := primeLogResolvent_eq hg
  unfold z
  rw [← he]
  exact norm_tsum_le_tsum_norm (Summable.norm hs)

/-- The full transformed harmonic series on the right half-plane.
The Poisson phase is covered by the general norm-one weight condition. -/
theorem shiftedHeat_meromorphic {j δ : ℝ} (hj : 0 < j) (hd : 0 < δ)
    {c : ℤ → ℂ} (hc : ∀ l, ‖c l‖ ≤ 1) {u : ℂ} (hu : 0 < u.re) :
    Summable (fun l => shiftedHeat j δ c l u) ∧
      MeromorphicAt (fun w => ∑' l, shiftedHeat j δ c l w) u := by
  let M := |u.im| + 1
  let U := {w : ℂ | 0 < w.re ∧ |w.im| < M}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hU : u ∈ U := ⟨hu,lt_add_one _⟩
  obtain ⟨B,K,hK,hb⟩ := high_index_bound hj hd hc M
  obtain ⟨N,hN⟩ := exists_nat_gt B
  let S := Finset.Icc (-(N:ℤ)) N
  let G := fun (l : ℤ) (w : ℂ) => if l ∈ S then 0 else shiftedHeat j δ c l w
  have hi (l : ℤ) (hl : l ∉ S) : B < |(l:ℝ)| := by
    apply hN.trans
    rw [lt_abs]
    unfold S at hl
    rw [Finset.mem_Icc] at hl
    rcases lt_or_ge l (-(N:ℤ)) with hn | hn
    · right
      exact_mod_cast (show (N:ℤ) < -l by omega)
    · left
      exact_mod_cast (show (N:ℤ) < l by omega)
  have hs : Summable (fun l : ℤ => K / (l:ℝ)^2) := by
    simpa only [mul_one_div] using (Real.summable_one_div_int_pow.mpr
      (show 1 < (2:ℕ) by decide)).mul_left K
  have hn (l : ℤ) (w : ℂ) (hw : w ∈ U) : ‖G l w‖ ≤ K / (l:ℝ)^2 := by
    by_cases hl : l ∈ S
    · simp only [G,if_pos hl,norm_zero]
      positivity
    simpa only [G,if_neg hl] using (hb l (hi l hl) w hw.1 hw.2).2
  have ha (l : ℤ) : DifferentiableOn ℂ (G l) U := by
    by_cases hl : l ∈ S
    · simp only [G,if_pos hl]
      exact differentiableOn_const _
    simp only [G,if_neg hl]
    exact fun w hw => (hb l (hi l hl) w hw.1 hw.2).1.differentiableAt.differentiableWithinAt
  have htail := (Complex.differentiableOn_tsum_of_summable_norm hs ha ho hn).analyticOnNhd ho u hU
  have hmerge (w : ℂ) (hw : w ∈ U) : HasSum (fun l => shiftedHeat j δ c l w)
      (∑ l ∈ S, shiftedHeat j δ c l w + ∑' l, G l w) := by
    have ht : Summable (fun l => G l w) := .of_norm_bounded hs (fun l => hn l w hw)
    have hf : HasSum (fun l => if l ∈ S then shiftedHeat j δ c l w else 0)
        (∑ l ∈ S, shiftedHeat j δ c l w) := by
      have he : (∑ l ∈ S, if l ∈ S then shiftedHeat j δ c l w else 0) =
          ∑ l ∈ S, shiftedHeat j δ c l w :=
        Finset.sum_congr rfl fun _ hl => if_pos hl
      rw [← he]
      exact hasSum_sum_of_ne_finset_zero fun l hl => if_neg hl
    convert (hf.add ht.hasSum) using 1
    ext1 l
    by_cases hl : l ∈ S <;> simp [G,hl]
  have hfin : MeromorphicAt (fun w => ∑ l ∈ S, shiftedHeat j δ c l w) u := by
    apply MeromorphicAt.fun_sum (G := shiftedHeat j δ c)
    intro l _
    have hw : 0 < (u + ((δ*(l:ℝ) : ℝ) : ℂ) * Complex.I).re := by simpa using hu
    have hg : AnalyticAt ℂ (fun x : ℂ => x + ((δ*(l:ℝ):ℝ):ℂ)*Complex.I) u :=
      analyticAt_id.add analyticAt_const
    exact (MeromorphicAt.const (c l) u).mul
      ((heatHarmonic_meromorphic hj hw).comp_analyticAt
        (g := fun x : ℂ => x + ((δ*(l:ℝ):ℝ):ℂ)*Complex.I) hg)
  refine ⟨(hmerge u hU).summable,(hfin.add htail.meromorphicAt).congr ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hU)] with w hw
  exact (hmerge w hw).tsum_eq.symm

#print axioms shiftedHeat_meromorphic

def samplingPhase (a : ℝ) (l : ℤ) :=
  Complex.exp ((2 * Real.pi * a * (l:ℝ) : ℝ) * Complex.I)

def liftedPrimeSum (j h a β : ℝ) (y : ℂ) :=
  Complex.exp (-(a:ℂ)*y) *
    ∑' l : ℤ, shiftedHeat j (2*Real.pi/h) (samplingPhase a) l ((β:ℂ) - y/h)

theorem liftedPrimeSum_eq (j h a β : ℝ) {x y : ℂ} (he : Complex.exp x = Complex.exp y) :
    liftedPrimeSum j h a β x = liftedPrimeSum j h a β y := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  unfold liftedPrimeSum
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine (Equiv.addRight k).tsum_eq (fun l : ℤ => Complex.exp (-(a:ℂ)*x) *
      shiftedHeat j (2*Real.pi/h) (samplingPhase a) l ((β:ℂ) - x/h)) |>.symm.trans ?_
  apply tsum_congr
  intro l
  simp only [Equiv.coe_addRight,shiftedHeat,samplingPhase,← mul_assoc,← Complex.exp_add]
  rw [hk]
  push_cast
  congr 2 <;> ring

/-- A global meromorphic function of z on the punctured continuation disk.
The local log may cross the principal branch cut. -/
theorem sampledPrimeSum_meromorphic {j h : ℝ} (hj : 0 < j) (hh : 0 < h)
    (a β : ℝ) {z : ℂ} (hz : z ≠ 0) (hr : ‖z‖ < Real.exp (h * β)) :
    MeromorphicAt (fun w => liftedPrimeSum j h a β (Complex.log w)) z := by
  let g := fun w : ℂ => Complex.log z + Complex.log (w / z)
  have hg : AnalyticAt ℂ g z :=
    analyticAt_const.add ((analyticAt_id.div analyticAt_const hz).clog
      (by simp [hz, Complex.slitPlane]))
  have hf : AnalyticAt ℂ (fun w => (β:ℂ) - g w / h) z :=
    analyticAt_const.sub (hg.div analyticAt_const (by exact_mod_cast hh.ne'))
  have hu : 0 < ((β:ℂ) - g z / h).re := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re, sub_pos,
      show g z = Complex.log z by simp [g,hz],Complex.log_re]
    have ht := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz)).mpr hr
    rw [div_lt_iff₀ hh]
    linarith
  have hc (l : ℤ) : ‖samplingPhase a l‖ ≤ 1 := by
    simp [samplingPhase,Complex.norm_exp]
  have hm := (shiftedHeat_meromorphic hj (by positivity : 0 < 2*Real.pi/h) hc hu).2
  have ha : AnalyticAt ℂ (fun w => Complex.exp (-(a:ℂ) * g w)) z :=
    (analyticAt_const.mul hg).cexp
  apply (ha.meromorphicAt.mul (hm.comp_analyticAt (g := fun w => (β:ℂ) - g w / h) hf)).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hz)] with w hw
  apply liftedPrimeSum_eq
  dsimp [g]
  rw [Complex.exp_add,Complex.exp_log hz,Complex.exp_log (div_ne_zero hw hz),
    Complex.exp_log hw,mul_div_cancel₀ _ hz]

#print axioms sampledPrimeSum_meromorphic

end RiemannResearch.Analysis.PrimeRuns
