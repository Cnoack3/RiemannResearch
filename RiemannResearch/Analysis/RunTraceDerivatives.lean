import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.DerivativeSublevel
import RiemannResearch.Analysis.PowerSumIsolation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Derivatives of the normalized Gaussian zero trace

Source: user-provided argument, Prime Windows and Fixed Zeros, §§2–3.
The calculation includes every mode in the cutoff. Only the leading modes
enter the degree of the small-value bound.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate PrimePhasePassage.SharedArray

def traceNode (j : ℕ) (d : ℝ) (z : ℂ) : ℂ :=
  (rate j z - d : ℝ) + (freq j z : ℂ) * Complex.I

def traceTerm (j : ℕ) (d : ℝ) (k : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  (zeroMult z : ℂ) * Complex.exp ((t : ℂ) * traceNode j d z) * traceNode j d z ^ k

def traceJet (j : ℕ) (d : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ z ∈ modes j, 2 * (traceTerm j d k t z).re

theorem traceJet_zero (j : ℕ) (d t : ℝ) :
    traceJet j d 0 t = Real.exp (-(t*d)) * runTrace j t := by
  rw [runTrace_scaled,traceJet]
  apply Finset.sum_congr rfl
  intro z _
  simp [traceTerm,traceNode,Complex.exp_re,Complex.mul_re,Complex.mul_im,wave]
  ring

theorem traceJet_deriv (j : ℕ) (d : ℝ) : DerivativeTower (traceJet j d) := by
  intro k t
  unfold traceJet
  apply HasDerivAt.fun_sum
  intro z _
  have ht : HasDerivAt (fun x => traceTerm j d k x z) (traceTerm j d (k+1) t z) t := by
    let w := traceNode j d z
    have h := ((((hasDerivAt_id' (t:ℂ)).mul_const w).cexp.const_mul
      (zeroMult z : ℂ)).mul_const (w^k)).comp_ofReal
    simp only [one_mul] at h
    unfold traceTerm
    convert h using 1
    unfold w
    rw [pow_succ]
    ring
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht).const_mul 2

theorem traceTerm_norm (j : ℕ) (d : ℝ) (k : ℕ) (t : ℝ) (z : ℂ) :
    ‖traceTerm j d k t z‖ = (zeroMult z:ℝ) * Real.exp (t*(rate j z-d)) *
      ‖traceNode j d z‖ ^ k := by
  simp [traceTerm,Complex.norm_exp,traceNode,Complex.mul_re]

theorem traceJet_bounded {j : ℕ} {d : ℝ} (h : ∀ z ∈ modes j, rate j z ≤ d) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k ≤ m, ∀ t : ℝ, 0 ≤ t → |traceJet j d k t| ≤ B := by
  let b := fun k : ℕ => ∑ z ∈ modes j, 2 * ((zeroMult z:ℝ) * ‖traceNode j d z‖^k)
  have hb (k : ℕ) : 0 ≤ b k := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨1 + ∑ k ∈ Finset.range (m+1), b k, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun k _ => hb k),?_⟩
  intro k hk t ht
  refine le_trans (b := b k) ?_ (le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f := b) (fun i _ => hb i) (Finset.mem_range.mpr (by omega))))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z hz
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Complex.abs_re_le_norm _).trans
  rw [traceTerm_norm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (h z hz)))))
      (by positivity)

def leaderJet (j : ℕ) (d : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ z ∈ leaders j d, 2 * (traceTerm j d k t z).re

theorem traceJet_remainder {j : ℕ} {d : ℝ} (h : ∀ z ∈ modes j, rate j z ≤ d) (k : ℕ) :
    Tendsto (fun t => traceJet j d k t - leaderJet j d k t) atTop (𝓝 0) := by
  let s := (modes j).filter (fun z => ¬rate j z = d)
  have dec (z : ℂ) (hz : z ∈ s) :
      Tendsto (fun t => 2 * (traceTerm j d k t z).re) atTop (𝓝 0) := by
    obtain ⟨hm,hne⟩ := Finset.mem_filter.mp hz
    have hp := sub_pos.mpr (lt_of_le_of_ne (h z hm) hne)
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const hp)
    have hl := (((he.const_mul (zeroMult z:ℝ)).mul_const (‖traceNode j d z‖^k)).const_mul 2)
    simp only [Function.comp_def,id_eq,mul_zero,zero_mul] at hl
    apply squeeze_zero_norm (fun t => ?_) hl
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      show -(t*(d-rate j z)) = t*(rate j z-d) by ring,← traceTerm_norm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
  have hl := tendsto_finsetSum s dec
  rw [Finset.sum_const_zero] at hl
  apply hl.congr'
  filter_upwards with t
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (Finset.sum_filter_add_sum_filter_not
    (modes j) (fun z => rate j z = d) (fun z => 2 * (traceTerm j d k t z).re)))

theorem leaderJet_lower {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hne : (leaders j d).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ∃ k < 2*(leaders j d).card, c ≤ |leaderJet j d k t| := by
  classical
  obtain ⟨z,hz⟩ := hne
  let s := leaders j d ×ˢ (Finset.univ : Finset Bool)
  let node := fun i : ℂ × Bool => if i.2 then traceNode j d i.1 else conj (traceNode j d i.1)
  have hi : (z,true) ∈ s := Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩
  have sep (i : ℂ × Bool) (hi' : i ∈ s) (hne' : i ≠ (z,true)) : node i ≠ node (z,true) := by
    rcases i with ⟨w,b⟩
    have hw := (Finset.mem_product.mp hi').1
    intro he
    have hh := congrArg Complex.im he
    cases b with
    | true =>
      have heq : freq j w = freq j z := by simpa [node,traceNode] using hh
      have hwz : (⟨w,hw⟩ : ↥(leaders j d)) = ⟨z,hz⟩ := leading_injective j hj d heq
      exact hne' (Prod.ext (congrArg Subtype.val hwz) rfl)
    | false =>
      simp [node,traceNode] at hh
      linarith [freq_pos hj (Finset.mem_filter.mp hw).1, freq_pos hj (Finset.mem_filter.mp hz).1]
  obtain ⟨C,hC,h⟩ := isolate_power_sum node (z,true) s hi sep
  have hp : (0:ℝ) < zeroMult z := by exact_mod_cast multiplicity_pos (Finset.mem_filter.mp hz).1
  refine ⟨(zeroMult z:ℝ)/C,by positivity,fun t => ?_⟩
  let a := fun i : ℂ × Bool =>
    if i.2 then traceTerm j d 0 t i.1 else conj (traceTerm j d 0 t i.1)
  obtain ⟨k,hk,he⟩ := h a
  have hk' : k < 2 * (leaders j d).card := by simpa [s,Nat.mul_comm] using hk
  refine ⟨k,hk',?_⟩
  have iden : (∑ i ∈ s, a i * node i ^ k) = (leaderJet j d k t : ℂ) := by
    rw [leaderJet,Complex.ofReal_sum,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro w _
    have hw := Complex.add_conj (traceTerm j d k t w)
    simp only [Fintype.sum_bool, a,node, Bool.false_eq_true, ↓reduceIte, ← map_pow, ← map_mul]
    simp only [traceTerm,pow_zero,mul_one] at hw ⊢
    simpa using hw
  have hn : ‖a (z,true)‖ = (zeroMult z:ℝ) := by
    change ‖traceTerm j d 0 t z‖ = _
    simp [traceTerm_norm,(Finset.mem_filter.mp hz).2]
  rw [iden,Complex.norm_real,Real.norm_eq_abs,hn] at he
  rwa [div_le_iff₀ hC,mul_comm]

theorem traceJet_large {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hne : (leaders j d).Nonempty)
    (h : ∀ z ∈ modes j, rate j z ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, ∃ k ≤ 2*(leaders j d).card-1, 2*c ≤ |traceJet j d k t| := by
  obtain ⟨c,hc,hl⟩ := leaderJet_lower hj hne
  refine ⟨c/4,by positivity,?_⟩
  have hu : ∀ᶠ t in atTop, ∀ k ∈ Finset.range (2*(leaders j d).card),
      traceJet j d k t - leaderJet j d k t ∈ Metric.ball (0 : ℝ) (c/2) :=
    (Finset.eventually_all (Finset.range (2*(leaders j d).card))).mpr
    (fun k _ => (traceJet_remainder h k).eventually (Metric.ball_mem_nhds 0
      (show 0 < c/2 by positivity)))
  filter_upwards [hu] with t ht
  obtain ⟨k,hk,he⟩ := hl t
  have hh := ht k (Finset.mem_range.mpr hk)
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh
  refine ⟨k,by omega,?_⟩
  linarith [abs_sub_abs_le_abs_sub (leaderJet j d k t) (traceJet j d k t),
    abs_sub_comm (leaderJet j d k t) (traceJet j d k t)]

end RiemannResearch.Analysis.PrimeRuns
