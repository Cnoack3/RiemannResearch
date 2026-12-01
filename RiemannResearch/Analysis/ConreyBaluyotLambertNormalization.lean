import RiemannResearch.Analysis.PowerSumCutoff
import RiemannResearch.Analysis.ConreyBaluyotPositiveMellinWeight
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.Ring.GeomSum

/-! Finite-scale bounds on Baluyot's actual Mellin normalization (dissertation,
equation (1.2.7)). A comparison of consecutive blocks of Dirichlet coefficients
controls the mass on both sides of any integer cutoff. The sharp geometric
ratio of a single Lambert row controls the true Möbius coefficients. -/

noncomputable section
open Complex Filter
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

/-- The scalar kernel averaged by the normalized Dirichlet series. -/
def lambertFactor (t : ℝ) : ℝ := t / (Real.exp t - 1)

private theorem factor_pos {t : ℝ} (ht : 0 < t) : 0 < lambertFactor t :=
  div_pos ht (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))

private theorem factor_le_one {t : ℝ} (ht : 0 < t) : lambertFactor t ≤ 1 := by
  apply (div_le_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))).mpr
  linarith [Real.add_one_le_exp t]

theorem lambertFactor_antitoneOn : AntitoneOn lambertFactor (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have h := convexOn_exp.secant_mono_aux2 (Set.mem_univ (0:ℝ)) (Set.mem_univ b) ha hab
  simp only [Real.exp_zero,sub_zero] at h
  have h₁ := (div_le_div_iff₀ ha hb).mp h
  apply (div_le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha))).mpr
  linarith only [h₁]

private def mass (s : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1)^(-s)

private theorem mass_pos (s : ℝ) (n : ℕ) : 0 < mass s n :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem mass_summable {s : ℝ} (hs : 1 < s) : Summable (mass s) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show -s < -1 by linarith))
  change Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s))
  simpa only [Nat.cast_add,Nat.cast_one] using h

private theorem mass_tsum {s : ℝ} (hs : 1 < s) :
    (∑' j : ℕ, mass s j) = (riemannZeta (s : ℂ)).re := by
  let f := fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (s:ℂ) n‖
  have h0 : f 0 = 0 := by simp [f]
  have hsumm := (LSeriesSummable_one_iff.mpr (show 1 < (s:ℂ).re by simpa using hs)).norm
  have h := hsumm.sum_add_tsum_nat_add 1
  change (∑ n ∈ Finset.range 1, f n) + (∑' j : ℕ, f (j+1)) = ∑' j : ℕ, f j at h
  rw [Finset.sum_range_one,h0,zero_add] at h
  rw [riemannZeta_real_eq_tsum_norm hs,Complex.ofReal_re,← h]
  apply tsum_congr; intro n
  simp [f,mass,LSeries.norm_term_eq,Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)+1)]

/-- Direct block comparison for the probability mass of the zeta distribution
beyond N. The resulting enclosure has relative width at most 1/ζ(s). -/
private theorem block_tail {s : ℝ} (hs : 1 < s) {N : ℕ} (hN : 0 < N) :
    (N:ℝ)^(1-s)*((∑' j : ℕ, mass s j)-1) ≤ ∑' j : ℕ, mass s (N+j) ∧
      (∑' j : ℕ, mass s (N+j)) ≤ (N:ℝ)^(1-s)*(∑' j : ℕ, mass s j) := by
  let f := mass s
  let Q := (N:ℝ)^(-s)
  let C := (N:ℝ)^(1-s)
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hc : C = (N:ℝ)*Q := by
    dsimp [C,Q]; rw [sub_eq_add_neg,Real.rpow_add hNr,Real.rpow_one]
  have hb (k r : ℕ) (hr : r < N) :
      Q*f (k+1) ≤ f (N+(k*N+r)) ∧ f (N+(k*N+r)) ≤ Q*f k := by
    have h₁ : (N:ℝ)*((k:ℝ)+1) ≤ ((N+(k*N+r):ℕ):ℝ)+1 := by
      push_cast; nlinarith only [Nat.cast_nonneg (α:=ℝ) r]
    have h₂ : ((N+(k*N+r):ℕ):ℝ)+1 ≤ (N:ℝ)*(((k+1:ℕ):ℝ)+1) := by
      have hr' : (r:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hr
      push_cast; nlinarith only [hr']
    dsimp [Q,f,mass]
    rw [← Real.mul_rpow hNr.le (by positivity), ← Real.mul_rpow hNr.le (by positivity)]
    constructor
    · exact Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (by linarith)
    · exact Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by linarith)
  have hblock (k : ℕ) :
      C*f (k+1) ≤ ∑ r ∈ Finset.range N, f (N+(k*N+r)) ∧
      (∑ r ∈ Finset.range N, f (N+(k*N+r))) ≤ C*f k := by
    constructor
    · have h := Finset.sum_le_sum (s:=Finset.range N) (fun r hr => (hb k r (Finset.mem_range.mp hr)).1)
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc, mul_assoc] using h
    · have h := Finset.sum_le_sum (s:=Finset.range N) (fun r hr => (hb k r (Finset.mem_range.mp hr)).2)
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc, mul_assoc] using h
  have hfinite (L : ℕ) :
      C*(∑ j ∈ Finset.range L, f (j+1)) ≤ ∑ j ∈ Finset.range (L*N), f (N+j) ∧
      (∑ j ∈ Finset.range (L*N), f (N+j)) ≤ C*(∑ j ∈ Finset.range L, f j) := by
    induction L with
    | zero => simp
    | succ L ih =>
      have hmid := Finset.sum_range_add (fun j : ℕ => f (N+j)) (L*N) N
      simp only [Nat.succ_mul, hmid, Finset.sum_range_succ, mul_add]
      exact ⟨add_le_add ih.1 (hblock L).1,add_le_add ih.2 (hblock L).2⟩
  have hf : Summable f := mass_summable hs
  have ht : Summable (fun j : ℕ => f (N+j)) := by simpa only [Nat.add_comm] using (summable_nat_add_iff N).mpr hf
  have hf1 := (summable_nat_add_iff 1).mpr hf
  have hsplit := hf.sum_add_tsum_nat_add 1
  have hf0 : f 0 = 1 := by simp [f,mass]
  rw [Finset.sum_range_one,hf0] at hsplit
  have heq : (∑' j : ℕ, f j)-1 = ∑' j : ℕ, f (j+1) := by linarith only [hsplit]
  change C*((∑' j : ℕ, f j)-1) ≤ ∑' j : ℕ, f (N+j) ∧ _
  constructor
  · rw [heq]
    apply le_of_tendsto (hf1.hasSum.tendsto_sum_nat.const_mul C)
    exact Filter.Eventually.of_forall fun n => (hfinite n).1.trans
      (ht.sum_le_tsum _ fun j _ => (mass_pos s _).le)
  · apply le_of_tendsto ht.hasSum.tendsto_sum_nat
    apply Filter.Eventually.of_forall
    intro n
    have hsub : n ≤ n*N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hN
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
      (fun j _ _ => (mass_pos s _).le)).trans ((hfinite n).2.trans
      (mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun j _ => (mass_pos s _).le) (Real.rpow_nonneg hNr.le _)))

private def scaledRow (σ x : ℝ) (j : ℕ) : ℝ :=
  mass (2*σ) j * lambertFactor (((j:ℝ)+1)/x)

private theorem scaledRow_eq {σ x : ℝ} (_hx : 0 < x) (j : ℕ) :
    scaledRow σ x j = weightLambertRow σ x (j+1) / x := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  simp only [scaledRow,mass,lambertFactor,weightLambertRow,Nat.succ_ne_zero,↓reduceIte,
    Nat.cast_add,Nat.cast_one,Real.rpow_sub_one hj.ne',inv_div,Real.rpow_neg hj.le]
  ring

private theorem scaledRow_complete {σ x : ℝ} (hσ : 1/2 < σ) (hx : 0 < x) :
    Summable (scaledRow σ x) ∧
      (∑' j : ℕ, scaledRow σ x j) = (weight σ x).re * (riemannZeta ((2*σ:ℝ):ℂ)).re := by
  have hl := summable_weightLambertRow σ hx
  have h₁ := (summable_nat_add_iff 1).mpr hl
  have hs : Summable (scaledRow σ x) := (h₁.mul_right x⁻¹).congr
    (fun n => by simp only [scaledRow_eq hx, div_eq_mul_inv])
  have hz : riemannZeta ((2*σ:ℝ):ℂ) = ((riemannZeta ((2*σ:ℝ):ℂ)).re:ℂ) := by
    rw [riemannZeta_real_eq_tsum_norm (by linarith)]; simp
  have h := congrArg Complex.re (weight_mul_scale_zeta_eq_lambert hσ hx)
  rw [hz] at h
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,
    mul_zero,add_zero,sub_zero] at h
  have hsplit := hl.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, show weightLambertRow σ x 0 = 0 by simp [weightLambertRow],
    zero_add] at hsplit
  refine ⟨hs,?_⟩
  rw [tsum_congr (scaledRow_eq hx), tsum_div_const]
  apply (div_eq_iff hx.ne').mpr
  calc
    _ = ∑' m : ℕ, weightLambertRow σ x m := hsplit
    _ = _ := by linarith only [h]

/-- All-scale head-and-tail enclosure. Any positive integer cutoff may be
selected after the abscissa and the scale; all constants are explicit. -/
theorem weight_re_block_bounds {σ x : ℝ} (hσ : 1/2 < σ) (hx : 0 < x)
    {N : ℕ} (hN : 0 < N) :
    lambertFactor ((N:ℝ)/x) * (1-(N:ℝ)^(1-2*σ)) ≤ (weight σ x).re ∧
    (weight σ x).re ≤ 1 - (1-lambertFactor (((N:ℝ)+1)/x)) *
      (N:ℝ)^(1-2*σ) * (1-((riemannZeta ((2*σ:ℝ):ℂ)).re)⁻¹) := by
  let Z := (riemannZeta ((2*σ:ℝ):ℂ)).re
  let f := mass (2*σ)
  let g := scaledRow σ x
  let Q := (N:ℝ)^(1-2*σ)
  let b := lambertFactor ((N:ℝ)/x)
  let c := lambertFactor (((N:ℝ)+1)/x)
  have hs : 1 < 2*σ := by linarith
  have hf : Summable f := mass_summable hs
  have hZ : ∑' j, f j = Z := mass_tsum hs
  have hZp : 0 < Z := by
    rw [← hZ]; exact lt_of_lt_of_le (mass_pos _ 0) (hf.le_tsum 0 fun j _ => (mass_pos _ j).le)
  obtain ⟨hg, hG⟩ := scaledRow_complete hσ hx
  have hsplit := hf.sum_add_tsum_nat_add N
  rw [hZ] at hsplit
  have hblock := block_tail hs hN
  rw [mass_tsum hs] at hblock
  have hTail : (∑' j, f (j+N)) ≤ Q*Z := by simpa only [Nat.add_comm] using hblock.2
  have hTail' : Q*(Z-1) ≤ ∑' j, f (j+N) := by simpa only [Nat.add_comm] using hblock.1
  have hb : 0 < b := factor_pos (div_pos (Nat.cast_pos.mpr hN) hx)
  have hc : 0 < c := factor_pos (div_pos (by positivity) hx)
  have hc1 : c ≤ 1 := factor_le_one (div_pos (by positivity) hx)
  have hgn (j : ℕ) : 0 ≤ g j := mul_nonneg (mass_pos _ _).le (factor_pos (div_pos (by positivity) hx)).le
  constructor
  · suffices he : b*(1-Q)*Z ≤ (weight σ x).re*Z from le_of_mul_le_mul_right he hZp
    have hsum : b*(∑ j ∈ Finset.range N, f j) ≤ ∑ j ∈ Finset.range N, g j := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
      have hjN : (j:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
      have hb' := lambertFactor_antitoneOn (div_pos (by positivity : 0 < (j:ℝ)+1) hx)
        (div_pos (Nat.cast_pos.mpr hN) hx) (div_le_div_of_nonneg_right hjN hx.le)
      change b*f j ≤ f j * _
      rw [mul_comm b]; exact mul_le_mul_of_nonneg_left hb' (mass_pos _ _).le
    have htotal := hsum.trans (hg.sum_le_tsum _ fun j _ => hgn j)
    have hh : (1-Q)*Z ≤ ∑ j ∈ Finset.range N, f j := by linarith only [hsplit,hTail]
    have hh' := mul_le_mul_of_nonneg_left hh hb.le
    change (∑' j, g j) = (weight σ x).re*Z at hG
    linarith only [hh',htotal,hG]
  · suffices hmain : (weight σ x).re * Z ≤ (1-(1-c)*Q*(1-Z⁻¹))*Z from
      le_of_mul_le_mul_right hmain hZp
    have hsplitg := hg.sum_add_tsum_nat_add N
    rw [hG] at hsplitg
    have head : (∑ j ∈ Finset.range N, g j) ≤ ∑ j ∈ Finset.range N, f j := by
      apply Finset.sum_le_sum; intro j _
      exact (mul_le_mul_of_nonneg_left (factor_le_one (div_pos (by positivity) hx)) (mass_pos _ _).le).trans_eq (mul_one _)
    have tail : (∑' j, g (j+N)) ≤ c*(∑' j, f (j+N)) := by
      rw [← tsum_mul_left]
      apply ((summable_nat_add_iff N).mpr hg).tsum_le_tsum _ (((summable_nat_add_iff N).mpr hf).mul_left c)
      intro j
      have hle : (N:ℝ)+1 ≤ ((j+N:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hc' := lambertFactor_antitoneOn (div_pos (by positivity : 0 < (N:ℝ)+1) hx)
        (div_pos (by positivity : 0 < ((j+N:ℕ):ℝ)+1) hx) (div_le_div_of_nonneg_right hle hx.le)
      change f (j+N)*_ ≤ c*f (j+N)
      rw [mul_comm c]; exact mul_le_mul_of_nonneg_left hc' (mass_pos _ _).le
    change (weight σ x).re * Z ≤ (1-(1-c)*Q*(1-Z⁻¹))*Z
    have hcancel : (1-Z⁻¹)*Z = Z-1 := by field_simp
    have hineq := mul_le_mul_of_nonneg_left hTail' (sub_nonneg.mpr hc1)
    calc
      _ ≤ Z-(1-c)*(∑' j, f (j+N)) := by linarith only [hsplit,hsplitg,head,tail]
      _ ≤ Z-(1-c)*Q*(Z-1) := by linarith only [hineq]
      _ = _ := by rw [← hcancel]; ring



/-- Once x ≥ N, a lower bound depending only on the coupled strike survives
as σ approaches the half-line. -/
theorem weight_re_lower_of_coupled_strike {σ x u : ℝ} (hσ : 1/2 < σ)
    {N : ℕ} (hN : 0 < N) (hx : (N:ℝ) ≤ x)
    (hu : u ≤ (2*σ-1)*Real.log N) :
    (1-Real.exp (-u))/(Real.exp 1-1) ≤ (weight σ x).re := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hx' := hn.trans_le hx
  have hpow : (N:ℝ)^(1-2*σ) ≤ Real.exp (-u) := by
    rw [Real.rpow_def_of_pos hn]
    apply Real.exp_le_exp.mpr
    linarith only [hu]
  have hpow1 : (N:ℝ)^(1-2*σ) ≤ 1 := by
    have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
    exact (Real.rpow_le_rpow_of_exponent_le hNr (show 1-2*σ ≤ 0 by linarith)).trans_eq (Real.rpow_zero _)
  have hk := lambertFactor_antitoneOn (div_pos hn hx') (by norm_num : (0:ℝ)<1)
    ((div_le_one hx').mpr hx)
  calc
    _ = lambertFactor 1 * (1-Real.exp (-u)) := by simp [lambertFactor,div_eq_mul_inv,mul_comm]
    _ ≤ lambertFactor 1 * (1-(N:ℝ)^(1-2*σ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hpow]) (factor_pos (by norm_num)).le
    _ ≤ _ := (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hpow1)).trans (weight_re_block_bounds hσ hx' hN).1

/-- On the coupled line the previous asymptotic denominator bound becomes
a strict finite-scale lower bound. The comparison constant is e⁻¹+e⁻². -/
theorem one_half_lt_weight_re_of_coupled_strike {σ x : ℝ} (hσ : 1/2 < σ)
    {N : ℕ} (hN : 0 < N) (hx : (N:ℝ) ≤ x)
    (hu : 2 ≤ (2*σ-1)*Real.log N) : 1/2 < (weight σ x).re := by
  let E := Real.exp 1
  have hE : 1 < E := Real.one_lt_exp_iff.mpr (by norm_num)
  have hEpos : 0 < E := zero_lt_one.trans hE
  have hEhi : E ≤ 68/25 := by dsimp [E]; linarith [Real.exp_one_lt_d9]
  have hi : (68/25:ℝ)⁻¹ ≤ E⁻¹ := inv_anti₀ hEpos hEhi
  have hh : (1/2:ℝ) < E⁻¹+E⁻¹*E⁻¹ := calc
    _ < (68/25:ℝ)⁻¹+(68/25:ℝ)⁻¹*(68/25:ℝ)⁻¹ := by norm_num
    _ ≤ _ := add_le_add hi (mul_le_mul hi hi (by norm_num) (inv_nonneg.mpr hEpos.le))
  have he : Real.exp (-2) = (E*E)⁻¹ := by
    rw [Real.exp_neg,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  have hfactor : E⁻¹+E⁻¹*E⁻¹ = (1-Real.exp (-2))/(Real.exp 1-1) := by
    rw [he]; change _ = _/(E-1)
    field_simp [hEpos.ne',sub_ne_zero.mpr hE.ne']; ring
  exact (hh.trans_eq hfactor).trans_le (weight_re_lower_of_coupled_strike hσ hN hx hu)

/-- Direct finite-scale denominator on the moving strike, with no rounding
hypothesis. The chosen cutoff is the ceiling of the square root. -/
theorem weight_re_lower_at_real_strike {σ x : ℝ} (hσ : 1 / 2 < σ)
    (hx : 36 ≤ x) (hu : 2 ≤ (2 * σ - 1) * Real.log x) :
    (4 / 5 : ℝ) * (1 - Real.exp (-1)) ≤ (weight σ x).re := by
  let N := ⌈Real.sqrt x⌉₊
  have hx' : 0 < x := by linarith
  have hrp := Real.sqrt_pos.mpr hx'
  have hr := Real.sq_sqrt hx'.le
  have hr6 : 6 ≤ Real.sqrt x := calc
    (6 : ℝ) = Real.sqrt 36 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt hx
  have hN : 0 < N := Nat.ceil_pos.mpr hrp
  have hNr : Real.sqrt x ≤ (N : ℝ) := Nat.le_ceil _
  have hNmax : (N : ℝ) ≤ Real.sqrt x + 1 := (Nat.ceil_lt_add_one hrp.le).le
  have hNx : (N : ℝ) / x ≤ 1 / 5 := (div_le_div_iff₀ hx' (by norm_num)).mpr (by
    nlinarith only [hNmax, hr, hr6, mul_nonneg (sub_nonneg.mpr hr6) hrp.le])
  have hlog := Real.log_le_log hrp hNr
  rw [Real.log_sqrt hx'.le] at hlog
  have hd : 0 < 2 * σ - 1 := by linarith
  have hstrike : 1 ≤ (2 * σ - 1) * Real.log N := by
    linarith only [hu, mul_le_mul_of_nonneg_left hlog hd.le]
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow : (N : ℝ) ^ (1 - 2 * σ) ≤ Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hn, Real.exp_le_exp]
    linarith only [hstrike]
  have ham := Real.add_one_le_exp (-(1 / 5 : ℝ))
  have hex := mul_le_mul_of_nonneg_right ham (Real.exp_pos (1/5)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hex
  have hb : (4 / 5 : ℝ) ≤ lambertFactor (1 / 5) := by
    apply (le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))).mpr
    linarith only [hex]
  have hm := lambertFactor_antitoneOn (div_pos hn hx') (by norm_num : (0 : ℝ) < 1/5) hNx
  exact (mul_le_mul (hb.trans hm) (sub_le_sub_left hpow 1)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) (factor_pos (div_pos hn hx')).le).trans
    (weight_re_block_bounds hσ hx' hN).1

theorem one_half_lt_weight_re_at_real_strike {σ x : ℝ} (hσ : 1 / 2 < σ)
    (hx : 36 ≤ x) (hu : 2 ≤ (2 * σ - 1) * Real.log x) :
    1 / 2 < (weight σ x).re := by
  have h : (8/3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he : Real.exp (-1) < 3/8 := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [h]
  exact lt_of_lt_of_le (by linarith only [he]) (weight_re_lower_at_real_strike hσ hx hu)

private def geometricDenominator (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.exp t ^ j

private theorem denom_pos {n : ℕ} (hn : 0 < n) (t : ℝ) :
    0 < geometricDenominator n t := by
  apply Finset.sum_pos
  · intro j _; exact pow_pos (Real.exp_pos _) _
  · exact ⟨0,Finset.mem_range.mpr hn⟩

private theorem denom_mul (n : ℕ) (t : ℝ) :
    geometricDenominator n t*(Real.exp t-1) = Real.exp ((n:ℝ)*t)-1 := by
  rw [Real.exp_nat_mul]
  exact geom_sum_mul (Real.exp t) n

private theorem denom_mono (n : ℕ) : Monotone (geometricDenominator n) := by
  intro a b h
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) j

private theorem factor_nat_mul {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    lambertFactor ((n:ℝ)*t) = ((n:ℝ)/geometricDenominator n t)*lambertFactor t := by
  have hg := denom_pos hn t
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  unfold lambertFactor
  rw [← denom_mul]
  field_simp

/-- The exact maximum of the Lambert row contraction over positive integer
rows is attained at row one. This yields the geometric rather than the
arithmetic-geometric mean envelope for the full Möbius coefficient. -/
theorem norm_mollifierCoefficient_le_lambertRatio {σ y : ℝ} (hσ : 1/2 < σ)
    (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    ‖mollifierCoefficient σ y n‖ ≤ ‖(ArithmeticFunction.moebius n : ℂ)‖ *
      ((n:ℝ)*(Real.exp (1/y)-1)/(Real.exp ((n:ℝ)/y)-1)) := by
  let t := 1/y
  let R := (n:ℝ)/geometricDenominator n t
  let Z := (riemannZeta ((2*σ:ℝ):ℂ)).re
  have ht := one_div_pos.mpr hy
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hyn : 0 < y/(n:ℝ) := div_pos hy hn'
  have hZ : 0 < Z := by
    rw [show Z = ∑' j : ℕ, mass (2*σ) j by exact (mass_tsum (by linarith)).symm]
    exact lt_of_lt_of_le (mass_pos _ 0) ((mass_summable (by linarith)).le_tsum 0 fun j _ => (mass_pos _ j).le)
  obtain ⟨hl,hl'⟩ := scaledRow_complete hσ hyn
  obtain ⟨hr,hr'⟩ := scaledRow_complete hσ hy
  have h := hl.tsum_le_tsum (g := fun j => R*scaledRow σ y j) (fun j => by
    let v := ((j:ℝ)+1)/y
    have hv : 0 < v := div_pos (by positivity) hy
    have htv : t ≤ v := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) j]) hy.le
    have hratio : (n:ℝ)/geometricDenominator n v ≤ R :=
      div_le_div_of_nonneg_left hn'.le (denom_pos hn t) (denom_mono n htv)
    have hfactor := mul_le_mul_of_nonneg_right hratio (factor_pos hv).le
    calc
      _ = mass (2*σ) j * lambertFactor ((n:ℝ)*v) := by
        dsimp [scaledRow,v]
        congr 2
        field_simp
      _ ≤ mass (2*σ) j * (R*lambertFactor v) := by
        rw [factor_nat_mul hn hv]
        exact mul_le_mul_of_nonneg_left hfactor (mass_pos _ _).le
      _ = _ := by dsimp [scaledRow,v]; ring) (hr.mul_left R)
  rw [tsum_mul_left, hl', hr'] at h
  change (weight σ (y/n)).re * Z ≤ R * ((weight σ y).re * Z) at h
  rw [← mul_assoc] at h
  have hratio := le_of_mul_le_mul_right h hZ
  have he (z : ℝ) (hz : 0 < z) : weight σ z = ((weight σ z).re:ℂ) := by
    apply Complex.ext <;> simp [weight_im_eq_zero (σ:=σ) hz]
  rw [mollifierCoefficient,norm_mul,norm_div,he _ hyn,he _ hy,
    Complex.norm_of_nonneg (weight_re_pos_of_pos hσ hyn).le,
    Complex.norm_of_nonneg (weight_re_pos_of_pos hσ hy).le]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hR : R = (n:ℝ)*(Real.exp (1/y)-1)/(Real.exp ((n:ℝ)/y)-1) := by
    have he' := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    rw [show (n:ℝ)/y = (n:ℝ)*t by dsimp [t]; ring, ← denom_mul]
    dsimp [R,t] at *
    field_simp [(denom_pos hn (1/y)).ne', he'.ne']
  rw [← hR]
  exact (div_le_iff₀ (weight_re_pos_of_pos hσ hy)).mpr hratio

/-- The geometric envelope carries the full exponential tail rate. -/
theorem lambertRatio_le_nat_exp {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*(Real.exp (1/y)-1)/(Real.exp ((n:ℝ)/y)-1) ≤
      (n:ℝ)*Real.exp (-(((n:ℝ)-1)/y)) := by
  have ht := one_div_pos.mpr hy
  have h₁ := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hg := denom_pos hn (1/y)
  have hs : Real.exp (1/y)^(n-1) ≤ geometricDenominator n (1/y) :=
    Finset.single_le_sum (fun j _ => pow_nonneg (Real.exp_pos _).le j)
      (Finset.mem_range.mpr (show n-1<n by omega))
  have he : Real.exp (1/y)^(n-1) = Real.exp (((n:ℝ)-1)/y) := by
    rw [← Real.exp_nat_mul,Nat.cast_sub hn,Nat.cast_one]; congr 1; ring
  rw [he] at hs
  have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n) (Real.exp_pos _) hs
  rw [show (n:ℝ)/y = (n:ℝ)*(1/y) by ring,← denom_mul,Real.exp_neg]
  calc
    _ = (n:ℝ)/geometricDenominator n (1/y) := by field_simp [hg.ne',h₁.ne']
    _ ≤ _ := by simpa only [div_eq_mul_inv] using h

#print axioms norm_mollifierCoefficient_le_lambertRatio
#print axioms lambertRatio_le_nat_exp

#print axioms weight_re_block_bounds
#print axioms one_half_lt_weight_re_at_real_strike
/-- Integral-test enclosure for the real zeta normalizer on the right of 1. -/
theorem weightZeta_power_bounds {σ : ℝ} (hσ : 1 / 2 < σ) :
    1 / (2 * σ - 1) ≤ (riemannZeta ((2 * σ : ℝ) : ℂ)).re ∧
      (riemannZeta ((2 * σ : ℝ) : ℂ)).re ≤ 1 + 1 / (2 * σ - 1) := by
  rw [← mass_tsum (show 1 < 2 * σ by linarith only [hσ])]
  simpa only [mass, show - 1 - (2 * σ - 1) = -(2 * σ) by ring] using
    (PowerSumCutoff.mass_bounds (d := 2 * σ - 1) (by linarith only [hσ]))

private theorem lambertFactor_head {u : ℝ} (hu : 0 < u) :
    1 - lambertFactor u ≤ u := by
  have h := Real.add_one_le_exp (-u)
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hl : Real.exp (-u) ≤ lambertFactor u := by
    unfold lambertFactor
    apply (le_div_iff₀ hd).mpr
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  linarith

private theorem lambertFactor_tail {u : ℝ} (hu : 0 < u) :
    lambertFactor u ≤ 2 / u := by
  unfold lambertFactor
  apply (div_le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) hu).mpr
  nlinarith [Real.quadratic_le_exp_of_nonneg hu.le]

/-- A floor split of the positive Lambert series. The head deficit, damped tail,
and discretization of the power tail are all measured at the same scale. -/
theorem weight_re_transition_approx {σ x : ℝ} (hσ : 1 / 2 < σ)
    (hd : 2 * σ - 1 ≤ 1 / 2) (hx : 1 ≤ x) :
    |(weight σ x).re - (1 - x ^ (-(2 * σ - 1)))| ≤ 6 * (2 * σ - 1) * x ^ (-(2 * σ - 1)) := by
  let d := 2 * σ - 1
  have hdp : 0 < d := by dsimp [d]; linarith
  have hd1 : d < 1 := by dsimp [d]; linarith
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let N := ⌊x⌋₊
  let P := x ^ (-d)
  let Z := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  let f := mass (2 * σ)
  let g := scaledRow σ x
  have hs : 1 < 2 * σ := by linarith
  have hp : 0 < P := Real.rpow_pos_of_pos hx0 _
  have hf : Summable f := mass_summable hs
  have hZ : ∑' j, f j = Z := mass_tsum hs
  obtain ⟨hg, hG⟩ := scaledRow_complete hσ hx0
  change Summable g at hg
  change (∑' j, g j) = (weight σ x).re * Z at hG
  have hsplit := hf.sum_add_tsum_nat_add N
  have hsplitg := hg.sum_add_tsum_nat_add N
  rw [hZ] at hsplit
  rw [hG] at hsplitg
  have hf_eq (j : ℕ) : f j = ((j : ℝ) + 1) ^ (-1 - d) := by
    dsimp [f, mass]; congr 1; dsimp [d]; ring
  have hzBounds : 1 / d ≤ Z ∧ Z ≤ 1 + 1 / d := by
    rw [← hZ, tsum_congr hf_eq]; exact PowerSumCutoff.mass_bounds hdp
  have hzpos : 0 < Z := (one_div_pos.mpr hdp).trans_le hzBounds.1
  have hpower : x ^ (-1 - d) = P / x := by
    rw [show - 1 - d = -d - 1 by ring, Real.rpow_sub_one hx0.ne']
  have hsmall : P / x ≤ P := (div_le_self hp.le hx)
  have hT : |(∑' j, f (j + N)) - P / d| ≤ P := by
    have ht := PowerSumCutoff.tail_bounds hx hdp
    rw [hpower] at ht
    have he : (∑' j, f (j + N)) = ∑' j : ℕ, ((⌊x⌋₊:ℝ) + (j : ℝ) + 1) ^ (-1 - d) := by
      apply tsum_congr; intro j
      rw [hf_eq, Nat.cast_add, add_comm (j : ℝ) (N : ℝ)]
    rw [he]; exact ht.trans hsmall
  have hmul (j : ℕ) : f j * ((j : ℝ) + 1) = ((j : ℝ) + 1) ^ (-d) := by
    have hj : 0 < (j : ℝ) + 1 := by positivity
    rw [hf_eq, show - 1 - d = -d - 1 by ring, Real.rpow_sub_one hj.ne', div_mul_cancel₀ _ hj.ne']
  have hhead : (∑ j ∈ Finset.range N, f j) - (∑ j ∈ Finset.range N, g j) ≤ 2 * P := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ (-d) / x := by
        apply Finset.sum_le_sum; intro j _
        have h := mul_le_mul_of_nonneg_left (lambertFactor_head (u:=((j : ℝ) + 1) / x)
          (div_pos (by positivity) hx0)) (mass_pos (2 * σ) j).le
        change f j * (1 - lambertFactor (((j : ℝ) + 1) / x)) ≤ f j * (((j : ℝ) + 1) / x) at h
        change f j - f j * _ ≤ _
        rw [mul_sub, mul_one, ← mul_div_assoc, hmul] at h
        exact h
      _ ≤ (x ^ (1 - d) / (1 - d)) / x := by
        rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (PowerSumCutoff.head_le hx hdp hd1) hx0.le
      _ = P / (1 - d) := by
        have he : x ^ (1 - d) = P * x := by
          rw [show 1 - d = -d + 1 by ring, Real.rpow_add_one hx0.ne']
        rw [he]; field_simp
      _ ≤ 2 * P := by
        apply (div_le_iff₀ (by linarith : 0 < 1 - d)).mpr
        have hdhalf : d ≤ 1 / 2 := hd
        nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hdhalf)]
  have hhead0 : (∑ j ∈ Finset.range N, g j) ≤ ∑ j ∈ Finset.range N, f j := by
    apply Finset.sum_le_sum; intro j _
    exact (mul_le_mul_of_nonneg_left (factor_le_one (div_pos (by positivity) hx0))
      (mass_pos (2 * σ) j).le).trans_eq (mul_one _)
  have hgt0 : 0 ≤ ∑' j, g (j + N) := tsum_nonneg fun j =>
    mul_nonneg (mass_pos _ _).le (factor_pos (div_pos (by positivity) hx0)).le
  let a := mass (2 + d)
  have ha (j : ℕ) : a j = ((j : ℝ) + 1) ^ (-1 - (d + 1)) := by
    dsimp [a, mass]; congr 1; ring
  have hat : (∑' j, a (j + N)) ≤ (P / x) / (d + 1) + (P / x) / x := by
    have ht := (abs_le.mp (PowerSumCutoff.tail_bounds hx (show 0 < d + 1 by linarith))).2
    have ht₁ : x ^ (-(d + 1)) = P / x := by rw [show - (d + 1) = -1 - d by ring, hpower]
    have ht₂ : x ^ (-1 - (d + 1)) = (P / x) / x := by
      rw [show - 1 - (d + 1) = (-1 - d) - 1 by ring, Real.rpow_sub_one hx0.ne', hpower]
    rw [ht₁, ht₂] at ht
    have he : (∑' j, a (j + N)) = ∑' j : ℕ, ((⌊x⌋₊:ℝ) + (j : ℝ) + 1) ^ (-1 - (d + 1)) := by
      apply tsum_congr; intro j
      rw [ha, Nat.cast_add, add_comm (j : ℝ) (N : ℝ)]
    rw [he]; linarith only [ht]
  have htail : (∑' j, g (j + N)) ≤ 4 * P := by
    have has : Summable (fun j : ℕ => a (j + N)) :=
      (summable_nat_add_iff N).mpr (mass_summable (show 1 < 2 + d by linarith))
    have hsum := ((summable_nat_add_iff N).mpr hg).tsum_le_tsum (g := fun j => (2 * x) * a (j + N))
      (fun j => by
        let m : ℝ := ((j + N : ℕ) : ℝ) + 1
        have hm : 0 < m := by dsimp [m]; positivity
        have h := mul_le_mul_of_nonneg_left (lambertFactor_tail (div_pos hm hx0)) (mass_pos (2 * σ) (j + N)).le
        change f (j + N) * lambertFactor (m / x) ≤ (2 * x) * a (j + N)
        refine h.trans_eq ?_
        change f (j + N) * (2 / (m / x)) = 2 * x * a (j + N)
        rw [hf_eq, ha, show - 1 - (d + 1) = (-1 - d) - 1 by ring, Real.rpow_sub_one hm.ne']
        change m ^ (-1 - d) * (2 / (m / x)) = 2 * x * (m ^ (-1 - d) / m)
        field_simp <;> ring) (has.mul_left (2 * x))
    rw [tsum_mul_left] at hsum
    have ha' : (P / x) / (d + 1) ≤ P / x := div_le_self (div_nonneg hp.le hx0.le) (by linarith)
    have hb' : (P / x) / x ≤ P / x := div_le_self (div_nonneg hp.le hx0.le) hx
    have ha'' := mul_le_mul_of_nonneg_left (hat.trans (add_le_add ha' hb')) (show 0 ≤ 2 * x by positivity)
    calc
      _ ≤ _ := hsum.trans ha''
      _ = 4 * P := by field_simp; ring
  obtain ⟨htl, htu⟩ := abs_le.mp hT
  have hzlo := mul_le_mul_of_nonneg_left hzBounds.1 hp.le
  have hzhi := mul_le_mul_of_nonneg_left hzBounds.2 hp.le
  have hunit : 1 ≤ d * Z := by
    have h := (div_le_iff₀ hdp).mp hzBounds.1; linarith only [h]
  have hBudget := mul_le_mul_of_nonneg_left hunit (show 0 ≤ 6 * P by positivity)
  simp only [div_eq_mul_inv, one_mul, mul_add, mul_one] at hzlo hzhi htl htu hBudget
  have hbalance : ((weight σ x).re - (1 - P)) * Z =
      ((∑ j ∈ Finset.range N, g j) - ∑ j ∈ Finset.range N, f j) +
      (∑' j, g (j + N)) + (P * Z - ∑' j, f (j + N)) := by
    calc
      _ = (weight σ x).re * Z - Z + P * Z := by ring
      _ = _ := by rw [← hsplitg, ← hsplit]; ring
  have hlo : -(6 * P) ≤ ((weight σ x).re - (1 - P)) * Z := by
    rw [hbalance]; linarith only [hhead, hgt0, hzlo, htu, hp.le]
  have hhi : ((weight σ x).re - (1 - P)) * Z ≤ 6 * P := by
    rw [hbalance]; linarith only [hhead0, htail, hzhi, htl]
  change |(weight σ x).re - (1 - P)| ≤ 6 * d * P
  rw [abs_le]
  have hcost : 6 * P ≤ (6 * d * P) * Z := hBudget.trans_eq (by ring)
  constructor
  · apply le_of_mul_le_mul_right _ hzpos
    rw [neg_mul]; exact (neg_le_neg hcost).trans hlo
  · exact le_of_mul_le_mul_right (hhi.trans hcost) hzpos

#print axioms weight_re_transition_approx
/-- The two normalized mass series, indexed by the positive integers. -/
theorem weight_lambert_mass_hasSum {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 * σ)))
        (riemannZeta ((2 * σ : ℝ) : ℂ)).re ∧
    HasSum (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 * σ)) *
        lambertFactor (((j : ℝ) + 1) / x))
        ((weight σ x).re * (riemannZeta ((2 * σ : ℝ) : ℂ)).re) := by
  have hs : 1 < 2 * σ := by linarith only [hσ]
  obtain ⟨hg, he⟩ := scaledRow_complete hσ hx
  exact ⟨(mass_tsum hs) ▸ (mass_summable hs).hasSum, he ▸ hg.hasSum⟩

/-- Increasing the positive physical scale increases the actual weight. -/
theorem weight_re_mono_scale {σ x y : ℝ} (hσ : 1 / 2 < σ)
    (hx : 0 < x) (hxy : x ≤ y) : (weight σ x).re ≤ (weight σ y).re := by
  have hy := hx.trans_le hxy
  obtain ⟨hxS, hxZ⟩ := scaledRow_complete hσ hx
  obtain ⟨hyS, hyZ⟩ := scaledRow_complete hσ hy
  have hz := (one_div_pos.mpr (show 0 < 2 * σ - 1 by linarith)).trans_le
    (weightZeta_power_bounds hσ).1
  apply le_of_mul_le_mul_right _ hz
  rw [← hxZ, ← hyZ]
  apply hxS.tsum_le_tsum _ hyS
  intro j
  have hj : 0 < (j : ℝ) + 1 := by positivity
  exact mul_le_mul_of_nonneg_left (lambertFactor_antitoneOn (div_pos hj hy)
    (div_pos hj hx) (div_le_div_of_nonneg_left hj.le hx hxy)) (mass_pos _ _).le

end RiemannResearch.Analysis.ConreyBaluyot
