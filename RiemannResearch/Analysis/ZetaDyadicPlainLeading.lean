import RiemannResearch.Analysis.DirichletMeanSquare
import RiemannResearch.Analysis.ZetaDyadicPolynomialMean
import RiemannResearch.Analysis.ZetaEulerTailPlancherel

/-! # Uniform leading term of the unweighted dyadic zeta mean
Montgomery–Vaughan's weighted mean value inequality preserves the entire
finite diagonal. The Euler-remainder estimate gives a uniform square-root
logarithmic error after comparison with the actual zeta function. -/

noncomputable section
open Complex Set MeasureTheory Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis
open DirichletMeanSquare

/-- Full finite diagonal, including the contribution at n=1. -/
def zetaMeanDiagonal (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (Real.exp (-σ * Real.log n))^2

private theorem coefficient_sq_le {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (Real.exp (-σ * Real.log n))^2 ≤ 1/(n:ℝ) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h1
  rw [← Real.exp_nat_mul,one_div,← Real.exp_log hp,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  simp only [Real.log_exp,Nat.cast_ofNat]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hσ) (Real.log_nonneg h1)]

theorem zetaMeanDiagonal_le {N : ℕ} {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    zetaMeanDiagonal N σ ≤ 1+Real.log N := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, 1/(n:ℝ) := Finset.sum_le_sum fun n hn =>
      coefficient_sq_le (Finset.mem_Icc.mp hn).1 hσ
    _ = (harmonic N : ℝ) := by simp [harmonic_eq_sum_Icc,one_div]
    _ ≤ _ := harmonic_le_one_add_log N

theorem zetaMeanDiagonal_half (N : ℕ) : zetaMeanDiagonal N (1/2) = (harmonic N : ℝ) := by
  rw [zetaMeanDiagonal,harmonic_eq_sum_Icc]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [← Real.exp_nat_mul,← Real.exp_log (zero_lt_one.trans_le h1),← Real.exp_neg]
  simp only [Real.log_exp,Nat.cast_ofNat]
  congr 1
  ring

/-- The signed prefix error has the sharp linear dependence on the truncation
length. Each label uses its own logarithmic separation, 1/(2n). -/
theorem zetaMeanPrefix_abs_sub_diagonal {N : ℕ} {σ : ℝ} (hσ : 1 / 2 ≤ σ) (S : ℝ) :
    |(∫ t in S..2*S, ‖zetaMeanPrefix N σ t‖^2) - S*zetaMeanDiagonal N σ| ≤ 52*(N:ℝ) := by
  classical
  let s := Finset.Icc 1 N
  let a (i : s) : ℂ := (Real.exp (-σ*Real.log (i:ℕ)):ℂ)
  let ω (i : s) : ℝ := -Real.log (i:ℕ)
  let δ (i : s) : ℝ := 1/(2*((i:ℕ):ℝ))
  have h1 (i : s) : 1≤(i:ℕ) := (Finset.mem_Icc.mp i.property).1
  have hr (i : s) : 0<((i:ℕ):ℝ) := by exact_mod_cast (show 0<(i:ℕ) by have := h1 i; omega)
  have hinj : Function.Injective ω := by
    intro i j hij
    apply Subtype.ext
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (hr i)) (Set.mem_Ioi.mpr (hr j))
      (neg_injective hij)
  have hsep (i j : s) (hij : i≠j) : δ i ≤ |ω i-ω j| := by
    have h := Zeta23.PrimeSide.inv_two_mul_le_abs_log_sub (h1 i) (h1 j)
      (fun he => hij (Subtype.ext he))
    change _ ≤ |-Real.log (i:ℕ) - -Real.log (j:ℕ)|
    simpa only [neg_sub_neg, abs_sub_comm] using h
  have h := abs_integral_norm_sq_sub_le a ω δ hinj
    (fun i => by dsimp [δ]; have := hr i; positivity) hsep S (2*S)
  have hphase (n : ℕ) (t : ℝ) :
      ZeroOrdinate.phase (-Real.log n) t = Complex.exp (I*t*(-Real.log n)) := by
    unfold ZeroOrdinate.phase; congr 1; push_cast; ring
  have hpoly (t : ℝ) : polynomial a ω t = zetaMeanPrefix N σ t := by
    unfold polynomial zetaMeanPrefix
    simp only [a, ω, hphase]
    exact Finset.sum_coe_sort s (fun n : ℕ =>
      (Real.exp (-σ*Real.log n):ℂ)*Complex.exp (I*t*(-Real.log n)))
  have hn (i : s) : ‖a i‖^2 = (Real.exp (-σ*Real.log (i:ℕ)))^2 := by
    simp only [a,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hdiag : (∑ i : s, ‖a i‖^2) = zetaMeanDiagonal N σ := by
    simp only [hn]
    exact Finset.sum_coe_sort s (fun n : ℕ => (Real.exp (-σ*Real.log n))^2)
  have hw (i : s) : ‖a i‖^2 / δ i ≤ 2 := by
    have hx := coefficient_sq_le (h1 i) hσ
    have hy := (le_div_iff₀ (hr i)).mp hx
    simp only [hn,δ,div_div_eq_mul_div,div_one]
    nlinarith only [hy]
  have hsum : (∑ i : s, ‖a i‖^2 / δ i) ≤ 2*(N:ℝ) := by
    refine (Finset.sum_le_sum fun i _ => hw i).trans ?_
    simp [s,Nat.card_Icc,mul_comm]
  simp_rw [hpoly,hdiag,show 2*S-S=S by ring] at h
  nlinarith only [h,hsum]

private theorem mean_difference_young {A B L : ℝ} (hAB : A ≤ B) (hL : 0 < L)
    (f g : ℝ → ℂ) (hf : ContinuousOn f (uIcc A B)) (hg : ContinuousOn g (uIcc A B)) :
    |(∫ t in A..B, ‖f t‖^2) - (∫ t in A..B, ‖g t‖^2)| ≤
      (∫ t in A..B, ‖g t‖^2)/L + (1+L)*(∫ t in A..B, ‖f t - g t‖^2) := by
  have hpoint (t : ℝ) :
      |‖f t‖^2-‖g t‖^2| ≤ ‖g t‖^2/L + (1+L)*‖f t-g t‖^2 := by
    let z := ‖f t‖
    let p := ‖g t‖
    let e := ‖f t-g t‖
    have hp : 0≤p := norm_nonneg _
    have he : 0≤e := norm_nonneg _
    have hz : 0≤z := norm_nonneg _
    have hdiff : |z-p| ≤ e := abs_norm_sub_norm_le _ _
    have hsum : z+p ≤ 2*p+e := by linarith only [(abs_le.mp hdiff).2]
    have hu : |z^2-p^2| ≤ e*(2*p+e) := by
      rw [show z^2-p^2 = (z-p)*(z+p) by ring, abs_mul, abs_of_nonneg (add_nonneg hz hp)]
      exact mul_le_mul hdiff hsum (add_nonneg hz hp) he
    refine hu.trans ?_
    rw [← mul_le_mul_iff_left₀ hL]
    field_simp [hL.ne']
    nlinarith only [sq_nonneg (p-L*e)]
  have cf : IntervalIntegrable (fun t => ‖f t‖^2) volume A B :=
    (hf.norm.pow 2).intervalIntegrable
  have cg : IntervalIntegrable (fun t => ‖g t‖^2) volume A B :=
    (hg.norm.pow 2).intervalIntegrable
  have ci : ContinuousOn (fun t => ‖g t‖^2/L) (uIcc A B) := (hg.norm.pow 2).div_const L
  have cj : ContinuousOn (fun t => (1+L)*‖f t-g t‖^2) (uIcc A B) :=
    ((hf.sub hg).norm.pow 2).const_mul (1+L)
  have cd : ContinuousOn (fun t => |‖f t‖^2-‖g t‖^2|) (uIcc A B) :=
    ((hf.norm.pow 2).sub (hg.norm.pow 2)).abs
  have hi := intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun t => ‖f t‖^2-‖g t‖^2) hAB
  simp only [Real.norm_eq_abs] at hi
  rw [intervalIntegral.integral_sub (f:=fun t => ‖f t‖^2) (g:=fun t => ‖g t‖^2)
    cf cg] at hi
  have hu := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun t => |‖f t‖^2-‖g t‖^2|) (g:=fun t => ‖g t‖^2/L+(1+L)*‖f t-g t‖^2)
    hAB cd.intervalIntegrable (ci.add cj).intervalIntegrable (fun t _ => hpoint t)
  rw [intervalIntegral.integral_add (f:=fun t => ‖g t‖^2/L)
    (g:=fun t => (1+L)*‖f t-g t‖^2) ci.intervalIntegrable cj.intervalIntegrable,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hu
  exact hi.trans hu

/-- The entire finite diagonal survives uniformly throughout the closed strip.
In particular, on the half-line its value is S times the harmonic sum. -/
theorem plainZeta_dyadic_abs_sub_diagonal :
    ∃ K H : ℝ, 0 ≤ K ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ σ ∈ Icc (1/2:ℝ) 1,
      |(∫ t in S..2*S, ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖^2) - S*zetaMeanDiagonal ⌈S⌉₊ σ| ≤
        K*S*Real.sqrt (Real.log S) := by
  obtain ⟨C,hC,htail⟩ := exists_zetaEuler_tail_dyadic_L2
  obtain ⟨B,H,hB,hH,hA⟩ := plainZeta_dyadic_mean_and_residual_of_eulerTail hC htail
  refine ⟨211+2*B,max H (Real.exp 1),by positivity,hH.trans_le (le_max_left _ _),?_⟩
  intro S hS σ hσ
  have hSB := (le_max_left H (Real.exp 1)).trans hS
  have hS1 := (le_max_right H (Real.exp 1)).trans hS
  have hSp : 0<S := zero_lt_one.trans (hH.trans_le hSB)
  have h1 : 1≤S := (hH.trans_le hSB).le
  have hlog : 1≤Real.log S := by simpa using Real.log_le_log (Real.exp_pos 1) hS1
  let L := Real.sqrt (Real.log S)
  have hLs : L^2 = Real.log S := Real.sq_sqrt (zero_le_one.trans hlog)
  have hL0 : 0≤L := Real.sqrt_nonneg _
  have hL : 1≤L := by nlinarith only [hLs,hlog,hL0]
  have hL' := zero_lt_one.trans_le hL
  let N := ⌈S⌉₊
  have hN := Nat.le_ceil S
  have hN' : (N:ℝ)≤2*S := (Nat.ceil_lt_add_one hSp.le).le.trans (by linarith)
  have hlogN : Real.log N ≤ Real.log S+1 := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hh := Real.log_le_log (hSp.trans_le hN) hN'
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hSp.ne'] at hh
    linarith
  let f := fun t : ℝ => riemannZeta ((σ:ℂ)+(t:ℂ)*I)
  let g := zetaMeanPrefix N σ
  let Ip := ∫ t in S..2*S, ‖g t‖^2
  let Iz := ∫ t in S..2*S, ‖f t‖^2
  let Ir := ∫ t in S..2*S, ‖f t-g t‖^2
  have hst : S≤2*S := by linarith
  have hfc : ContinuousOn f (uIcc S (2*S)) := by
    intro t ht
    have htz : (σ:ℂ)+(t:ℂ)*I ≠ 1 := by
      rw [uIcc_of_le hst] at ht
      intro he; have him := congrArg Complex.im he
      simp at him
      linarith only [him,ht.1,hSp]
    let z := fun t : ℝ => (σ:ℂ)+(t:ℂ)*I
    have hz : Continuous z := by dsimp [z]; fun_prop
    have hzt : z t ≠ 1 := htz
    exact ((analyticAt_riemannZeta hzt).continuousAt.comp hz.continuousAt).continuousWithinAt
  have hgc : Continuous g := by
    change Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
      (Real.exp (-σ*Real.log n):ℂ) * Complex.exp (I*t*(-Real.log n)))
    fun_prop
  have hmv : |Ip-S*zetaMeanDiagonal N σ| ≤ 52*N :=
    zetaMeanPrefix_abs_sub_diagonal hσ.1 S
  have hpre : Ip ≤ S*(Real.log S+106) := by
    have hd := mul_le_mul_of_nonneg_left (zetaMeanDiagonal_le (N:=N) hσ.1) hSp.le
    have hl := mul_le_mul_of_nonneg_left hlogN hSp.le
    nlinarith only [(abs_le.mp hmv).2,hd,hl,hN']
  have hrem : Ir ≤ B*S := (hA S hSB σ hσ).2
  have hpert : |Iz-Ip| ≤ Ip/L + (1+L)*Ir := mean_difference_young hst hL' f g hfc hgc.continuousOn
  have hdiv : Ip/L ≤ 107*S*L := by
    rw [div_le_iff₀ hL']
    have hL2 : 1≤L^2 := by linarith only [hlog,hLs]
    nlinarith only [hpre,mul_le_mul_of_nonneg_left hL2 hSp.le,
      congrArg (fun y => S*y) hLs]
  have hmul : (1+L)*Ir ≤ 2*B*S*L := by
    apply (mul_le_mul_of_nonneg_left hrem (by positivity : 0≤1+L)).trans
    nlinarith only [mul_le_mul_of_nonneg_left hL (mul_nonneg hB hSp.le)]
  have hNloss : 52*(N:ℝ) ≤ 104*S*L := by nlinarith only [hN',mul_le_mul_of_nonneg_left hL hSp.le]
  calc
    _ = |(Iz-Ip) + (Ip-S*zetaMeanDiagonal N σ)| := by dsimp [Iz,f,N]; congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hpert hmv)
    _ ≤ _ := by change _ ≤ (211+2*B)*S*L; linarith only [hdiv,hmul,hNloss]

/-- Uniform leading coefficient one, and the matching two-sided estimate on
the critical line. The same error constant works in both estimates. -/
theorem plainZeta_dyadic_sharp_leading :
    ∃ K H : ℝ, 0 ≤ K ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S →
      (∀ σ ∈ Icc (1/2:ℝ) 1, (∫ t in S..2*S, ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖^2) ≤
        S*Real.log S + K*S*Real.sqrt (Real.log S)) ∧
      |(∫ t in S..2*S, ‖riemannZeta (((1/2:ℝ):ℂ)+(t:ℂ)*I)‖^2)-S*Real.log S| ≤
        K*S*Real.sqrt (Real.log S) := by
  obtain ⟨K,H,hK,hH,h⟩ := plainZeta_dyadic_abs_sub_diagonal
  refine ⟨K+2,max H (Real.exp 1),by positivity,hH.trans_le (le_max_left _ _),?_⟩
  intro S hS
  have h₁ := (le_max_left H (Real.exp 1)).trans hS
  have h₂ := (le_max_right H (Real.exp 1)).trans hS
  have hSp : 0<S := zero_lt_one.trans (hH.trans_le h₁)
  have hS1 := (hH.trans_le h₁).le
  have hl : 1≤Real.log S := by simpa using Real.log_le_log (Real.exp_pos 1) h₂
  have hs : 1≤Real.sqrt (Real.log S) := by
    nlinarith only [Real.sq_sqrt (zero_le_one.trans hl),Real.sqrt_nonneg (Real.log S),hl]
  have hbudget := mul_le_mul_of_nonneg_left hs hSp.le
  let N := ⌈S⌉₊
  have hNS := Nat.le_ceil S
  have hN : (N:ℝ) ≤ 2*S := (Nat.ceil_lt_add_one hSp.le).le.trans (by linarith)
  have hlN : Real.log N ≤ Real.log S+1 := by
    have hx := Real.log_le_log (hSp.trans_le hNS) hN
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hSp.ne'] at hx
    linarith only [hx,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hbound {σ : ℝ} (hσ : σ ∈ Icc (1/2:ℝ) 1) :
      (∫ t in S..2*S, ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖^2) ≤
        S*Real.log S+(K+2)*S*Real.sqrt (Real.log S) := by
    have hu := (abs_le.mp (h S h₁ σ hσ)).2
    have hd : zetaMeanDiagonal N σ ≤ Real.log S+2 := by
      linarith only [zetaMeanDiagonal_le (N:=N) hσ.1,hlN]
    nlinarith only [hu,mul_le_mul_of_nonneg_left hd hSp.le,hbudget]
  have hh : (1/2:ℝ) ∈ Icc (1/2:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  refine ⟨fun σ hσ => hbound hσ,abs_le.mpr ⟨?_,by linarith only [hbound hh]⟩⟩
  have hlo := (abs_le.mp (h S h₁ (1/2) hh)).1
  rw [zetaMeanDiagonal_half] at hlo
  have hx : S ≤ ((N+1:ℕ):ℝ) := by push_cast; linarith only [hNS]
  have hdiag := (Real.log_le_log hSp hx).trans (log_add_one_le_harmonic N)
  nlinarith only [hlo,mul_le_mul_of_nonneg_left hdiag hSp.le,
    mul_nonneg hSp.le (Real.sqrt_nonneg (Real.log S))]

#print axioms plainZeta_dyadic_abs_sub_diagonal
#print axioms plainZeta_dyadic_sharp_leading

end RiemannResearch.Analysis
