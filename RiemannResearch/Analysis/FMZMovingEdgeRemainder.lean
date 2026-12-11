import RiemannResearch.Analysis.FMZNearestPrimePower
import RiemannResearch.Analysis.FMZMovingEdgeMass
import RiemannResearch.Analysis.DemodulatedPrimeRightEdge

/-! # Isolate the actual nearest prime power on the moving right edge -/
noncomputable section
open Complex Filter MeasureTheory Zeta23
open scoped BigOperators ArithmeticFunction Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ZeroOrdinate ActualZeroOrdinate

private theorem index_of_coeff_ne {k : ℕ} (h : (Λ k : ℝ) ≠ 0) : PrimePowerIndex k := by
  obtain ⟨p,j,hp,hj,he⟩ := (isPrimePow_nat_iff k).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  exact ⟨p,j,hp,hj,he.symm⟩

private theorem gap_mul_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x-y| ≤ |Real.log x-Real.log y| * max x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h))]
    linarith only [sub_le_mul_log_sub hx h]
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
    exact sub_le_mul_log_sub hy h

private theorem scaled_edge_coeff {k : ℕ} (hk : 0 < (k:ℝ)) (u c : ℝ) :
    Real.exp (u*c)*edgeCoeff c k = (Λ k : ℝ)*Real.exp (c*(u-Real.log k)) := by
  rw [edgeCoeff,Real.rpow_def_of_pos hk,show c*(u-Real.log (k:ℝ)) =
    u*c + Real.log k*(-c) by ring,Real.exp_add]
  ring

/-- The positive majorant drops the nearest conductor on the right edge. -/
def offEdgeTerm (u A B : ℝ) (k : ℕ) : ℝ :=
  if k = nearestPrimePower u then 0 else
    Real.exp (u*(1+1/u)) * edgeCoeff (1+1/u) k *
      ‖finitePhaseKernel A B (u-Real.log k)‖

private theorem far_edge_term {u : ℝ} (hu : 1 ≤ u) (A B : ℝ) (k : ℕ)
    (hfar : ¬ (Real.exp u / 2 ≤ k ∧ (k:ℝ) ≤ 2 * Real.exp u)) :
    offEdgeTerm u A B k ≤ (2/Real.log 2)*Real.exp (u*(1+1/u))*edgeCoeff (1+1/u) k := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold offEdgeTerm
  split_ifs with he
  · have hk0 := edgeCoeff_nonneg (1+1/u) k
    positivity
  by_cases hk : k = 0
  · simp [hk,edgeCoeff]
  have hk0 : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hgap : Real.log 2 ≤ |u-Real.log k| := by
    by_cases hsmall : (k:ℝ) < Real.exp u / 2
    · have h := Real.log_le_log (mul_pos hk0 (by norm_num : (0:ℝ)<2))
          (show (k:ℝ)*2 ≤ Real.exp u by linarith)
      rw [Real.log_mul hk0.ne' (by norm_num),Real.log_exp] at h
      exact (show Real.log 2 ≤ u-Real.log k by linarith).trans (le_abs_self _)
    · have hlarge : 2*Real.exp u < k := lt_of_not_ge (fun hk' => hfar ⟨le_of_not_gt hsmall,hk'⟩)
      have h := Real.log_le_log (by positivity : 0 < 2*Real.exp u) hlarge.le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
      have h' := neg_abs_le (u-Real.log k)
      linarith
  have hz : u-Real.log k ≠ 0 := abs_pos.mp (hl.trans_le hgap)
  have hb := (norm_finitePhaseKernel_le hz A B).trans
    (div_le_div_of_nonneg_left (by norm_num) hl hgap)
  have hh := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (Real.exp_pos (u*(1+1/u))).le (edgeCoeff_nonneg (1+1/u) k))
  linarith only [hh]

private theorem near_edge_term {u : ℝ} (hu : 1 ≤ u) (A B : ℝ) {k : ℕ}
    (hkq : k ≠ nearestPrimePower u)
    (hknear : Real.exp u / 2 ≤ k ∧ (k:ℝ) ≤ 2 * Real.exp u) :
    offEdgeTerm u A B k ≤ (32*(1+u)*Real.exp u) * |(nearestPrimePower u:ℝ)-k|⁻¹ := by
  let x := Real.exp u
  let c := 1+1/u
  let q := nearestPrimePower u
  have hu0 : 0 < u := by linarith
  have hx : 0 < x := Real.exp_pos _
  have hk0 : (0:ℝ) < k := by linarith [hknear.1,Real.exp_pos u]
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc2 : c ≤ 2 := by
    have h := (div_le_one hu0).mpr hu
    dsimp [c]
    linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hΛ0 : 0 ≤ (Λ k : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  rw [offEdgeTerm,if_neg hkq,scaled_edge_coeff hk0]
  by_cases hΛ : (Λ k : ℝ) = 0
  · rw [hΛ,zero_mul,zero_mul]
    positivity
  have hp := (nearestPrimePower_spec u).2 k (index_of_coeff_ne hΛ)
  have hd : |(q:ℝ)-k| ≤ 2*|x-k| := by
    have h := abs_sub_le (q:ℝ) x k
    rw [abs_sub_comm (q:ℝ) x] at h
    change |x-(q:ℝ)| ≤ _ at hp
    linarith
  have hd0 : 0 < |(q:ℝ)-k| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hkq.symm))
  have hlog := gap_mul_log hx hk0
  have hlogx : Real.log x = u := Real.log_exp _
  rw [hlogx] at hlog
  have hm : max x (k:ℝ) ≤ 2*x := max_le (by linarith) hknear.2
  have hlog' := mul_le_mul_of_nonneg_left hm (abs_nonneg (u-Real.log k))
  have hgap : |(q:ℝ)-k| ≤ 4*x*|u-Real.log k| := by linarith
  have hz : u-Real.log k ≠ 0 := by intro h; rw [h,abs_zero,mul_zero] at hgap; linarith
  have hn := norm_finitePhaseKernel_le hz A B
  have hph : ‖finitePhaseKernel A B (u-Real.log k)‖ ≤ 8*x/|(q:ℝ)-k| := hn.trans
    ((div_le_div_iff₀ (abs_pos.mpr hz) hd0).mpr (by linarith only [hgap]))
  have hupper := Real.log_le_log hk0 hknear.2
  change Real.log (k:ℝ) ≤ Real.log (2*x) at hupper
  rw [Real.log_mul (by norm_num) hx.ne',hlogx] at hupper
  have hlo := Real.log_le_log hx (show x ≤ (k:ℝ)*2 by linarith [hknear.1])
  rw [hlogx,Real.log_mul hk0.ne' (by norm_num)] at hlo
  have hex : Real.exp (c*(u-Real.log k)) ≤ 4 := by
    have h1 := mul_le_mul_of_nonneg_left (show u-Real.log k ≤ Real.log 2 by linarith) hc0
    have h2 := mul_le_mul_of_nonneg_right hc2 hl.le
    calc
      _ ≤ Real.exp (Real.log 2 + Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add,Real.exp_log (by norm_num)]; norm_num
  have hb : (Λ k : ℝ) ≤ 1+u := by linarith [ArithmeticFunction.vonMangoldt_le_log (n:=k)]
  have hprod := mul_le_mul hb hex (Real.exp_pos _).le (by linarith)
  have hf := mul_le_mul hprod hph (norm_nonneg _) (by positivity : 0 ≤ (1+u)*4)
  change _ ≤ (32*(1+u)*x)*|(q:ℝ)-k|⁻¹
  exact hf.trans_eq (by ring)


/-- The entire off-resonant prime series has a bound uniform in both heights.
At a tie the unchosen nearest conductor belongs to the finite harmonic sum. -/
theorem moving_off_edge_mass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (u A B : ℝ), 1 ≤ u →
      (∑' k, offEdgeTerm u A B k) ≤ C * Real.exp u * (1+u)^2 := by
  let K := 2 / Real.log 2 * Real.exp 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨6*K+192,by positivity,?_⟩
  intro u A B hu
  let x := Real.exp u
  let q := nearestPrimePower u
  let M := ⌊4*x⌋₊
  let c := 1+1/u
  let D := 32*(1+u)*x
  let P := fun k : ℕ => k ≠ q ∧ x/2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*x
  have hu0 : 0 < u := by linarith
  have hx : 0 < x := Real.exp_pos _
  have hx1 : 1 ≤ x := Real.one_le_exp_iff.mpr hu0.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlogx : Real.log x = u := Real.log_exp _
  have hqM : q ≤ M := Nat.le_floor (nearestPrimePower_le hu0.le)
  have hex : Real.exp (u*c) = x * Real.exp 1 := by
    rw [show u*c = u+1 by dsimp [c]; field_simp <;> ring,Real.exp_add]
  have hmass := moving_edge_mass_le hu
  have hfarC : 0 ≤ (2/Real.log 2)*Real.exp (u*c) := by positivity
  have hmajor := (summable_edgeCoeff (show 1 < c by dsimp [c]; linarith [one_div_pos.mpr hu0])).mul_left
      ((2/Real.log 2)*Real.exp (u*c))
  have hHM : (harmonic M : ℝ) ≤ 3+u := by
    apply (harmonic_floor_le_one_add_log (4*x) (by linarith)).trans
    rw [Real.log_mul (by norm_num) hx.ne',hlogx]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hpos (k : ℕ) : 0 ≤ offEdgeTerm u A B k := by
    unfold offEdgeTerm
    have hk0 := edgeCoeff_nonneg (1+1/u) k
    split_ifs <;> positivity
  apply Real.tsum_le_of_sum_le hpos
  intro f
  let near := f.filter P
  let far := f.filter (fun k => ¬ P k)
  have hnear (k) (hk : k ∈ near) : P k := (Finset.mem_filter.mp hk).2
  have hne : (∑ k ∈ near, offEdgeTerm u A B k) ≤ D*(2*(3+u)) := by
    have hh := sum_inv_conductor_distance_le near hqM (fun k hk =>
      ⟨(hnear k hk).1,Nat.le_floor (show (k:ℝ) ≤ 4*x by linarith [(hnear k hk).2.2])⟩)
    calc
      _ ≤ ∑ k ∈ near, D*|(q:ℝ)-k|⁻¹ := Finset.sum_le_sum (fun k hk =>
        near_edge_term hu A B (hnear k hk).1 (hnear k hk).2)
      _ = D * ∑ k ∈ near, |(q:ℝ)-k|⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans (by linarith)) hD
  have hfar : (∑ k ∈ far, offEdgeTerm u A B k) ≤ K*x*(2*u*(1+2*u)) := by
    calc
      _ ≤ ∑ k ∈ far, ((2/Real.log 2)*Real.exp (u*c))*edgeCoeff c k := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hq : k=q
        · simp only [offEdgeTerm,show k=nearestPrimePower u from hq,if_true]
          exact mul_nonneg hfarC (edgeCoeff_nonneg c _)
        · have hnot := (Finset.mem_filter.mp hk).2
          exact far_edge_term hu A B k (fun he => hnot ⟨hq,he⟩)
      _ ≤ ∑' k : ℕ, ((2/Real.log 2)*Real.exp (u*c))*edgeCoeff c k :=
        hmajor.sum_le_tsum far (fun k _ => mul_nonneg hfarC (edgeCoeff_nonneg c k))
      _ = ((2/Real.log 2)*Real.exp (u*c))*(∑' k, edgeCoeff c k) := tsum_mul_left ..
      _ ≤ ((2/Real.log 2)*Real.exp (u*c))*(2*u*(1+2*u)) :=
        mul_le_mul_of_nonneg_left hmass hfarC
      _ = _ := by rw [hex]; dsimp [K]; ring
  rw [← Finset.sum_filter_add_sum_filter_not f P]
  change (∑ k ∈ near, _) + (∑ k ∈ far, _) ≤ _
  have h₁ : (1+u)*(2*(3+u)) ≤ 6*(1+u)^2 := by nlinarith [sq_nonneg u]
  have h₂ : 2*u*(1+2*u) ≤ 6*(1+u)^2 := by nlinarith [sq_nonneg u]
  have hn := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hx.le)
  have hf := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK hx.le)
  dsimp only [D] at hne
  linarith only [hne,hfar,hn,hf]


private theorem exp_change_le {t M : ℝ} (hM : 0 ≤ M) (ht : t ≤ M) :
    |Real.exp t - 1| ≤ |t| * Real.exp M := by
  by_cases hp : 0 ≤ t
  · exact (MontgomeryHorizontalBessel.abs_exp_sub_one_le t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rwa [abs_of_nonneg hp])) (abs_nonneg t))
  · have he := Real.exp_le_one_iff.mpr (le_of_not_ge hp)
    rw [abs_of_nonpos (by linarith : Real.exp t - 1 ≤ 0),abs_of_nonpos (le_of_not_ge hp)]
    have hh := Real.add_one_le_exp t
    have h' := le_mul_of_one_le_right (by linarith : 0 ≤ -t) (Real.one_le_exp_iff.mpr hM)
    linarith

private theorem frozen_kernel_bound (A B : ℝ) {u : ℝ} (hu : 1 ≤ u) (k : ℕ) (hk : 1 ≤ k) :
    ‖((Real.exp ((1+1/u)*(u-Real.log k)) - 1 : ℝ):ℂ) *
      finitePhaseKernel A B (u-Real.log k)‖ ≤ 4*(Real.exp 1 * Real.exp u) := by
  let c := 1+1/u
  let z := u-Real.log (k:ℝ)
  have hu0 : 0 < u := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c ≤ 2 := by have h := (div_le_one hu0).mpr hu; dsimp [c]; linarith
  have hlog := Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)
  have hcu : c*u = 1+u := by dsimp [c]; field_simp <;> ring
  have hm : c*z ≤ 1+u := by rw [← hcu]; apply mul_le_mul_of_nonneg_left _ hc.le; dsimp [z]; linarith
  have hh := exp_change_le (by linarith : (0:ℝ) ≤ 1+u) hm
  rw [abs_mul,abs_of_pos hc,Real.exp_add] at hh
  change ‖((Real.exp (c*z)-1 : ℝ):ℂ)*finitePhaseKernel A B z‖ ≤ _
  by_cases hz : z=0
  · simp [hz] <;> positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h := mul_le_mul hh (norm_finitePhaseKernel_le hz A B) (norm_nonneg _) (by positivity)
  apply h.trans
  calc
    _ = 2*c*(Real.exp 1*Real.exp u) := by field_simp [(abs_pos.mpr hz).ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The classical unshifted nearest-conductor coefficient times its exact oscillatory kernel. -/
def classicalKernel (q : ℕ) (A B u : ℝ) : ℂ :=
  (((Λ q : ℝ)/(2*Real.pi) : ℝ):ℂ) * finitePhaseKernel A B (u-Real.log q)

theorem moving_right_classical_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ u A B : ℝ, 1 ≤ u →
      ‖(Real.exp (u/2):ℂ)*movingRightLine (1+1/u) A B u +
        classicalKernel (nearestPrimePower u) A B u‖ ≤ D*Real.exp u*(1+u)^2 := by
  obtain ⟨C,hC,hoff⟩ := moving_off_edge_mass_bound
  refine ⟨C+8*Real.exp 1,by positivity,?_⟩
  intro u A B hu
  let c := 1+1/u
  let q := nearestPrimePower u
  let K := fun k : ℕ => finitePhaseKernel A B (u-Real.log k)
  let P := fun k : ℕ => ((Real.exp (u*c)*edgeCoeff c k:ℝ):ℂ)*K k
  let R := ∑' k : ℕ, if k=q then 0 else P k
  let w : ℂ := (1/(2*Real.pi):ℂ)
  have hu0 : 0 < u := by linarith
  have hc : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr hu0]
  have hq := nearestPrimePower_pos u
  have hq1 : 1 ≤ q := by
    have hi : 0 < q := by exact_mod_cast hq
    omega
  have hpn (k): ‖P k‖ = Real.exp (u*c)*edgeCoeff c k*‖K k‖ := by
    dsimp only [P]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (edgeCoeff_nonneg _ _))]
  have hs : Summable P := by
    apply ((summable_edgeCoeff hc).mul_left (Real.exp (u*c)*|B-A|)).of_norm_bounded
    intro k
    rw [hpn]
    have hh := mul_le_mul_of_nonneg_left (norm_finitePhaseKernel_le_abs_length A B (u-Real.log k))
      (mul_nonneg (Real.exp_pos (u*c)).le (edgeCoeff_nonneg c k))
    exact hh.trans_eq (by ring)
  have hsR : Summable (fun k : ℕ => if k=q then (0:ℂ) else P k) := by
    apply hs.norm.of_norm_bounded
    intro k
    split_ifs <;> simp
  have hR : ‖R‖ ≤ C*Real.exp u*(1+u)^2 := by
    have hh := norm_tsum_le_tsum_norm hsR.norm
    have he (k : ℕ) : ‖if k=q then 0 else P k‖ = offEdgeTerm u A B k := by
      by_cases hk : k=q
      · rw [if_pos hk,offEdgeTerm,if_pos hk,norm_zero]
      · rw [if_neg hk,hpn,offEdgeTerm,if_neg hk]
    simp_rw [he] at hh
    exact hh.trans (hoff u A B hu)
  have hqr : (q:ℝ) ≤ 4*Real.exp u := nearestPrimePower_le hu0.le
  have hΛ : (Λ q:ℝ) ≤ 2*(1+u) := by
    have h := Real.log_le_log hq hqr
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    linarith [ArithmeticFunction.vonMangoldt_le_log (n:=q)]
  have hcost : ‖P q - ((Λ q:ℝ):ℂ)*K q‖ ≤ 8 * Real.exp 1 * Real.exp u * (1+u)^2 := by
    have he : P q - ((Λ q:ℝ):ℂ)*K q = ((Λ q:ℝ):ℂ) *
        (((Real.exp (c*(u-Real.log q))-1:ℝ):ℂ)*K q) := by
      dsimp only [P]
      rw [scaled_edge_coeff hq]
      push_cast
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h := mul_le_mul hΛ (frozen_kernel_bound A B hu q hq1) (norm_nonneg _) (by linarith)
    have hh := le_mul_of_one_le_right (by positivity : 0 ≤ 8*Real.exp 1*Real.exp u*(1+u))
      (by linarith : 1 ≤ 1+u)
    exact h.trans (by linarith only [hh])
  have hscale : Real.exp (u/2)*Real.exp (u*(c-1/2)) = Real.exp (u*c) := by
    rw [← Real.exp_add]; congr 1; ring
  have hterm : (Real.exp (u/2):ℂ)*movingRightLine c A B u = -w*(∑' k, P k) := by
    rw [movingRightLine_eq_series hc]
    have he : (∑' k, P k) = (Real.exp (u*c):ℂ)*(∑' k, (edgeCoeff c k:ℂ)*K k) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only [P]
      push_cast
      ring
    rw [he,← hscale]
    dsimp only [w,K]
    push_cast
    ring
  have hid : (Real.exp (u/2):ℂ)*movingRightLine c A B u + classicalKernel q A B u =
      -w*(R+(P q-((Λ q:ℝ):ℂ)*K q)) := by
    rw [hterm,hs.tsum_eq_add_tsum_ite q]
    dsimp only [R,classicalKernel,K,w]
    push_cast
    ring
  change ‖(Real.exp (u/2):ℂ)*movingRightLine c A B u+classicalKernel q A B u‖ ≤ _
  rw [hid,norm_mul,norm_neg]
  have hw : ‖w‖ ≤ 1 := norm_landau_normalizer_le_one
  apply (mul_le_mul hw (norm_add_le _ _) (norm_nonneg _) zero_le_one).trans
  rw [one_mul]
  linarith only [hR,hcost]

end RiemannResearch.Analysis.GeneralFrequencyFMZ
