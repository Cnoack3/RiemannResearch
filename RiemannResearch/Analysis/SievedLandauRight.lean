import RiemannResearch.Analysis.SievedLandauAnnuli
import RiemannResearch.Analysis.FMZMovingEdgeRemainder
import RiemannResearch.Analysis.MangoldtLogWindows

/-! # The right line at an integral resonance

We retain the actual Λ on every near annulus. In the complementary range
the phase kernel is bounded, and the distant tail uses the old total mass.
The series decomposition follows FMZMovingEdgeRemainder.
-/
noncomputable section
open Complex Filter MeasureTheory Zeta23
open scoped BigOperators ArithmeticFunction Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ZeroOrdinate ActualZeroOrdinate IntervalSieve

private theorem sieve_gap_mul_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x-y| ≤ |Real.log x-Real.log y| * max x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h))]
    linarith only [sub_le_mul_log_sub hx h]
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
    exact sub_le_mul_log_sub hy h

private theorem sieve_scaled_edge_coeff {k : ℕ} (hk : 0 < (k : ℝ)) (u c : ℝ) :
    Real.exp (u*c)*edgeCoeff c k = (Λ k : ℝ)*Real.exp (c*(u-Real.log k)) := by
  rw [edgeCoeff,Real.rpow_def_of_pos hk,show c*(u-Real.log (k : ℝ)) =
    u*c + Real.log k*(-c) by ring,Real.exp_add]
  ring


private theorem nearby_conductors {u : ℝ} (hu : 1 ≤ u) {q : ℕ}
    (hq : 0 < q) (he : Real.log q = u) (A B : ℝ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k ≠ q ∧ Real.exp u / 2 ≤ k ∧ (k : ℝ) ≤ 2 * Real.exp u) :
    (∑ k ∈ s, edgeCoeff (1+1/u) k * ‖finitePhaseKernel A B (u-Real.log k)‖)
      ≤ 10880*u*(1+Real.log u) := by
  have hq0 : (0:ℝ) < q := by positivity
  have hex : Real.exp u = (q:ℝ) := by rw [← he,Real.exp_log hq0]
  rw [hex] at hs
  have hu0 : 0 < u := by linarith
  have hpos (k : ℕ) (hk : k ∈ s) : 0 < (k : ℝ) := by linarith [(hs k hk).2.1]
  have hn := mangoldt_inverse_distance hq hu he s (by
    intro k hk
    exact ⟨by exact_mod_cast hpos k hk,by exact_mod_cast (hs k hk).2.2,(hs k hk).1⟩)
  calc
    _ ≤ ∑ k ∈ s, 8*((Λ k:ℝ)/|(q:ℝ)-k|) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk0 := hpos k hk
      obtain ⟨hne,hlo,hhi⟩ := hs k hk
      have hd : 0 < |(q:ℝ)-k| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
      have hg := sieve_gap_mul_log hq0 hk0
      rw [he] at hg
      have hmax : max (q:ℝ) k ≤ 2*(k : ℝ) := max_le (by linarith) (by linarith)
      have hb := hg.trans (mul_le_mul_of_nonneg_left hmax (abs_nonneg _))
      have hz : 0 < |u-Real.log k| := by
        by_contra! h
        linarith [mul_nonpos_of_nonpos_of_nonneg h (by positivity : (0:ℝ) ≤ 2*k)]
      apply (mul_le_mul (edgeCoeff_le_logWeight (by linarith [one_div_pos.mpr hu0] :
        1 ≤ 1+1/u) k) (norm_finitePhaseKernel_le (abs_pos.mp hz) A B)
          (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hk0.le)).trans
      have hΛ : 0 ≤ (Λ k:ℝ) := ArithmeticFunction.vonMangoldt_nonneg
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hb hΛ,
        mul_nonneg hΛ (mul_nonneg hk0.le hz.le)]
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [hn]

private theorem outside_conductors {u : ℝ} (hu : 1 ≤ u) (A B : ℝ) (k : ℕ)
    (hfar : ¬ (Real.exp u / 2 ≤ k ∧ (k : ℝ) ≤ 2 * Real.exp u)) :
    edgeCoeff (1+1/u) k * ‖finitePhaseKernel A B (u-Real.log k)‖ ≤ 4 * ((Λ k:ℝ)/k) := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hk : k = 0
  · simp [hk,edgeCoeff]
  have hk0 : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hgap : Real.log 2 ≤ |u-Real.log k| := by
    by_cases hsmall : (k : ℝ) < Real.exp u / 2
    · have h := Real.log_le_log (mul_pos hk0 (by norm_num : (0:ℝ)<2))
          (show (k : ℝ)*2 ≤ Real.exp u by linarith)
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
  have hb' : ‖finitePhaseKernel A B (u-Real.log k)‖ ≤ 4 :=
    hb.trans ((div_le_iff₀ hl).mpr (by linarith [half_le_log_two]))
  rw [mul_comm 4]
  exact mul_le_mul (edgeCoeff_le_logWeight (by linarith [one_div_pos.mpr hu0]) k) hb'
    (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hk0.le)

private theorem sieved_series_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ q : ℕ, 0 < q → Real.log q = u →
      ∀ A B : ℝ, ∀ s : Finset ℕ, (∀ k ∈ s, k ≠ q) →
      (∑ k ∈ s, edgeCoeff (1+1/u) k * ‖finitePhaseKernel A B (u-Real.log k)‖)
        ≤ C*(u*(1+Real.log u)) := by
  obtain ⟨C,hC,hw⟩ := high_frequency_prime_windows
  refine ⟨10880+8*C+6,by positivity,?_⟩
  have he : Tendsto (fun u : ℝ => Real.exp (u/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_gt_atTop (2:ℝ),he.eventually hw] with u h2 hwin
  intro q hq heq A B s hs
  have hu : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hc : 1 < 1+1/u := by linarith [one_div_pos.mpr hu0]
  let f := fun k : ℕ => edgeCoeff (1+1/u) k * ‖finitePhaseKernel A B (u-Real.log k)‖
  let p := fun k : ℕ => Real.exp u / 2 ≤ k ∧ (k : ℝ) ≤ 2 * Real.exp u
  let t := s.filter fun k => ¬p k
  let v := fun k : ℕ => |u-Real.log k| ≤ 2*u
  have hsmall := nearby_conductors hu hq heq A B (s.filter p)
    (fun k hk => ⟨hs k (Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩)
  have hmid : (∑ k ∈ t.filter v, f k) ≤ 4*(C*(2*u)) := by
    have htop : Real.exp (u/2) < Real.exp (u/2)*Real.log (Real.exp (u/2)) := by
      rw [Real.log_exp]
      exact lt_mul_of_one_lt_right (Real.exp_pos _) (by linarith)
    have hr : 1/Real.exp (u/2) ≤ 2*u := by
      apply (div_le_self (by norm_num) (Real.one_le_exp (by linarith))).trans
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hwin u htop (2*u) hr (t.filter v) (fun k hk => (Finset.mem_filter.mp hk).2))
        (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk =>
      outside_conductors hu A B k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
  have hfar : (∑ k ∈ t.filter (fun k => ¬v k), f k) ≤ 6*u := by
    calc
      _ ≤ ∑ k ∈ t.filter (fun k => ¬v k), edgeCoeff (1+1/u) k * (1/u) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : 2*u < |u-Real.log k| := lt_of_not_ge (Finset.mem_filter.mp hk).2
        apply mul_le_mul_of_nonneg_left _ (edgeCoeff_nonneg _ _)
        have hd : 0 < |u-Real.log k| := by linarith
        exact (norm_finitePhaseKernel_le (abs_pos.mp hd) A B).trans
          ((div_le_div_iff₀ hd hu0).mpr (by linarith))
      _ ≤ (2*u*(1+2*u)) * (1/u) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (((summable_edgeCoeff hc).sum_le_tsum _
          (fun k _ => edgeCoeff_nonneg _ _)).trans (moving_edge_mass_le hu)) (by positivity)
      _ ≤ 6*u := by field_simp; linarith
  change (∑ k ∈ s, f k) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  change (∑ k ∈ s.filter p, f k) + (∑ k ∈ t, f k) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not t v]
  apply (add_le_add hsmall (add_le_add hmid hfar)).trans
  linarith only [mul_nonneg (show 0 ≤ (8*C+6)*u by positivity) (Real.log_nonneg hu)]

/-- Full right vertical line with the integral resonance removed exactly. -/
theorem sieved_right_line :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ q : ℕ, 0 < q → Real.log q = u →
      ∀ A B : ℝ, ‖(Real.exp (u/2):ℂ)*movingRightLine (1+1/u) A B u +
        classicalKernel q A B u‖ ≤ C*(Real.exp u*(u*(1+Real.log u))) := by
  obtain ⟨C,hC,hoff⟩ := sieved_series_bound
  refine ⟨Real.exp 1*C,by positivity,?_⟩
  filter_upwards [hoff,eventually_ge_atTop (1:ℝ)] with u hw hu
  intro q hq' he A B
  let c := 1+1/u
  let K := fun k : ℕ => finitePhaseKernel A B (u-Real.log k)
  let P := fun k : ℕ => ((Real.exp (u*c)*edgeCoeff c k:ℝ):ℂ)*K k
  let R := ∑' k : ℕ, if k=q then 0 else P k
  let w : ℂ := (1/(2*Real.pi):ℂ)
  have hu0 : 0 < u := by linarith
  have hc : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr hu0]
  have hq : (0:ℝ) < q := by positivity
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
  have hR : ‖R‖ ≤ Real.exp 1*C*(Real.exp u*(u*(1+Real.log u))) := by
    apply (norm_tsum_le_tsum_norm hsR.norm).trans
    apply hsR.norm.tsum_le_of_sum_le
    intro s
    have h := hw q hq' he A B (s.erase q) (fun _ hk => (Finset.mem_erase.mp hk).1)
    have hex : Real.exp (u*c) = Real.exp u * Real.exp 1 := by
      rw [← Real.exp_add,show u*c = u+1 by dsimp [c]; field_simp]
    let f := fun k : ℕ => ‖if k=q then 0 else P k‖
    have heq : ∑ k ∈ s, f k = ∑ k ∈ s.erase q, f k := by
      by_cases hqs : q ∈ s
      · have hh := Finset.sum_erase_add s f hqs
        rw [show f q = 0 by simp [f],add_zero] at hh
        exact hh.symm
      · rw [Finset.erase_eq_of_notMem hqs]
    change ∑ k ∈ s, f k ≤ _
    rw [heq]
    calc
      _ = Real.exp (u*c) * ∑ k ∈ s.erase q, edgeCoeff c k * ‖K k‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [f]
        rw [if_neg (Finset.mem_erase.mp hk).1,hpn,mul_assoc]
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left h (Real.exp_pos (u*c)).le).trans_eq
        rw [hex]
        ring
  have hcost : P q = ((Λ q:ℝ):ℂ)*K q := by
    dsimp only [P]
    rw [sieve_scaled_edge_coeff hq,he,sub_self,mul_zero,Real.exp_zero,mul_one]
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
  rw [hid,hcost,sub_self,add_zero,norm_mul,norm_neg]
  exact (mul_le_mul_of_nonneg_right norm_landau_normalizer_le_one (norm_nonneg R)).trans
    (by rw [one_mul]; exact hR)

end RiemannResearch.Analysis.GeneralFrequencyFMZ
