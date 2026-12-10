import RiemannResearch.Analysis.FMZDirectionalShells
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Sparse dyadic shells prove sharpness of exponent two for the absolute
phase-tail implication in §3 of `FMZ_Sobolev_Endpoint.md`. -/
noncomputable section
open Filter Function Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FMZDirectionalShells
open RiemannResearch.Fourier FMZCriticalSobolev

def sparseIndex (h : ℕ) : ℕ := 2^h
private theorem sparse_pos (h : ℕ) : 0 < sparseIndex h := by dsimp [sparseIndex]; positivity
private theorem sparse_mono : StrictMono sparseIndex := by
  apply strictMono_nat_of_lt_succ
  intro h
  dsimp [sparseIndex]
  rw [pow_succ]
  have H : 0 < (2 : ℕ)^h := by positivity
  omega

private theorem sparse_majorant {η : ℝ} (hη : η < 2) (A : ℝ) :
    Summable (fun h : ℕ => A * (sparseIndex h : ℝ)^η / (sparseIndex h : ℝ)^2) := by
  have hs := (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (η-2))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (by linarith : η-2<0))).mul_left A
  apply hs.congr
  intro h
  have hr : 0 < (2:ℝ)^h := by positivity
  simp only [sparseIndex, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm (η-2),
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_sub hr]
  norm_num [Real.rpow_two, mul_div_assoc]

private theorem sparse_energy {d : ℕ} {α : Fin d → ℝ} (ha : α ≠ 0) :
    Summable (energy (test α sparseIndex)) := by
  apply test_energy ha sparse_mono sparse_pos
  simpa using sparse_majorant (η := 0) (by norm_num) ((3 : ℝ)^(d+2))

private theorem log_on_layer {d : ℕ} {α : Fin d → ℝ} (ha : α ≠ 0)
    (h : ℕ) (y : (layers α sparseIndex h : Type)) :
    1 ≤ Real.log (2+‖y.val‖) ∧ Real.log (2+‖y.val‖) ≤ 4*(sparseIndex h : ℝ) := by
  let R := radius sparseIndex h
  obtain ⟨i, _hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra! H
    exact ha (funext H)
  have hR : 1 ≤ (R : ℝ) := by
    exact_mod_cast (show 0 < R by dsimp [R, radius]; positivity)
  have Hcoord := (Fintype.mem_piFinset.mp y.property) i
  have hnorm : (1 : ℝ) ≤ ‖y.val‖ := by
    apply le_trans _ (norm_le_pi_norm y.val i)
    rw [Int.norm_eq_abs]
    by_cases hi : 0 ≤ α i
    · rw [if_pos hi, Finset.mem_Ioc] at Hcoord
      have hl : (R:ℝ) < (y.val i : ℝ) := by exact_mod_cast Hcoord.1
      exact (hR.trans hl.le).trans (le_abs_self _)
    · rw [if_neg hi, Finset.mem_Ico] at Hcoord
      have hl : (y.val i : ℝ) < -(R:ℝ) := by exact_mod_cast Hcoord.2
      exact (show (1 : ℝ) ≤ -(y.val i : ℝ) by linarith).trans (neg_le_abs _)
  have ht : (1:ℝ) ≤ sparseIndex h := by exact_mod_cast sparse_pos h
  have hn := (box_bounds y.property).1
  change ‖y.val‖ ≤ 2*(R : ℝ) at hn
  constructor
  · apply (Real.le_log_iff_exp_le (by positivity)).2
    linarith [Real.exp_one_lt_three]
  · calc
      _ ≤ Real.log (4*(R:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 4 + (sparseIndex h : ℝ)*Real.log 2 := by
        rw [Real.log_mul (by norm_num) (by positivity : (R : ℝ) ≠ 0)]
        simp [R, radius, Real.log_pow]
      _ ≤ _ := by
        have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        have h₄ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
        have hh := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (sparseIndex h : ℝ))
        linarith

/-- One test works for every logarithmic energy exponent strictly below two. -/
theorem sparse_log_energy {d : ℕ} {α : Fin d → ℝ} (ha : α ≠ 0) {η : ℝ} (hη : η < 2) :
    Summable (fun k => energy (test α sparseIndex) k * (Real.log (2+‖k‖))^η) := by
  let t := max η 0
  have ht : 0 ≤ t := le_max_right _ _
  have hlt : t < 2 := max_lt hη (by norm_num)
  let G := fun k : Lattice d => energy (test α sparseIndex) k * (Real.log (2+‖k‖))^η
  have hpos (k) : 0 ≤ G k := by
    dsimp [G, energy]
    exact mul_nonneg (by positivity)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith [norm_nonneg k])) _)
  have hoff (k : Lattice d) (hk : k ∉ range (@toLattice d α sparseIndex)) : G k = 0 := by
    simp [G, energy, test_off hk]
  apply ((toLattice_injective ha sparse_mono).summable_iff hoff).1
  apply (summable_sigma_of_nonneg (fun x => hpos (toLattice x))).2
  refine ⟨fun _ => (hasSum_fintype _).summable,
    (sparse_majorant hlt ((4:ℝ)^t * 3^(d+2))).of_norm_bounded ?_⟩
  intro h
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun y => hpos (toLattice ⟨h,y⟩)), tsum_fintype]
  have hlog (y : (layers α sparseIndex h : Type)) :
      (Real.log (2+‖y.val‖))^η ≤ (4*(sparseIndex h : ℝ))^t := by
    obtain ⟨hl,hu⟩ := log_on_layer ha h y
    exact (Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _)).trans
      (Real.rpow_le_rpow (by linarith) hu ht)
  calc
    _ ≤ ∑ y : (layers α sparseIndex h : Type),
        energy (test α sparseIndex) y.val * (4*(sparseIndex h : ℝ))^t := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hlog y) (by dsimp [energy]; positivity)
    _ = (∑ y : (layers α sparseIndex h : Type), energy (test α sparseIndex) y.val) *
          (4*(sparseIndex h : ℝ))^t := (Finset.sum_mul ..).symm
    _ ≤ ((3:ℝ)^(d+2)/(sparseIndex h : ℝ)^2) * (4*(sparseIndex h : ℝ))^t :=
      mul_le_mul_of_nonneg_right (layer_energy_le ha sparse_mono h (sparse_pos h))
        (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring

private theorem sparse_layer_le_tail {d : ℕ} {α : Fin d → ℝ} (ha : α ≠ 0) (h : ℕ) :
    1 / ((sparseIndex h : ℝ)*(radius sparseIndex h : ℝ)) ≤
      modeTail (test α sparseIndex) (frequency α)
        (frequencyScale α*(radius sparseIndex h : ℝ)) := by
  let tailTerm := fun k : Lattice d =>
    if frequencyScale α*(radius sparseIndex h : ℝ) < frequency α k
    then ‖test α sparseIndex k‖ else 0
  have hs : Summable tailTerm := modeTail_summable (summable_norm_of_energy (sparse_energy ha)) _ _
  have hb := hs.sum_le_tsum (layers α sparseIndex h)
    (fun k _ => by dsimp [tailTerm]; split_ifs <;> positivity)
  rw [← Finset.sum_attach] at hb
  calc
    _ = ∑ y : (layers α sparseIndex h : Type), ‖test α sparseIndex y.val‖ :=
      (layer_mass ha sparse_mono h (sparse_pos h)).symm
    _ = ∑ y ∈ (layers α sparseIndex h).attach, tailTerm y.val := by
      rw [Finset.univ_eq_attach]
      apply Finset.sum_congr rfl
      intro y _
      exact (if_pos ((cutoff_iff ha sparse_mono h (⟨h,y⟩ : Sites α sparseIndex)).2 le_rfl)).symm
    _ ≤ _ := hb

/-- The strict absolute phase-tail conclusion fails for this sparse test
even though all log-energy exponents below two are summable. -/
theorem sparse_log_tail_fails {d : ℕ} {α : Fin d → ℝ} (ha : α ≠ 0) :
    ¬ Tendsto (fun J : ℝ => J * Real.log (2*J) *
        modeTail (test α sparseIndex) (frequency α) J) atTop (𝓝 0) := by
  let c := frequencyScale α
  have hc : 0 < c := frequencyScale_pos ha
  let M := fun h : ℕ => (sparseIndex h : ℝ)
  let R := fun h : ℕ => (radius sparseIndex h : ℝ)
  have hm : Tendsto M atTop atTop := by
    simpa [M, sparseIndex] using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have hmn : Tendsto sparseIndex atTop atTop := sparse_mono.tendsto_atTop
  have hR : Tendsto R atTop atTop := by
    have ht : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa [R, radius, Function.comp_def] using ht.comp hmn
  let J := fun h => c*R h
  have hJ : Tendsto J atTop atTop := hR.const_mul_atTop hc
  have hlim : Tendsto (fun h : ℕ => c*(Real.log (2*c)/M h + Real.log 2))
      atTop (𝓝 (c*Real.log 2)) := by
    have H : Tendsto (fun h => Real.log (2*c) / M h) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm
    simpa using (H.add_const (Real.log 2)).const_mul c
  intro hz
  have hupper := hz.comp hJ
  have hle : ∀ᶠ h in atTop, c*(Real.log (2*c)/M h + Real.log 2) ≤
      J h*Real.log (2*J h) * modeTail (test α sparseIndex) (frequency α) (J h) := by
    filter_upwards [hJ.eventually_ge_atTop 1] with h H
    have hr : 0 < R h := by dsimp [R,radius]; positivity
    have hh : 0 < M h := by dsimp [M,sparseIndex]; positivity
    have hs : 0 ≤ J h*Real.log (2*J h) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    calc
      _ = J h*Real.log (2*J h) * (1/(M h*R h)) := by
        dsimp [J]
        have hl : Real.log (2*(c*R h)) = Real.log (2*c) + M h * Real.log 2 := by
          rw [← mul_assoc, Real.log_mul (by positivity : 2*c ≠ 0) hr.ne']
          simp [R, M, radius, Real.log_pow]
        rw [hl]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sparse_layer_le_tail ha h) hs
  have hbad : c*Real.log 2 ≤ 0 := le_of_tendsto_of_tendsto hlim hupper hle
  exact (not_le_of_gt (mul_pos hc (Real.log_pos (by norm_num)))) hbad

end RiemannResearch.Analysis.FMZDirectionalShells
