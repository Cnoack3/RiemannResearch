import RiemannResearch.Analysis.FMZDyadicShells

/-! Full-dimensional signed boxes for the counterexample in §2 of
`FMZ_Sobolev_Endpoint.md`. The coordinates of the frequency vector may
include the factor `2 * π`. -/
noncomputable section
open Filter Function Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FMZDirectionalShells
open RiemannResearch.Fourier FMZCriticalSobolev FMZDyadicShells
abbrev Lattice (d : ℕ) := Fin d → ℤ

def box {d : ℕ} (α : Fin d → ℝ) (R : ℕ) : Finset (Lattice d) :=
  Fintype.piFinset fun i => if 0 ≤ α i then Finset.Ioc (R : ℤ) (2*R)
    else Finset.Ico (-2*(R : ℤ)) (-(R : ℤ))

theorem card_box {d : ℕ} (α : Fin d → ℝ) (R : ℕ) : (box α R).card = R^d := by
  classical
  have h (i : Fin d) : (if 0 ≤ α i then Finset.Ioc (R : ℤ) (2*R)
      else Finset.Ico (-2*(R : ℤ)) (-(R : ℤ))).card = R := by
    split_ifs <;> simp only [Int.card_Ico, Int.card_Ioc] <;> omega
  simp only [box, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def frequency {d : ℕ} (α : Fin d → ℝ) (k : Lattice d) : ℝ :=
  |∑ i, α i * (k i : ℝ)|

def frequencyScale {d : ℕ} (α : Fin d → ℝ) := ∑ i, |α i|

theorem frequencyScale_pos {d : ℕ} {α : Fin d → ℝ} (ha : α ≠ 0) :
    0 < frequencyScale α := by
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum
    (fun i _ => abs_nonneg (α i)) (Finset.mem_univ i))

theorem box_bounds {d R : ℕ} {α : Fin d → ℝ} {k : Lattice d} (hk : k ∈ box α R) :
    ‖k‖ ≤ 2*(R : ℝ) ∧
    frequencyScale α*((R : ℝ)+1) ≤ frequency α k ∧
    frequency α k ≤ frequencyScale α*(2*(R : ℝ)) := by
  have hcoords := Fintype.mem_piFinset.mp hk
  have h (i : Fin d) : ‖k i‖ ≤ 2*(R : ℝ) ∧
      |α i| * ((R : ℝ)+1) ≤ α i*(k i : ℝ) ∧ α i*(k i : ℝ) ≤ |α i| * (2*(R : ℝ)) := by
    have H := hcoords i
    by_cases hi : 0 ≤ α i
    · rw [if_pos hi, Finset.mem_Ioc] at H
      have h₁ : (R : ℝ)+1 ≤ (k i : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr H.1)
      have h₂ : (k i : ℝ) ≤ 2*(R : ℝ) := by exact_mod_cast H.2
      rw [abs_of_nonneg hi, Int.norm_eq_abs, abs_of_nonneg (by linarith [show 0 ≤ (R:ℝ) by positivity])]
      exact ⟨h₂, mul_le_mul_of_nonneg_left h₁ hi, mul_le_mul_of_nonneg_left h₂ hi⟩
    · rw [if_neg hi, Finset.mem_Ico] at H
      have h₁ : (R : ℝ)+1 ≤ -(k i : ℝ) := by
        exact_mod_cast (show (R : ℤ)+1 ≤ -k i by omega)
      have h₂ : -(k i : ℝ) ≤ 2*(R : ℝ) := by
        exact_mod_cast (show -(k i) ≤ 2*(R : ℤ) by omega)
      rw [abs_of_nonpos (le_of_not_ge hi), Int.norm_eq_abs,
        abs_of_nonpos (by linarith [show 0 ≤ (R:ℝ) by positivity])]
      have ha := neg_nonneg.mpr (le_of_not_ge hi)
      constructor
      · exact h₂
      · simpa only [neg_mul_neg] using
          And.intro (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ ha)
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2.1)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2.2)
  rw [← Finset.sum_mul] at hlo hhi
  have hs : 0 ≤ ∑ i, α i*(k i : ℝ) := (by positivity : 0 ≤ (∑ i, |α i|)*((R : ℝ)+1)).trans hlo
  exact ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => (h i).1),
    by simpa [frequency, frequencyScale, abs_of_nonneg hs] using hlo,
    by simpa [frequency, frequencyScale, abs_of_nonneg hs] using hhi⟩

def radius (m : ℕ → ℕ) (j : ℕ) : ℕ := 2^(m j)
def layers {d : ℕ} (α : Fin d → ℝ) (m : ℕ → ℕ) (j : ℕ) := box α (radius m j)
abbrev Sites {d : ℕ} (α : Fin d → ℝ) (m : ℕ → ℕ) := Σ j : ℕ, (layers α m j : Type)
def toLattice {d : ℕ} {α : Fin d → ℝ} {m : ℕ → ℕ} (x : Sites α m) : Lattice d := x.2.val

private theorem sep {m : ℕ → ℕ} (hm : StrictMono m) {i j : ℕ} (hij : i < j) :
    2*radius m i ≤ radius m j := by
  calc
    2*radius m i = 2^(m i + 1) := by simp [radius, pow_succ, Nat.mul_comm]
    _ ≤ radius m j := Nat.pow_le_pow_right (by decide) (hm hij)

theorem cutoff_iff {d : ℕ} {α : Fin d → ℝ} {m : ℕ → ℕ} (ha : α ≠ 0) (hm : StrictMono m)
    (j : ℕ) (x : Sites α m) :
    frequencyScale α * (radius m j : ℝ) < frequency α (toLattice x) ↔ j ≤ x.1 := by
  have hp := frequencyScale_pos ha
  obtain ⟨_,hl,hu⟩ := box_bounds x.2.property
  constructor
  · intro hh
    by_contra! h
    have H : 2*(radius m x.1 : ℝ) ≤ (radius m j : ℝ) := by exact_mod_cast sep hm h
    exact (not_lt_of_ge (hu.trans (mul_le_mul_of_nonneg_left H hp.le))) hh
  · intro h
    have H : (radius m j : ℝ) ≤ (radius m x.1 : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (hm.monotone h))
    exact (mul_lt_mul_of_pos_left (lt_of_le_of_lt H (by linarith)) hp).trans_le hl

theorem toLattice_injective {d : ℕ} {α : Fin d → ℝ} {m : ℕ → ℕ}
    (ha : α ≠ 0) (hm : StrictMono m) : Injective (@toLattice d α m) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have h₁ := (cutoff_iff ha hm i ⟨i,x⟩).2 (le_refl i)
  have h₂ := (cutoff_iff ha hm j ⟨j,y⟩).2 (le_refl j)
  rw [e] at h₁
  rw [← e] at h₂
  obtain rfl := le_antisymm ((cutoff_iff ha hm i ⟨j,y⟩).1 h₁)
      ((cutoff_iff ha hm j ⟨i,x⟩).1 h₂)
  have hxy : x = y := Subtype.ext e
  subst y
  rfl

def amplitude (d : ℕ) (m : ℕ → ℕ) (j : ℕ) : ℝ := 1/((m j : ℝ)*(radius m j : ℝ)^(d+1))

def test {d : ℕ} (α : Fin d → ℝ) (m : ℕ → ℕ) : Lattice d → ℂ :=
  Function.extend (@toLattice d α m) (fun x : Sites α m => ((amplitude d m x.1 : ℝ) : ℂ)) 0

theorem norm_on {d : ℕ} {α : Fin d → ℝ} {m : ℕ → ℕ} (ha : α ≠ 0) (hm : StrictMono m)
    (x : Sites α m) : ‖test α m (toLattice x)‖ = amplitude d m x.1 := by
  rw [test, (toLattice_injective ha hm).extend_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by dsimp [amplitude]; positivity)]

theorem test_off {d : ℕ} {α : Fin d → ℝ} {m : ℕ → ℕ} {k : Lattice d}
    (hk : k ∉ range (@toLattice d α m)) : test α m k = 0 := extend_apply' _ _ _ hk

theorem layer_energy_le {d : ℕ} {α : Fin d → ℝ} {m : ℕ → ℕ}
    (ha : α ≠ 0) (hm : StrictMono m) (j : ℕ) (hj : 0 < m j) :
    (∑ y : (layers α m j : Type), energy (test α m) y.val) ≤ (3:ℝ)^(d+2)/(m j : ℝ)^2 := by
  have hr : 0 < radius m j := by dsimp [radius]; positivity
  have h := box_energy_le hr hj (layers α m j) (card_box _ _)
    (fun k hk => (box_bounds hk).1)
  calc
    _ = ∑ y : (layers α m j : Type), (amplitude d m j)^2*(1+‖y.val‖)^(d+2) := by
      apply Finset.sum_congr rfl
      intro y _
      change ‖test α m (toLattice (⟨j,y⟩ : Sites α m))‖^2 * _ = _
      rw [norm_on ha hm]
    _ ≤ _ := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (layers α m j)
        (fun k : Lattice d => (amplitude d m j)^2 * (1 + ‖k‖)^(d+2))]
      exact h

theorem layer_mass {d : ℕ} {α : Fin d → ℝ} {m : ℕ → ℕ}
    (ha : α ≠ 0) (hm : StrictMono m) (j : ℕ) (hj : 0 < m j) :
    (∑ y : (layers α m j : Type), ‖test α m y.val‖) = 1 / ((m j : ℝ)*(radius m j : ℝ)) := by
  have hr : 0 < radius m j := by dsimp [radius]; positivity
  calc
    _ = ∑ _y : (layers α m j : Type), amplitude d m j :=
      Finset.sum_congr rfl fun y _ => norm_on ha hm (⟨j,y⟩ : Sites α m)
    _ = _ := by
      simpa [amplitude, Finset.univ_eq_attach, Finset.sum_attach] using
        box_mass hr hj (layers α m j) (card_box _ _)

theorem test_energy {d : ℕ} {α : Fin d → ℝ} {m : ℕ → ℕ}
    (ha : α ≠ 0) (hm : StrictMono m) (hpos : ∀ j, 0 < m j)
    (hbudget : Summable (fun j => (3 : ℝ) ^ (d + 2) / (m j : ℝ) ^ 2)) :
    Summable (energy (test α m)) := by
  apply ((toLattice_injective ha hm).summable_iff (f := energy (test α m))
    (fun k hk => by simp [energy, test_off hk])).1
  apply (summable_sigma_of_nonneg (fun x => by dsimp [Function.comp, energy]; positivity)).2
  refine ⟨fun _ => (hasSum_fintype _).summable, hbudget.of_norm_bounded ?_⟩
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun y => by
    dsimp [Function.comp, energy]; positivity), tsum_fintype]
  exact layer_energy_le ha hm j (hpos j)

theorem full_tail {d : ℕ} {α : Fin d → ℝ} (ha : α ≠ 0) (j : ℕ) :
    modeTail (test α (fun n => n+1)) (frequency α) (frequencyScale α * 2^(j+1)) = tailMass j := by
  let m := fun n : ℕ => n+1
  have hm : StrictMono m := by intro i k hik; dsimp [m]; omega
  have hn (i : ℕ) : 0 < m i := by dsimp [m]; omega
  have hsob := test_energy ha hm hn (by simpa [m] using summable_box_bound d)
  let G := fun k : Lattice d => if frequencyScale α*(radius m j : ℝ) < frequency α k
    then ‖test α m k‖ else 0
  have hsum : Summable G := modeTail_summable (summable_norm_of_energy hsob) _ _
  have hoff (k) (hk : k ∉ range (@toLattice d α m)) : G k = 0 := by simp [G, test_off hk]
  have hinj := toLattice_injective ha hm
  have hcomp : Summable (G ∘ toLattice) := (hinj.summable_iff hoff).2 hsum
  have hrow (i : ℕ) : (∑' y : (layers α m i : Type), (G ∘ toLattice) ⟨i,y⟩) =
      if j ≤ i then shellMass i else 0 := by
    rw [tsum_fintype]
    simp only [Function.comp_apply, G, cutoff_iff ha hm]
    by_cases h : j ≤ i
    · simp only [if_pos h]
      simpa [shellMass, radius, m, toLattice] using layer_mass ha hm i (hn i)
    · simp [h]
  have HS : Summable (fun i => if j ≤ i then shellMass i else 0) := hcomp.sigma.congr hrow
  have he : (2:ℝ)^(j+1) = (radius m j : ℝ) := by simp [radius, m]
  rw [he]
  change ∑' k, G k = _
  rw [← hinj.tsum_eq (support_subset_iff'.2 hoff)]
  change (∑' x, (G ∘ toLattice) x) = _
  rw [hcomp.tsum_sigma]
  simp_rw [hrow]
  rw [← HS.sum_add_tsum_nat_add j]
  have hp : (∑ i ∈ Finset.range j, if j ≤ i then shellMass i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (not_le.mpr (Finset.mem_range.mp hi))
  simp [hp, tailMass, Nat.add_comm]

theorem every_direction_logarithmic_limit {d : ℕ} {α : Fin d → ℝ} (ha : α ≠ 0) :
    Tendsto (fun j : ℕ => frequencyScale α*2^(j+1) *
      Real.log (2*frequencyScale α*2^(j+1)) *
      modeTail (test α (fun n => n+1)) (frequency α) (frequencyScale α*2^(j+1)))
      atTop (𝓝 (2*frequencyScale α*Real.log 2)) := by
  simpa only [full_tail ha] using (logarithmic_tail_tendsto (frequencyScale_pos ha))

end RiemannResearch.Analysis.FMZDirectionalShells
