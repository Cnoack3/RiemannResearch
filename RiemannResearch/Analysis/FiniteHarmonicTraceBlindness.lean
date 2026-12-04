/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCoshMass

/-!
# Finite aggregate frequencies can miss labelled Mellin defects

Translate a multiset of ordinates by π/u and append the translated copy. Its
u-th Fourier mode vanishes, and previously vanishing modes still vanish. This
produces finite, positive-height configurations with reflected nonzero marks
which escape all prescribed prime and prime-power log-frequencies at once.
These are model configurations. The arithmetic zeta spectrum has additional
structure.
-/

noncomputable section
namespace RiemannResearch.Analysis.FiniteHarmonicTraceBlindness

/-- A real projection with log-frequency u and phase origin a. -/
def cosTrace (s : List ℝ) (u a : ℝ) : ℝ :=
  (s.map fun t => Real.cos (a+u*t)).sum

theorem cosTrace_translate (s : List ℝ) (u a h : ℝ) :
    cosTrace (s.map (·+h)) u a = cosTrace s u (a+u*h) := by
  have hf : (fun t : ℝ => Real.cos (a+u*(t+h))) =
      (fun t : ℝ => Real.cos (a+u*h+u*t)) := by
    funext t
    congr 1
    ring
  simp [cosTrace, List.map_map, Function.comp_def, hf]

theorem cosTrace_add_pi (s : List ℝ) (u a : ℝ) :
    cosTrace s u (a+Real.pi) = -cosTrace s u a := by
  induction s with
  | nil => simp [cosTrace]
  | cons t ts ih =>
    change Real.cos (a+Real.pi+u*t) + cosTrace ts u (a+Real.pi) =
      -(Real.cos (a+u*t) + cosTrace ts u a)
    rw [show a+Real.pi+u*t = (a+u*t)+Real.pi by ring, Real.cos_add_pi, ih]
    ring

/-- All ordinates count with their list multiplicities. -/
def phaseCloud (b : ℝ) : List ℝ → List ℝ
  | [] => [b]
  | u::us => phaseCloud b us ++ (phaseCloud b us).map (·+Real.pi/u)

theorem cloud_base_mem (b : ℝ) (us : List ℝ) : b ∈ phaseCloud b us := by
  induction us with
  | nil => simp [phaseCloud]
  | cons u us ih => exact List.mem_append_left _ ih

theorem cloud_length (b : ℝ) (us : List ℝ) :
    (phaseCloud b us).length = 2^us.length := by
  induction us with
  | nil => simp [phaseCloud]
  | cons u us ih =>
    simp only [phaseCloud,List.length_append,List.length_map,List.length_cons,ih,pow_succ]
    omega

/-- Total translation length in the construction. -/
def phaseSpan : List ℝ → ℝ
  | [] => 0
  | u::us => Real.pi/u + phaseSpan us

theorem cloud_height_bounds (b : ℝ) (us : List ℝ) (hu : ∀ u ∈ us, 0 < u)
    {t : ℝ} (ht : t ∈ phaseCloud b us) : b ≤ t ∧ t ≤ b + phaseSpan us := by
  induction us generalizing t with
  | nil =>
    have he : t = b := by simpa [phaseCloud] using ht
    simp [he,phaseSpan]
  | cons u us ih =>
    have htail : ∀ v ∈ us, 0 < v := fun v hv => hu v (List.mem_cons_of_mem _ hv)
    have hΔ : 0 ≤ Real.pi/u := (div_pos Real.pi_pos (hu u List.mem_cons_self)).le
    change b ≤ t ∧ t ≤ b + (Real.pi/u + phaseSpan us)
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨hlo,hhi⟩ := ih htail h
      exact ⟨hlo, by linarith only [hhi,hΔ]⟩
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      obtain ⟨hlo,hhi⟩ := ih htail hc
      exact ⟨by linarith only [hlo,hΔ], by linarith only [hhi]⟩

/-- Every real projection of every chosen nonzero frequency is exactly zero. -/
theorem all_frequencies_vanish (b : ℝ) (us : List ℝ) {v : ℝ} (hv : v ≠ 0)
    (hmem : v ∈ us) (a : ℝ) : cosTrace (phaseCloud b us) v a = 0 := by
  induction us generalizing a with
  | nil => simp at hmem
  | cons u us ih =>
    have hstep : cosTrace (phaseCloud b (u::us)) v a =
        cosTrace (phaseCloud b us) v a +
        cosTrace ((phaseCloud b us).map (·+Real.pi/u)) v a := by
      simp [phaseCloud,cosTrace,List.map_append,List.sum_append]
    rw [hstep, cosTrace_translate]
    rcases List.mem_cons.mp hmem with heq | hin
    · subst u
      rw [show v*(Real.pi/v) = Real.pi by field_simp, cosTrace_add_pi]
      ring
    · rw [ih hin, ih hin, add_zero]

/-- Net real discrepancy of the marked and projected rows. -/
def markedTrace (s : List ℝ) (u a d : ℝ) : ℝ :=
  (Real.cosh (u*d)-1) * cosTrace s u a

theorem markedTrace_eq_sum (s : List ℝ) (u a d : ℝ) :
    markedTrace s u a d = (s.map fun t => (Real.cosh (u*d)-1)*Real.cos (a+u*t)).sum := by
  unfold markedTrace cosTrace
  induction s with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

/-- Sum the real squared row defects separately at each occurrence. -/
def labelledEnergy (v d : ℝ) : List ℝ → ℝ
  | [] => 0
  | t::s => ((Real.cosh (v*d)-1)*Real.cos (v*t))^2 + labelledEnergy v d s

theorem labelledEnergy_nonneg (v d : ℝ) (s : List ℝ) : 0 ≤ labelledEnergy v d s := by
  induction s with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (sq_nonneg _) ih

theorem single_le_labelledEnergy (v d : ℝ) {s : List ℝ} {t : ℝ} (ht : t ∈ s) :
    ((Real.cosh (v*d)-1)*Real.cos (v*t))^2 ≤ labelledEnergy v d s := by
  induction s with
  | nil => simp at ht
  | cons b s ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_add_of_nonneg_right (labelledEnergy_nonneg _ _ _)
    · exact (ih ht).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- A symmetric pair of marks ±d at every height has positive labelled energy
at any prescribed positive reference frequency v. Every aggregate complex
Fourier projection on the finite frequency list vanishes (all origins a). -/
theorem reflected_trace_blindness (us : List ℝ) (hu : ∀ u ∈ us, 0 < u)
    {v d : ℝ} (hv : 0 < v) (hd : d ≠ 0) :
    ∃ s : List ℝ, s.length = 2^us.length ∧
      (∀ t ∈ s, 2*Real.pi/v ≤ t ∧ t ≤ 2*Real.pi/v + phaseSpan us) ∧
      (∀ u ∈ us, ∀ a : ℝ, markedTrace s u a d = 0 ∧ markedTrace s u a (-d) = 0) ∧
      0 < labelledEnergy v d s + labelledEnergy v (-d) s := by
  let b := 2*Real.pi/v
  refine ⟨phaseCloud b us,cloud_length _ _,fun _ ht => cloud_height_bounds b us hu ht,?_,?_⟩
  · intro u hmem a
    simp [markedTrace,all_frequencies_vanish b us (hu u hmem).ne' hmem a]
  · have hf := single_le_labelledEnergy v d (cloud_base_mem b us)
    have hvb : v*b = 2*Real.pi := by dsimp [b]; field_simp [hv.ne']
    rw [hvb, Real.cos_two_pi, mul_one] at hf
    have hdv := mul_ne_zero hv.ne' hd
    have hn : Real.cosh (v*d)-1 ≠ 0 := by
      have hsq := Real.sq_div_two_le_cosh_sub_one (v*d)
      nlinarith only [hsq, sq_pos_of_ne_zero hdv]
    exact add_pos_of_pos_of_nonneg ((sq_pos_of_ne_zero hn).trans_le hf)
      (labelledEnergy_nonneg _ _ _)

/--
info: 'RiemannResearch.Analysis.FiniteHarmonicTraceBlindness.reflected_trace_blindness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_trace_blindness

end RiemannResearch.Analysis.FiniteHarmonicTraceBlindness
