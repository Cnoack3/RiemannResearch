import RiemannResearch.RH.ParetoSparseLegalDiagonal
import RiemannResearch.RH.ParetoPrimePalmMovingCenter
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A nested exhaustive sparse divisor tower and its two different local traces
The new prime is chosen after the old period is fixed. Centers can vary
arbitrarily in the legal estimate. The auxiliary sine limit permits every
sublogarithmic moving center.
Neither statement counts zeta occurrences.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseComposite
open ResidueMellin QFullDivisorProjection

def tolerance (j : ℕ) := (1/2 : ℝ)^j

theorem exists_fresh {H : ℕ} (hH : 4 ≤ H) (j : ℕ) :
    ∃ p : ℕ, p.Prime ∧ H < p ∧ ∀ c x,
      legalQuotientDiagonal (H*p-1) c x ≤ tolerance j := by
  have hH' : 0 < H := by omega
  have hperiod : Tendsto (fun p : ℕ => ((H*p:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_mono
      (fun p => Nat.le_mul_of_pos_left p hH') tendsto_id
  have hsmall : Tendsto (fun p : ℕ => legalConstant H / Real.log ((H*p:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hperiod)
  have hall := (sparse_diagonal_bound hH).and <| (hsmall.eventually
    (gt_mem_nhds (show 0 < tolerance j by unfold tolerance; positivity))).and (eventually_gt_atTop H)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hall
  obtain ⟨p,hm',hp⟩ := Nat.exists_infinite_primes m
  obtain ⟨hg,hh,ht⟩ := hm p hm'
  exact ⟨p,hp,ht,fun c x => (hg hp c x).trans hh.le⟩

abbrev Stage := {n : ℕ // 4 ≤ n}

def baseAt (j : ℕ) (L : Stage) : Stage :=
  ⟨(j+5).factorial * L.val,L.property.trans
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))⟩
def fresh (H : Stage) (j : ℕ) : ℕ := Classical.choose (exists_fresh H.property j)
theorem fresh_spec (H : Stage) (j : ℕ) :
    (fresh H j).Prime ∧ H.val < fresh H j ∧ ∀ c x,
      legalQuotientDiagonal (H.val*fresh H j-1) c x ≤ tolerance j :=
  Classical.choose_spec (exists_fresh H.property j)

def next (j : ℕ) (L : Stage) : Stage :=
  let H := baseAt j L
  ⟨H.val * fresh H (j+1),H.property.trans
    (Nat.le_mul_of_pos_right _ (fresh_spec H _).1.pos)⟩

def sparseStage : ℕ → Stage
  | 0 => ⟨4,by decide⟩
  | j+1 => next j (sparseStage j)

def period (j : ℕ) : ℕ+ :=
  ⟨(sparseStage j).val,by have := (sparseStage j).property; omega⟩
def index (j : ℕ) := (period j : ℕ)-1

theorem period_succ (j : ℕ) :
    (period (j+1) : ℕ) = (j+5).factorial*(period j : ℕ)*fresh (baseAt j (sparseStage j)) (j+1) :=
  rfl

theorem period_nested {i j : ℕ} (hij : i ≤ j) : (period i : ℕ) ∣ (period j : ℕ) := by
  induction j,hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [period_succ]
    exact ih.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem stages_nested {i j : ℕ} (h : i ≤ j) : paretoStage (period i) ≤ paretoStage (period j) :=
  paretoStage_mono (period_nested h)

theorem period_contains {d j : ℕ} (hd : 0 < d) (hb : d ≤ j+5) :
    d ∣ (period (j+1) : ℕ) := by
  rw [period_succ]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_factorial hd hb) _) _

theorem period_exhausts (d : ℕ) (hd : 0 < d) :
    ∀ᶠ j in atTop, d ∣ (period j : ℕ) := by
  filter_upwards [eventually_ge_atTop (d+1)] with j hj
  cases j with
  | zero => omega
  | succ j => exact period_contains hd (by omega)

theorem period_rank_lower (j : ℕ) : j+4 ≤ Module.finrank ℝ (paretoStage (period (j+1))) := by
  rw [paretoStage_finrank_eq_divisors]
  have hsub : Finset.Icc 1 (j+5) ⊆ (period (j+1) : ℕ).divisors := by
    intro d hd; obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨period_contains ha hb,(period _).ne_zero⟩
  have hh := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hh
  omega

theorem period_rank_tendsto :
    Tendsto (fun j => Module.finrank ℝ (paretoStage (period j))) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro j
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact (show j+1 ≤ j+4 by omega).trans (period_rank_lower j)

theorem index_tendsto : Tendsto index atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro j
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    have h := Nat.le_of_dvd (period (j+1)).pos (period_contains (j:=j) (d:=j+5) (by omega) le_rfl)
    dsimp [index]; omega

theorem legal_diagonal_succ (j : ℕ) (c x : ℝ) :
    legalQuotientDiagonal (index (j+1)) c x ≤ tolerance (j+1) :=
  (fresh_spec (baseAt j (sparseStage j)) (j+1)).2.2 c x

/-- The quantitative bound holds on every measurable window of finite measure. -/
theorem legal_trace_succ (j : ℕ) (c : ℝ) {W : Set ℝ} (hW : MeasurableSet W)
    (hf : volume W ≠ ⊤) :
    |∫ x in W, legalQuotientDiagonal (index (j+1)) c x| ≤
      (volume W).toReal * tolerance (j+1) := by
  have hi : IntegrableOn (legalQuotientDiagonal (index (j+1)) c) W :=
    (integrableOn_const (C:=tolerance (j+1)) hf).mono'
      (continuous_legalQuotientDiagonal _ _).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (legalQuotientDiagonal_nonneg _ _ _)]
        exact legal_diagonal_succ j c x)
  rw [abs_of_nonneg (integral_nonneg fun x => legalQuotientDiagonal_nonneg _ _ _)]
  calc
    _ ≤ ∫ _ in W, tolerance (j+1) := setIntegral_mono_on hi
      (integrableOn_const (hs:=hf)) hW fun x _ => legal_diagonal_succ j c x
    _ = _ := by rw [setIntegral_const,smul_eq_mul,measureReal_def]

/-- One index threshold works for all real centers simultaneously. -/
theorem legal_trace_uniform {W : Set ℝ} (hW : MeasurableSet W) (hf : volume W ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ c : ℝ, |∫ x in W, legalQuotientDiagonal (index j) c x| < ε := by
  have ht : Tendsto (fun j => (volume W).toReal * tolerance j) atTop (𝓝 0) := by
    simpa [tolerance] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num : (1/2:ℝ)<1)).const_mul (volume W).toReal
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds hε)] with j hj hb
  intro c
  cases j with
  | zero => omega
  | succ j => exact (legal_trace_succ j c hW hf).trans_lt hb

theorem legal_trace_tendsto (c : ℕ → ℝ) {W : Set ℝ} (hW : MeasurableSet W) (hf : volume W ≠ ⊤) :
    Tendsto (fun j => ∫ x in W, legalQuotientDiagonal (index j) (c j) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [legal_trace_uniform hW hf hε] with j hj
  simpa [Real.dist_eq] using hj (c j)

/-- Fixed-center auxiliary reduced trace minus the full ordinary legal trace. -/
theorem fixed_center_trace_deficit (c : ℝ) {W : Set ℝ} (hW : MeasurableSet W)
    {a b : ℝ} (hsub : W ⊆ Icc a b) :
    Tendsto (fun j => (∫ x in W, (palmAtOrigin (unfoldedResidueKernel (index j) c) x x).re) -
        ∫ x in W, legalQuotientDiagonal (index j) c x) atTop
      (𝓝 (∫ x in W, 1 - Real.sinc (Real.pi*x)^2)) := by
  have hp (j : ℕ) : 0 < index j := by
    change 0 < (sparseStage j).val-1; have := (sparseStage j).property; omega
  have hf : volume W ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  simpa only [sub_zero] using
    (unfoldedPalm_set_trace_tendsto index index_tendsto hp c W hW hsub).sub
      (legal_trace_tendsto (fun _ => c) hW hf)

/-- The full reduced-sine deficit persists at every sublogarithmic moving center. -/
theorem slow_center_trace_deficit (c : ℕ → ℝ)
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((index j : ℝ) + 1))
      atTop (𝓝 0)) {W : Set ℝ} (hW : MeasurableSet W)
    {a b : ℝ} (hsub : W ⊆ Icc a b) :
    Tendsto (fun j =>
      (∫ x in W, (palmAtOrigin (unfoldedResidueKernel (index j) (c j)) x x).re) -
        ∫ x in W, legalQuotientDiagonal (index j) (c j) x)
      atTop (𝓝 (∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2)) := by
  have hf : volume W ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  simpa only [sub_zero] using
    (unfoldedPalm_slowCenter_set_trace_tendsto index index_tendsto c hc W hW hsub).sub
      (legal_trace_tendsto c hW hf)

theorem sine_deficit_pos {W : Set ℝ} (hW : MeasurableSet W) (hpos : volume W ≠ 0)
    {a b : ℝ} (hsub : W ⊆ Icc a b) :
    0 < ∫ x in W, 1 - Real.sinc (Real.pi*x)^2 := by
  let f := fun x : ℝ => 1 - Real.sinc (Real.pi*x)^2
  have hi : IntegrableOn f W :=
    (show Continuous f by dsimp [f]; fun_prop).continuousOn.integrableOn_Icc.mono_set hsub
  have hn (x : ℝ) : 0 ≤ f x := by
    have h := Real.abs_sinc_le_one (Real.pi*x)
    dsimp [f]; nlinarith [sq_abs (Real.sinc (Real.pi*x)),abs_nonneg (Real.sinc (Real.pi*x))]
  have hs {x : ℝ} (hx : x ≠ 0) : 0 < f x := by
    have hπ := mul_ne_zero Real.pi_ne_zero hx
    have hl : |Real.sinc (Real.pi*x)| < 1 := by
      rw [Real.sinc_of_ne_zero hπ,abs_div,div_lt_one (abs_pos.mpr hπ)]
      exact Real.abs_sin_lt_abs hπ
    dsimp [f]
    nlinarith only [sq_abs (Real.sinc (Real.pi*x)),
      mul_pos (sub_pos.mpr hl) (show 0 < 1+|Real.sinc (Real.pi*x)| by positivity)]
  by_contra h
  have hz := le_antisymm (le_of_not_gt h) (integral_nonneg hn)
  have h0 := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
  have hne : ∀ᵐ x ∂volume.restrict W, x ≠ (0:ℝ) := ae_restrict_of_ae (by rw [ae_iff]; simp)
  obtain ⟨x,_,hx,hx0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (hne.and h0)
  exact (ne_of_gt (hs hx)) hx0

/-- Divisibility cofinality and unbounded legal rank do not force a vanishing trace deficit. -/
theorem slow_center_trace_deficit_not_tendsto_zero (c : ℕ → ℝ)
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((index j : ℝ) + 1))
      atTop (𝓝 0)) {W : Set ℝ} (hW : MeasurableSet W) (hpos : volume W ≠ 0)
    {a b : ℝ} (hsub : W ⊆ Icc a b) :
    ¬ Tendsto (fun j =>
      (∫ x in W, (palmAtOrigin (unfoldedResidueKernel (index j) (c j)) x x).re) -
        ∫ x in W, legalQuotientDiagonal (index j) (c j) x)
      atTop (𝓝 0) := by
  intro hz
  exact (ne_of_gt (sine_deficit_pos hW hpos hsub))
    (tendsto_nhds_unique (slow_center_trace_deficit c hc hW hsub) hz)

end RiemannResearch.RH.Pareto.SparseComposite
