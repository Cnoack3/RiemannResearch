import RiemannResearch.Analysis.HankelWindow
import RiemannResearch.Analysis.HankelDistinctCount
import RiemannResearch.Analysis.HankelMultiplicity
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Filter.Finite

/-!
# Disjoint intervals certified by finite Hankel tests

Source: user-provided Hankel count and the strict -1/8 question.
A tilted two-by-two moment block detects an atom in an open interval.
Packing disjoint intervals charges each distinct atom only once.
The supremum recovers each distinct moment under RH.
-/

noncomputable section
open Zeta23 LiCriterion Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.HankelWindow
open ActualZeroOrdinate

/-- Centered Hankel matrix for the measure tilted by the nth peak.
The second centered moment is the drop between successive probes. -/
def tilted (b : ℕ → ℝ) (c : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := applyMom b ((Polynomial.X - Polynomial.C c) * peak c n)
  !![probe b c n, u; u, probe b c n - probe b c (n + 1)]

def hit (b : ℕ → ℝ) (c r : ℝ) : Prop :=
  ∃ n : ℕ, 0 < probe b c n ∧
    (tilted b c n).det + ((tilted b c n) 0 1)^2 < (r * probe b c n)^2

theorem hit_iff (b : ℕ → ℝ) (c r : ℝ) :
    hit b c r ↔ ∃ n : ℕ, 0 < probe b c n ∧
      (1 - r^2) * probe b c n < probe b c (n + 1) := by
  unfold hit
  refine exists_congr fun n => and_congr_right fun hp => ?_
  rw [Matrix.det_fin_two]
  let u := applyMom b ((Polynomial.X - Polynomial.C c) * peak c n)
  change probe b c n * (probe b c n - probe b c (n + 1)) - u*u + u^2 <
    (r * probe b c n)^2 ↔ _
  constructor
  · intro h
    apply (mul_lt_mul_iff_right₀ hp).mp
    nlinarith
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hp]

private theorem probe_series (rh : RiemannHypothesis) (c : ℝ) (n : ℕ) :
    HasSum (fun z : NontrivialZero => atom z * (1 - (point z.val.im - c)^2)^n)
      (probe moment c n) := by
  simpa [probe,peak] using applyMom_sum rh (peak c n)

private theorem base_nonneg {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    0 ≤ 1 - (point y - c)^2 := by
  nlinarith [mul_nonneg
    (show 0 ≤ 1 - (point y - c) by linarith [hc.1, point_le y])
    (show 0 ≤ 1 + (point y - c) by linarith [hc.2, point_pos y])]

/-- A finite degree bound for finding a witness. The lower side only
needs a single copy and a bound on the distance to its center. -/
theorem finite_hit (rh : RiemannHypothesis) {c r : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : 0 ≤ 1-r^2)
    {z : NontrivialZero} (hz : 0 < z.val.im) (hx : 0 < 1 - (point z.val.im - c)^2) {N : ℕ}
    (hN : moment 0 * (1-r^2)^N <
      point z.val.im * (1 - (point z.val.im - c)^2)^N) :
    ∃ n < N, 0 < probe moment c n ∧
      (1-r^2) * probe moment c n < probe moment c (n + 1) := by
  let a := fun w : NontrivialZero => 1 - (point w.val.im - c)^2
  have hn (n : ℕ) (w : NontrivialZero) : 0 ≤ atom w * a w ^ n :=
    mul_nonneg (atom_nonneg w) (pow_nonneg (base_nonneg hc _) _)
  have hl (n : ℕ) : point z.val.im * a z ^ n ≤ probe moment c n := by
    rw [← (probe_series rh c n).tsum_eq]
    refine le_trans (b := atom z * a z ^ n) ?_
      ((probe_series rh c n).summable.le_tsum z (fun w _ => hn n w))
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (base_nonneg hc z.val.im) n)
    rw [atom, if_pos hz]
    exact le_mul_of_one_le_left (point_pos _).le
      (by exact_mod_cast zetaSeam.one_le_mult z.val z.property)
  have h0 : probe moment c 0 = moment 0 := by
    have ha : HasSum atom (moment 0) :=
      (moment_sum rh 0).congr_fun (fun w => by simp [term])
    have hb : HasSum atom (probe moment c 0) := by simpa using probe_series rh c 0
    exact hb.unique ha
  by_contra! h
  have hu (n : ℕ) (he : n ≤ N) : probe moment c n ≤ moment 0 * (1-r^2)^n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hzpow : 0 < a z ^ n := pow_pos hx _
      have hh := h n he (lt_of_lt_of_le (mul_pos (point_pos _) hzpow) (hl n))
      refine hh.trans ?_
      rw [pow_succ (1-r^2) n, ← mul_assoc, mul_comm (1-r^2)]
      exact mul_le_mul_of_nonneg_right (ih (by omega)) hq
  exact hN.not_ge ((hl N).trans (hu N le_rfl))

/-- Each strict test certifies one actual positive ordinate. -/
theorem hit_witness (rh : RiemannHypothesis) {c r : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hr : 0 < r) (h : hit moment c r) :
    ∃ z : NontrivialZero, 0 < z.val.im ∧ |point z.val.im - c| < r := by
  obtain ⟨n,_,hn⟩ := (hit_iff _ _ _).mp h
  by_contra! hempty
  apply hn.not_ge
  apply hasSum_le _ (probe_series rh c (n + 1)) ((probe_series rh c n).mul_left (1-r^2))
  intro z
  by_cases hy : 0 < z.val.im
  · have hs := hempty z hy
    have ht : 1 - (point z.val.im - c)^2 ≤ 1-r^2 := by
      nlinarith [sq_abs (point z.val.im - c)]
    have hb := base_nonneg hc z.val.im
    rw [pow_succ, ← mul_assoc, mul_comm (1-r^2)]
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg (atom_nonneg z) (pow_nonneg hb n))
  · simp [atom,hy]

theorem hit_at_node (rh : RiemannHypothesis) {z : NontrivialZero}
    (hz : 0 < z.val.im) {r : ℝ} (hr : 0 < r) : hit moment (point z.val.im) r := by
  let c := point z.val.im
  have ht := probe_limit rh (x:=c) ⟨(point_pos _).le,point_le _⟩
  let w := limUnder atTop (probe moment c)
  have hw : 0 < w := by
    have hq := copies_eq rh z.property hz
    change w / c = (zeroMult z.val : ℝ) at hq
    have hp : (1 : ℝ) ≤ zeroMult z.val := by
      exact_mod_cast zetaSeam.one_le_mult z.val z.property
    rw [div_eq_iff (point_pos _).ne'] at hq
    rw [hq]
    exact mul_pos (by linarith) (point_pos _)
  have ht' : Tendsto (probe moment c) atTop (𝓝 w) := by
    unfold w
    rw [ht.limUnder_eq]
    exact ht
  have hl : (1-r^2)*w < w := by nlinarith [mul_pos (sq_pos_of_pos hr) hw]
  have hd := (ht'.comp (tendsto_add_atTop_nat 1)).sub (ht'.const_mul (1-r^2))
  obtain ⟨n,hn,hpos⟩ := ((ht'.eventually (lt_mem_nhds hw)).and
    (hd.eventually (lt_mem_nhds (sub_pos.mpr hl)))).exists
  exact (hit_iff _ _ _).mpr ⟨n,hn,sub_pos.mp hpos⟩

def unitMass (z : NontrivialZero) := if 0 < z.val.im then point z.val.im else 0

theorem unit_bounds (z : NontrivialZero) : 0 ≤ unitMass z ∧ unitMass z ≤ atom z := by
  by_cases hy : 0 < z.val.im
  · simp only [unitMass, atom, if_pos hy]
    exact ⟨(point_pos _).le, le_mul_of_one_le_left (point_pos _).le
      (by exact_mod_cast zetaSeam.one_le_mult z.val z.property)⟩
  · simp [unitMass, atom, hy]

def simpleTerm (k : ℕ) (z : NontrivialZero) := unitMass z * point z.val.im ^ k

theorem term_bounds (k : ℕ) (z : NontrivialZero) :
    0 ≤ simpleTerm k z ∧ simpleTerm k z ≤ term k z :=
  ⟨mul_nonneg (unit_bounds z).1 (pow_nonneg (point_pos _).le _),
   mul_le_mul_of_nonneg_right (unit_bounds z).2 (pow_nonneg (point_pos _).le _)⟩

theorem simple_summable (rh : RiemannHypothesis) (k : ℕ) : Summable (simpleTerm k) :=
  Summable.of_nonneg_of_le (fun z => (term_bounds k z).1)
    (fun z => (term_bounds k z).2) (term_sum rh k)

def packing (b : ℕ → ℝ) (s : Finset ℝ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ c ∈ s, c ∈ Set.Icc (0 : ℝ) 1 ∧ hit b c r) ∧
  ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 2*r ≤ |c-d|

def score (k : ℕ) (s : Finset ℝ) (r : ℝ) :=
  ∑ c ∈ s, max 0 (c-r) ^ (k + 1)

theorem score_le (rh : RiemannHypothesis) (k : ℕ) {s : Finset ℝ} {r : ℝ}
    (h : packing moment s r) : score k s r ≤ ∑' z, simpleTerm k z := by
  classical
  have he : ∀ c : ↥s, ∃ z : NontrivialZero, 0 < z.val.im ∧ |point z.val.im - c.val| < r :=
    fun c => hit_witness rh (h.2.1 _ c.property).1 h.1 (h.2.1 _ c.property).2
  choose f hf using he
  have hi : Function.Injective f := by
    intro c d heq
    by_contra hne
    have hh := h.2.2 _ c.property _ d.property (fun e => hne (Subtype.ext e))
    have hc := (hf c).2
    rw [heq] at hc
    exact hh.not_gt (abs_lt.mpr (by
      constructor <;> linarith [(abs_lt.mp hc).1, (abs_lt.mp hc).2,
        (abs_lt.mp (hf d).2).1, (abs_lt.mp (hf d).2).2]))
  calc
    score k s r = ∑ c : ↥s, max 0 (c.val-r) ^ (k + 1) :=
      (Finset.sum_attach s (fun c => max 0 (c-r) ^ (k + 1))).symm
    _ ≤ ∑ c : ↥s, simpleTerm k (f c) := by
      apply Finset.sum_le_sum
      intro c _
      rw [simpleTerm, unitMass, if_pos (hf c).1, ← pow_succ']
      apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le (point_pos _).le (by linarith [(abs_lt.mp (hf c).2).1])
    _ = ∑ z ∈ Finset.univ.image f, simpleTerm k z := (Finset.sum_image hi.injOn).symm
    _ ≤ ∑' z, simpleTerm k z :=
      (simple_summable rh k).sum_le_tsum _ (fun z _ => (term_bounds k z).1)

private theorem separate (s : Finset ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 2*r ≤ |c-d| := by
  refine (Filter.eventually_all_finset s).mpr fun c _ =>
    (Filter.eventually_all_finset s).mpr fun d _ => ?_
  by_cases h : c = d
  · exact Eventually.of_forall fun _ hne => (hne h).elim
  have hp : (0 : ℝ) < |c-d|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with r hr _
  change r < |c-d|/2 at hr
  linarith

private theorem node_inj (rh : RiemannHypothesis) {z w : NontrivialZero}
    (hz : 0 < z.val.im) (hw : 0 < w.val.im)
    (h : point z.val.im = point w.val.im) : z = w := by
  apply Subtype.ext
  apply Complex.ext
    ((RH_implies_on_line rh z.property).trans (RH_implies_on_line rh w.property).symm)
  unfold point at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  nlinarith

/-- The lower bounds can approach the distinct mass from below, even
when some atoms carry several copies. -/
theorem packing_above (rh : RiemannHypothesis) (k : ℕ) {a : ℝ}
    (ha : a < ∑' z, simpleTerm k z) :
    ∃ (s : Finset ℝ) (r : ℝ), packing moment s r ∧ a < score k s r := by
  classical
  obtain ⟨u,hu⟩ := ((simple_summable rh k).hasSum.eventually (lt_mem_nhds ha)).exists
  change a < ∑ z ∈ u, simpleTerm k z at hu
  let v := u.filter fun z => 0 < z.val.im
  let f := fun z : NontrivialZero => point z.val.im
  let s := v.image f
  have hi : Set.InjOn f (v : Set NontrivialZero) :=
    fun _ hz _ hw => node_inj rh (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hw).2
  have h0 : a < score k s 0 := by
    unfold score
    dsimp only [s]
    rw [Finset.sum_image hi]
    have he : (∑ z ∈ v, max 0 (f z - 0) ^ (k + 1)) = ∑ z ∈ u, simpleTerm k z := by
      dsimp only [v]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hy : 0 < z.val.im <;>
        simp [simpleTerm, unitMass, hy, f, max_eq_right (point_pos z.val.im).le, pow_succ']
    rwa [he]
  have hc : Continuous (score k s) := by unfold score; fun_prop
  have ht : Tendsto (score k s) (𝓝[>] 0) (𝓝 (score k s 0)) := hc.continuousWithinAt
  obtain ⟨r,hr,hsep,hs⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    r ∈ Set.Ioi 0) ((separate s).and (ht.eventually (lt_mem_nhds h0)))).exists
  refine ⟨s,r,⟨hr,?_,hsep⟩,hs⟩
  intro c h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  exact ⟨⟨(point_pos _).le,point_le _⟩,hit_at_node rh (Finset.mem_filter.mp hz).2 hr⟩

def packedMass (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ (s : Finset ℝ) (r : ℝ), packing b s r ∧ score k s r = x}

theorem packedMass_eq (rh : RiemannHypothesis) (k : ℕ) :
    packedMass moment k = ∑' z, simpleTerm k z := by
  let B := {x : ℝ | ∃ (s : Finset ℝ) (r : ℝ), packing moment s r ∧ score k s r = x}
  have hu : (∑' z, simpleTerm k z) ∈ upperBounds B := by
    rintro _ ⟨s,r,h,rfl⟩
    exact score_le rh k h
  have hl : B.Nonempty := ⟨score k ∅ 1, ∅, 1, by simp [packing], rfl⟩
  change sSup B = _
  refine le_antisymm (csSup_le hl hu) ?_
  by_contra! h
  obtain ⟨s,r,hp,hs⟩ := packing_above rh k h
  exact hs.not_ge (le_csSup ⟨_,hu⟩ ⟨s,r,hp,rfl⟩)

/-- Exact loss at every moment order, without a counting asymptotic. -/
theorem packing_loss (rh : RiemannHypothesis) (k : ℕ) :
    moment k - packedMass moment k =
      ∑' z : NontrivialZero, (atom z - unitMass z) * point z.val.im ^ k := by
  rw [packedMass_eq rh]
  symm
  apply HasSum.tsum_eq
  refine ((moment_sum rh k).sub (simple_summable rh k).hasSum).congr_fun ?_
  intro z
  simp only [term, simpleTerm, sub_mul]

private def includeZero (T : ℝ) : ↥(cutoff T) ↪ NontrivialZero where
  toFun z := ⟨z.1,(mem_cutoff.mp z.2).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : NontrivialZero => z.val) h)


/-- A single packing bounds the entire missing rank at every height. -/
theorem rank_loss_bound (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    point T ^ (k + 1) * excess moment T ≤ moment k - packedMass moment k := by
  classical
  rw [packedMass_eq rh, ← ((moment_sum rh k).sub (simple_summable rh k).hasSum).tsum_eq,
    excess_eq rh hT, Finset.mul_sum]
  have h := ((term_sum rh k).sub (simple_summable rh k)).sum_le_tsum
    (Finset.univ.map (includeZero T)) (fun z _ => sub_nonneg.mpr (term_bounds k z).2)
  rw [Finset.sum_map] at h
  refine le_trans ?_ h
  rw [← Finset.sum_attach (cutoff T) (fun z => point T ^ (k + 1) * ((zeroMult z : ℝ) - 1))]
  apply Finset.sum_le_sum
  intro z _
  obtain ⟨_,hp,ht⟩ := mem_cutoff.mp z.property
  have hm : (1 : ℝ) ≤ zeroMult z.val := by exact_mod_cast multiplicity_pos z.property
  let w : NontrivialZero := ⟨z.val,(mem_cutoff.mp z.property).1⟩
  change point T ^ (k + 1) * ((zeroMult z.val : ℝ) - 1) ≤ term k w - simpleTerm k w
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (point_pos _).le ((point_iff hT hp).mpr ht) (k + 1))
    (sub_nonneg.mpr hm)) ?_
  simp only [w,term,simpleTerm,atom,unitMass,if_pos hp,pow_succ]
  exact le_of_eq (by ring)

theorem finite_saturation (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T)
    {s : Finset ℝ} {r : ℝ} (h : packing moment s r) {k : ℕ}
    (hs : moment k - score k s r < point T ^ (k + 1)) :
    (block moment T (Ncount 0 T)).det ≠ 0 := by
  have hp := score_le rh k h
  rw [← packedMass_eq rh k] at hp
  have he : excess moment T < 1 := by
    apply (mul_lt_mul_iff_right₀ (pow_pos (point_pos T) (k + 1))).mp
    linarith [rank_loss_bound rh hT k]
  obtain ⟨n,hn,hd⟩ := (saturated_iff rh hT).mpr fun _ hz => simple_below rh hT he hz
  rw [mass_eq rh hT] at hn
  rwa [show Ncount 0 T = n from Nat.cast_injective hn]

/-- If the cutoff is simple, high powers remove every contribution from
above the cutoff, even if the higher zeros have arbitrary multiplicity. -/
theorem loss_ratio_zero (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ z ∈ cutoff T, zeroMult z = 1) :
    Tendsto (fun k : ℕ => (moment k - packedMass moment k) / point T ^ k)
      atTop (𝓝 0) := by
  let f (k : ℕ) (z : NontrivialZero) :=
    (atom z - unitMass z) * (point z.val.im / point T)^k
  have tail (z : NontrivialZero) (h : atom z ≠ unitMass z) :
      point z.val.im / point T < 1 := by
    have hp : 0 < z.val.im := by
      by_contra hn
      exact h (by simp [atom,unitMass,hn])
    apply (div_lt_one (point_pos _)).mpr
    by_contra! he
    have hm := hs z.val (mem_cutoff.mpr ⟨z.property,hp,(point_iff hT hp).mp he⟩)
    exact h (by simp [atom,unitMass,hp,hm])
  have ht : Tendsto (fun k => ∑' z, f k z) atTop (𝓝 (∑' _z : NontrivialZero, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (summable_atom rh)
    · intro z
      by_cases h : atom z = unitMass z
      · simp [f,h]
      · simpa only [f,mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (div_nonneg (point_pos _).le (point_pos _).le) (tail z h)).const_mul
              (atom z - unitMass z)
    · filter_upwards with k z
      by_cases h : atom z = unitMass z
      · simpa [f,h] using (unit_bounds z).1
      have hp := div_nonneg (point_pos z.val.im).le (point_pos T).le
      have hd := sub_nonneg.mpr (unit_bounds z).2
      unfold f
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hd (pow_nonneg hp _))]
      exact (mul_le_of_le_one_right hd (pow_le_one₀ hp (tail z h).le)).trans
        (sub_le_self _ (unit_bounds z).1)
  rw [tsum_zero] at ht
  apply ht.congr'
  filter_upwards with k
  rw [packing_loss rh k, ← tsum_div_const]
  exact tsum_congr (fun z => by simp only [f, div_pow, mul_div_assoc])

def powerTest (b : ℕ → ℝ) (T : ℝ) : Prop :=
  ∃ (k : ℕ) (s : Finset ℝ) (r : ℝ), packing b s r ∧ b k - score k s r < point T ^ (k + 1)

theorem powerTest_iff (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    powerTest moment T ↔ saturated moment T := by
  constructor
  · rintro ⟨k,s,r,hp,h⟩
    exact ⟨Ncount 0 T,mass_eq rh hT,finite_saturation rh hT hp h⟩
  · intro h
    have ht := loss_ratio_zero rh hT ((saturated_iff rh hT).mp h)
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (point_pos T))).exists
    have he := (div_lt_iff₀ (pow_pos (point_pos T) k)).mp hk
    rw [packedMass_eq rh k, ← pow_succ'] at he
    obtain ⟨s,r,hp,hw⟩ := packing_above rh k (a:=moment k - point T ^ (k + 1)) (by linarith)
    exact ⟨k,s,r,hp,by linarith⟩

/-- Saturating the *first* moment by disjoint signed tests forces full
rank at the total mass. This hypothesis is open for the zeta moments. -/
def coversFirstMoment (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (s : Finset ℝ) (r : ℝ), packing b s r ∧ b 0 - score 0 s r < ε

theorem covers_iff_simple (rh : RiemannHypothesis) :
    coversFirstMoment moment ↔ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro h
    apply (simple_iff_saturated rh).mpr
    intro A
    let T := max A 0
    have hT : 0 ≤ T := le_max_right _ _
    obtain ⟨s,r,hp,hs⟩ := h (point T) (point_pos T)
    exact ⟨T,le_max_left _ _,hT,Ncount 0 T,mass_eq rh hT,
      finite_saturation rh hT hp (k:=0) (by simpa using hs)⟩
  · intro h ε hε
    have he : atom = unitMass := by
      funext z
      simp [atom, unitMass, h z.val z.property]
    have ht : HasSum (simpleTerm 0) (moment 0) :=
      (moment_sum rh 0).congr_fun (fun w => by simp [term, simpleTerm, he])
    obtain ⟨s,r,hp,hs⟩ := packing_above rh 0 (a:=moment 0-ε) (by rw [ht.tsum_eq]; linarith)
    exact ⟨s,r,hp,by linarith⟩

/-- info: 'RiemannResearch.Analysis.HankelWindow.finite_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_hit

/-- info: 'RiemannResearch.Analysis.HankelWindow.packing_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packing_loss

/-- info: 'RiemannResearch.Analysis.HankelWindow.powerTest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms powerTest_iff

/-- info: 'RiemannResearch.Analysis.HankelWindow.covers_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covers_iff_simple

end RiemannResearch.Analysis.HankelWindow
