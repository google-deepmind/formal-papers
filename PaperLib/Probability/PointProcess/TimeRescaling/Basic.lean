module

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import PaperLib.Probability.PointProcess.CountingIntensity.Uniqueness

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Independence.InfinitePi

/-!
# Time-Rescaling Operators and Canonical Inverse Process on `Exp(1)^ℕ`

Defines cumulative-intensity rescaled inter-arrival times (`rescaledInterarrival`) and constructs
the canonical inverse-time-rescaling process (`invRescaleStep`, `invRescalePrefix`,
`invRescaleTime`, `invRescaleMeasure`, `invRescaleIntensity`) on
`Measure.infinitePi (fun _ ↦ nnrealExpMeasure 1)`, establishing its measurability, Chernoff
non-explosion bounds, orderliness, and `IsStochasticIntensity` on the full-measure event
`nonexplosivePosSeq`.

## Main declarations

- `ProbabilityTheory.rescaledInterarrival`, `ProbabilityTheory.rescaledInterarrival_def`,
  `ProbabilityTheory.rescaledInterarrival_zero`, `ProbabilityTheory.rescaledInterarrival_succ`,
  `ProbabilityTheory.sum_range_rescaledInterarrival`,
  `ProbabilityTheory.measurable_rescaledInterarrival`,
  `ProbabilityTheory.measurable_rescaledInterarrival_of_measurable`,
  `ProbabilityTheory.measurable_rescaledInterarrival_pi`
- `ProbabilityTheory.invRescaleStep`, `ProbabilityTheory.invRescalePrefix`,
  `ProbabilityTheory.invRescaleTime`, `ProbabilityTheory.invRescaleMeasure`,
  `ProbabilityTheory.invRescaleIntensity`, `ProbabilityTheory.nonexplosivePosSeq`
- `ProbabilityTheory.invRescaleTime_ne_top`, `ProbabilityTheory.monotone_invRescaleTime`,
  `ProbabilityTheory.strictMono_invRescaleTime_of_pos`,
  `ProbabilityTheory.integral_invRescaleTime_zero`,
  `ProbabilityTheory.integral_invRescaleTime_succ`,
  `ProbabilityTheory.measurable_invRescaleTime`,
  `ProbabilityTheory.measurable_invRescaleTime_pi`,
  `ProbabilityTheory.measurable_invRescaleMeasure`
- `ProbabilityTheory.chernoff_invRescaleTime_le`,
  `ProbabilityTheory.measureReal_invRescaleTime_le_div_sq`,
  `ProbabilityTheory.ae_tendsto_invRescaleTime_atTop`,
  `ProbabilityTheory.ae_mem_nonexplosivePosSeq`,
  `ProbabilityTheory.integrable_invRescaleMeasure_real_Ioc`,
  `ProbabilityTheory.isOrderlyCountingMeasure_invRescale`,
  `ProbabilityTheory.ae_rescaledInterarrival_invRescaleMeasure_eq`

## References

* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Cumulative Intensity and Time-Rescaling Operators -/

section RescaledInterarrival

/-- Cumulative-intensity rescaled inter-arrival times of a measure `M` on `ℝ` with respect to an
intensity trajectory `lam : ℝ → ℝ`: `∫_{(0, τ_0]} lam` at `0`, and `∫_{(τ_n, τ_{n+1}]} lam` at
`n + 1`, defaulting to `0` when the upper jump time is `∞`. -/
def rescaledInterarrival (M : Measure ℝ) (lam : ℝ → ℝ) : ℕ → ℝ≥0
  | 0 => if countingJumpTime M 0 = ∞ then 0 else
      (∫ u in Ioc 0 (countingJumpTime M 0).toReal, lam u).toNNReal
  | n + 1 => if countingJumpTime M (n + 1) = ∞ then 0 else
      (∫ u in Ioc (countingJumpTime M n).toReal (countingJumpTime M (n + 1)).toReal,
        lam u).toNNReal

/-- Defining equation for `rescaledInterarrival`. -/
theorem rescaledInterarrival_def (M : Measure ℝ) (lam : ℝ → ℝ) :
    rescaledInterarrival M lam = fun
      | 0 => if countingJumpTime M 0 = ∞ then 0 else
          (∫ u in Ioc 0 (countingJumpTime M 0).toReal, lam u).toNNReal
      | n + 1 => if countingJumpTime M (n + 1) = ∞ then 0 else
          (∫ u in Ioc (countingJumpTime M n).toReal (countingJumpTime M (n + 1)).toReal,
            lam u).toNNReal := rfl

@[simp, grind =] theorem rescaledInterarrival_zero (M : Measure ℝ) (lam : ℝ → ℝ) :
    rescaledInterarrival M lam 0 = if countingJumpTime M 0 = ∞ then 0 else
      (∫ u in Ioc 0 (countingJumpTime M 0).toReal, lam u).toNNReal := rfl

@[simp, grind =] theorem rescaledInterarrival_succ (M : Measure ℝ) (lam : ℝ → ℝ) (n : ℕ) :
    rescaledInterarrival M lam (n + 1) = if countingJumpTime M (n + 1) = ∞ then 0 else
      (∫ u in Ioc (countingJumpTime M n).toReal (countingJumpTime M (n + 1)).toReal,
        lam u).toNNReal := rfl

@[simp, grind =] theorem rescaledInterarrival_zero_measure (lam : ℝ → ℝ) (n : ℕ) :
    rescaledInterarrival (0 : Measure ℝ) lam n = 0 := by cases n <;> simp

/-- Telescoping partial sums of `rescaledInterarrival` on `(0, (countingJumpTime M n).toReal]`. -/
theorem sum_range_rescaledInterarrival {M : Measure ℝ} {lam : ℝ → ℝ} {n : ℕ}
    (hfin : countingJumpTime M n ≠ ∞)
    (hnn : ∀ u ∈ Ioc 0 (countingJumpTime M n).toReal, 0 ≤ lam u)
    (hint : IntegrableOn lam (Ioc 0 (countingJumpTime M n).toReal)) :
    ∑ k ∈ Finset.range (n + 1), rescaledInterarrival M lam k =
      (∫ u in Ioc 0 (countingJumpTime M n).toReal, lam u).toNNReal := by
  induction n with
  | zero => simp [hfin]
  | succ n ih =>
    have hle := monotone_countingJumpTime M (Nat.le_succ n)
    have hfin_n : countingJumpTime M n ≠ ∞ := ne_top_of_le_ne_top hfin hle
    have hle_real := ENNReal.toReal_mono hfin hle
    have hsub : Ioc 0 (countingJumpTime M n).toReal ⊆ Ioc 0 (countingJumpTime M (n + 1)).toReal :=
      Ioc_subset_Ioc_right hle_real
    rw [Finset.sum_range_succ, ih hfin_n (fun u hu ↦ hnn u (hsub hu)) (hint.mono_set hsub),
      rescaledInterarrival_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hfin]
    have hnn1 : 0 ≤ ∫ u in Ioc 0 (countingJumpTime M n).toReal, lam u :=
      setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hnn u (hsub hu)
    have hnn2 : 0 ≤ ∫ u in Ioc (countingJumpTime M n).toReal (countingJumpTime M (n + 1)).toReal,
        lam u := setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      hnn u ⟨ENNReal.toReal_nonneg.trans_lt hu.1, hu.2⟩
    rw [← Real.toNNReal_add hnn1 hnn2, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hint.mono_set hsub)
      (hint.mono_set (Ioc_subset_Ioc_left ENNReal.toReal_nonneg)),
      Ioc_union_Ioc_eq_Ioc ENNReal.toReal_nonneg hle_real]

/-- Joint measurability of `ω ↦ ∫ u in Ioc (a ω) (b ω), lam u ω`. -/
theorem measurable_setIntegral_Ioc_endpoints {Ω : Type*} [MeasurableSpace Ω]
    {a b : Ω → ℝ} {lam : ℝ → Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hlam : Measurable (uncurry lam)) :
    Measurable (fun ω ↦ ∫ u in Ioc (a ω) (b ω), lam u ω) := by
  let g : Ω → ℝ → ℝ := fun ω u ↦ if u ∈ Ioc (a ω) (b ω) then lam u ω else 0
  have hg : Measurable (uncurry g) := (hlam.comp measurable_swap).ite
    ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))) measurable_const
  rw [show (fun ω ↦ ∫ u in Ioc (a ω) (b ω), lam u ω) = fun ω ↦ ∫ u, g ω u from funext fun ω ↦ by
    rw [← integral_indicator measurableSet_Ioc]; congr 1; ext u; dsimp [g]
    by_cases hu : u ∈ Ioc (a ω) (b ω) <;> simp [hu]]
  exact (hg.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

/-- Measurability of the `k`-th rescaled inter-arrival time. -/
@[fun_prop] theorem measurable_rescaledInterarrival {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure ℝ} {lam : ℝ → Ω → ℝ}
    (hT : ∀ j, Measurable (fun ω ↦ countingJumpTime (M ω) j))
    (hlam : Measurable (uncurry lam)) (k : ℕ) :
    Measurable (fun ω ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) := by
  cases k with
  | zero =>
    exact measurable_const.ite (measurableSet_eq_fun (hT 0) measurable_const)
      (measurable_setIntegral_Ioc_endpoints measurable_const (hT 0).ennreal_toReal
        hlam).real_toNNReal
  | succ n =>
    exact measurable_const.ite (measurableSet_eq_fun (hT (n + 1)) measurable_const)
      (measurable_setIntegral_Ioc_endpoints (hT n).ennreal_toReal (hT (n + 1)).ennreal_toReal
        hlam).real_toNNReal

/-- Measurability of the `k`-th rescaled inter-arrival time when `M` and `uncurry lam` are
measurable. -/
theorem measurable_rescaledInterarrival_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure ℝ} {lam : ℝ → Ω → ℝ} (hM : Measurable M)
    (hlam : Measurable (uncurry lam)) (k : ℕ) :
    Measurable (fun ω ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) :=
  measurable_rescaledInterarrival (fun j ↦ (measurable_countingJumpTime j).comp hM) hlam k

/-- Joint measurability of the entire rescaled inter-arrival sequence. -/
@[fun_prop] theorem measurable_rescaledInterarrival_pi {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure ℝ} {lam : ℝ → Ω → ℝ}
    (hT : ∀ j, Measurable (fun ω ↦ countingJumpTime (M ω) j))
    (hlam : Measurable (uncurry lam)) :
    Measurable (fun ω k ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) :=
  measurable_pi_iff.mpr (measurable_rescaledInterarrival hT hlam)

end RescaledInterarrival

/-! ### Canonical Inverse-Time-Rescaling Process on `Exp(1)^ℕ` -/

section CanonicalInverseProcess

/-- Single-step inverse cumulative-intensity map `invRescaleStep Λ a n v z`. -/
def invRescaleStep (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (a : ℝ≥0∞) (n : ℕ)
    (v : Fin n → ℝ≥0∞) (z : ℝ≥0) : ℝ≥0∞ :=
  if a = ∞ then ∞ else
    ENNReal.ofReal (sInf {t : ℝ | a.toReal ≤ t ∧ (z : ℝ) ≤ ∫ u in Ioc a.toReal t, Λ n u v})

theorem invRescaleStep_def (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (a : ℝ≥0∞) (n : ℕ)
    (v : Fin n → ℝ≥0∞) (z : ℝ≥0) :
    invRescaleStep Λ a n v z = if a = ∞ then ∞ else
      ENNReal.ofReal
        (sInf {t : ℝ | a.toReal ≤ t ∧ (z : ℝ) ≤ ∫ u in Ioc a.toReal t, Λ n u v}) := rfl

@[simp] theorem invRescaleStep_top (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (n : ℕ)
    (v : Fin n → ℝ≥0∞) (z : ℝ≥0) : invRescaleStep Λ ∞ n v z = ∞ := by simp [invRescaleStep_def]

/-- Inductively constructed prefix of the first `n` inverse-rescaled jump times. -/
def invRescalePrefix (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (e : ℕ → ℝ≥0) :
    (n : ℕ) → (Fin n → ℝ≥0∞)
  | 0 => Fin.elim0
  | n + 1 =>
      let prev := invRescalePrefix Λ e n
      let prevLast : ℝ≥0∞ := match n, prev with
        | 0, _ => 0
        | k + 1, v => v (Fin.last k)
      Fin.snoc prev (invRescaleStep Λ prevLast n prev (e n))

/-- Canonical inverse-time-rescaling jump times `invRescaleTime Λ e : ℕ → ℝ≥0∞`. -/
def invRescaleTime (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (e : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  invRescalePrefix Λ e (n + 1) (Fin.last n)

/-- Canonical inverse-time-rescaled counting measure `measureOfJumpTimes ∘ invRescaleTime Λ`. -/
def invRescaleMeasure (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (e : ℕ → ℝ≥0) : Measure ℝ :=
  measureOfJumpTimes (invRescaleTime Λ e)

theorem invRescaleMeasure_def (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (e : ℕ → ℝ≥0) :
    invRescaleMeasure Λ e = measureOfJumpTimes (invRescaleTime Λ e) := rfl

/-- Canonical history-determined intensity process for `invRescaleMeasure Λ`. -/
def invRescaleIntensity (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (t : ℝ) (e : ℕ → ℝ≥0) : ℝ :=
  Λ ⌊(invRescaleMeasure Λ e).real (Ioc 0 t)⌋₊ t fun j ↦
    countingJumpTime (invRescaleMeasure Λ e) j

theorem invRescaleIntensity_def (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (t : ℝ) (e : ℕ → ℝ≥0) :
    invRescaleIntensity Λ t e = Λ ⌊(invRescaleMeasure Λ e).real (Ioc 0 t)⌋₊ t fun j ↦
      countingJumpTime (invRescaleMeasure Λ e) j := rfl

/-- Full-measure regularity event of positive, non-explosive waiting-time sequences for `Λ`. -/
def nonexplosivePosSeq (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) : Set (ℕ → ℝ≥0) :=
  {e | (∀ n, 0 < e n) ∧ Tendsto (fun n ↦ (invRescaleTime Λ e n).toReal) atTop atTop}

theorem nonexplosivePosSeq_def (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) :
    nonexplosivePosSeq Λ =
      {e | (∀ n, 0 < e n) ∧ Tendsto (fun n ↦ (invRescaleTime Λ e n).toReal) atTop atTop} := rfl

@[simp, grind =] theorem mem_nonexplosivePosSeq_iff {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    {e : ℕ → ℝ≥0} : e ∈ nonexplosivePosSeq Λ ↔
      (∀ n, 0 < e n) ∧ Tendsto (fun n ↦ (invRescaleTime Λ e n).toReal) atTop atTop := Iff.rfl

theorem invRescalePrefix_castSucc (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (e : ℕ → ℝ≥0)
    (n : ℕ) (j : Fin n) :
    invRescalePrefix Λ e (n + 1) j.castSucc = invRescalePrefix Λ e n j := by
  simp [invRescalePrefix]

theorem invRescalePrefix_eq_invRescaleTime (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ)
    (e : ℕ → ℝ≥0) (n : ℕ) (j : Fin n) :
    invRescalePrefix Λ e n j = invRescaleTime Λ e j.val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases rfl (fun i ↦ ?_) j
    rw [invRescalePrefix_castSucc, ih i]; rfl

theorem invRescaleTime_zero (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (e : ℕ → ℝ≥0) :
    invRescaleTime Λ e 0 = invRescaleStep Λ 0 0 Fin.elim0 (e 0) := rfl

theorem invRescaleTime_succ (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (e : ℕ → ℝ≥0) (n : ℕ) :
    invRescaleTime Λ e (n + 1) = invRescaleStep Λ (invRescaleTime Λ e n) (n + 1)
      (fun j : Fin (n + 1) ↦ invRescaleTime Λ e j.val) (e (n + 1)) := by
  have hprev : invRescalePrefix Λ e (n + 1) = fun j : Fin (n + 1) ↦ invRescaleTime Λ e j.val :=
    funext (invRescalePrefix_eq_invRescaleTime Λ e (n + 1))
  have hlast : invRescaleTime Λ e (n + 1) =
      invRescaleStep Λ (invRescalePrefix Λ e (n + 1) (Fin.last n)) (n + 1)
        (invRescalePrefix Λ e (n + 1)) (e (n + 1)) := by
    simp [invRescaleTime, invRescalePrefix]
  rw [hlast, hprev]; rfl

theorem invRescaleTime_eq_of_eq_le {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    {e₁ e₂ : ℕ → ℝ≥0} {n : ℕ} (he : ∀ k ≤ n, e₁ k = e₂ k) :
    invRescaleTime Λ e₁ n = invRescaleTime Λ e₂ n := by
  have hpref : ∀ m : ℕ, (∀ k < m, e₁ k = e₂ k) →
      invRescalePrefix Λ e₁ m = invRescalePrefix Λ e₂ m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have ihn := ih fun k hk ↦ hm k (hk.trans (Nat.lt_succ_self m))
      funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [invRescalePrefix, Fin.snoc_last]
        rw [hm m (Nat.lt_succ_self m), ihn]
      · simp only [invRescalePrefix_castSucc, ihn]
  simp [invRescaleTime, hpref (n + 1) fun k hk ↦ he k (Nat.lt_succ_iff.mp hk)]

/-- Extension of a finite prefix `w : Fin n → ℝ≥0` by zero on indices `k ≥ n`. -/
def truncPrefix (n : ℕ) (w : Fin n → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  if hk : k < n then w ⟨k, hk⟩ else 0

@[simp, grind =] theorem truncPrefix_of_lt {n : ℕ} (w : Fin n → ℝ≥0) {k : ℕ} (hk : k < n) :
    truncPrefix n w k = w ⟨k, hk⟩ := dite_eq_left hk

@[simp, grind =] theorem truncPrefix_of_ge {n : ℕ} (w : Fin n → ℝ≥0) {k : ℕ} (hk : n ≤ k) :
    truncPrefix n w k = 0 := dite_eq_right (not_lt.mpr hk)

theorem measurable_truncPrefix (n : ℕ) : Measurable (truncPrefix n) :=
  measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k < n
    · simpa only [truncPrefix_of_lt _ hk] using
        (measurable_pi_apply (⟨k, hk⟩ : Fin n) : Measurable fun w : Fin n → ℝ≥0 ↦ w ⟨k, hk⟩)
    · simpa only [truncPrefix_of_ge _ (not_lt.mp hk)] using measurable_const

theorem adapted_Ioc_poissonRestrictionFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    {M : Ω → Measure ℝ} (hM : Measurable M) (s : ℝ) :
    Measurable[(poissonRestrictionFiltration (m := m) M) s] (fun ω ↦ M ω (Ioc 0 s)) := by
  rw [poissonRestrictionFiltration_apply_of_measurable hM s,
    show (fun ω : Ω ↦ M ω (Ioc 0 s)) = (fun ν : Measure ℝ ↦ ν univ) ∘
      (fun ω : Ω ↦ (M ω).restrict (Ioc 0 s)) by
        ext ω; simp [Measure.restrict_apply MeasurableSet.univ]]
  exact (Measure.measurable_coe MeasurableSet.univ).comp (comap_measurable _)

private lemma cumLambda_continuousOn {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (n : ℕ) (v : Fin n → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun t ↦ ∫ u in Ioc a t, Λ n u v) (Ici a) := fun x hx ↦ by
  have hx1 : a ≤ x + 1 := (mem_Ici.mp hx).trans (by linarith)
  have hloc := hΛ_loc n v (x + 1) (ha.trans hx1)
  have hloc_Icc : IntegrableOn (fun u ↦ Λ n u v) (Icc 0 (x + 1)) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr hloc
  have hc : ContinuousOn (fun t ↦ ∫ u in Icc 0 t, Λ n u v) (Icc 0 (x + 1)) :=
    intervalIntegral.continuousOn_primitive_Icc hloc_Icc
  have hsub (t : ℝ) (ht : t ∈ Icc a (x + 1)) :
      (∫ u in Ioc a t, Λ n u v) = (∫ u in Icc 0 t, Λ n u v) - ∫ u in Ioc 0 a, Λ n u v := by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← Ioc_union_Ioc_eq_Ioc ha ht.1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hloc.mono_set (Ioc_subset_Ioc_right (ht.1.trans ht.2)))
        (hloc.mono_set (Ioc_subset_Ioc ha ht.2)), add_sub_cancel_left]
  refine (((hc.mono (Icc_subset_Icc_left ha)).sub continuousOn_const).congr hsub x
    ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private lemma cumLambda_strictMonoOn {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (n : ℕ) (v : Fin n → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (fun t ↦ ∫ u in Ioc a t, Λ n u v) (Ici a) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
  dsimp only; have hloc := hΛ_loc n v t₂ (ha.trans ht₂)
  rw [← Ioc_union_Ioc_eq_Ioc (mem_Ici.mp ht₁) h12.le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hloc.mono_set ((Ioc_subset_Ioc_left ha).trans (Ioc_subset_Ioc_right h12.le)))
      (hloc.mono_set (Ioc_subset_Ioc_left (ha.trans ht₁)))]
  refine lt_add_of_pos_right _ ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioc).mpr <|
    Eventually.of_forall fun u hu ↦ (hΛ_pos n u v ((ha.trans ht₁).trans hu.1.le)).le)
    (hloc.mono_set (Ioc_subset_Ioc_left (ha.trans ht₁)))]
  exact (Real.volume_Ioc (a := t₁) (b := t₂) ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr h12)).trans_le
    (measure_mono fun u hu ↦ ⟨ne_of_gt (hΛ_pos n u v ((ha.trans ht₁).trans hu.1.le)), hu⟩)

theorem map_nnrealExpMeasure_toReal :
    (nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  exact (Measure.map_congr <| (ae_pos_expMeasure 1).mono fun x hx ↦
    Real.coe_toNNReal x hx.le).trans Measure.map_id

theorem hasLaw_coe_eval_expMeasure_one (k : ℕ) :
    HasLaw (fun e : ℕ → ℝ≥0 ↦ (e k : ℝ)) (expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1) := by
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  simpa [map_nnrealExpMeasure_toReal] using (hasLaw_map (P := nnrealExpMeasure 1)
    (X := NNReal.toReal) measurable_coe_nnreal_real.aemeasurable).fun_comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) k).hasLaw

private lemma integral_exp_neg_mul_eval_expMeasure_one {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∫ e : ℕ → ℝ≥0, Real.exp (-(c * (e k : ℝ)))
      ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1) = (1 + c)⁻¹ := by
  have h1 := (hasLaw_coe_eval_expMeasure_one k).integral_comp
    (f := fun x : ℝ ↦ Real.exp ((-c) * x)) (by fun_prop)
  have hmgf := mgf_id_expMeasure zero_lt_one (t := -c) (by linarith)
  simp only [mgf, id_eq, one_div] at hmgf; simpa [neg_mul, sub_neg_eq_add] using h1.trans hmgf

theorem ae_pos_infinitePi_nnrealExpMeasure :
    ∀ᵐ e ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1), ∀ n : ℕ, 0 < e n :=
  ae_all_iff.mpr fun n ↦ (ae_pos_of_hasLaw_expMeasure (hasLaw_coe_eval_expMeasure_one n)).mono
    fun _ h ↦ by exact_mod_cast h

section StepAndTimeProperties
variable {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
  (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
  (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
  (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop)
include hΛ_pos hΛ_loc hΛ_div

private lemma invRescaleStep_spec {a : ℝ≥0∞} (ha : a ≠ ∞) (n : ℕ) (v : Fin n → ℝ≥0∞) (z : ℝ≥0) :
    invRescaleStep Λ a n v z ≠ ∞ ∧ a ≤ invRescaleStep Λ a n v z ∧
      (0 < z → a < invRescaleStep Λ a n v z) ∧
      ∫ u in Ioc a.toReal (invRescaleStep Λ a n v z).toReal, Λ n u v = (z : ℝ) := by
  let a₀ : ℝ := a.toReal; have ha₀ : 0 ≤ a₀ := ENNReal.toReal_nonneg
  have hF_mono := cumLambda_strictMonoOn hΛ_pos hΛ_loc n v ha₀
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (hΛ_div n v a₀ ha₀) (z : ℝ)
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (le_max_left a₀ T)
    ((cumLambda_continuousOn hΛ_loc n v ha₀).mono Icc_subset_Ici_self)
    ⟨by simp, hT (max a₀ T) (le_max_right _ _)⟩
  have hset_eq : {t : ℝ | a₀ ≤ t ∧ (z : ℝ) ≤ ∫ u in Ioc a₀ t, Λ n u v} = Ici t₀ := by
    ext t; simp only [mem_ofPred_eq, mem_Ici]
    exact ⟨fun ⟨ht, hFt⟩ ↦ not_lt.mp fun hlt ↦ (hF_mono ht ht₀_mem.1 hlt).not_ge (ht₀_eq ▸ hFt),
      fun ht ↦ ⟨ht₀_mem.1.trans ht, ht₀_eq ▸ hF_mono.monotoneOn ht₀_mem.1 (ht₀_mem.1.trans ht) ht⟩⟩
  have hstep : invRescaleStep Λ a n v z = ENNReal.ofReal t₀ := by
    rw [invRescaleStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ha), hset_eq, csInf_Ici]
  have hlt_a₀ (hz : 0 < z) : a₀ < t₀ := not_le.mp fun hle ↦ by
    have h0 : ∫ u in Ioc a₀ t₀, Λ n u v = 0 := by simp [le_antisymm hle ht₀_mem.1]
    linarith [NNReal.coe_pos.mpr hz, ht₀_eq]
  refine ⟨by rw [hstep]; exact ENNReal.ofReal_ne_top,
    by rw [hstep, ← ENNReal.ofReal_toReal ha]; exact ENNReal.ofReal_le_ofReal ht₀_mem.1,
    fun hz ↦ by rw [hstep, ← ENNReal.ofReal_toReal ha]
                exact (ENNReal.ofReal_lt_ofReal_iff (ha₀.trans_lt (hlt_a₀ hz))).mpr (hlt_a₀ hz),
    by rw [hstep, ENNReal.toReal_ofReal (ha₀.trans ht₀_mem.1)]; exact ht₀_eq⟩

private lemma invRescaleStep_le_coe_iff (a : ℝ≥0∞) (n : ℕ) (v : Fin n → ℝ≥0∞) (z c : ℝ≥0) :
    invRescaleStep Λ a n v z ≤ (c : ℝ≥0∞) ↔
      a ≤ (c : ℝ≥0∞) ∧ (z : ℝ) ≤ ∫ u in Ioc a.toReal (c : ℝ), Λ n u v := by
  by_cases ha : a = ∞
  · simp [ha]
  · obtain ⟨hfin, hale, _, hint⟩ := invRescaleStep_spec hΛ_pos hΛ_loc hΛ_div ha n v z
    have hmono :=
      (cumLambda_strictMonoOn hΛ_pos hΛ_loc n v (ENNReal.toReal_nonneg (a := a))).monotoneOn
    refine ⟨fun hle ↦ ⟨hale.trans hle, ?_⟩, fun ⟨hac, hzc⟩ ↦ ?_⟩
    · have hle_r : (invRescaleStep Λ a n v z).toReal ≤ (c : ℝ) := by
        simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hle
      have hale_r := ENNReal.toReal_mono hfin hale; rw [← hint]
      exact hmono hale_r (hale_r.trans hle_r) hle_r
    · have hac_r : a.toReal ≤ (c : ℝ) := by
        simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hac
      rw [invRescaleStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (csInf_le ⟨a.toReal, fun _ h ↦ h.1⟩ ⟨hac_r, hzc⟩)

/-- Every canonical jump time `invRescaleTime Λ e n` is finite. -/
theorem invRescaleTime_ne_top (e : ℕ → ℝ≥0) (n : ℕ) : invRescaleTime Λ e n ≠ ∞ := by
  induction n with
  | zero =>
    rw [invRescaleTime_zero]
    exact (invRescaleStep_spec hΛ_pos hΛ_loc hΛ_div ENNReal.zero_ne_top 0 Fin.elim0 (e 0)).1
  | succ n ih =>
    rw [invRescaleTime_succ]
    exact (invRescaleStep_spec hΛ_pos hΛ_loc hΛ_div ih (n + 1) _ (e (n + 1))).1

/-- Monotonicity of `invRescaleTime Λ e`. -/
theorem monotone_invRescaleTime (e : ℕ → ℝ≥0) : Monotone (invRescaleTime Λ e) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [invRescaleTime_succ]
  exact (invRescaleStep_spec hΛ_pos hΛ_loc hΛ_div
    (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e n) (n + 1) _ (e (n + 1))).2.1

/-- Strict positivity and strict monotonicity of `invRescaleTime Λ e` for positive `e`. -/
theorem strictMono_invRescaleTime_of_pos {e : ℕ → ℝ≥0} (he : ∀ n, 0 < e n) :
    0 < invRescaleTime Λ e 0 ∧ StrictMono (invRescaleTime Λ e) := by
  refine ⟨?_, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  · rw [invRescaleTime_zero]
    exact (invRescaleStep_spec hΛ_pos hΛ_loc hΛ_div ENNReal.zero_ne_top 0 Fin.elim0 (e 0)).2.2.1
      (he 0)
  · rw [invRescaleTime_succ]
    exact (invRescaleStep_spec hΛ_pos hΛ_loc hΛ_div
      (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e n) (n + 1) _ (e (n + 1))).2.2.1 (he (n + 1))

/-- Exact cumulative-intensity equation at `n = 0`. -/
theorem integral_invRescaleTime_zero (e : ℕ → ℝ≥0) :
    ∫ u in Ioc 0 (invRescaleTime Λ e 0).toReal, Λ 0 u Fin.elim0 = (e 0 : ℝ) := by
  simpa [invRescaleTime_zero] using
    (invRescaleStep_spec hΛ_pos hΛ_loc hΛ_div ENNReal.zero_ne_top 0 Fin.elim0 (e 0)).2.2.2

/-- Exact cumulative-intensity equation at `n + 1`. -/
theorem integral_invRescaleTime_succ (e : ℕ → ℝ≥0) (n : ℕ) :
    ∫ u in Ioc (invRescaleTime Λ e n).toReal (invRescaleTime Λ e (n + 1)).toReal,
      Λ (n + 1) u (fun j : Fin (n + 1) ↦ invRescaleTime Λ e j.val) = (e (n + 1) : ℝ) := by
  simpa [invRescaleTime_succ] using
    (invRescaleStep_spec hΛ_pos hΛ_loc hΛ_div (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e n)
      (n + 1) (fun j : Fin (n + 1) ↦ invRescaleTime Λ e j.val) (e (n + 1))).2.2.2

theorem invRescaleTime_le_real_iff (e : ℕ → ℝ≥0) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hprev : (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) ≤ c) :
    (invRescaleTime Λ e n).toReal ≤ c ↔
      (e n : ℝ) ≤ ∫ u in Ioc (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) c,
        Λ n u (invRescalePrefix Λ e n) := by
  have hc_nn : (c.toNNReal : ℝ) = c := Real.coe_toNNReal c hc
  have h0 : (invRescaleTime Λ e n).toReal ≤ c ↔ invRescaleTime Λ e n ≤ (c.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hc_nn,
      ← ENNReal.ofReal_le_ofReal_iff hc,
      ENNReal.ofReal_toReal (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e n)]
  rw [h0]
  cases n with
  | zero =>
    rw [invRescaleTime_zero, invRescaleStep_le_coe_iff hΛ_pos hΛ_loc hΛ_div]
    simp [hc_nn, show invRescalePrefix Λ e 0 = Fin.elim0 from rfl]
  | succ m =>
    have hm_le : invRescaleTime Λ e m ≤ (c.toNNReal : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, hc_nn,
        ← ENNReal.ofReal_toReal (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e m)]
      exact ENNReal.ofReal_le_ofReal (by simpa using hprev)
    have hpref : invRescalePrefix Λ e (m + 1) = fun j : Fin (m + 1) ↦ invRescaleTime Λ e j.val :=
      funext (invRescalePrefix_eq_invRescaleTime Λ e (m + 1))
    rw [invRescaleTime_succ, invRescaleStep_le_coe_iff hΛ_pos hΛ_loc hΛ_div]
    simp [hm_le, hc_nn, hpref]

theorem invRescaleMeasure_Ioc_eq_tsum {e : ℕ → ℝ≥0} (he_pos : ∀ n, 0 < e n)
    {t : ℝ} (ht : 0 ≤ t) : invRescaleMeasure Λ e (Ioc 0 t) =
      ∑' n : ℕ, if invRescaleTime Λ e n ≤ ENNReal.ofReal t then (1 : ℝ≥0∞) else 0 := by
  rw [invRescaleMeasure_def, measureOfJumpTimes_def, Measure.sum_apply _ measurableSet_Ioc]
  refine tsum_congr fun n ↦ ?_
  have hfin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e n
  have hpos_n : 0 < (invRescaleTime Λ e n).toReal := ENNReal.toReal_pos
    ((strictMono_invRescaleTime_of_pos hΛ_pos hΛ_loc hΛ_div he_pos).1.trans_le
      (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (Nat.zero_le n))).ne' hfin
  have hmem : (invRescaleTime Λ e n).toReal ∈ Ioc 0 t ↔ invRescaleTime Λ e n ≤ ENNReal.ofReal t :=
    ⟨fun ⟨_, hle⟩ ↦ (ENNReal.ofReal_toReal hfin) ▸ ENNReal.ofReal_le_ofReal hle,
      fun hle ↦ ⟨hpos_n, by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal ht] at h⟩⟩
  rw [ite_eq_left hfin, Measure.dirac_apply' _ measurableSet_Ioc]
  by_cases h : invRescaleTime Λ e n ≤ ENNReal.ofReal t
  · rw [ite_eq_left h, Set.indicator_of_mem (hmem.mpr h), Pi.one_apply]
  · rw [ite_eq_right h, Set.indicator_of_notMem (mt hmem.mp h)]

theorem invRescaleMeasure_path_orderly {e : ℕ → ℝ≥0} (he : e ∈ nonexplosivePosSeq Λ) :
    ((invRescaleMeasure Λ e).restrict (Ioi 0)).IsIntegerValued ∧
    (∀ x > 0, invRescaleMeasure Λ e {x} ≤ 1) ∧
    (∀ T ≥ 0, invRescaleMeasure Λ e (Ioc 0 T) < ∞) ∧
    (∀ n, countingJumpTime (invRescaleMeasure Λ e) n = invRescaleTime Λ e n) := by
  have hfin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e
  obtain ⟨_, hstrict⟩ := strictMono_invRescaleTime_of_pos hΛ_pos hΛ_loc hΛ_div he.1
  have hint : ((invRescaleMeasure Λ e).restrict (Ioi 0)).IsIntegerValued :=
    (Measure.IsIntegerValued.sum fun k ↦ by
      split_ifs
      · exact Measure.isIntegerValued_dirac _
      · exact Measure.isIntegerValued_zero).restrict
  have hsimp (x : ℝ) (_ : 0 < x) : invRescaleMeasure Λ e {x} ≤ 1 := by
    rw [invRescaleMeasure_def, measureOfJumpTimes_def,
      Measure.sum_apply _ (measurableSet_singleton x)]
    have hinj : Injective fun k ↦ (invRescaleTime Λ e k).toReal := fun a b hab ↦
      hstrict.injective ((ENNReal.toReal_eq_toReal_iff' (hfin a) (hfin b)).mp hab)
    by_cases hx : ∃ k, (invRescaleTime Λ e k).toReal = x
    · obtain ⟨k, rfl⟩ := hx; rw [tsum_eq_single k]; · simp [hfin k]
      intro m hm; simp only [hfin m, ne_eq, not_false_eq_true, ite_true,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      have hnot : (invRescaleTime Λ e m).toReal ∉ ({(invRescaleTime Λ e k).toReal} : Set ℝ) :=
        fun heq ↦ hm (hinj heq)
      exact Set.indicator_of_notMem hnot _
    · push Not at hx
      rw [tsum_eq_zero_iff.mpr fun k ↦ by
        simp [hfin k, Measure.dirac_apply' _ (measurableSet_singleton _), hx k]]
      exact zero_le_one
  have hIoc_fin (T : ℝ) (hT : 0 ≤ T) : invRescaleMeasure Λ e (Ioc 0 T) < ∞ := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp he.2 (T + 1)
    rw [invRescaleMeasure_Ioc_eq_tsum hΛ_pos hΛ_loc hΛ_div he.1 hT,
      tsum_eq_sum (s := Finset.range N)]
    · exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by split_ifs <;> simp).trans_lt (by simp)
    · intro k hk; have hgt : T < (invRescaleTime Λ e k).toReal := by
        linarith [hN k (not_lt.mp (Finset.mem_range.not.mp hk))]
      have hnot : ¬ (invRescaleTime Λ e k ≤ ENNReal.ofReal T) := fun hle ↦ hgt.not_ge
        (by simpa [ENNReal.toReal_ofReal hT] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)
      simp [hnot]
  have hjump (n : ℕ) : countingJumpTime (invRescaleMeasure Λ e) n = invRescaleTime Λ e n := by
    refine ENNReal.eq_of_forall_le_nnreal_iff fun c ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, countingJumpTime_le_ofReal_iff hIoc_fin n c.coe_nonneg,
      invRescaleMeasure_Ioc_eq_tsum hΛ_pos hΛ_loc hΛ_div he.1 c.coe_nonneg]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      have hzero (k : ℕ) (hk : k ∉ Finset.range n) :
          (if invRescaleTime Λ e k ≤ ENNReal.ofReal (c : ℝ) then (1 : ℝ≥0∞) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd (hlt.trans_le (monotone_invRescaleTime hΛ_pos hΛ_loc
          hΛ_div e (not_lt.mp (Finset.mem_range.not.mp hk)))) h.not_gt
      rw [tsum_eq_sum hzero] at hle
      have : (n + 1 : ℝ≥0∞) ≤ n := hle.trans <|
        (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by split_ifs <;> simp).trans_eq (by simp)
      have : n + 1 ≤ n := by exact_mod_cast this
      omega
    · calc (n + 1 : ℝ≥0∞) = ∑ k ∈ Finset.range (n + 1),
            if invRescaleTime Λ e k ≤ ENNReal.ofReal (c : ℝ) then (1 : ℝ≥0∞) else 0 := by
            rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left
              ((monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans hle)]; simp
        _ ≤ ∑' k, if invRescaleTime Λ e k ≤ ENNReal.ofReal (c : ℝ) then (1 : ℝ≥0∞) else 0 :=
            sum_le_tsum (Finset.range (n + 1))
  exact ⟨hint, hsimp, hIoc_fin, hjump⟩

theorem integrableOn_invRescaleIntensity_of_mem {e : ℕ → ℝ≥0}
    (he : e ∈ nonexplosivePosSeq Λ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u ↦ invRescaleIntensity Λ u e) (Ioc 0 t) := by
  obtain ⟨hint, _, hfin, _⟩ := invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div he
  obtain ⟨N, _, hN_real⟩ := orderly_count_nat hint hfin ht
  have hsub (u : ℝ) (hu : u ∈ Ioc 0 t) : invRescaleIntensity Λ u e =
      ∑ k ∈ Finset.range (N + 1), if ⌊(invRescaleMeasure Λ e).real (Ioc 0 u)⌋₊ = k
        then Λ k u (fun j ↦ countingJumpTime (invRescaleMeasure Λ e) j) else 0 := by
    have hle_u := Nat.floor_le_of_le
      (hN_real ▸ measureReal_mono (Ioc_subset_Ioc_right hu.2) (hfin t ht).ne)
    rw [Finset.sum_eq_single ⌊(invRescaleMeasure Λ e).real (Ioc 0 u)⌋₊]
    · simp [invRescaleIntensity_def]
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle_u))).elim
  have hm_meas : Measurable (fun u ↦ ⌊(invRescaleMeasure Λ e).real (Ioc 0 u)⌋₊) :=
    Nat.measurable_floor.comp (Monotone.measurable fun a b hab ↦ by
      rcases le_or_gt b 0 with hb | hb
      · simp [Ioc_eq_empty (not_lt.mpr (hab.trans hb)), Ioc_eq_empty (not_lt.mpr hb)]
      · exact measureReal_mono (Ioc_subset_Ioc_right hab) (hfin b hb.le).ne)
  have hsum_int : IntegrableOn (fun u ↦ ∑ k ∈ Finset.range (N + 1),
      if ⌊(invRescaleMeasure Λ e).real (Ioc 0 u)⌋₊ = k
      then Λ k u (fun j ↦ countingJumpTime (invRescaleMeasure Λ e) j) else 0) (Ioc 0 t) :=
    integrable_finsetSum (Finset.range (N + 1)) fun k _ ↦
      ((hΛ_loc k (fun j ↦ countingJumpTime (invRescaleMeasure Λ e) j) t ht).indicator
        (hm_meas (measurableSet_singleton k))).congr_fun
        (fun u _ ↦ by
          by_cases h : ⌊(invRescaleMeasure Λ e).real (Ioc 0 u)⌋₊ = k <;> simp [h])
        measurableSet_Ioc
  exact hsum_int.congr_fun (fun u hu ↦ (hsub u hu).symm) measurableSet_Ioc

end StepAndTimeProperties

section MeasurabilityAndChernoff
variable {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
  (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
  (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
  (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
  (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop)
include hΛ_meas hΛ_pos hΛ_loc hΛ_div

private lemma measurable_invRescaleStep (n : ℕ) :
    Measurable (fun p : ℝ≥0∞ × (Fin n → ℝ≥0∞) × ℝ≥0 ↦ invRescaleStep Λ p.1 n p.2.1 p.2.2) := by
  refine measurable_of_Iic fun b ↦ ?_; induction b using ENNReal.recTopCoe with
  | top => simp
  | coe c =>
    rw [show (fun p : ℝ≥0∞ × (Fin n → ℝ≥0∞) × ℝ≥0 ↦ invRescaleStep Λ p.1 n p.2.1 p.2.2) ⁻¹'
        Iic (c : ℝ≥0∞) = {p | p.1 ≤ (c : ℝ≥0∞)} ∩
          {p | (p.2.2 : ℝ) ≤ ∫ u in Ioc p.1.toReal (c : ℝ), Λ n u p.2.1} by
      ext p; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
      exact invRescaleStep_le_coe_iff hΛ_pos hΛ_loc hΛ_div p.1 n p.2.1 p.2.2 c]
    have hint_meas : Measurable (fun q : ℝ≥0∞ × (Fin n → ℝ≥0∞) ↦
        ∫ u in Ioc q.1.toReal (c : ℝ), Λ n u q.2) := by
      let g : (ℝ≥0∞ × (Fin n → ℝ≥0∞)) → ℝ → ℝ := fun q u ↦
        if u ∈ Ioc q.1.toReal (c : ℝ) then Λ n u q.2 else 0
      have hg : Measurable (uncurry g) :=
        ((hΛ_meas n).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).ite
          ((measurableSet_lt ((measurable_fst.comp measurable_fst).ennreal_toReal)
            measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
          measurable_const
      rw [show (fun q : ℝ≥0∞ × (Fin n → ℝ≥0∞) ↦ ∫ u in Ioc q.1.toReal (c : ℝ), Λ n u q.2) =
          fun q ↦ ∫ u, g q u from funext fun q ↦ by
        rw [← integral_indicator measurableSet_Ioc]; congr 1; ext u; dsimp [g]
        by_cases hu : u ∈ Ioc q.1.toReal (c : ℝ) <;> simp [hu]]
      exact (hg.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_coe_nnreal_real.comp (measurable_snd.comp measurable_snd))
        (hint_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))

@[fun_prop] theorem measurable_invRescaleTime (n : ℕ) :
    Measurable (fun e : ℕ → ℝ≥0 ↦ invRescaleTime Λ e n) := by
  have hpref (m : ℕ) : Measurable (fun e : ℕ → ℝ≥0 ↦ invRescalePrefix Λ e m) := by
    induction m with
    | zero => simp [invRescalePrefix]
    | succ m ih =>
      have hlast : Measurable (fun e ↦ match m, invRescalePrefix Λ e m with
          | 0, _ => (0 : ℝ≥0∞) | k + 1, v => v (Fin.last k)) := by
        cases m with | zero => simp | succ k => exact (measurable_pi_apply (Fin.last k)).comp ih
      have hstep := (measurable_invRescaleStep hΛ_meas hΛ_pos hΛ_loc hΛ_div m).comp
        (hlast.prodMk (ih.prodMk (measurable_pi_apply m)))
      have hsnoc : Measurable (fun p : (Fin m → ℝ≥0∞) × ℝ≥0∞ ↦
          @Fin.snoc m (fun _ ↦ ℝ≥0∞) p.1 p.2) :=
        measurable_pi_iff.mpr (Fin.lastCases (by simpa using measurable_snd) fun i ↦ by
          simp_rw [Fin.snoc_castSucc]
          exact (measurable_pi_apply i).comp measurable_fst)
      exact hsnoc.comp (ih.prodMk hstep)
  exact (measurable_pi_apply (Fin.last n)).comp (hpref (n + 1))

@[fun_prop] theorem measurable_invRescaleTime_pi :
    Measurable (fun e : ℕ → ℝ≥0 ↦ invRescaleTime Λ e) :=
  measurable_pi_iff.mpr (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div)

@[fun_prop] theorem measurable_invRescaleMeasure : Measurable (invRescaleMeasure Λ) :=
  measurable_measureOfJumpTimes.comp
    (measurable_invRescaleTime_pi hΛ_meas hΛ_pos hΛ_loc hΛ_div)

omit hΛ_meas in
private lemma invRescale_sum_div_le_of_le {T A B : ℝ} (hT : 0 ≤ T) (hA : 0 < A) (hB : 0 ≤ B)
    (hbd : ∀ n t v, t ∈ Ioc 0 T → Λ n t v ≤ A + B * n)
    {e : ℕ → ℝ≥0} {n : ℕ} (hle : invRescaleTime Λ e n ≤ ENNReal.ofReal T) :
    ∑ k ∈ Finset.range (n + 1), (e k : ℝ) / (A + B * k) ≤ T := by
  have hτ_fin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e
  have hτ_mono := monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (invRescaleTime Λ e (k - 1)).toReal
  let b : ℕ → ℝ := fun k ↦ (invRescaleTime Λ e k).toReal
  have hb_le_T {k : ℕ} (hk : k ≤ n) : b k ≤ T := by
    simpa [b, ENNReal.toReal_ofReal hT] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hτ_mono hk).trans hle)
  have hterm {k : ℕ} (hk : k ∈ Finset.range (n + 1)) : (e k : ℝ) / (A + B * k) ≤ b k - a k := by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [div_le_iff₀ (by positivity : 0 < A + B * (k : ℝ))]
    cases k with
    | zero =>
      have hi_le := setIntegral_mono_on (hΛ_loc 0 Fin.elim0 (b 0) ENNReal.toReal_nonneg)
        (integrableOn_const (C := A + B * ((0 : ℕ) : ℝ)) measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun u hu ↦ hbd 0 u Fin.elim0 (Ioc_subset_Ioc_right (hb_le_T hk_le) hu)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero,
        max_eq_left (ENNReal.toReal_nonneg : 0 ≤ b 0), mul_comm] at hi_le
      simpa [a, b, integral_invRescaleTime_zero hΛ_pos hΛ_loc hΛ_div e, mul_comm] using hi_le
    | succ m =>
      have hab := ENNReal.toReal_mono (hτ_fin (m + 1)) (hτ_mono (Nat.le_succ m))
      let v : Fin (m + 1) → ℝ≥0∞ := fun j ↦ invRescaleTime Λ e j.val
      have hi_le := setIntegral_mono_on
        ((hΛ_loc (m + 1) v (b (m + 1)) ENNReal.toReal_nonneg).mono_set
          (Ioc_subset_Ioc_left (ENNReal.toReal_nonneg (a := invRescaleTime Λ e m))))
        (integrableOn_const (C := A + B * ((m + 1 : ℕ) : ℝ)) measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun u hu ↦
          hbd (m + 1) u v (Ioc_subset_Ioc ENNReal.toReal_nonneg (hb_le_T hk_le) hu)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc,
        max_eq_left (sub_nonneg.mpr hab), mul_comm] at hi_le
      simpa [a, b, v, integral_invRescaleTime_succ hΛ_pos hΛ_loc hΛ_div e m, mul_comm] using hi_le
  have hsum (m : ℕ) : ∑ k ∈ Finset.range (m + 1), (b k - a k) = b m := by
    induction m with
    | zero => simp [a, b]
    | succ m ihm => rw [Finset.sum_range_succ, ihm, show a (m + 1) = b m by simp [a, b]]; ring
  exact ((Finset.sum_le_sum fun k hk ↦ hterm hk).trans_eq (hsum n)).trans (hb_le_T le_rfl)

/-- **Exponential Chernoff tail bound** for `invRescaleTime`. -/
theorem chernoff_invRescaleTime_le {T A B θ : ℝ} (hT : 0 ≤ T) (hA : 0 < A) (hB : 0 ≤ B)
    (hθ : 0 < θ) (hbd : ∀ n t v, t ∈ Ioc 0 T → Λ n t v ≤ A + B * n) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).real
        {e | invRescaleTime Λ e n ≤ ENNReal.ofReal T} ≤
      Real.exp (θ * T) * ∏ k ∈ Finset.range (n + 1), (1 + θ / (A + B * k))⁻¹ := by
  let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let S : Set (ℕ → ℝ≥0) := {e | invRescaleTime Λ e n ≤ ENNReal.ofReal T}
  have hS_meas : MeasurableSet S := measurableSet_le
    (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div n) measurable_const
  let c (k : ℕ) : ℝ := θ / (A + B * k)
  have hc_pos (k : ℕ) : 0 < c k := div_pos hθ (by positivity)
  let X (k : ℕ) (e : ℕ → ℝ≥0) : ℝ := Real.exp (-(c k * (e k : ℝ)))
  have hX_meas (k : ℕ) : Measurable (X k) := by fun_prop
  have hX_indep : iIndepFun X P_exp :=
    (iIndepFun_eval_infinitePi fun _ ↦ nnrealExpMeasure 1).comp
      (fun k x ↦ Real.exp (-(c k * (x : ℝ)))) (fun _ ↦ by fun_prop)
  have hX_bd (e : ℕ → ℝ≥0) : 0 ≤ ∏ k ∈ Finset.range (n + 1), X k e ∧
      ∏ k ∈ Finset.range (n + 1), X k e ≤ 1 :=
    Finset.prod_induction _ (fun x ↦ 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq
        (one_mul 1)⟩) ⟨zero_le_one, le_rfl⟩ fun k _ ↦ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hc_pos k).le (e k).coe_nonneg))⟩
  have hprod_int : Integrable (fun e ↦ ∏ k ∈ Finset.range (n + 1), X k e) P_exp :=
    (integrable_const (1 : ℝ)).mono' (Finset.aestronglyMeasurable_fun_prod (Finset.range (n + 1))
      fun k _ ↦ (hX_meas k).aestronglyMeasurable) (ae_of_all P_exp fun e ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX_bd e).1]; exact (hX_bd e).2)
  have hmarkov : Real.exp (-(θ * T)) * P_exp.real S ≤
      ∫ e, ∏ k ∈ Finset.range (n + 1), X k e ∂P_exp := by
    calc Real.exp (-(θ * T)) * P_exp.real S
        = ∫ _ in S, Real.exp (-(θ * T)) ∂P_exp := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ e in S, ∏ k ∈ Finset.range (n + 1), X k e ∂P_exp := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hprod_int.integrableOn hS_meas fun e he ↦ ?_
          have hsum := invRescale_sum_div_le_of_le hΛ_pos hΛ_loc hΛ_div hT hA hB hbd he
          have h2 : ∑ k ∈ Finset.range (n + 1), c k * (e k : ℝ) =
              θ * ∑ k ∈ Finset.range (n + 1), (e k : ℝ) / (A + B * k) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; ring
          change Real.exp (-(θ * T)) ≤ ∏ k ∈ Finset.range (n + 1), Real.exp (-(c k * (e k : ℝ)))
          rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (by
            simp only [Finset.sum_neg_distrib]; linarith [mul_le_mul_of_nonneg_left hsum hθ.le])
      _ ≤ ∫ e, ∏ k ∈ Finset.range (n + 1), X k e ∂P_exp :=
          setIntegral_le_integral hprod_int (ae_of_all P_exp fun e ↦ (hX_bd e).1)
  have hprod_eval : ∫ e, ∏ k ∈ Finset.range (n + 1), X k e ∂P_exp =
      ∏ k ∈ Finset.range (n + 1), (1 + c k)⁻¹ := by
    have h1 := (hX_indep.precomp Fin.val_injective).integral_fun_prod_eq_prod_integral
      fun i : Fin (n + 1) ↦ (hX_meas i.val).aestronglyMeasurable
    rw [show (fun e ↦ ∏ k ∈ Finset.range (n + 1), X k e) =
        fun e ↦ ∏ i : Fin (n + 1), X i.val e from
        funext fun e ↦ (Fin.prod_univ_eq_prod_range (fun k ↦ X k e) _).symm,
      h1, ← Fin.prod_univ_eq_prod_range (fun k ↦ (1 + c k)⁻¹) (n + 1)]
    exact Finset.prod_congr rfl fun i _ ↦ integral_exp_neg_mul_eval_expMeasure_one
        (hc_pos i.val) i.val
  rw [hprod_eval] at hmarkov
  calc P_exp.real S
      = Real.exp (θ * T) * (Real.exp (-(θ * T)) * P_exp.real S) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (θ * T) * ∏ k ∈ Finset.range (n + 1), (1 + c k)⁻¹ :=
        mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le

section LinearGrowth
variable (hΛ_lin : ∀ T ≥ 0, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n t v, t ∈ Ioc 0 T → Λ n t v ≤ A + B * n)
include hΛ_lin

/-- Inverse-square Chernoff tail bound under linear intensity growth. -/
theorem measureReal_invRescaleTime_le_div_sq {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).real
      {e | invRescaleTime Λ e n ≤ ENNReal.ofReal T} ≤ C / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨A, B, _, _, hbd⟩ := hΛ_lin T hT
  let A' : ℝ := max A 1; let B' : ℝ := max B 1
  have hA' : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbd' (n : ℕ) (t : ℝ) (v : Fin n → ℝ≥0∞) (ht : t ∈ Ioc 0 T) :
      Λ n t v ≤ A' + B' * n := (hbd n t v ht).trans <|
    add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
  let θ : ℝ := 3 * (A' + B'); have hθ : 0 < θ := by positivity
  refine ⟨Real.exp (θ * T), Real.exp_pos _, fun n ↦ ?_⟩
  have hch := chernoff_invRescaleTime_le hΛ_meas hΛ_pos hΛ_loc hΛ_div hT hA' hB'.le hθ hbd' n
  have hterm (k : ℕ) : (1 + θ / (A' + B' * k))⁻¹ ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h3 : (3 : ℝ) / ((k : ℝ) + 1) ≤ θ / (A' + B' * k) := by
      rw [div_le_div_iff₀ hk1 (by positivity : 0 < A' + B' * (k : ℝ))]
      simpa [θ] using show 3 * (A' + B' * (k : ℝ)) ≤ 3 * (A' + B') * ((k : ℝ) + 1) by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ 2 ≤ 1 + 3 / ((k : ℝ) + 1) := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hk1),
        show (1 + 3 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ 2 =
          ((k : ℝ) + 1) ^ 2 + 3 * ((k : ℝ) + 1) by field_simp]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ 2)
      (h2.trans (add_le_add_right h3 1))
    rwa [div_pow, inv_div, ← div_pow] at hinv
  have htele (m : ℕ) : ∏ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) / ((k : ℝ) + 2) =
      1 / ((m : ℝ) + 2) := by
    induction m with
    | zero => simp
    | succ m ihm => rw [Finset.prod_range_succ, ihm, Nat.cast_succ]; field_simp; ring
  have hprod : ∏ k ∈ Finset.range (n + 1), (1 + θ / (A' + B' * k))⁻¹ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    have h1 : ∏ k ∈ Finset.range (n + 1), (1 + θ / (A' + B' * k))⁻¹ ≤
        ∏ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 := by
      gcongr with k _; exact hterm k
    rw [Finset.prod_pow, htele n, div_pow, one_pow] at h1; exact h1.trans (by gcongr; linarith)
  exact hch.trans ((mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans_eq (by ring))

theorem summable_measureReal_invRescaleTime_le {T : ℝ} (hT : 0 ≤ T) :
    Summable fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).real
      {e | invRescaleTime Λ e n ≤ ENNReal.ofReal T} := by
  obtain ⟨C, _, hC⟩ := measureReal_invRescaleTime_le_div_sq hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hT
  have h2 := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hC
    (by simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using h2.mul_left C)

/-- **Almost-sure non-explosion** of `invRescaleTime Λ` under `P_exp`. -/
theorem ae_tendsto_invRescaleTime_atTop :
    ∀ᵐ e ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1),
      Tendsto (fun n ↦ (invRescaleTime Λ e n).toReal) atTop atTop := by
  let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hev (N : ℕ) : ∀ᵐ e ∂P_exp, ∀ᶠ n in atTop,
      ¬ (invRescaleTime Λ e n ≤ ENNReal.ofReal (N : ℝ)) := by
    refine ae_eventually_notMem (μ := P_exp) (s := fun n : ℕ ↦
      {e | invRescaleTime Λ e n ≤ ENNReal.ofReal (N : ℝ)}) ?_
    have hs := summable_measureReal_invRescaleTime_le hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
      (Nat.cast_nonneg N)
    have hts : (∑' n : ℕ, P_exp {e | invRescaleTime Λ e n ≤ ENNReal.ofReal (N : ℝ)}) =
        ENNReal.ofReal
          (∑' n : ℕ, P_exp.real {e | invRescaleTime Λ e n ≤ ENNReal.ofReal (N : ℝ)}) := by
      have hts1 : ∑' n : ℕ, P_exp.real {e | invRescaleTime Λ e n ≤ ENNReal.ofReal (N : ℝ)} =
          ∑' n : ℕ, (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).real
            {e | invRescaleTime Λ e n ≤ ENNReal.ofReal (N : ℝ)} := rfl
      rw [hts1, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs]
      exact tsum_congr fun n ↦ by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P_exp _)]
    rw [hts]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.mpr hev] with e he
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt b; obtain ⟨M, hM⟩ := eventually_atTop.mp (he N)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hgt : ENNReal.ofReal (N : ℝ) < invRescaleTime Λ e n := not_le.mp (hM n hn)
  have hN_lt : (N : ℝ) < (invRescaleTime Λ e n).toReal := by
    rw [← ENNReal.toReal_ofReal (Nat.cast_nonneg N)]
    exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e n)).mpr hgt
  linarith

/-- Almost surely under `P_exp`, `e` belongs to `nonexplosivePosSeq Λ`. -/
theorem ae_mem_nonexplosivePosSeq :
    ∀ᵐ e ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1), e ∈ nonexplosivePosSeq Λ :=
  ae_pos_infinitePi_nnrealExpMeasure.and
    (ae_tendsto_invRescaleTime_atTop hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin)

theorem nonexplosivePosSeq_prob_data :
    let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    let P_can : Measure ↥(nonexplosivePosSeq Λ) := P_exp.comap Subtype.val
    MeasurableSet (nonexplosivePosSeq Λ) ∧
      MeasurableEmbedding (Subtype.val : ↥(nonexplosivePosSeq Λ) → ℕ → ℝ≥0) ∧
      IsProbabilityMeasure P_can ∧ P_can.map Subtype.val = P_exp := by
  let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have h1 : MeasurableSet {e : ℕ → ℝ≥0 | ∀ n : ℕ, 0 < e n} := by
    rw [show {e : ℕ → ℝ≥0 | ∀ n : ℕ, 0 < e n} = ⋂ n : ℕ, {e | 0 < e n} by ext; simp]
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const (measurable_pi_apply n)
  have h2 : MeasurableSet
      {e : ℕ → ℝ≥0 | Tendsto (fun n ↦ (invRescaleTime Λ e n).toReal) atTop atTop} := by
    have heq : {e : ℕ → ℝ≥0 | Tendsto (fun n ↦ (invRescaleTime Λ e n).toReal) atTop atTop} =
        ⋂ N : ℕ, ⋃ n : ℕ, {e | (N : ℝ) ≤ (invRescaleTime Λ e n).toReal} := by
      ext e; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      refine ⟨fun h N ↦ (tendsto_atTop_atTop.mp h (N : ℝ)).imp fun n hn ↦ hn n le_rfl,
        fun h ↦ tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge b; obtain ⟨n, hn⟩ := h N
      exact ⟨n, fun m hm ↦ hN.trans (hn.trans (ENNReal.toReal_mono
        (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e m)
        (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e hm)))⟩
    rw [heq]; exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦ measurableSet_le
      measurable_const (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div n).ennreal_toReal
  have hS : MeasurableSet (nonexplosivePosSeq Λ) := h1.inter h2
  have hEmb : MeasurableEmbedding (Subtype.val : ↥(nonexplosivePosSeq Λ) → ℕ → ℝ≥0) :=
    MeasurableEmbedding.subtypeVal hS
  have hae := ae_mem_nonexplosivePosSeq hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
  have hnull_compl : P_exp (nonexplosivePosSeq Λ)ᶜ = 0 := ae_iff.mp hae
  have hS_meas_eq : P_exp (nonexplosivePosSeq Λ) = 1 := by
    have h0 := measure_compl hS (measure_ne_top P_exp _)
    rw [measure_univ, hnull_compl] at h0
    exact (le_antisymm (prob_le_one) (tsub_eq_zero_iff_le.mp h0.symm))
  have huniv : P_exp.comap (Subtype.val : ↥(nonexplosivePosSeq Λ) → ℕ → ℝ≥0) univ = 1 := by
    rw [hEmb.comap_apply, Set.image_univ, Subtype.range_coe, hS_meas_eq]
  have hmap : (P_exp.comap (Subtype.val : ↥(nonexplosivePosSeq Λ) → ℕ → ℝ≥0)).map Subtype.val =
      P_exp := by
    rw [hEmb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hae
  exact ⟨hS, hEmb, ⟨huniv⟩, hmap⟩

/-- `P_exp`-integrability of the canonical count `(invRescaleMeasure Λ e).real (Ioc 0 T)`. -/
theorem integrable_invRescaleMeasure_real_Ioc {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun e ↦ (invRescaleMeasure Λ e).real (Ioc 0 T))
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1) := by
  let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hm : Measurable (fun e ↦ (invRescaleMeasure Λ e).real (Ioc 0 T)) :=
    ((Measure.measurable_coe measurableSet_Ioc).comp
      (measurable_invRescaleMeasure hΛ_meas hΛ_pos hΛ_loc hΛ_div)).ennreal_toReal
  refine ⟨hm.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
  have hae : (fun e ↦ ‖(invRescaleMeasure Λ e).real (Ioc 0 T)‖ₑ) ≤ᵐ[P_exp]
      fun e ↦ ∑' n : ℕ, {e' | invRescaleTime Λ e' n ≤ ENNReal.ofReal T}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) e := by
    filter_upwards [ae_pos_infinitePi_nnrealExpMeasure] with e he
    rw [Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def,
      invRescaleMeasure_Ioc_eq_tsum hΛ_pos hΛ_loc hΛ_div he hT]
    exact ENNReal.ofReal_toReal_le.trans_eq (tsum_congr fun n ↦ by
      by_cases h : invRescaleTime Λ e n ≤ ENNReal.ofReal T <;> simp [h])
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_tsum fun n ↦ (measurable_const.indicator (measurableSet_le
    (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div n) measurable_const)).aemeasurable]
  have hs := summable_measureReal_invRescaleTime_le hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hT
  have hts : (∑' n : ℕ, ∫⁻ e, {e' | invRescaleTime Λ e' n ≤ ENNReal.ofReal T}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) e ∂P_exp) =
      ENNReal.ofReal (∑' n : ℕ, P_exp.real {e | invRescaleTime Λ e n ≤ ENNReal.ofReal T}) := by
    have hts1 : ∑' n : ℕ, P_exp.real {e | invRescaleTime Λ e n ≤ ENNReal.ofReal T} =
        ∑' n : ℕ, (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).real
          {e | invRescaleTime Λ e n ≤ ENNReal.ofReal T} := rfl
    rw [hts1, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs]
    exact tsum_congr fun n ↦ by
      rw [lintegral_indicator_const (measurableSet_le
        (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div n) measurable_const),
        one_mul, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P_exp _)]
  rw [hts]; exact ENNReal.ofReal_lt_top

/-- The canonical inverse-time-rescaled measure is an orderly counting measure under `P_exp`. -/
theorem isOrderlyCountingMeasure_invRescale :
    IsOrderlyCountingMeasure (invRescaleMeasure Λ)
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1) := by
  filter_upwards [ae_mem_nonexplosivePosSeq hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin] with e he
  obtain ⟨h1, h2, h3, _⟩ := invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div he
  exact ⟨h1, h2, h3⟩

/-- `P_exp`-a.s., `rescaledInterarrival` recovers the original exponential increments `e`. -/
theorem ae_rescaledInterarrival_invRescaleMeasure_eq :
    ∀ᵐ e ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1), ∀ n : ℕ,
      rescaledInterarrival (invRescaleMeasure Λ e) (fun u ↦ invRescaleIntensity Λ u e) n = e n := by
  filter_upwards [ae_mem_nonexplosivePosSeq hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin] with e he n
  obtain ⟨hint, _, hfin, hjump⟩ := invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div he
  obtain ⟨hpos0, hstrict⟩ := strictMono_invRescaleTime_of_pos hΛ_pos hΛ_loc hΛ_div he.1
  have hτ_fin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e
  have hint_eq {a b : ℝ} {m : ℕ}
      (hu_cnt : ∀ u ∈ Ioo a b, (invRescaleMeasure Λ e).real (Ioc 0 u) = m) :
      ∫ u in Ioc a b, invRescaleIntensity Λ u e =
        ∫ u in Ioc a b, Λ m u (fun j ↦ invRescaleTime Λ e j.val) := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [invRescaleIntensity_def, hu_cnt u hu, Nat.floor_natCast]; simp [hjump]
  cases n with
  | zero =>
    have h0_pos : 0 < (invRescaleTime Λ e 0).toReal := ENNReal.toReal_pos hpos0.ne' (hτ_fin 0)
    have h0_cnt (u : ℝ) (hu : u ∈ Ioo 0 (invRescaleTime Λ e 0).toReal) :
        (invRescaleMeasure Λ e).real (Ioc 0 u) = (0 : ℕ) := by
      have hlt : ENNReal.ofReal u < countingJumpTime (invRescaleMeasure Λ e) 0 := by
        rw [hjump 0, ← ENNReal.ofReal_toReal (hτ_fin 0)]
        exact (ENNReal.ofReal_lt_ofReal_iff h0_pos).mpr hu.2
      have hle0 : (invRescaleMeasure Λ e).real (Ioc 0 u) ≤ 0 := by
        simpa using (orderly_count_le_iff_lt hint hfin 0 hu.1.le).mpr hlt
      simpa using le_antisymm hle0 measureReal_nonneg
    rw [rescaledInterarrival_zero, ite_eq_right_iff.mpr fun h ↦ absurd (hjump 0 ▸ h) (hτ_fin 0),
      hjump 0, hint_eq h0_cnt,
      Subsingleton.elim (fun j : Fin 0 ↦ invRescaleTime Λ e j.val) Fin.elim0,
      integral_invRescaleTime_zero hΛ_pos hΛ_loc hΛ_div e, Real.toNNReal_coe]
  | succ m =>
    have hlt_m := (ENNReal.toReal_lt_toReal (hτ_fin m) (hτ_fin (m + 1))).mpr
      (hstrict (Nat.lt_succ_self m))
    have hm_cnt (u : ℝ) (hu : u ∈ Ioo (invRescaleTime Λ e m).toReal
        (invRescaleTime Λ e (m + 1)).toReal) :
        (invRescaleMeasure Λ e).real (Ioc 0 u) = (m + 1 : ℕ) := by
      refine (orderly_count_eq_iff hint hfin (m + 1) (ENNReal.toReal_nonneg.trans hu.1.le)).mpr
        ⟨fun j ↦ ?_, ?_⟩
      · rw [hjump j.val, ← ENNReal.ofReal_toReal (hτ_fin j.val)]
        exact ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (hτ_fin m)
          (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (Nat.le_of_lt_succ j.isLt))).trans
          hu.1.le)
      · rw [hjump (m + 1), ← ENNReal.ofReal_toReal (hτ_fin (m + 1))]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hlt_m)).mpr hu.2
    rw [rescaledInterarrival_succ, ite_eq_right_iff.mpr fun h ↦
        absurd (hjump (m + 1) ▸ h) (hτ_fin (m + 1)),
      hjump m, hjump (m + 1), hint_eq hm_cnt,
      integral_invRescaleTime_succ hΛ_pos hΛ_loc hΛ_div e m, Real.toNNReal_coe]

end LinearGrowth
end MeasurabilityAndChernoff

end CanonicalInverseProcess

end ProbabilityTheory
