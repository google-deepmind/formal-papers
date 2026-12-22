module

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pathwise Ornstein–Uhlenbeck Innovation and Mild-to-Strong Flow

Develops the pathwise integration-by-parts theory of Ornstein–Uhlenbeck processes driven by
càdlàg trajectories on arbitrary real Banach spaces:

1. **Pathwise Ornstein–Uhlenbeck innovation and mild trajectory** (`levyOUInnovation`,
   `levyOUProcess`), defined via integration by parts against the smooth exponential weight
   $u \mapsto e^{-\lambda (t - u)}$ on $[0, t]$.
2. **Additive cocycle and affine semigroup flow identities** (`levyOUInnovation_add`,
   `levyOUProcess_add`).
3. **Bochner interval integrability and mild-to-strong equivalence**
   (`intervalIntegrable_levyOUProcess`, `levyOUProcess_integral_eq`,
   `eq_levyOUProcess_of_integral_eq`).

## Main declarations

* `ProbabilityTheory.levyOUInnovation`: pathwise innovation $W_{s, t}(\omega)$ over $[s, s + t]$.
* `ProbabilityTheory.levyOUProcess`: pathwise mild Ornstein–Uhlenbeck trajectory $Y_t(\omega)$.
* `ProbabilityTheory.levyOUInnovation_add`: cocycle identity
  $W_{r, s + t} = e^{-\lambda t} W_{r, s} + W_{r + s, t}$.
* `ProbabilityTheory.levyOUProcess_add`: semigroup flow identity
  $Y_{s + t} = e^{-\lambda t} Y_s + W_{s, t}$.
* `ProbabilityTheory.intervalIntegrable_levyOUProcess`: Bochner integrability on $[0, t]$.
* `ProbabilityTheory.levyOUProcess_integral_eq`: pathwise strong integral equation
  $Y_t = Y_0 - \lambda \int_0^t Y_u\,du + L_t$.
* `ProbabilityTheory.eq_levyOUProcess_of_integral_eq`: uniqueness among locally integrable
  solutions.

## References

* Michael Grabchak, Piergiacomo Sabino, *Efficient Simulation of $p$-Tempered $\alpha$-Stable OU
  Processes*, arXiv:2203.00635 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Càdlàg path interval integrability -/

section CadlagIntegrability

variable {E : Type*} [NormedAddCommGroup E]

private lemma ae_ne_singleton (c : ℝ) : ∀ᵐ u : ℝ ∂volume, u ≠ c :=
  ae_iff.mpr (by simp)

private lemma isCadlag_norm_bound {f : ℝ → E} (hf : IsCadlag (fun r : ℝ≥0 ↦ f r))
    {T : ℝ} (hT : 0 ≤ T) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc 0 T, ‖f u‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) ⟨T, hT⟩))).subset_closedBall 0
  refine ⟨max C 0, le_max_right _ _, fun u hu ↦ (le_max_left C 0).trans' ?_⟩
  have hmem : f u ∈ (fun r : ℝ≥0 ↦ f r) '' Icc 0 ⟨T, hT⟩ :=
    ⟨⟨u, hu.1⟩, ⟨NNReal.coe_le_coe.mp hu.1, NNReal.coe_le_coe.mp hu.2⟩, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hC hmem

private lemma tendsto_cadlag_right_step {f : ℝ → E} (hf : IsCadlag (fun r : ℝ≥0 ↦ f r))
    {s T u : ℝ} (hs : 0 ≤ s) (hTp : 0 < T) (hu0 : 0 ≤ u) (_huT : u < T) :
    Tendsto (fun n : ℕ ↦ f (s + (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1))))
      atTop (𝓝 (f (s + u))) := by
  let r0 : ℝ≥0 := ⟨s + u, add_nonneg hs hu0⟩
  let r (n : ℕ) : ℝ≥0 := ⟨s + (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)), by positivity⟩
  have hr_gt : ∀ n, r0 < r n := fun n ↦ by
    change s + u < s + (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1))
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hlt : u < (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)) := by
      rw [lt_div_iff₀ hpos]
      simpa [Nat.cast_add, Nat.cast_one] using
        (div_lt_iff₀ hTp).mp (Nat.lt_floor_add_one (u * (n + 1) / T))
    linarith
  have hr_tend : Tendsto r atTop (𝓝[>] r0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨NNReal.tendsto_coe.mp ?_, Eventually.of_forall hr_gt⟩
    have h1 : Tendsto (fun n : ℕ ↦ (s + u) + T / (n + 1 : ℝ)) atTop (𝓝 ((s + u) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n ↦ (hr_gt n).le) fun n ↦ ?_
    change s + (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)) ≤ (s + u) + T / (n + 1)
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hfl : (⌊u * (n + 1) / T⌋₊ : ℝ) * T ≤ u * (n + 1) :=
      (le_div_iff₀ hTp).mp (Nat.floor_le (by positivity))
    have hdiv : (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)) ≤ u + T / (n + 1) := by
      rw [div_le_iff₀ hpos]
      calc ((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T
          = (⌊u * (n + 1) / T⌋₊ : ℝ) * T + T := by push_cast; ring
        _ ≤ u * (n + 1) + T := by linarith
        _ = (u + T / (n + 1)) * (n + 1) := by field_simp
    linarith
  exact (hf.isRightContinuous r0).tendsto.comp hr_tend

private lemma grid_step_eq_floor {α : Type*} [AddCommMonoid α] (g : ℕ → α) {T u : ℝ}
    (hTp : 0 < T) (hu0 : 0 ≤ u) (huT : u < T) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (Ico ((k : ℝ) * T / (n + 1)) (((k + 1 : ℕ) : ℝ) * T / (n + 1))).indicator
        (fun _ ↦ g k) u) = g ⌊u * (n + 1) / T⌋₊ := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  set k₀ := ⌊u * (n + 1) / T⌋₊
  have hk₀_lt : k₀ < n + 1 := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ hTp]; push_cast; nlinarith
  have hk₀_mem : u ∈ Ico ((k₀ : ℝ) * T / (n + 1)) (((k₀ + 1 : ℕ) : ℝ) * T / (n + 1)) := by
    refine ⟨(div_le_iff₀ hpos).mpr ((le_div_iff₀ hTp).mp (Nat.floor_le (by positivity))),
      (lt_div_iff₀ hpos).mpr ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using
      (div_lt_iff₀ hTp).mp (Nat.lt_floor_add_one (u * (n + 1) / T))
  rw [Finset.sum_eq_single k₀]
  · exact Set.indicator_of_mem hk₀_mem _
  · intro k _ hne
    refine Set.indicator_of_notMem (fun hku ↦ hne ?_) _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((k + 1 : ℕ) : ℝ) * T / (n + 1) ≤ (k₀ : ℝ) * T / (n + 1) := by
        gcongr; exact_mod_cast hlt
      linarith [hku.2, hk₀_mem.1]
    · have : ((k₀ + 1 : ℕ) : ℝ) * T / (n + 1) ≤ (k : ℝ) * T / (n + 1) := by
        gcongr; exact_mod_cast hgt
      linarith [hk₀_mem.2, hku.1]
  · intro hk₀; exact absurd (Finset.mem_range.mpr hk₀_lt) hk₀

private lemma isCadlag_integrableOn_Icc {f : ℝ → E} (hf : IsCadlag (fun r : ℝ≥0 ↦ f r))
    {T : ℝ} (hT : 0 ≤ T) : IntegrableOn f (Icc 0 T) volume := by
  rcases hT.eq_or_lt with rfl | hTp
  · rw [Icc_self, IntegrableOn, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
    exact integrable_zero_measure
  · let step (n : ℕ) : ℝ → E :=
      ∑ k ∈ Finset.range (n + 1),
        (Ico ((k : ℝ) * T / (n + 1)) (((k + 1 : ℕ) : ℝ) * T / (n + 1))).indicator
          (fun _ ↦ f (((k + 1 : ℕ) : ℝ) * T / (n + 1)))
    have hsm : ∀ n, StronglyMeasurable (step n) := fun n ↦
      Finset.stronglyMeasurable_sum _ fun _ _ ↦
        stronglyMeasurable_const.indicator measurableSet_Ico
    have hae : ∀ᵐ u ∂volume.restrict (Icc 0 T), Tendsto (fun n ↦ step n u) atTop (𝓝 (f u)) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_singleton T] with u hu hmem
      have huT : u < T := lt_of_le_of_ne hmem.2 hu
      have heq : ∀ n, step n u = f (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)) := fun n ↦ by
        simpa [step, Finset.sum_apply] using
          grid_step_eq_floor (fun k ↦ f (((k + 1 : ℕ) : ℝ) * T / (n + 1))) hTp hmem.1 huT n
      simp_rw [heq]; simpa [zero_add] using tendsto_cadlag_right_step hf le_rfl hTp hmem.1 huT
    obtain ⟨M, _, hM⟩ := isCadlag_norm_bound hf hT
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
    exact Integrable.of_bound
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hsm n).aestronglyMeasurable) hae) M
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hM))

end CadlagIntegrability

/-! ### Pathwise Ornstein–Uhlenbeck innovation and mild-to-strong SDE -/

section PathwiseOU

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pathwise Ornstein–Uhlenbeck innovation driven by `L` over `[s, s + t]`, defined via
integration by parts against the exponential kernel $u \mapsto e^{-\lambda (t - u)}$. -/
def levyOUInnovation (lam : ℝ) (L : ℝ → Ω → E) (s t : ℝ) (ω : Ω) : E :=
  (L (s + t) ω - L s ω) -
    lam • ∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) • (L (s + u) ω - L s ω)

/-- Defining equation for `ProbabilityTheory.levyOUInnovation`. -/
theorem levyOUInnovation_def (lam : ℝ) (L : ℝ → Ω → E) (s t : ℝ) :
    levyOUInnovation lam L s t = fun ω ↦
      (L (s + t) ω - L s ω) -
        lam • ∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) • (L (s + u) ω - L s ω) := by
  rfl

@[simp, grind =]
theorem levyOUInnovation_apply (lam : ℝ) (L : ℝ → Ω → E) (s t : ℝ) (ω : Ω) :
    levyOUInnovation lam L s t ω =
      (L (s + t) ω - L s ω) -
        lam • ∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) • (L (s + u) ω - L s ω) := by
  rfl

@[simp, grind =]
theorem levyOUInnovation_zero (lam : ℝ) (L : ℝ → Ω → E) (s : ℝ) :
    levyOUInnovation lam L s 0 = 0 := by ext ω; simp

theorem levyOUInnovation_zero_apply (lam : ℝ) (L : ℝ → Ω → E) (s : ℝ) (ω : Ω) :
    levyOUInnovation lam L s 0 ω = 0 := by simp

/-- Pathwise Ornstein–Uhlenbeck process starting at `Y₀` with damping rate `lam` and driving
path `L`. -/
def levyOUProcess (lam : ℝ) (Y₀ : Ω → E) (L : ℝ → Ω → E) (t : ℝ) (ω : Ω) : E :=
  Real.exp (-lam * t) • Y₀ ω + levyOUInnovation lam L 0 t ω

/-- Defining equation for `ProbabilityTheory.levyOUProcess`. -/
theorem levyOUProcess_def (lam : ℝ) (Y₀ : Ω → E) (L : ℝ → Ω → E) (t : ℝ) :
    levyOUProcess lam Y₀ L t = fun ω ↦
      Real.exp (-lam * t) • Y₀ ω + levyOUInnovation lam L 0 t ω := by
  rfl

@[simp, grind =]
theorem levyOUProcess_apply (lam : ℝ) (Y₀ : Ω → E) (L : ℝ → Ω → E) (t : ℝ) (ω : Ω) :
    levyOUProcess lam Y₀ L t ω =
      Real.exp (-lam * t) • Y₀ ω + levyOUInnovation lam L 0 t ω := by
  rfl

@[simp, grind =]
theorem levyOUProcess_zero (lam : ℝ) (Y₀ : Ω → E) (L : ℝ → Ω → E) :
    levyOUProcess lam Y₀ L 0 = Y₀ := by ext ω; simp

theorem levyOUProcess_zero_apply (lam : ℝ) (Y₀ : Ω → E) (L : ℝ → Ω → E) (ω : Ω) :
    levyOUProcess lam Y₀ L 0 ω = Y₀ ω := by simp

private lemma isCadlag_integrableOn_shift (f : ℝ → E)
    (hf : IsCadlag (fun r : ℝ≥0 ↦ f r)) {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) (c : E) :
    IntervalIntegrable (fun u ↦ g u • (f (s + u) - c)) volume a b := by
  have hint_f := isCadlag_integrableOn_Icc hf (add_nonneg hs (le_max_of_le_left ha) :
    0 ≤ s + max a b)
  have hsub : uIcc a b ⊆ (fun u : ℝ ↦ s + u) ⁻¹' Icc 0 (s + max a b) := fun u hu ↦ by
    have hu' := uIcc_subset_Icc ⟨ha, le_max_left a b⟩ ⟨hb, le_max_right a b⟩ hu
    exact ⟨add_nonneg hs hu'.1, by linarith [hu'.2]⟩
  have hint_sub : IntegrableOn (fun u ↦ f (s + u) - c) (uIcc a b) volume :=
    (((measurePreserving_add_left volume s).integrableOn_comp_preimage
      (measurableEmbedding_addLeft s)).mpr hint_f |>.mono_set hsub).sub
      (integrableOn_const (by simp))
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  have hprod : IntegrableOn (fun u ↦ g u • (f (s + u) - c)) (uIcc a b) volume :=
    (hint_sub.norm.const_mul K).mono'
      (hg.aestronglyMeasurable.smul hint_sub.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_uIcc).mpr (Eventually.of_forall fun u hu ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)))
  exact hprod.intervalIntegrable

private lemma integral_lam_exp_sub (lam a b t : ℝ) :
    ∫ u in a..b, lam * Real.exp (-lam * (t - u)) =
      Real.exp (-lam * (t - b)) - Real.exp (-lam * (t - a)) := by
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun u ↦ Real.exp (-lam * (t - u))) (lam * Real.exp (-lam * (t - u))) u :=
    fun u _ ↦ by
      simpa [mul_comm] using (((hasDerivAt_const u t).sub (hasDerivAt_id u)).const_mul (-lam)).exp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable a b)

/-- Cocycle identity for `levyOUInnovation` along adjacent intervals `[r, r + s]` and
`[r + s, r + s + t]`. -/
theorem levyOUInnovation_add [CompleteSpace E] (lam : ℝ) {L : ℝ → Ω → E} {ω : Ω}
    (hL : IsCadlag (fun q : ℝ≥0 ↦ L q ω)) {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    levyOUInnovation lam L r (s + t) ω =
      Real.exp (-lam * t) • levyOUInnovation lam L r s ω +
        levyOUInnovation lam L (r + s) t ω := by
  have hi1 := isCadlag_integrableOn_shift (fun u ↦ L u ω) hL hr le_rfl hs
    (by fun_prop : Continuous fun u ↦ Real.exp (-lam * (s + t - u))) (L r ω)
  have hi2 := isCadlag_integrableOn_shift (fun u ↦ L u ω) hL hr hs (add_nonneg hs ht)
    (by fun_prop : Continuous fun u ↦ Real.exp (-lam * (s + t - u))) (L r ω)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hpart1 : ∫ u in (0 : ℝ)..s, Real.exp (-lam * (s + t - u)) • (L (r + u) ω - L r ω) =
      Real.exp (-lam * t) •
        ∫ u in (0 : ℝ)..s, Real.exp (-lam * (s - u)) • (L (r + u) ω - L r ω) := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [smul_smul, ← Real.exp_add]; congr 2; ring
  have hpart2 : ∫ u in s..(s + t), Real.exp (-lam * (s + t - u)) • (L (r + u) ω - L r ω) =
      (∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) • (L (r + s + u) ω - L (r + s) ω)) +
        (∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u))) • (L (r + s) ω - L r ω) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u ↦ Real.exp (-lam * (s + t - u)) • (L (r + u) ω - L r ω)) s (a := 0) (b := t)
    rw [zero_add, add_comm t s] at hcomp; rw [← hcomp]
    have hia := isCadlag_integrableOn_shift (fun u ↦ L u ω) hL (add_nonneg hr hs) le_rfl ht
      (by fun_prop : Continuous fun u ↦ Real.exp (-lam * (t - u))) (L (r + s) ω)
    have hib : IntervalIntegrable
        (fun u ↦ Real.exp (-lam * (t - u)) • (L (r + s) ω - L r ω)) volume 0 t :=
      ((by fun_prop : Continuous fun u ↦ Real.exp (-lam * (t - u))).smul
        continuous_const).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_smul_const, ← intervalIntegral.integral_add hia hib]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show s + t - (u + s) = t - u by ring, show r + (u + s) = r + s + u by ring,
      ← smul_add, sub_add_sub_cancel]
  have hscalar : lam * ∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) = 1 - Real.exp (-lam * t) := by
    rw [← intervalIntegral.integral_const_mul]; simpa using integral_lam_exp_sub lam 0 t t
  rw [levyOUInnovation_apply, levyOUInnovation_apply, levyOUInnovation_apply, hsplit, hpart1,
    hpart2, smul_add, smul_add, smul_smul lam (∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u))),
    hscalar, sub_smul, one_smul, smul_sub, smul_smul, mul_comm lam (Real.exp (-lam * t))]
  simp only [add_assoc]; module

/-- Semigroup flow identity for the pathwise Ornstein–Uhlenbeck process:
`Y (s + t) = exp (-lam * t) • Y s + levyOUInnovation lam L s t`. -/
theorem levyOUProcess_add [CompleteSpace E] (lam : ℝ) (Y₀ : Ω → E) {L : ℝ → Ω → E} {ω : Ω}
    (hL : IsCadlag (fun r : ℝ≥0 ↦ L r ω)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    levyOUProcess lam Y₀ L (s + t) ω =
      Real.exp (-lam * t) • levyOUProcess lam Y₀ L s ω + levyOUInnovation lam L s t ω := by
  rw [levyOUProcess_apply, levyOUProcess_apply, levyOUInnovation_add lam hL le_rfl hs ht,
    zero_add, smul_add, smul_smul, ← Real.exp_add,
    show -lam * (s + t) = -lam * t + -lam * s by ring]
  abel

/-- Every pathwise Ornstein–Uhlenbeck trajectory driven by a càdlàg path is interval-integrable
on `[0, t]` for `t ≥ 0`. -/
theorem intervalIntegrable_levyOUProcess (lam : ℝ) (Y₀ : Ω → E)
    {L : ℝ → Ω → E} {ω : Ω} (hL : IsCadlag (fun r : ℝ≥0 ↦ L r ω)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u ↦ levyOUProcess lam Y₀ L u ω) volume 0 t := by
  have hi_y0 : IntervalIntegrable (fun u ↦ Real.exp (-lam * u) • Y₀ ω) volume 0 t :=
    ((by fun_prop : Continuous fun u ↦ Real.exp (-lam * u)).smul
      continuous_const).intervalIntegrable 0 t
  have hi_L : IntervalIntegrable (fun u ↦ L u ω - L 0 ω) volume 0 t := by
    simpa [one_smul, zero_add] using isCadlag_integrableOn_shift (fun u ↦ L u ω) hL le_rfl le_rfl ht
      (continuous_const (y := (1 : ℝ))) (L 0 ω)
  have hg_int : IntegrableOn (fun v ↦ Real.exp (lam * v) • (L v ω - L 0 ω)) (uIcc 0 t) volume := by
    rw [uIcc_of_le ht, ← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    simpa [zero_add] using isCadlag_integrableOn_shift (fun u ↦ L u ω) hL le_rfl le_rfl ht
      (by fun_prop) (L 0 ω)
  have hconv_cont : ContinuousOn
      (fun u ↦ Real.exp (-lam * u) •
        ∫ v in (0 : ℝ)..u, Real.exp (lam * v) • (L v ω - L 0 ω)) (uIcc 0 t) :=
    (by fun_prop : Continuous fun u ↦ Real.exp (-lam * u)).continuousOn.smul
      (intervalIntegral.continuousOn_primitive_interval hg_int)
  have hi_conv : IntervalIntegrable
      (fun u ↦ lam • ∫ v in (0 : ℝ)..u, Real.exp (-lam * (u - v)) • (L (0 + v) ω - L 0 ω))
      volume 0 t := by
    have hcongr : ∀ u, (∫ v in (0 : ℝ)..u, Real.exp (-lam * (u - v)) • (L (0 + v) ω - L 0 ω)) =
        Real.exp (-lam * u) • ∫ v in (0 : ℝ)..u, Real.exp (lam * v) • (L v ω - L 0 ω) := fun u ↦ by
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun v _ ↦ by
        rw [zero_add, smul_smul, ← Real.exp_add]; congr 2; ring
    simp_rw [hcongr]; exact (hconv_cont.const_smul lam).intervalIntegrable
  simpa [levyOUProcess_apply, levyOUInnovation_apply, add_sub_assoc] using
    (hi_y0.add hi_L).sub hi_conv

/-- Pathwise strong integral equation for `levyOUProcess`: when `L` is càdlàg on `[0, ∞)` with
`L 0 ω = 0`, `Y t = Y₀ - lam • ∫ u in 0..t, Y u + L t` for all `t ≥ 0`. -/
theorem levyOUProcess_integral_eq [CompleteSpace E] (lam : ℝ) (Y₀ : Ω → E)
    {L : ℝ → Ω → E} {ω : Ω} (hL : IsCadlag (fun r : ℝ≥0 ↦ L r ω)) (hL0 : L 0 ω = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    levyOUProcess lam Y₀ L t ω =
      Y₀ ω - lam • (∫ u in (0 : ℝ)..t, levyOUProcess lam Y₀ L u ω) + L t ω := by
  have hi_y0 : IntervalIntegrable (fun u ↦ Real.exp (-lam * u) • Y₀ ω) volume 0 t :=
    ((by fun_prop : Continuous fun u ↦ Real.exp (-lam * u)).smul
      continuous_const).intervalIntegrable 0 t
  have hi_L : IntervalIntegrable (fun u ↦ L u ω) volume 0 t := by
    simpa [hL0] using isCadlag_integrableOn_shift (fun u ↦ L u ω) hL le_rfl le_rfl ht
      (continuous_const (y := (1 : ℝ))) (L 0 ω)
  let F : ℝ → ℝ → E := fun u v ↦
    {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ Real.exp (-lam * (p.1 - p.2)) • L p.2 ω) (u, v)
  have hF_int : IntegrableOn F.uncurry (uIoc 0 t ×ˢ uIoc 0 t) volume := by
    rw [uIoc_of_le ht]
    refine IntegrableOn.mono_set ?_ (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Icc 0 t ×ˢ Icc 0 t) =
        (volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)) := by
      rw [Measure.prod_restrict]; rfl
    rw [IntegrableOn, hprod_eq]
    have h2 : Integrable (fun p : ℝ × ℝ ↦ L p.2 ω)
        ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t))) := by
      simpa [one_smul] using
        (integrableOn_const (μ := (volume : Measure ℝ)) (s := Icc 0 t) (C := (1 : ℝ))
          (by simp)).smul_prod (isCadlag_integrableOn_Icc (f := fun r ↦ L r ω) hL ht)
    have hexp_cont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-lam * (p.1 - p.2))) := by fun_prop
    obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := t)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := t))).exists_bound_of_continuousOn hexp_cont.continuousOn
    refine (Integrable.mono' (h2.norm.const_mul K)
      (hexp_cont.aestronglyMeasurable.smul h2.aestronglyMeasurable) ?_).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
    rw [← hprod_eq, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    exact Eventually.of_forall fun p hp ↦ by
      change ‖Real.exp (-lam * (p.1 - p.2)) • L p.2 ω‖ ≤ K * ‖L p.2 ω‖
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hK p hp) (norm_nonneg _)
  have hF_lhs : ∀ u ∈ Ioc 0 t, (∫ v in (0 : ℝ)..t, F u v) =
      ∫ v in (0 : ℝ)..u, Real.exp (-lam * (u - v)) • L v ω := fun u hu ↦ by
    have hia : IntervalIntegrable (F u) volume 0 u := by
      refine (isCadlag_integrableOn_shift (fun r ↦ L r ω) hL le_rfl le_rfl hu.1.le
        (by fun_prop : Continuous fun v ↦ Real.exp (-lam * (u - v))) (L 0 ω)).congr fun v hv ↦ ?_
      rw [uIoc_of_le hu.1.le] at hv
      have hmem : (u, v) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} := hv.2
      simp [F, hL0, Set.indicator_of_mem hmem]
    have hib : IntervalIntegrable (F u) volume u t :=
      intervalIntegrable_const.congr fun v hv ↦ by
        rw [uIoc_of_le hu.2] at hv
        have hnot : (u, v) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} := not_le.mpr hv.1
        exact (Set.indicator_of_notMem hnot _).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hia hib,
      intervalIntegral.integral_of_le hu.2,
      setIntegral_eq_zero_of_forall_eq_zero (fun v (hv : v ∈ Ioc u t) ↦
        Set.indicator_of_notMem (show (u, v) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from not_le.mpr hv.1) _),
      add_zero]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hu.1.le]
    exact Eventually.of_forall fun v hv ↦
      Set.indicator_of_mem (show (u, v) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hv.2) _
  have hF_rhs : ∀ v ∈ Ioc 0 t, (∫ u in (0 : ℝ)..t, F u v) =
      (∫ u in v..t, Real.exp (-lam * (u - v))) • L v ω := fun v hv ↦ by
    have hae0_mem : ∀ᵐ u, u ∈ Ioc 0 v → F u v = 0 := by
      filter_upwards [ae_ne_singleton v] with u huv hu
      exact Set.indicator_of_notMem
        (show (u, v) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from not_le.mpr (lt_of_le_of_ne hu.2 huv)) _
    have hia : IntervalIntegrable (fun u ↦ F u v) volume 0 v :=
      (intervalIntegrable_const (c := (0 : E))).congr_ae <| by
        rw [uIoc_of_le hv.1.le]
        exact EventuallyEq.symm ((ae_restrict_iff' measurableSet_Ioc).mpr hae0_mem)
    have hib : IntervalIntegrable (fun u ↦ F u v) volume v t :=
      (((by fun_prop : Continuous fun u ↦ Real.exp (-lam * (u - v))).smul
        (continuous_const (y := L v ω))).intervalIntegrable v t).congr fun u hu ↦ by
          rw [uIoc_of_le hv.2] at hu
          dsimp only [F]
          rw [Set.indicator_of_mem (show (u, v) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hu.1.le)]
          rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hia hib,
      intervalIntegral.integral_of_le hv.1.le, setIntegral_eq_zero_of_ae_eq_zero hae0_mem,
      zero_add, ← intervalIntegral.integral_smul_const]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hv.2]
    exact Eventually.of_forall fun u hu ↦
      Set.indicator_of_mem (show (u, v) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hu.1.le) _
  have hswap1 : (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, F u v) =
      ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..u, Real.exp (-lam * (u - v)) • L v ω :=
    intervalIntegral.integral_congr_ae (by rw [uIoc_of_le ht]; exact Eventually.of_forall hF_lhs)
  have hswap2 : (∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, F u v) =
      ∫ v in (0 : ℝ)..t, (∫ u in v..t, Real.exp (-lam * (u - v))) • L v ω :=
    intervalIntegral.integral_congr_ae (by rw [uIoc_of_le ht]; exact Eventually.of_forall hF_rhs)
  have hswap : (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..u, Real.exp (-lam * (u - v)) • L v ω) =
      ∫ v in (0 : ℝ)..t, (∫ u in v..t, Real.exp (-lam * (u - v))) • L v ω := by
    rw [← hswap1, ← hswap2]; exact intervalIntegral_intervalIntegral_swap hF_int
  have hexp_y0 : lam * ∫ u in (0 : ℝ)..t, Real.exp (-lam * u) = 1 - Real.exp (-lam * t) := by
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ u ∈ uIcc 0 t,
        HasDerivAt (fun u ↦ -Real.exp (-lam * u)) (lam * Real.exp (-lam * u)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun u ↦ -lam * u) (-lam * 1) u := (hasDerivAt_id u).const_mul (-lam)
      convert h1.exp.neg using 1; ring
    simpa [sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 t)
  have hexp_inner : ∀ v : ℝ, lam * (lam * ∫ u in v..t, Real.exp (-lam * (u - v))) =
      lam * (1 - Real.exp (-lam * (t - v))) := fun v ↦ by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hd : ∀ u ∈ uIcc v t, HasDerivAt (fun u ↦ -lam * Real.exp (-lam * (u - v)))
        (lam * (lam * Real.exp (-lam * (u - v)))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun u ↦ -lam * (u - v)) (-lam * (1 - 0)) u :=
        ((hasDerivAt_id u).sub (hasDerivAt_const u v)).const_mul (-lam)
      convert h1.exp.const_mul (-lam) using 1; ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable v t)
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at heq; linarith
  have hi_conv : IntervalIntegrable
      (fun u ↦ lam • ∫ v in (0 : ℝ)..u, Real.exp (-lam * (u - v)) • L v ω) volume 0 t :=
    ((((intervalIntegrable_levyOUProcess lam Y₀ hL ht).sub hi_y0).sub hi_L).neg).congr fun u _ ↦ by
      simp [levyOUProcess_apply, levyOUInnovation_apply, hL0]
  have htotal : lam • (∫ u in (0 : ℝ)..t, levyOUProcess lam Y₀ L u ω) =
      (1 - Real.exp (-lam * t)) • Y₀ ω +
        lam • ∫ v in (0 : ℝ)..t, Real.exp (-lam * (t - v)) • L v ω := by
    have hrew : (∫ u in (0 : ℝ)..t, levyOUProcess lam Y₀ L u ω) =
        ((∫ u in (0 : ℝ)..t, Real.exp (-lam * u) • Y₀ ω) + ∫ u in (0 : ℝ)..t, L u ω) -
          ∫ u in (0 : ℝ)..t, lam • ∫ v in (0 : ℝ)..u, Real.exp (-lam * (u - v)) • L v ω := by
      rw [← intervalIntegral.integral_add hi_y0 hi_L,
        ← intervalIntegral.integral_sub (hi_y0.add hi_L) hi_conv]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        simp [levyOUProcess_apply, levyOUInnovation_apply, hL0, add_sub_assoc]
    have hi_expL : IntervalIntegrable (fun v ↦ Real.exp (-lam * (t - v)) • L v ω) volume 0 t := by
      simpa [hL0] using isCadlag_integrableOn_shift (fun r ↦ L r ω) hL le_rfl le_rfl ht
        (by fun_prop : Continuous fun v ↦ Real.exp (-lam * (t - v))) (L 0 ω)
    have hdiff : (lam * lam) •
        (∫ v in (0 : ℝ)..t, (∫ u in v..t, Real.exp (-lam * (u - v))) • L v ω) =
        lam • (∫ v in (0 : ℝ)..t, L v ω) -
          lam • ∫ v in (0 : ℝ)..t, Real.exp (-lam * (t - v)) • L v ω := by
      have hi1 : IntervalIntegrable (fun u ↦ lam • L u ω) volume 0 t := hi_L.smul lam
      have hi2 : IntervalIntegrable (fun v ↦ lam • Real.exp (-lam * (t - v)) • L v ω)
          volume 0 t := hi_expL.smul lam
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun v _ ↦ by
        rw [smul_smul, mul_assoc, hexp_inner v, mul_sub, mul_one, sub_smul, smul_smul]
    rw [hrew, smul_sub, smul_add, intervalIntegral.integral_smul_const, smul_smul, hexp_y0,
      intervalIntegral.integral_smul, smul_smul, hswap, hdiff]
    abel
  rw [htotal, levyOUProcess_apply, levyOUInnovation_apply]
  simp only [zero_add, hL0, sub_zero, sub_smul, one_smul]; abel

/-- Pathwise uniqueness for the strong Ornstein–Uhlenbeck integral equation among locally
integrable trajectories on `[0, ∞)`. -/
theorem eq_levyOUProcess_of_integral_eq [CompleteSpace E] (lam : ℝ) (Y₀ : Ω → E)
    {L : ℝ → Ω → E} {ω : Ω} (hL : IsCadlag (fun r : ℝ≥0 ↦ L r ω)) (hL0 : L 0 ω = 0)
    {Y : ℝ → E} (hY_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable Y volume 0 t)
    (hY_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → Y t = Y₀ ω - lam • (∫ u in (0 : ℝ)..t, Y u) + L t ω)
    {t : ℝ} (ht : 0 ≤ t) :
    Y t = levyOUProcess lam Y₀ L t ω := by
  let Z : ℝ → E := (Ici (0 : ℝ)).indicator fun u ↦ Y u - levyOUProcess lam Y₀ L u ω
  have hZ_int0 : ∀ b : ℝ, IntervalIntegrable Z volume 0 b := fun b ↦
    (le_total 0 b).elim
      (fun hb ↦ ((hY_int hb).sub (intervalIntegrable_levyOUProcess lam Y₀ hL hb)).congr fun u hu ↦
        by
          rw [uIoc_of_le hb] at hu
          dsimp only [Z]
          rw [Set.indicator_of_mem (mem_Ici.mpr (le_of_lt hu.1))])
      (fun hb ↦ (intervalIntegrable_const (c := (0 : E))).congr_ae <| by
        rw [uIoc_of_ge hb]
        have hae : ∀ᵐ u ∂volume.restrict (Ioc b 0), (0 : E) = Z u := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [ae_ne_singleton 0] with u hu0 hu
          exact (Set.indicator_of_notMem (fun hmem : u ∈ Ici (0 : ℝ) ↦
            hu0 (le_antisymm hu.2 hmem)) _).symm
        exact hae)
  let G : ℝ → E := fun u ↦ ∫ s in (0 : ℝ)..u, Z s
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b ↦ (hZ_int0 a).symm.trans (hZ_int0 b)) 0
  have hZ_eq : ∀ u : ℝ, Z u = -(lam • G u) := fun u ↦ by
    by_cases hu : 0 ≤ u
    · have hint_eq : G u = (∫ s in (0 : ℝ)..u, Y s) -
          ∫ s in (0 : ℝ)..u, levyOUProcess lam Y₀ L s ω := by
        rw [← intervalIntegral.integral_sub (hY_int hu)
          (intervalIntegrable_levyOUProcess lam Y₀ hL hu)]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hu] at hs; exact Set.indicator_of_mem (mem_Ici.mpr hs.1) _
      rw [show Z u = Y u - levyOUProcess lam Y₀ L u ω from Set.indicator_of_mem (mem_Ici.mpr hu) _,
        hY_eq hu, levyOUProcess_integral_eq lam Y₀ hL hL0 hu, hint_eq, smul_sub]; abel
    · have hGu : G u = 0 := by
        dsimp only [G]
        rw [intervalIntegral.integral_of_ge (not_le.mp hu).le, neg_eq_zero]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_ne_singleton 0] with s hs0 hs
        exact Set.indicator_of_notMem (fun hmem : s ∈ Ici (0 : ℝ) ↦ hs0 (le_antisymm hs.2 hmem)) _
      rw [show Z u = 0 from Set.indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu) _,
        hGu, smul_zero, neg_zero]
  have hZ_cont : Continuous Z :=
    (funext hZ_eq : Z = fun u ↦ -(lam • G u)) ▸ (hG_cont.const_smul lam).neg
  let H : ℝ → E := fun u ↦ Real.exp (lam * u) • G u
  have hH_deriv : ∀ u : ℝ, HasDerivAt H 0 u := fun u ↦ by
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul lam).exp
    have hd := hd_exp.smul (hZ_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
    have hzero : Real.exp (lam * u) • Z u + (lam * Real.exp (lam * u)) • G u = 0 := by
      rw [hZ_eq u, smul_neg, smul_smul, mul_comm (Real.exp (lam * u)) lam, neg_add_cancel]
    rwa [hzero] at hd
  have hH_zero : H t = 0 := by
    simpa [H, G] using is_const_of_deriv_eq_zero (fun u ↦ (hH_deriv u).differentiableAt)
      (fun u ↦ (hH_deriv u).deriv) t 0
  have hGt : G t = 0 := (smul_eq_zero.mp hH_zero).resolve_left (Real.exp_ne_zero _)
  have h1 := hZ_eq t
  rw [show Z t = Y t - levyOUProcess lam Y₀ L t ω from Set.indicator_of_mem (mem_Ici.mpr ht) _,
    hGt, smul_zero, neg_zero] at h1
  exact sub_eq_zero.mp h1

end PathwiseOU

end ProbabilityTheory
