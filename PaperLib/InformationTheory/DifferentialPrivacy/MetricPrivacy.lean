module

public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Normalized Total Variation Distance and Metric Privacy

This module develops normalized total variation distance (`MeasureTheory.normTvDist`) on general
measurable spaces alongside general metric privacy (`InformationTheory.IsApproxMetricPrivate`,
randomized mechanisms whose input domain carries an arbitrary distance or pseudometric:

1. **Normalized total variation distance (`MeasureTheory.normTvDist`)**: half of Mathlib's
   signed-measure total variation distance `MeasureTheory.tvDist`, taking values in $[0, 1]$ on
   probability measures. We establish its pseudometric properties, supremum characterization
   $\sup_{A \in \Sigma} |\mu(A) - \nu(A)|$ for finite measures of equal total mass (and in
   particular probability measures), countable-space singleton $\frac{1}{2}\ell_1$ formula and
   agreement with `ProbabilityTheory.finTvDist`, measurable pushforward contraction (data-processing
   inequality) for `etvDist`, `tvDist`, and `normTvDist`, invariance under measurable equivalences,
   and sharp normalized Hamming sensitivity
   $\mathrm{normTvDist}(\mu_x, \mu_{x'}) \le d_H(x, x') / |\kappa|$ for empirical finite and
   probability measures (`TauCeti.Probability.empiricalFiniteMeasure` and
   `TauCeti.Probability.empiricalMeasureOfFintype`).
2. **General metric privacy (`InformationTheory.IsApproxMetricPrivate`,
   `InformationTheory.IsSeedApproxMetricPrivate`)**: $(\alpha, \beta)$-metric privacy with
   respect to an arbitrary real-valued dissimilarity $d : X \to X \to \mathbb{R}$
   `PseudoMetricSpace`), with monotonicity, measurable post-processing invariance, probability
   mixture (`Measure.bind`) and product (`Measure.prod`) composition, pullback along Lipschitz and
   coarse-sensitivity maps, exact equivalence between metric privacy under `hammingDist` and
   classical differential privacy (`isApproxMetricPrivate_hammingDist_iff_isDifferentiallyPrivate`),
   reduction from normalized total variation metric privacy on `ProbabilityMeasure α` to classical
   $n$-sample differential privacy via `empiricalMeasureOfFintype`, scalar and vector metric-private
   Laplace mechanisms, and `[Nontrivial]` positive and negative sharpness witnesses.

## Main declarations

- `MeasureTheory.normTvDist`, `MeasureTheory.normTvDist_def`, `MeasureTheory.normTvDist_apply`,
  `MeasureTheory.two_mul_normTvDist`, `MeasureTheory.abs_measureReal_sub_le_normTvDist_of_univ_eq`,
  `MeasureTheory.normTvDist_eq_iSup_abs_sub_of_univ_eq`,
  `MeasureTheory.normTvDist_eq_iSup_abs_sub`, `MeasureTheory.normTvDist_le_iff_of_univ_eq`,
  `MeasureTheory.normTvDist_le_one`, `MeasureTheory.normTvDist_dirac_left`,
  `MeasureTheory.normTvDist_dirac_dirac_of_ne`: normalized total variation distance, event-supremum
  characterization, and point-mass evaluations.
- `MeasureTheory.normTvDist_eq_half_tsum_abs_singleton`,
  `MeasureTheory.normTvDist_eq_finTvDist_singleton`, `MeasureTheory.normTvDist_map_le`,
  `MeasureTheory.normTvDist_map_measurableEquiv`: countable $\frac{1}{2}\ell_1$ formula, pushforward
  contraction, and measurable-equivalence invariance.
- `MeasureTheory.normTvDist_empiricalFiniteMeasure_le`,
  `MeasureTheory.normTvDist_empiricalMeasureOfFintype_le`: empirical-measure normalized Hamming
  total variation bounds.
- `InformationTheory.IsApproxMetricPrivate`, `InformationTheory.IsSeedApproxMetricPrivate`,
  with `mono_left`, `mono_right`, `map`, `isApproxMetricPrivate_bind_const`, `prod`,
  `comp_le`, and `comp_lipschitzWith`: general metric privacy and seed-based metric privacy
  closed under post-processing, mixtures, products, and Lipschitz pullbacks.
  metric privacy with closure under post-processing, mixtures, products, and Lipschitz pullbacks.
- `InformationTheory.isApproxMetricPrivate_hammingDist_iff_isDifferentiallyPrivate`,
  `InformationTheory.isSeedApproxMetricPrivate_hammingDist_iff_isSeedDifferentiallyPrivate`,
  `InformationTheory.IsApproxMetricPrivate.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype`,
  `InformationTheory.IsSeedApproxMetricPrivate.isSeedDifferentiallyPrivate_comp_empiricalMeasure`:
  equivalence of Hamming metric privacy with differential privacy and empirical-measure pullback
  from normalized TV metric privacy to differential privacy.
- `InformationTheory.isApproxMetricPrivate_laplaceScalar`,
  `InformationTheory.isApproxMetricPrivate_laplaceMechanism`,
  `InformationTheory.isApproxMetricPrivate_laplaceScalar_id`,
  `InformationTheory.not_isApproxMetricPrivate_laplaceScalar_id_half`: metric-private Laplace
  mechanisms and `[Nontrivial]` positive and negative sharpness witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Normalized total variation distance -/

namespace MeasureTheory

section NormTvDist

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν ξ : Measure α}

/-- Normalized total variation distance $\frac{1}{2}\,\mathrm{tvDist}(\mu, \nu)$ between two
measures $\mu, \nu$ on a measurable space $\alpha$. On probability measures this takes values in
$[0, 1]$ and equals $\sup_{A \in \Sigma_\alpha} |\mu(A) - \nu(A)|$; if either measure is infinite,
it takes Mathlib's totalized default $0$. -/
@[expose] noncomputable def normTvDist (μ ν : Measure α) : ℝ :=
  (1 / 2 : ℝ) * tvDist μ ν

/-- Unfolding formula for `MeasureTheory.normTvDist`. -/
lemma normTvDist_def :
    normTvDist (α := α) = fun μ ν ↦ (1 / 2 : ℝ) * tvDist μ ν :=
  rfl

/-- Evaluation formula for `MeasureTheory.normTvDist`. -/
@[grind =]
lemma normTvDist_apply (μ ν : Measure α) :
    normTvDist μ ν = (1 / 2 : ℝ) * tvDist μ ν :=
  rfl

/-- Mathlib's signed-measure total variation distance `tvDist` is twice `normTvDist`. -/
lemma two_mul_normTvDist (μ ν : Measure α) :
    2 * normTvDist μ ν = tvDist μ ν := by
  rw [normTvDist_apply]
  ring

/-- Normalized total variation distance is nonnegative. -/
@[simp]
lemma normTvDist_nonneg : 0 ≤ normTvDist μ ν :=
  mul_nonneg (by norm_num) tvDist_nonneg

/-- Normalized total variation distance vanishes on the diagonal. -/
@[simp]
lemma normTvDist_self (μ : Measure α) : normTvDist μ μ = 0 := by
  simp [normTvDist_apply]

/-- Normalized total variation distance is symmetric. -/
lemma normTvDist_comm (μ ν : Measure α) : normTvDist μ ν = normTvDist ν μ := by
  rw [normTvDist_apply, normTvDist_apply, tvDist_comm]

/-- Triangle inequality for `MeasureTheory.normTvDist` when the intermediate measure is finite. -/
lemma normTvDist_triangle (μ ν ξ : Measure α) [IsFiniteMeasure ν] :
    normTvDist μ ξ ≤ normTvDist μ ν + normTvDist ν ξ := by
  rw [normTvDist_apply, normTvDist_apply, normTvDist_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (tvDist_triangle μ ν ξ) (by norm_num)

/-- Between finite measures, `normTvDist` vanishes if and only if the measures are equal. -/
@[simp]
lemma normTvDist_eq_zero_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    normTvDist μ ν = 0 ↔ μ = ν := by
  rw [normTvDist_apply, mul_eq_zero]
  simp

/-- If one of the measures is not finite, `normTvDist` evaluates to $0$. -/
lemma normTvDist_of_not_isFiniteMeasure (h : ¬ (IsFiniteMeasure μ ∧ IsFiniteMeasure ν)) :
    normTvDist μ ν = 0 := by
  rw [normTvDist_apply, tvDist_of_not_isFiniteMeasure h, mul_zero]

/-- For a finite measure $\mu$ and a measure $\nu$ of the same total mass, every measurable event
$s$ satisfies $|\mu.\mathrm{real}(s) - \nu.\mathrm{real}(s)| \le \mathrm{normTvDist}(\mu, \nu)$. -/
theorem abs_measureReal_sub_le_normTvDist_of_univ_eq [IsFiniteMeasure μ]
    (h : μ univ = ν univ) {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ normTvDist μ ν := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have hc : normTvDist μ ν ≥ 0 := normTvDist_nonneg
  have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal (normTvDist μ ν) := by
    rw [← ofReal_tvDist μ ν, ← two_mul_normTvDist, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  have hle := (etvDist_le_two_mul_iff h).mp hetv
  have hle_symm : etvDist ν μ ≤ 2 * ENNReal.ofReal (normTvDist μ ν) := by
    rwa [etvDist_comm]
  have hle' := (etvDist_le_two_mul_iff h.symm).mp hle_symm
  have h1 : μ.real s ≤ ν.real s + normTvDist μ ν := by
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν s, ENNReal.ofReal_ne_top⟩) (hle s hs)
    rwa [ENNReal.toReal_add (measure_ne_top ν s) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] at hr
  have h2 : ν.real s ≤ μ.real s + normTvDist μ ν := by
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, ENNReal.ofReal_ne_top⟩) (hle' s hs)
    rwa [ENNReal.toReal_add (measure_ne_top μ s) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] at hr
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- For probability measures $\mu$ and $\nu$, every measurable event $s$ satisfies
$|\mu.\mathrm{real}(s) - \nu.\mathrm{real}(s)| \le \mathrm{normTvDist}(\mu, \nu)$. -/
theorem abs_measureReal_sub_le_normTvDist [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ normTvDist μ ν :=
  abs_measureReal_sub_le_normTvDist_of_univ_eq (by simp) hs

/-- Eventwise upper bound for `normTvDist` between finite measures of equal total mass: if
$c \ge 0$ and $\mu.\mathrm{real}(A) \le \nu.\mathrm{real}(A) + c$ for every measurable $A$, then
$\mathrm{normTvDist}(\mu, \nu) \le c$. -/
theorem normTvDist_le_of_forall_le_add_of_univ_eq [IsFiniteMeasure μ] (h : μ univ = ν univ)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ A, MeasurableSet A → μ.real A ≤ ν.real A + c) :
    normTvDist μ ν ≤ c := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
    rw [etvDist_le_two_mul_iff h]
    intro A hA
    have hof := ENNReal.ofReal_le_ofReal (hle A hA)
    rwa [ofReal_measureReal, ENNReal.ofReal_add measureReal_nonneg hc, ofReal_measureReal] at hof
  have htop : (2 : ℝ≥0∞) * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have htv : tvDist μ ν ≤ 2 * c := by
    calc
      tvDist μ ν = (etvDist μ ν).toReal := rfl
      _ ≤ (2 * ENNReal.ofReal c).toReal := ENNReal.toReal_mono htop hetv
      _ = 2 * c := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hc]
  rw [normTvDist_apply]
  linarith

/-- Eventwise characterization of `normTvDist μ ν ≤ c` ($c \ge 0$) for finite measures of equal
total mass. -/
theorem normTvDist_le_iff_of_univ_eq [IsFiniteMeasure μ] (h : μ univ = ν univ)
    {c : ℝ} (hc : 0 ≤ c) :
    normTvDist μ ν ≤ c ↔ ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ c := by
  refine ⟨fun hle A hA ↦ (abs_measureReal_sub_le_normTvDist_of_univ_eq h hA).trans hle, fun hA ↦ ?_⟩
  refine normTvDist_le_of_forall_le_add_of_univ_eq h hc fun A hmA ↦ ?_
  linarith [(abs_sub_le_iff.mp (hA A hmA)).1]

/-- Eventwise characterization of `normTvDist μ ν ≤ c` ($c \ge 0$) for probability measures. -/
theorem normTvDist_le_iff [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) :
    normTvDist μ ν ≤ c ↔ ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ c :=
  normTvDist_le_iff_of_univ_eq (by simp) hc

/-- For finite measures $\mu, \nu$ of equal total mass, `normTvDist μ ν` is the supremum of
$\mu.\mathrm{real}(A) - \nu.\mathrm{real}(A)$ over all measurable sets $A$. -/
theorem normTvDist_eq_iSup_sub_of_univ_eq [IsFiniteMeasure μ] (h : μ univ = ν univ) :
    normTvDist μ ν = ⨆ (A : Set α) (_ : MeasurableSet A), (μ.real A - ν.real A) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have hbdd :
      BddAbove (range fun A : {A : Set α // MeasurableSet A} ↦ μ.real A.val - ν.real A.val) := by
    refine ⟨normTvDist μ ν, ?_⟩
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    exact (le_abs_self _).trans (abs_measureReal_sub_le_normTvDist_of_univ_eq h hA)
  have h0 : 0 ≤ ⨆ A : {A : Set α // MeasurableSet A}, (μ.real A.val - ν.real A.val) := by
    have hempty := le_ciSup hbdd ⟨∅, MeasurableSet.empty⟩
    simpa using hempty
  rw [cbiSup_eq_ciSup_subtype hbdd (by simpa [Real.sSup_empty] using h0)]
  apply le_antisymm
  · refine normTvDist_le_of_forall_le_add_of_univ_eq h h0 fun A hA ↦ ?_
    have hle := le_ciSup hbdd ⟨A, hA⟩
    linarith
  · refine ciSup_le fun ⟨A, hA⟩ ↦ ?_
    exact (le_abs_self _).trans (abs_measureReal_sub_le_normTvDist_of_univ_eq h hA)

/-- For finite measures $\mu, \nu$ of equal total mass, `normTvDist μ ν` equals
$\sup_{A \in \Sigma_\alpha} |\mu.\mathrm{real}(A) - \nu.\mathrm{real}(A)|$. -/
theorem normTvDist_eq_iSup_abs_sub_of_univ_eq [IsFiniteMeasure μ] (h : μ univ = ν univ) :
    normTvDist μ ν = ⨆ (A : Set α) (_ : MeasurableSet A), |μ.real A - ν.real A| := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have hbdd :
      BddAbove (range fun A : {A : Set α // MeasurableSet A} ↦ |μ.real A.val - ν.real A.val|) := by
    refine ⟨normTvDist μ ν, ?_⟩
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    exact abs_measureReal_sub_le_normTvDist_of_univ_eq h hA
  have h0 : 0 ≤ ⨆ A : {A : Set α // MeasurableSet A}, |μ.real A.val - ν.real A.val| := by
    have hempty := le_ciSup hbdd ⟨∅, MeasurableSet.empty⟩
    simpa using hempty
  rw [cbiSup_eq_ciSup_subtype hbdd (by simpa [Real.sSup_empty] using h0)]
  apply le_antisymm
  · refine (normTvDist_le_iff_of_univ_eq h h0).mpr fun A hA ↦ ?_
    exact le_ciSup hbdd ⟨A, hA⟩
  · refine ciSup_le fun ⟨A, hA⟩ ↦ abs_measureReal_sub_le_normTvDist_of_univ_eq h hA

/-- For probability measures $\mu$ and $\nu$, `normTvDist μ ν` equals
$\sup_{A \in \Sigma_\alpha} |\mu.\mathrm{real}(A) - \nu.\mathrm{real}(A)|$. -/
theorem normTvDist_eq_iSup_abs_sub [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    normTvDist μ ν = ⨆ (A : Set α) (_ : MeasurableSet A), |μ.real A - ν.real A| :=
  normTvDist_eq_iSup_abs_sub_of_univ_eq (by simp)

/-- Between probability measures, `normTvDist` is at most $1$. -/
lemma normTvDist_le_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    normTvDist μ ν ≤ 1 := by
  have h := tvDist_le_add (μ := μ) (ν := ν)
  rw [probReal_univ, probReal_univ] at h
  rw [normTvDist_apply]
  linarith

/-- Normalized total variation distance from a Dirac mass $\delta_x$ to a probability measure $\nu$
equals $1 - \nu.\mathrm{real}(\{x\})$. -/
@[simp]
theorem normTvDist_dirac_left (x : α) [IsProbabilityMeasure ν] :
    normTvDist (Measure.dirac x) ν = 1 - ν.real {x} := by
  rw [normTvDist_apply, tvDist_dirac_left]
  ring

/-- Normalized total variation distance between distinct Dirac masses on a space with measurable
singletons is $1$. -/
lemma normTvDist_dirac_dirac_of_ne [MeasurableSingletonClass α] {x y : α} (hxy : x ≠ y) :
    normTvDist (Measure.dirac x) (Measure.dirac y) = 1 := by
  rw [normTvDist_dirac_left, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_of_notMem (by simpa [eq_comm] using hxy)]
  simp

/-- On a countable measurable space with measurable singletons, `normTvDist` between finite measures
is half the $\ell_1$ norm of their singleton mass differences. -/
theorem normTvDist_eq_half_tsum_abs_singleton [Countable α] [MeasurableSingletonClass α]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    normTvDist μ ν = (1 / 2 : ℝ) * ∑' x, |μ.real {x} - ν.real {x}| := by
  rw [normTvDist_apply, tvDist_eq_tsum_abs_singleton]

/-- On a finite measurable space with measurable singletons, `normTvDist` between finite measures
agrees with `ProbabilityTheory.finTvDist` on their real singleton mass functions. -/
theorem normTvDist_eq_finTvDist_singleton [Fintype α] [MeasurableSingletonClass α]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    normTvDist μ ν = finTvDist (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by
  rw [normTvDist_eq_half_tsum_abs_singleton, tsum_fintype, finTvDist_apply]

private lemma etvDist_map_le {f : α → β} (hf : Measurable f) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  have := Measure.isFiniteMeasure_map μ f
  have := Measure.isFiniteMeasure_map ν f
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
  refine add_le_add (iSup₂_le fun A hA ↦ ?_) (iSup₂_le fun A hA ↦ ?_)
  · rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ μ B - ν B) (f ⁻¹' A) (hf hA)
  · rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ ν B - μ B) (f ⁻¹' A) (hf hA)

private lemma tvDist_map_le {f : α → β} (hf : Measurable f) (μ ν : Measure α) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  by_cases h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := h
    exact ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_map_le hf μ ν)
  · have hmap : ¬ (IsFiniteMeasure (μ.map f) ∧ IsFiniteMeasure (ν.map f)) := by
      rintro ⟨hμf, hνf⟩
      refine h ⟨⟨?_⟩, ⟨?_⟩⟩
      · have hu := measure_lt_top (μ.map f) univ
        rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ] at hu
      · have hu := measure_lt_top (ν.map f) univ
        rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ] at hu
    rw [tvDist_of_not_isFiniteMeasure hmap, tvDist_of_not_isFiniteMeasure h]

/-- Data-processing contraction for `normTvDist` under a measurable map. -/
theorem normTvDist_map_le {f : α → β} (hf : Measurable f) (μ ν : Measure α) :
    normTvDist (μ.map f) (ν.map f) ≤ normTvDist μ ν :=
  mul_le_mul_of_nonneg_left (tvDist_map_le hf μ ν) (by norm_num)

private lemma tvDist_map_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α) :
    tvDist (μ.map e) (ν.map e) = tvDist μ ν := by
  refine le_antisymm (tvDist_map_le e.measurable μ ν) ?_
  calc
    tvDist μ ν = tvDist ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
      rw [Measure.map_map e.symm.measurable e.measurable,
        Measure.map_map e.symm.measurable e.measurable]
      simp
    _ ≤ tvDist (μ.map e) (ν.map e) := tvDist_map_le e.symm.measurable (μ.map e) (ν.map e)

/-- Pushforward along a measurable equivalence preserves `normTvDist`. -/
@[simp]
theorem normTvDist_map_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α) :
    normTvDist (μ.map e) (ν.map e) = normTvDist μ ν := by
  rw [normTvDist_apply, normTvDist_apply, tvDist_map_measurableEquiv]

/-- Normalized Hamming sensitivity of empirical finite measures: for any finite index type $\kappa$
and samples $x, x' : \kappa \to \alpha$, the normalized total variation distance between their
empirical finite measures is at most $d_H(x, x') / |\kappa|$ (with $0 / 0 = 0$ when $\kappa$ is
empty, matching `empiricalFiniteMeasure` vanishing on empty families). -/
theorem normTvDist_empiricalFiniteMeasure_le {κ : Type*} [Fintype κ] [DecidableEq α]
    (x x' : κ → α) :
    normTvDist (empiricalFiniteMeasure x : Measure α)
      (empiricalFiniteMeasure x' : Measure α) ≤
      (hammingDist x x' : ℝ) / (Fintype.card κ : ℝ) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [Subsingleton.elim x x']
  · have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv_nonneg : 0 ≤ (hammingDist x x' : ℝ) / (Fintype.card κ : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hpos.le
    refine normTvDist_le_of_forall_le_add_of_univ_eq (by simp) hdiv_nonneg fun A hA ↦ ?_
    have hreal (y : κ → α) :
        (empiricalFiniteMeasure y : Measure α).real A =
          ((Fintype.card κ : ℝ)⁻¹) * ∑ i : κ, A.indicator (1 : α → ℝ) (y i) := by
      rw [Measure.real, empiricalFiniteMeasure_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_sum]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hy : y i ∈ A <;> simp [hy]
      · intro i _
        by_cases hy : y i ∈ A <;> simp [hy]
    rw [hreal x, hreal x', div_eq_inv_mul, ← mul_add]
    have hsum_le :
        (∑ i : κ, A.indicator (1 : α → ℝ) (x i)) ≤
          (∑ i : κ, A.indicator (1 : α → ℝ) (x' i)) + (hammingDist x x' : ℝ) := by
      have hcard : (hammingDist x x' : ℝ) =
          ∑ i : κ, if x i ≠ x' i then (1 : ℝ) else 0 := by
        rw [hammingDist, Finset.card_filter]
        push_cast
        rfl
      rw [hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hne : x i = x' i
      · simp [hne]
      · by_cases hx : x i ∈ A <;> by_cases hx' : x' i ∈ A <;> simp [hne, hx, hx']
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)

/-- Normalized Hamming sensitivity of empirical probability measures: for any nonempty finite index
type $\kappa$ and samples $x, x' : \kappa \to \alpha$,
$\mathrm{normTvDist}(\mu_x, \mu_{x'}) \le d_H(x, x') / |\kappa|$. -/
theorem normTvDist_empiricalMeasureOfFintype_le {κ : Type*} [Fintype κ] [Nonempty κ]
    [DecidableEq α] (x x' : κ → α) :
    normTvDist (empiricalMeasureOfFintype x : Measure α)
      (empiricalMeasureOfFintype x' : Measure α) ≤
      (hammingDist x x' : ℝ) / (Fintype.card κ : ℝ) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, toFiniteMeasure_empiricalMeasureOfFintype]
  exact normTvDist_empiricalFiniteMeasure_le x x'

end NormTvDist

end MeasureTheory

/-! ### General metric privacy and bridges to differential privacy -/

namespace InformationTheory

section MetricPrivacyDefs

variable {X R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]

/-- A measure-valued randomized mechanism $A : X \to \mathrm{Measure}\,Y$ is
$(\alpha, \beta)$-metrically private with respect to a real-valued dissimilarity
$d : X \to X \to \mathbb{R}$ if for all inputs $x, x' \in X$ its output distributions satisfy
$A(x) \approx_{\alpha\, d(x, x'),\, \beta} A(x')$. Setting $\beta = 0$ yields pure $\alpha$-metric
privacy $A(x)(S) \le \exp(\alpha\, d(x, x'))\, A(x')(S)$ on every measurable event $S \subseteq Y$.
-/
@[expose] def IsApproxMetricPrivate (d : X → X → ℝ) (A : X → Measure Y) (α β : ℝ) : Prop :=
  ∀ x x' : X, IsApproxIndistinguishable (α * d x x') β (A x) (A x')

/-- Unfolding formula for `InformationTheory.IsApproxMetricPrivate`. -/
lemma isApproxMetricPrivate_def (d : X → X → ℝ) (A : X → Measure Y) (α β : ℝ) :
    IsApproxMetricPrivate d A α β =
      (∀ x x' : X, IsApproxIndistinguishable (α * d x x') β (A x) (A x')) :=
  rfl

/-- Characterization of `InformationTheory.IsApproxMetricPrivate`. -/
@[simp, grind =]
lemma isApproxMetricPrivate_iff (d : X → X → ℝ) (A : X → Measure Y) (α β : ℝ) :
    IsApproxMetricPrivate d A α β ↔
      ∀ x x' : X, IsApproxIndistinguishable (α * d x x') β (A x) (A x') :=
  Iff.rfl

/-- A seed-based randomized mechanism $A : X \to R \to Y$ under seed measure $\mu_R$ is
$(\alpha, \beta)$-metrically private with respect to $d : X \to X \to \mathbb{R}$ if its induced
output-law map $x \mapsto (\mu_R)_*(A(x))$ satisfies
`IsApproxMetricPrivate d (fun x ↦ μR.map (A x)) α β`.
-/
@[expose] def IsSeedApproxMetricPrivate (d : X → X → ℝ) (A : X → R → Y) (μR : Measure R) (α β : ℝ) :
    Prop :=
  IsApproxMetricPrivate d (fun x ↦ μR.map (A x)) α β

/-- Unfolding formula for `InformationTheory.IsSeedApproxMetricPrivate`. -/
lemma isSeedApproxMetricPrivate_def (d : X → X → ℝ) (A : X → R → Y) (μR : Measure R) (α β : ℝ) :
    IsSeedApproxMetricPrivate d A μR α β = IsApproxMetricPrivate d (fun x ↦ μR.map (A x)) α β :=
  rfl

/-- Characterization of `InformationTheory.IsSeedApproxMetricPrivate`. -/
@[simp, grind =]
lemma isSeedApproxMetricPrivate_iff (d : X → X → ℝ) (A : X → R → Y) (μR : Measure R) (α β : ℝ) :
    IsSeedApproxMetricPrivate d A μR α β ↔ IsApproxMetricPrivate d (fun x ↦ μR.map (A x)) α β :=
  Iff.rfl

end MetricPrivacyDefs

section MetricPrivacyCalculus

variable {X X' R Y Y' : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace Y']

/-- Any input-independent finite-measure mechanism is $(0, 0)$-metrically private with respect to
every dissimilarity $d$. -/
lemma isApproxMetricPrivate_const (d : X → X → ℝ) (P : Measure Y) [IsFiniteMeasure P] :
    IsApproxMetricPrivate d (fun _ ↦ P) 0 0 := by
  intro x x'
  simp

/-- Any input-independent seed-based mechanism under a finite seed measure is $(0, 0)$-metrically
private with respect to every dissimilarity $d$. -/
lemma isSeedApproxMetricPrivate_const (d : X → X → ℝ) (f : R → Y) (μR : Measure R)
    [IsFiniteMeasure μR] :
    IsSeedApproxMetricPrivate d (fun _ r ↦ f r) μR 0 0 :=
  isApproxMetricPrivate_const d (μR.map f)

/-- Monotonicity of `IsApproxMetricPrivate` in the privacy parameters when $d \ge 0$ pointwise. -/
lemma IsApproxMetricPrivate.mono_right {d : X → X → ℝ} {A : X → Measure Y} {α₁ α₂ β₁ β₂ : ℝ}
    (h : IsApproxMetricPrivate d A α₁ β₁) (hd : ∀ x x', 0 ≤ d x x')
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    IsApproxMetricPrivate d A α₂ β₂ :=
  fun x x' ↦ (h x x').mono (mul_le_mul_of_nonneg_right hα (hd x x')) hβ

/-- Monotonicity of `IsApproxMetricPrivate` in the input dissimilarity when $\alpha \ge 0$. -/
lemma IsApproxMetricPrivate.mono_left {d₁ d₂ : X → X → ℝ} {A : X → Measure Y} {α β : ℝ}
    (h : IsApproxMetricPrivate d₁ A α β) (hα : 0 ≤ α) (hd : ∀ x x', d₁ x x' ≤ d₂ x x') :
    IsApproxMetricPrivate d₂ A α β :=
  fun x x' ↦ (h x x').mono (mul_le_mul_of_nonneg_left (hd x x') hα) le_rfl

/-- Scaling the dissimilarity by a constant $c$ trades off inversely with the privacy parameter:
`IsApproxMetricPrivate d A (α * c) β ↔ IsApproxMetricPrivate (fun x x' ↦ c * d x x') A α β`. -/
lemma isApproxMetricPrivate_mul_iff (d : X → X → ℝ) (A : X → Measure Y) (α c β : ℝ) :
    IsApproxMetricPrivate d A (α * c) β ↔ IsApproxMetricPrivate (fun x x' ↦ c * d x x') A α β := by
  simp only [isApproxMetricPrivate_iff, mul_assoc]

/-- Rescaling corollary: if $A$ is $(\alpha, \beta)$-metrically private under $d$ and
$d(x, x') \le c \cdot d'(x, x')$ with $\alpha \ge 0$, then $A$ is $(\alpha c, \beta)$-metrically
private under $d'$. -/
lemma IsApproxMetricPrivate.scale_dist {d d' : X → X → ℝ} {A : X → Measure Y} {α c β : ℝ}
    (h : IsApproxMetricPrivate d A α β) (hα : 0 ≤ α) (hd : ∀ x x', d x x' ≤ c * d' x x') :
    IsApproxMetricPrivate d' A (α * c) β :=
  (isApproxMetricPrivate_mul_iff d' A α c β).mpr (h.mono_left hα hd)

/-- Measurable post-processing preserves `IsApproxMetricPrivate`. -/
theorem IsApproxMetricPrivate.map {d : X → X → ℝ} {A : X → Measure Y} {α β : ℝ}
    (h : IsApproxMetricPrivate d A α β) {f : Y → Y'} (hf : Measurable f) :
    IsApproxMetricPrivate d (fun x ↦ (A x).map f) α β :=
  fun x x' ↦ (h x x').map hf

/-- Measurable post-processing preserves `IsSeedApproxMetricPrivate`. -/
theorem IsSeedApproxMetricPrivate.map {d : X → X → ℝ} {A : X → R → Y} {μR : Measure R} {α β : ℝ}
    (h : IsSeedApproxMetricPrivate d A μR α β) (hA : ∀ x, Measurable (A x))
    {f : Y → Y'} (hf : Measurable f) :
    IsSeedApproxMetricPrivate d (fun x r ↦ f (A x r)) μR α β := by
  rw [isSeedApproxMetricPrivate_iff, isApproxMetricPrivate_iff]
  intro x x'
  rw [← Function.comp_def f (A x), ← Measure.map_map hf (hA x),
    ← Function.comp_def f (A x'), ← Measure.map_map hf (hA x')]
  exact (h x x').map hf

/-- Mixing a family of $(\alpha, \beta)$-metrically private mechanisms over a probability measure
$\nu$ yields an $(\alpha, \beta)$-metrically private mechanism, provided each mixed output measure
is finite. -/
theorem isApproxMetricPrivate_bind_const {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {d : X → X → ℝ} {A : S → X → Measure Y} {α β : ℝ}
    (hAm : ∀ x, AEMeasurable (fun s ↦ A s x) ν)
    (hfin : ∀ x, IsFiniteMeasure (ν.bind fun s ↦ A s x))
    (hMP : ∀ s, IsApproxMetricPrivate d (A s) α β) :
    IsApproxMetricPrivate d (fun x ↦ ν.bind fun s ↦ A s x) α β := by
  rw [isApproxMetricPrivate_iff]
  intro x x'
  exact IsApproxIndistinguishable.bind (hAm x) (hAm x') (hfin x) (hfin x')
    (ae_of_all ν fun s ↦ hMP s x x')

/-- Mixing a family of probability-measure-valued $(\alpha, \beta)$-metrically private mechanisms
over a probability measure $\nu$ yields an $(\alpha, \beta)$-metrically private mechanism. -/
theorem isApproxMetricPrivate_bind_const_of_isProbabilityMeasure {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {d : X → X → ℝ} {A : S → X → Measure Y} {α β : ℝ}
    (hAm : ∀ x, AEMeasurable (fun s ↦ A s x) ν)
    (hProb : ∀ s x, IsProbabilityMeasure (A s x))
    (hMP : ∀ s, IsApproxMetricPrivate d (A s) α β) :
    IsApproxMetricPrivate d (fun x ↦ ν.bind fun s ↦ A s x) α β := by
  refine isApproxMetricPrivate_bind_const hAm (fun x ↦ ?_) hMP
  have : IsProbabilityMeasure (ν.bind fun s ↦ A s x) :=
    isProbabilityMeasure_bind (hAm x) (ae_of_all ν fun s ↦ hProb s x)
  infer_instance

/-- Pure product composition for `IsApproxMetricPrivate`: if $A$ is $(\alpha_1, 0)$-metrically
private and $B$ is $(\alpha_2, 0)$-metrically private under the same dissimilarity $d$, then
$x \mapsto A(x) \otimes B(x)$ is $(\alpha_1 + \alpha_2, 0)$-metrically private. -/
theorem IsApproxMetricPrivate.prod {d : X → X → ℝ} {A : X → Measure Y} {B : X → Measure Y'}
    {α₁ α₂ : ℝ} (hA : IsApproxMetricPrivate d A α₁ 0) (hB : IsApproxMetricPrivate d B α₂ 0) :
    IsApproxMetricPrivate d (fun x ↦ (A x).prod (B x)) (α₁ + α₂) 0 := by
  rw [isApproxMetricPrivate_iff]
  intro x x'
  rw [add_mul]
  exact (hA x x').prod (hB x x')

/-- Pullback of `IsApproxMetricPrivate` along a map $g : X' \to X$ with sensitivity bound
$d(g(x), g(x')) \le L \cdot d'(x, x')$ ($\alpha \ge 0$). -/
theorem IsApproxMetricPrivate.comp_le {d : X → X → ℝ} {d' : X' → X' → ℝ} {A : X → Measure Y}
    {α β L : ℝ} (h : IsApproxMetricPrivate d A α β) (hα : 0 ≤ α) {g : X' → X}
    (hg : ∀ x x', d (g x) (g x') ≤ L * d' x x') :
    IsApproxMetricPrivate d' (A ∘ g) (α * L) β := by
  rw [isApproxMetricPrivate_iff]
  intro x x'
  have hle : α * d (g x) (g x') ≤ α * L * d' x x' := by
    calc
      α * d (g x) (g x') ≤ α * (L * d' x x') := mul_le_mul_of_nonneg_left (hg x x') hα
      _ = α * L * d' x x' := (mul_assoc α L (d' x x')).symm
  exact (h (g x) (g x')).mono hle le_rfl

/-- Pullback of `IsApproxMetricPrivate` along a `LipschitzWith K` map between pseudometric spaces
($\alpha \ge 0$). -/
theorem IsApproxMetricPrivate.comp_lipschitzWith [PseudoMetricSpace X] [PseudoMetricSpace X']
    {A : X → Measure Y} {α β : ℝ} (h : IsApproxMetricPrivate dist A α β) (hα : 0 ≤ α)
    {K : ℝ≥0} {g : X' → X} (hg : LipschitzWith K g) :
    IsApproxMetricPrivate dist (A ∘ g) (α * K) β :=
  h.comp_le hα fun x x' ↦ hg.dist_le_mul x x'

/-- Pullback of `IsSeedApproxMetricPrivate` along a map $g : X' \to X$ with sensitivity bound
$d(g(x), g(x')) \le L \cdot d'(x, x')$ ($\alpha \ge 0$). -/
theorem IsSeedApproxMetricPrivate.comp_le {d : X → X → ℝ} {d' : X' → X' → ℝ} {A : X → R → Y}
    {μR : Measure R} {α β L : ℝ} (h : IsSeedApproxMetricPrivate d A μR α β) (hα : 0 ≤ α) {g : X' →
      X}
    (hg : ∀ x x', d (g x) (g x') ≤ L * d' x x') :
    IsSeedApproxMetricPrivate d' (fun x r ↦ A (g x) r) μR (α * L) β :=
  IsApproxMetricPrivate.comp_le h hα hg

/-- Pullback of `IsSeedApproxMetricPrivate` along a `LipschitzWith K` map between
pseudometric spaces ($\alpha \ge 0$). -/
theorem IsSeedApproxMetricPrivate.comp_lipschitzWith [PseudoMetricSpace X] [PseudoMetricSpace X']
    {A : X → R → Y} {μR : Measure R} {α β : ℝ} (h : IsSeedApproxMetricPrivate dist A μR α β)
    (hα : 0 ≤ α) {K : ℝ≥0} {g : X' → X} (hg : LipschitzWith K g) :
    IsSeedApproxMetricPrivate dist (fun x r ↦ A (g x) r) μR (α * K) β :=
  IsApproxMetricPrivate.comp_lipschitzWith h hα hg

end MetricPrivacyCalculus

section HammingAndEmpiricalBridges

variable {Z R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]

/-- Equivalence of pure $\alpha$-metric privacy with respect to Hamming distance and classical
$(\alpha, 0)$-differential privacy on $n$-sample product spaces ($\alpha \ge 0$): for any
finite-measure-valued mechanism $A : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$, $A$ is
$(\alpha, 0)$-metrically private under $(S, S') \mapsto (d_H(S, S') : \mathbb{R})$ if and only if
$A$ is $(\alpha, 0)$-differentially private. -/
theorem isApproxMetricPrivate_hammingDist_iff_isDifferentiallyPrivate [DecidableEq Z] {n : ℕ}
    {A : (Fin n → Z) → Measure Y} [∀ S, IsFiniteMeasure (A S)] {α : ℝ} (hα : 0 ≤ α) :
    IsApproxMetricPrivate (fun S S' ↦ (hammingDist S S' : ℝ)) A α 0 ↔
      IsDifferentiallyPrivate A α 0 := by
  refine ⟨fun hMP ↦ ?_, fun hDP ↦ ?_⟩
  · rw [isDifferentiallyPrivate_iff]
    intro S S' hAdj
    have hd : (hammingDist S S' : ℝ) ≤ 1 := by
      exact_mod_cast hammingDist_le_one_of_adjacentDatasets hAdj
    have hmul : α * (hammingDist S S' : ℝ) ≤ α := by
      nlinarith
    exact (hMP S S').mono hmul le_rfl
  · rw [isApproxMetricPrivate_iff]
    intro S S'
    simpa [mul_comm] using hDP.isApproxIndistinguishable_hammingDist_zero S S'

/-- Seed-based counterpart of `isApproxMetricPrivate_hammingDist_iff_isDifferentiallyPrivate`: for a
seed-based mechanism $A : (\mathrm{Fin}\,n \to Z) \to R \to Y$ under a finite seed measure $\mu_R$
and $\alpha \ge 0$, $(\alpha, 0)$-metric privacy under `hammingDist` is equivalent to
$(\alpha, 0)$-seed differential privacy. -/
theorem isSeedApproxMetricPrivate_hammingDist_iff_isSeedDifferentiallyPrivate [DecidableEq Z]
    {n : ℕ}
    {A : (Fin n → Z) → R → Y} {μR : Measure R} [IsFiniteMeasure μR] {α : ℝ} (hα : 0 ≤ α) :
    IsSeedApproxMetricPrivate (fun S S' ↦ (hammingDist S S' : ℝ)) A μR α 0 ↔
      IsSeedDifferentiallyPrivate A μR α 0 := by
  have : ∀ S, IsFiniteMeasure (μR.map (A S)) := fun S ↦ Measure.isFiniteMeasure_map μR (A S)
  rw [isSeedApproxMetricPrivate_iff, isSeedDifferentiallyPrivate_iff]
  exact isApproxMetricPrivate_hammingDist_iff_isDifferentiallyPrivate hα

/-- Private measure yields differentially private synthetic data: if a mechanism
$A : \mathrm{ProbabilityMeasure}\,Z \to \mathrm{Measure}\,Y$ is $(\alpha, \beta)$-metrically
private with respect to normalized total variation distance `normTvDist` ($\alpha \ge 0$), then for
any $n > 0$ (represented via `[NeZero n]`), feeding the empirical measure
$\mu_S = \frac{1}{n}\sum_{i=0}^{n-1} \delta_{S_i}$ into $A$ yields an $(\alpha / n, \beta)$-
differentially private mechanism on $Z^n$ (without requiring `[DecidableEq Z]`). -/
theorem IsApproxMetricPrivate.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype
    [MeasurableSpace Z] (n : ℕ) [NeZero n]
    {A : ProbabilityMeasure Z → Measure Y} {α β : ℝ}
    (hMP : IsApproxMetricPrivate (fun μ ν : ProbabilityMeasure Z ↦ normTvDist (μ : Measure Z) ν) A
    α β)
    (hα : 0 ≤ α) :
    IsDifferentiallyPrivate (fun S : Fin n → Z ↦ A (empiricalMeasureOfFintype S))
      (α / (n : ℝ)) β := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  have htv : normTvDist (empiricalMeasureOfFintype S : Measure Z)
      (empiricalMeasureOfFintype S' : Measure Z) ≤ 1 / (n : ℝ) := by
    have h1 := normTvDist_empiricalMeasureOfFintype_le S S'
    rw [Fintype.card_fin] at h1
    have hham : (hammingDist S S' : ℝ) ≤ 1 := by
      exact_mod_cast hammingDist_le_one_of_adjacentDatasets hAdj
    exact h1.trans (div_le_div_of_nonneg_right hham (Nat.cast_nonneg n))
  have hmul : α * normTvDist (empiricalMeasureOfFintype S : Measure Z)
      (empiricalMeasureOfFintype S' : Measure Z) ≤ α / (n : ℝ) := by
    calc
      α * normTvDist (empiricalMeasureOfFintype S : Measure Z)
          (empiricalMeasureOfFintype S' : Measure Z)
        ≤ α * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left htv hα
      _ = α / (n : ℝ) := mul_one_div α (n : ℝ)
  exact (hMP (empiricalMeasureOfFintype S) (empiricalMeasureOfFintype S')).mono hmul le_rfl

/-- Parameterized form of
`IsApproxMetricPrivate.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype`:
if $A : \mathrm{ProbabilityMeasure}\,Z \to \mathrm{Measure}\,Y$ is $(\varepsilon n, \beta)$-
metrically private in `normTvDist` with $\varepsilon \ge 0$, then $S \mapsto A(\mu_S)$ is
$(\varepsilon, \beta)$-differentially private for any nonempty `Fin n`. -/
theorem IsApproxMetricPrivate.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype_mul
    [MeasurableSpace Z] (n : ℕ) [Nonempty (Fin n)]
    {A : ProbabilityMeasure Z → Measure Y} {ε β : ℝ}
    (hMP : IsApproxMetricPrivate
      (fun μ ν : ProbabilityMeasure Z ↦ normTvDist (μ : Measure Z) ν) A (ε * (n : ℝ)) β)
    (hε : 0 ≤ ε) :
    IsDifferentiallyPrivate (fun S : Fin n → Z ↦ A (empiricalMeasureOfFintype S)) ε β := by
  have hn0 : n ≠ 0 := (Fin.pos_iff_nonempty.mpr ‹Nonempty (Fin n)›).ne'
  have : NeZero n := ⟨hn0⟩
  have h := hMP.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype n
    (mul_nonneg hε (Nat.cast_nonneg n))
  rwa [mul_div_cancel_right₀ ε (Nat.cast_ne_zero.mpr hn0)] at h

/-- Seed-based counterpart of
`IsApproxMetricPrivate.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype`. -/
theorem IsSeedApproxMetricPrivate.isSeedDifferentiallyPrivate_comp_empiricalMeasure
    [MeasurableSpace Z] (n : ℕ) [NeZero n]
    {A : ProbabilityMeasure Z → R → Y} {μR : Measure R} {α β : ℝ}
    (hMP : IsSeedApproxMetricPrivate
      (fun μ ν : ProbabilityMeasure Z ↦ normTvDist (μ : Measure Z) ν) A μR α β)
    (hα : 0 ≤ α) :
    IsSeedDifferentiallyPrivate (fun S : Fin n → Z ↦ A (empiricalMeasureOfFintype S))
      μR (α / (n : ℝ)) β := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [isSeedDifferentiallyPrivate_iff]
  exact IsApproxMetricPrivate.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype n hMP hα

/-- Seed-based counterpart of
`IsApproxMetricPrivate.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype_mul`: if a seed-based
mechanism $A : \mathrm{ProbabilityMeasure}\,Z \to R \to Y$ is $(\varepsilon n, \beta)$-metrically
private in `normTvDist` with $\varepsilon \ge 0$, then $(S, r) \mapsto A(\mu_S, r)$ is
$(\varepsilon, \beta)$-seed differentially private. -/
theorem IsSeedApproxMetricPrivate.isSeedDifferentiallyPrivate_comp_empiricalMeasure_mul
    [MeasurableSpace Z] (n : ℕ) [Nonempty (Fin n)]
    {A : ProbabilityMeasure Z → R → Y} {μR : Measure R} {ε β : ℝ}
    (hMP : IsSeedApproxMetricPrivate
      (fun μ ν : ProbabilityMeasure Z ↦ normTvDist (μ : Measure Z) ν) A μR (ε * (n : ℝ)) β)
    (hε : 0 ≤ ε) :
    IsSeedDifferentiallyPrivate (fun S : Fin n → Z ↦ A (empiricalMeasureOfFintype S)) μR ε β := by
  rw [isSeedDifferentiallyPrivate_iff]
  exact IsApproxMetricPrivate.isDifferentiallyPrivate_comp_empiricalMeasureOfFintype_mul n hMP hε

end HammingAndEmpiricalBridges

section MetricPrivateLaplaceAndWitnesses

/-- Scalar Laplace mechanism under metric privacy: if $q : X \to \mathbb{R}$ satisfies
$|q(x) - q(x')| \le \Delta \cdot d(x, x')$ with $\Delta > 0$ and $\alpha > 0$, then
$x \mapsto \mathrm{Lap}(q(x), \Delta / \alpha)$ is $(\alpha, 0)$-metrically private with respect to
$d$. -/
theorem isApproxMetricPrivate_laplaceScalar {X : Type*} {d : X → X → ℝ} {q : X → ℝ} {Δ α : ℝ}
    (hΔ : 0 < Δ) (hα : 0 < α) (hq : ∀ x x', |q x - q x'| ≤ Δ * d x x') :
    IsApproxMetricPrivate d (fun x ↦ laplaceMeasure (q x) (Δ / α)) α 0 := by
  have hb : 0 < Δ / α := div_pos hΔ hα
  rw [isApproxMetricPrivate_iff]
  intro x x'
  have hratio : |q x - q x'| / (Δ / α) ≤ α * d x x' := by
    rw [div_div_eq_mul_div, div_le_iff₀ hΔ]
    have := mul_le_mul_of_nonneg_left (hq x x') hα.le
    linarith
  exact (isApproxIndistinguishable_laplaceMeasure hb (q x) (q x')).mono hratio le_rfl

/-- Product Laplace mechanism under metric privacy: if $q : X \to (\iota \to \mathbb{R})$ satisfies
$\sum_{i \in \iota} |q(x)_i - q(x')_i| \le \Delta \cdot d(x, x')$ with $\Delta > 0$ and
$\alpha > 0$, then $x \mapsto \mathrm{Lap}^{\otimes \iota}(q(x), \Delta / \alpha)$ is
$(\alpha, 0)$-metrically private with respect to $d$. -/
theorem isApproxMetricPrivate_laplaceMechanism {X ι : Type*} [Fintype ι] {d : X → X → ℝ}
    {q : X → ι → ℝ} {Δ α : ℝ} (hΔ : 0 < Δ) (hα : 0 < α)
    (hq : ∀ x x', (∑ i : ι, |q x i - q x' i|) ≤ Δ * d x x') :
    IsApproxMetricPrivate d (fun x ↦ laplacePiMeasure (q x) (Δ / α)) α 0 := by
  have hb : 0 < Δ / α := div_pos hΔ hα
  rw [isApproxMetricPrivate_iff]
  intro x x'
  have hratio : (∑ i : ι, |q x i - q x' i|) / (Δ / α) ≤ α * d x x' := by
    rw [div_div_eq_mul_div, div_le_iff₀ hΔ]
    have := mul_le_mul_of_nonneg_left (hq x x') hα.le
    linarith
  exact (isApproxIndistinguishable_laplacePiMeasure hb (q x) (q x')).mono hratio le_rfl

/-- Euclidean Laplace mechanism under metric privacy: if
$q : X \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ satisfies
$\sum_{i \in \iota} |q(x)_i - q(x')_i| \le \Delta \cdot d(x, x')$ with $\Delta > 0$ and
$\alpha > 0$, then $x \mapsto \mathrm{Lap}_{\ell_2}(q(x), \Delta / \alpha)$ is
$(\alpha, 0)$-metrically private with respect to $d$. -/
theorem isApproxMetricPrivate_laplaceEuclideanMechanism {X ι : Type*} [Fintype ι] {d : X → X → ℝ}
    {q : X → EuclideanSpace ℝ ι} {Δ α : ℝ} (hΔ : 0 < Δ) (hα : 0 < α)
    (hq : ∀ x x', (∑ i : ι, |(q x).ofLp i - (q x').ofLp i|) ≤ Δ * d x x') :
    IsApproxMetricPrivate d (fun x ↦ laplaceEuclideanMeasure (q x) (Δ / α)) α 0 := by
  have hb : 0 < Δ / α := div_pos hΔ hα
  rw [isApproxMetricPrivate_iff]
  intro x x'
  have hratio : (∑ i : ι, |(q x).ofLp i - (q x').ofLp i|) / (Δ / α) ≤ α * d x x' := by
    rw [div_div_eq_mul_div, div_le_iff₀ hΔ]
    have := mul_le_mul_of_nonneg_left (hq x x') hα.le
    linarith
  exact (isApproxIndistinguishable_laplaceEuclideanMeasure hb (q x) (q x')).mono hratio le_rfl

/-- Positive `[Nontrivial]` witness on $\mathbb{R}$: for every $\alpha > 0$, the identity scalar
Laplace mechanism $x \mapsto \mathrm{Lap}(x, 1 / \alpha)$ is $(\alpha, 0)$-metrically private on
$(\mathbb{R}, |\cdot - \cdot|)$. -/
lemma isApproxMetricPrivate_laplaceScalar_id {α : ℝ} (hα : 0 < α) :
    IsApproxMetricPrivate dist (fun x : ℝ ↦ laplaceMeasure x (1 / α)) α 0 := by
  refine isApproxMetricPrivate_laplaceScalar zero_lt_one hα fun x x' ↦ ?_
  simp [Real.dist_eq]

/-- Negative sharpness witness on $\mathbb{R}$: for every $\alpha > 0$, the identity scalar Laplace
mechanism $x \mapsto \mathrm{Lap}(x, 1 / \alpha)$ fails to be $(\alpha / 2, 0)$-metrically private
on $(\mathbb{R}, |\cdot - \cdot|)$. -/
lemma not_isApproxMetricPrivate_laplaceScalar_id_half {α : ℝ} (hα : 0 < α) :
    ¬ IsApproxMetricPrivate dist (fun x : ℝ ↦ laplaceMeasure x (1 / α)) (α / 2) 0 := by
  intro hMP
  have hDP : IsDifferentiallyPrivate
      (fun S : Fin 2 → Bool ↦ laplaceMeasure (if S 0 then (1 : ℝ) else 0) (1 / α)) (α / 2) 0 := by
    rw [isDifferentiallyPrivate_iff]
    intro S S' _
    let x : ℝ := if S 0 then 1 else 0
    let x' : ℝ := if S' 0 then 1 else 0
    have hd : dist x x' ≤ 1 := by
      by_cases h0 : S 0 <;> by_cases h0' : S' 0 <;> simp [x, x', h0, h0', Real.dist_eq]
    have hmul : α / 2 * dist x x' ≤ α / 2 := by nlinarith
    exact (hMP x x').mono hmul le_rfl
  exact not_isDifferentiallyPrivate_bool_laplaceScalar_half hα hDP

/-- Non-tautology witness on any `[Nontrivial]` measurable space with measurable singletons: the
deterministic Dirac mechanism $x \mapsto \delta_x$ is not $(0, 0)$-metrically private under any
dissimilarity $d$. -/
lemma not_isApproxMetricPrivate_dirac_id_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Nontrivial X] (d : X → X → ℝ) :
    ¬ IsApproxMetricPrivate d (fun x : X ↦ Measure.dirac x) 0 0 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  intro hMP
  have hxy_ind := hMP x y
  simp only [zero_mul, isApproxIndistinguishable_zero_zero_iff] at hxy_ind
  have h1 : (Measure.dirac x : Measure X) {x} = (Measure.dirac y : Measure X) {x} :=
    congrArg (fun μ : Measure X ↦ μ {x}) hxy_ind
  rw [Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_of_mem (Set.mem_singleton x),
    Set.indicator_of_notMem (by simpa [eq_comm] using hxy)] at h1
  simp at h1

end MetricPrivateLaplaceAndWitnesses

end InformationTheory
