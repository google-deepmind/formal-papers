module

public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Convergents
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# $\theta$-Gauss Measure, Cylinder Coding, and Length Estimates

Metric, measure-theoretic, and symbolic-dynamical foundations for $\theta$-expansions with
$\theta > 0$ (and in particular $\theta^2 = 1 / m$ for $m \in \mathbb{N}_{>0}$): the invariant
$\theta$-Gauss probability measure $\gamma_\theta$, full and irrational $\theta$-cylinders,
endpoint and M\"obius interval characterizations, exact cylinder diameter and Lebesgue measure
formulas, canonical infinite sequence coding $\mathrm{evalSeq}$, and Hausdorff dimension bounds
under H\"older maps.

## Main declarations

* `ThetaExpansion.gaussMeasureDensity`, `ThetaExpansion.gaussMeasureDensity_def`,
  `ThetaExpansion.gaussMeasureDensity_pos`, `ThetaExpansion.gaussMeasure`,
  `ThetaExpansion.gaussMeasure_def`, `ThetaExpansion.gaussMeasure_apply`,
  `ThetaExpansion.isProbabilityMeasure_gaussMeasure`:
  the $\theta$-Gauss density $h_\theta(x)$ and proof that $\gamma_\theta$ is a probability
  measure on $\mathbb{R}$ supported on $[0, \theta]$.
* `ThetaExpansion.fullCylinder`, `ThetaExpansion.cylinder`, `ThetaExpansion.fullCylinder_def`,
  `ThetaExpansion.mem_fullCylinder_iff`, `ThetaExpansion.fullCylinder_zero`,
  `ThetaExpansion.cylinder_def`, `ThetaExpansion.mem_cylinder_iff`, `ThetaExpansion.cylinder_zero`,
  `ThetaExpansion.cylinder_subset_fullCylinder`, `ThetaExpansion.fullCylinder_congr`,
  `ThetaExpansion.cylinder_congr`, `ThetaExpansion.fullCylinder_antitone`,
  `ThetaExpansion.cylinder_antitone`, `ThetaExpansion.fullCylinder_succ`:
  full and irrational $\theta$-expansion cylinders and their order and prefix properties.
* `ThetaExpansion.mem_fullCylinder_iff_exists_mobiusEval`,
  `ThetaExpansion.mem_fullCylinder_iff_exists_mobiusEval_of_eq`,
  `ThetaExpansion.fullCylinder_not_mem_mobiusEval_zero`,
  `ThetaExpansion.fullCylinder_eq_Ico_of_even`, `ThetaExpansion.fullCylinder_eq_Ioc_of_odd`,
  `ThetaExpansion.fullCylinder_eq_Ioo_of_even`, `ThetaExpansion.fullCylinder_eq_Ioo_of_odd`,
  `ThetaExpansion.Ioo_subset_fullCylinder`, `ThetaExpansion.fullCylinder_subset_Icc`,
  `ThetaExpansion.closure_cylinder_eq_Icc`: M\"obius interval characterizations and closures of
  $\theta$-cylinders.
* `ThetaExpansion.diam_cylinder`, `ThetaExpansion.ediam_cylinder`,
  `ThetaExpansion.volume_cylinder`, `ThetaExpansion.volume_real_cylinder`,
  `ThetaExpansion.cylinder_diam_bounds`, `ThetaExpansion.dist_le_of_mem_fullCylinder`:
  exact cylinder diameter and Lebesgue measure $\theta / (Q_n(Q_n + \theta Q_{n-1}))$ and
  two-sided $Q_n^{-2}$ bounds.
* `ThetaExpansion.evalSeq`, `ThetaExpansion.evalSeq_def`, `ThetaExpansion.evalSeq_congr`,
  `ThetaExpansion.evalSeq_mem_Ioo`, `ThetaExpansion.evalSeq_mem_fullCylinder`,
  `ThetaExpansion.digit_evalSeq`, `ThetaExpansion.infiniteExpansion_evalSeq`,
  `ThetaExpansion.natDigit_evalSeq`, `ThetaExpansion.evalSeq_natDigit_eq`,
  `ThetaExpansion.continuous_evalSeq_subtype`: canonical infinite sequence coding
  $w \mapsto \lim_{n \to \infty} \psi_n(\theta; w; 0)$, inverse identity on non-terminating
  expansions, and product-topology continuity on bounded digit spaces.
* `ThetaExpansion.dimH_image_holder_le`: Hausdorff dimension bound for images under H\"older maps.

## References

* Andreas Rusu, Gabriela Ileana Sebe, *Hausdorff Dimension of Growth Rate Level Sets in
  $θ$-expansions*, arXiv:2604.00587 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ThetaExpansion

open scoped NNReal ENNReal Topology

section GaussMeasure

/-- Density function of the invariant $\theta$-Gauss probability measure on $[0, \theta]$:
$h_\theta(x) = \frac{1}{\log(1 + \theta^2)} \cdot \frac{\theta}{1 + \theta x}$. -/
noncomputable def gaussMeasureDensity (θ x : ℝ) : ℝ :=
  (1 / Real.log (1 + θ ^ 2)) * (θ / (1 + θ * x))

/-- Definitional unfolding of `ThetaExpansion.gaussMeasureDensity`. -/
theorem gaussMeasureDensity_def (θ x : ℝ) :
    gaussMeasureDensity θ x = (1 / Real.log (1 + θ ^ 2)) * (θ / (1 + θ * x)) := rfl

/-- Positivity of `ThetaExpansion.gaussMeasureDensity θ x` for `0 < θ` and `0 ≤ x`. -/
theorem gaussMeasureDensity_pos {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    0 < gaussMeasureDensity θ x := by
  have hlog : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have hden : 0 < 1 + θ * x := by nlinarith
  rw [gaussMeasureDensity_def]
  positivity

/-- The $\theta$-Gauss measure $\gamma_\theta$ on $\mathbb{R}$, given by Lebesgue measure weighted
by `gaussMeasureDensity θ` on `[0, θ]` and `0` outside. -/
noncomputable def gaussMeasure (θ : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity fun x ↦
    ENNReal.ofReal (if x ∈ Set.Icc 0 θ then gaussMeasureDensity θ x else 0)

/-- Definitional unfolding of `ThetaExpansion.gaussMeasure`. -/
theorem gaussMeasure_def (θ : ℝ) :
    gaussMeasure θ =
      MeasureTheory.volume.withDensity fun x ↦
        ENNReal.ofReal (if x ∈ Set.Icc 0 θ then gaussMeasureDensity θ x else 0) := rfl

/-- Evaluation of `ThetaExpansion.gaussMeasure θ` on a measurable set. -/
@[simp]
theorem gaussMeasure_apply (θ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    gaussMeasure θ s =
      ∫⁻ x in s, ENNReal.ofReal (if x ∈ Set.Icc 0 θ then gaussMeasureDensity θ x else 0)
        ∂MeasureTheory.volume := by
  rw [gaussMeasure_def, MeasureTheory.withDensity_apply _ hs]

/-- For `0 < θ`, `ThetaExpansion.gaussMeasure θ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gaussMeasure (θ : ℝ) (hθ : 0 < θ) :
    MeasureTheory.IsProbabilityMeasure (gaussMeasure θ) := by
  refine ⟨?_⟩
  rw [gaussMeasure_apply θ MeasurableSet.univ, MeasureTheory.setLIntegral_univ]
  let g : ℝ → ℝ := Set.indicator (Set.Icc 0 θ) (gaussMeasureDensity θ)
  have hg_eq :
      (fun x ↦ ENNReal.ofReal (if x ∈ Set.Icc 0 θ then gaussMeasureDensity θ x else 0)) =
        fun x ↦ ENNReal.ofReal (g x) := by
    ext x
    simp [g, Set.indicator_apply]
  rw [hg_eq]
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := by
    intro x
    simp only [g, Set.indicator_apply]
    split_ifs with hx
    · exact (gaussMeasureDensity_pos hθ hx.1).le
    · exact le_rfl
  have hg_cont : ContinuousOn (gaussMeasureDensity θ) (Set.Icc 0 θ) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_const ?_ ?_)
    · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    · intro x hx
      have hden : 0 < 1 + θ * x := by linarith [mul_nonneg hθ.le hx.1]
      exact hden.ne'
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hg_cont.integrableOn_Icc
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall hg_nonneg),
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hθ.le]
  let F : ℝ → ℝ := fun x ↦ Real.log (1 + θ * x) / Real.log (1 + θ ^ 2)
  have hint : IntervalIntegrable (gaussMeasureDensity θ) MeasureTheory.volume 0 θ :=
    (hg_cont.mono (Set.uIcc_of_le hθ.le).le).intervalIntegrable
  have hderiv : ∀ x ∈ Set.uIcc 0 θ, HasDerivAt F (gaussMeasureDensity θ x) x := by
    intro x hx
    rw [Set.uIcc_of_le hθ.le] at hx
    have hden : 0 < 1 + θ * x := by linarith [mul_nonneg hθ.le hx.1]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + θ * t) θ x := by
      simpa using ((hasDerivAt_id x).const_mul θ).const_add 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + θ * t)) (θ / (1 + θ * x)) x :=
      hlin.log hden.ne'
    convert hlog.div_const (Real.log (1 + θ ^ 2)) using 1
    rw [gaussMeasureDensity_def]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog_ne : Real.log (1 + θ ^ 2) ≠ 0 := (Real.log_pos (by nlinarith)).ne'
  simp only [F, mul_zero, add_zero, Real.log_one, zero_div, sub_zero, ← sq, div_self hlog_ne,
    ENNReal.ofReal_one]

end GaussMeasure

section Cylinders

/-- Full cylinder interval of order `n` for digit sequence `a : ℕ → ℕ`:
`{x ∈ [0, θ] | ∀ i, 1 ≤ i ≤ n → digit θ x i = a i}`. -/
def fullCylinder (θ : ℝ) (n : ℕ) (a : ℕ → ℕ) : Set ℝ :=
  {x ∈ Set.Icc 0 θ | ∀ i, 1 ≤ i → i ≤ n → digit θ x i = (a i : ℕ∞)}

/-- Definitional unfolding of `ThetaExpansion.fullCylinder`. -/
theorem fullCylinder_def (θ : ℝ) (n : ℕ) (a : ℕ → ℕ) :
    fullCylinder θ n a =
      {x ∈ Set.Icc 0 θ | ∀ i, 1 ≤ i → i ≤ n → digit θ x i = (a i : ℕ∞)} := rfl

/-- Membership characterization for `ThetaExpansion.fullCylinder`. -/
@[simp]
theorem mem_fullCylinder_iff {θ : ℝ} {n : ℕ} {a : ℕ → ℕ} {x : ℝ} :
    x ∈ fullCylinder θ n a ↔
      0 ≤ x ∧ x ≤ θ ∧ ∀ i, 1 ≤ i → i ≤ n → digit θ x i = (a i : ℕ∞) := by
  rw [fullCylinder_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]

/-- The `0`-th full cylinder equals `[0, θ]`. -/
@[simp]
theorem fullCylinder_zero (θ : ℝ) (a : ℕ → ℕ) : fullCylinder θ 0 a = Set.Icc 0 θ := by
  ext x
  simp only [mem_fullCylinder_iff, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun i hi1 hi0 ↦ by omega⟩⟩

/-- Irrational cylinder of order `n` for digit sequence `a : ℕ → ℕ`:
`{x ∈ [0, θ] | Irrational x ∧ ∀ i, 1 ≤ i ≤ n → digit θ x i = a i}`. -/
def cylinder (θ : ℝ) (n : ℕ) (a : ℕ → ℕ) : Set ℝ :=
  {x ∈ Set.Icc 0 θ | Irrational x ∧ ∀ i, 1 ≤ i → i ≤ n → digit θ x i = (a i : ℕ∞)}

/-- Definitional unfolding of `ThetaExpansion.cylinder`. -/
theorem cylinder_def (θ : ℝ) (n : ℕ) (a : ℕ → ℕ) :
    cylinder θ n a =
      {x ∈ Set.Icc 0 θ | Irrational x ∧ ∀ i, 1 ≤ i → i ≤ n → digit θ x i = (a i : ℕ∞)} := rfl

/-- Membership characterization for `ThetaExpansion.cylinder`. -/
@[simp]
theorem mem_cylinder_iff {θ : ℝ} {n : ℕ} {a : ℕ → ℕ} {x : ℝ} :
    x ∈ cylinder θ n a ↔
      0 ≤ x ∧ x ≤ θ ∧ Irrational x ∧ ∀ i, 1 ≤ i → i ≤ n → digit θ x i = (a i : ℕ∞) := by
  rw [cylinder_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]

/-- The `0`-th irrational cylinder equals `{x ∈ [0, θ] | Irrational x}`. -/
@[simp]
theorem cylinder_zero (θ : ℝ) (a : ℕ → ℕ) :
    cylinder θ 0 a = {x ∈ Set.Icc 0 θ | Irrational x} := by
  ext x
  simp only [mem_cylinder_iff, Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2, fun i hi1 hi0 ↦ by omega⟩⟩

/-- Every irrational cylinder is contained in the corresponding full cylinder. -/
theorem cylinder_subset_fullCylinder (θ : ℝ) (n : ℕ) (a : ℕ → ℕ) :
    cylinder θ n a ⊆ fullCylinder θ n a := by
  intro x hx
  rw [mem_cylinder_iff] at hx
  rw [mem_fullCylinder_iff]
  exact ⟨hx.1, hx.2.1, hx.2.2.2⟩

/-- Full cylinders depend only on the prefix of digits `(a 1, ..., a n)`. -/
theorem fullCylinder_congr (θ : ℝ) {n : ℕ} {a b : ℕ → ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    fullCylinder θ n a = fullCylinder θ n b := by
  ext x
  simp only [mem_fullCylinder_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hx i hi1 hin
    rw [hx i hi1 hin, h i hi1 hin]
  · intro hx i hi1 hin
    rw [hx i hi1 hin, h i hi1 hin]

/-- Irrational cylinders depend only on the prefix of digits `(a 1, ..., a n)`. -/
theorem cylinder_congr (θ : ℝ) {n : ℕ} {a b : ℕ → ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    cylinder θ n a = cylinder θ n b := by
  ext x
  simp only [mem_cylinder_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hx i hi1 hin
    rw [hx i hi1 hin, h i hi1 hin]
  · intro hx i hi1 hin
    rw [hx i hi1 hin, h i hi1 hin]

/-- Full cylinders are antitone in the cylinder order `n`. -/
theorem fullCylinder_antitone (θ : ℝ) (a : ℕ → ℕ) :
    Antitone (fun n ↦ fullCylinder θ n a) := by
  intro m n hmn x hx
  rw [mem_fullCylinder_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1, fun i hi1 him ↦ hx.2.2 i hi1 (him.trans hmn)⟩

/-- Irrational cylinders are antitone in the cylinder order `n`. -/
theorem cylinder_antitone (θ : ℝ) (a : ℕ → ℕ) :
    Antitone (fun n ↦ cylinder θ n a) := by
  intro m n hmn x hx
  rw [mem_cylinder_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, fun i hi1 him ↦ hx.2.2.2 i hi1 (him.trans hmn)⟩

/-- One-step inductive decomposition of `ThetaExpansion.fullCylinder`. -/
theorem fullCylinder_succ (θ : ℝ) (n : ℕ) (a : ℕ → ℕ) :
    fullCylinder θ (n + 1) a =
      {x ∈ fullCylinder θ n a | digit θ x (n + 1) = (a (n + 1) : ℕ∞)} := by
  ext x
  simp only [mem_fullCylinder_iff, Set.mem_ofPred_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact ⟨fun i hi1 hin ↦ h i hi1 (Nat.le_succ_of_le hin), h (n + 1) (Nat.succ_pos n) le_rfl⟩
  · rintro ⟨h1, h2⟩ i hi1 hin
    rcases Nat.lt_or_eq_of_le hin with hlt | rfl
    · exact h1 i hi1 (Nat.lt_succ_iff.mp hlt)
    · exact h2

private lemma one_div_le_self_of_sq {θ : ℝ} (hθ0 : 0 < θ) {m d : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hd : m ≤ d) :
    1 / ((d : ℝ) * θ) ≤ θ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hm0.trans_le hd)
  rw [div_le_iff₀ (mul_pos hd_pos hθ0)]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
  have hd_cast : (m : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  nlinarith [sq_nonneg θ]

private lemma one_div_lt_self_of_sq {θ : ℝ} (hθ0 : 0 < θ) {m d : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hd : m < d) :
    1 / ((d : ℝ) * θ) < θ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hm0.trans hd)
  rw [div_lt_iff₀ (mul_pos hd_pos hθ0)]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
  have hd_cast : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hd
  nlinarith [sq_pos_of_pos hθ0]

private lemma conv_shift_pair (θ : ℝ) (a : ℕ → ℕ) :
    ∀ n : ℕ,
      convNum θ a (n + 1) = convDen θ (fun i ↦ a (i + 1)) n ∧
      convDen θ a (n + 1) =
        (a 1 : ℝ) * θ * convDen θ (fun i ↦ a (i + 1)) n +
          convNum θ (fun i ↦ a (i + 1)) n
  | 0 => by simp
  | 1 => by
    refine ⟨?_, ?_⟩
    · rw [convNum_succ, convNumPrev_succ, convNum_zero, convNum_one, convDen_one]
      ring
    · rw [convDen_succ, convDenPrev_succ, convDen_one, convDen_one, convDen_zero, convNum_one]
      ring
  | n + 2 => by
    obtain ⟨ih1_num, ih1_den⟩ := conv_shift_pair θ a (n + 1)
    obtain ⟨ih0_num, ih0_den⟩ := conv_shift_pair θ a n
    refine ⟨?_, ?_⟩
    · rw [convNum_succ, convNumPrev_succ, ih1_num, ih0_num,
        convDen_succ (n := n + 1), convDenPrev_succ]
    · rw [convDen_succ, convDenPrev_succ, ih1_den, ih0_den,
        convDen_succ (n := n + 1), convDenPrev_succ,
        convNum_succ (n := n + 1), convNumPrev_succ]
      ring

private lemma mobiusEval_succ_shift {θ : ℝ} (hθ0 : 0 < θ) (a : ℕ → ℕ) (n : ℕ)
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a (i + 1)) {y : ℝ} (hy : 0 ≤ y) :
    mobiusEval θ a (n + 1) y =
      1 / ((a 1 : ℝ) * θ + mobiusEval θ (fun i ↦ a (i + 1)) n y) := by
  set a' : ℕ → ℕ := fun i ↦ a (i + 1)
  have hq : 0 < convDen θ a' n := convDen_pos hθ0 ha
  have hqp : 0 ≤ convDenPrev θ a' n := convDenPrev_nonneg hθ0 ha
  have hden_pos : 0 < convDen θ a' n + y * convDenPrev θ a' n := by positivity
  have hden_ne : convDen θ a' n + y * convDenPrev θ a' n ≠ 0 := hden_pos.ne'
  obtain ⟨hnum_s, hden_s⟩ := conv_shift_pair θ a n
  have hnum_prev : convNumPrev θ a (n + 1) = convDenPrev θ a' n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [convNumPrev_succ, convDenPrev_succ]
      exact (conv_shift_pair θ a k).1
  have hden_prev : convDenPrev θ a (n + 1) =
      (a 1 : ℝ) * θ * convDenPrev θ a' n + convNumPrev θ a' n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [convDenPrev_succ, convDenPrev_succ, convNumPrev_succ]
      exact (conv_shift_pair θ a k).2
  rw [mobiusEval_def, mobiusEval_def, hnum_s, hden_s, hnum_prev, hden_prev]
  change (convDen θ a' n + y * convDenPrev θ a' n) /
      (((a 1 : ℝ) * θ * convDen θ a' n + convNum θ a' n) +
        y * ((a 1 : ℝ) * θ * convDenPrev θ a' n + convNumPrev θ a' n)) =
    1 / ((a 1 : ℝ) * θ + (convNum θ a' n + y * convNumPrev θ a' n) /
      (convDen θ a' n + y * convDenPrev θ a' n))
  field_simp
  ring

private lemma digit_one_and_gaussMap_of_inv_add {θ : ℝ} (hθ0 : 0 < θ) {m d : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hd : m ≤ d) {y : ℝ} (hy0 : 0 ≤ y) (hyθ : y < θ) :
    let x := 1 / ((d : ℝ) * θ + y)
    x ∈ Set.Ioc 0 θ ∧ digit θ x 1 = (d : ℕ∞) ∧ gaussMap θ x = y := by
  intro x
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hm0.trans_le hd)
  have hden_pos : 0 < (d : ℝ) * θ + y := by positivity
  have hx_pos : 0 < x := one_div_pos.mpr hden_pos
  have hx_le : x ≤ θ := by
    calc
      x ≤ 1 / ((d : ℝ) * θ) := one_div_le_one_div_of_le (mul_pos hd_pos hθ0) (by linarith)
      _ ≤ θ := one_div_le_self_of_sq hθ0 hm0 hθm hd
  have hx_ioc : x ∈ Set.Ioc 0 θ := ⟨hx_pos, hx_le⟩
  have hinv_eq : 1 / (θ * x) = (d : ℝ) + y / θ := by
    simp only [x]
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    field_simp
  have hfl : ⌊1 / (θ * x)⌋ = (d : ℤ) := by
    rw [hinv_eq, Int.floor_eq_iff, Int.cast_natCast]
    have hlt1 : y / θ < 1 := (div_lt_one hθ0).mpr hyθ
    exact ⟨le_add_of_nonneg_right (div_nonneg hy0 hθ0.le), by linarith⟩
  have hdig : digit θ x 1 = (d : ℕ∞) := by
    rw [digit_succ, Function.iterate_zero_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_pos.ne'),
      hfl, Int.toNat_natCast]
  have hmap : gaussMap θ x = y := by
    rw [gaussMap_of_mem hx_ioc, hfl, Int.cast_natCast]
    simp only [x]
    have hden_ne : (d : ℝ) * θ + y ≠ 0 := hden_pos.ne'
    field_simp
    ring
  exact ⟨hx_ioc, hdig, hmap⟩

private lemma mobiusEval_mem_Ioo_of_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ n → m ≤ a i) →
      ∀ y ∈ Set.Ioo 0 θ,
        mobiusEval θ a n y ∈ Set.Ioo 0 θ ∧
        mobiusEval θ a n y ∈ fullCylinder θ n a ∧
        (gaussMap θ)^[n] (mobiusEval θ a n y) = y
  | 0, hn, _, _, _, _ => by omega
  | 1, _, a, ha, y, hy => by
    have ha1 : m ≤ a 1 := ha 1 le_rfl le_rfl
    have h1 : mobiusEval θ a 1 y = 1 / ((a 1 : ℝ) * θ + y) := by
      simp [mobiusEval_def]
    rw [h1]
    obtain ⟨hx_ioc, hdig, hmap⟩ :=
      digit_one_and_gaussMap_of_inv_add hθ0 hm0 hθm ha1 hy.1.le hy.2
    have ha1_pos : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (hm0.trans_le ha1)
    have hx_lt : 1 / ((a 1 : ℝ) * θ + y) < θ := by
      calc
        1 / ((a 1 : ℝ) * θ + y) < 1 / ((a 1 : ℝ) * θ) :=
          one_div_lt_one_div_of_lt (mul_pos ha1_pos hθ0) (by linarith [hy.1])
        _ ≤ θ := one_div_le_self_of_sq hθ0 hm0 hθm ha1
    refine ⟨⟨hx_ioc.1, hx_lt⟩, ?_, ?_⟩
    · rw [mem_fullCylinder_iff]
      refine ⟨hx_ioc.1.le, hx_lt.le, fun i hi1 hil ↦ ?_⟩
      have hi_eq : i = 1 := by omega
      subst hi_eq
      exact hdig
    · simpa using hmap
  | n + 2, _, a, ha, y, hy => by
    let a' : ℕ → ℕ := fun i ↦ a (i + 1)
    have ha' : ∀ i, 1 ≤ i → i ≤ n + 1 → m ≤ a' i :=
      fun i hi1 hin ↦ ha (i + 1) (by omega) (by omega)
    have ha'1 : ∀ i, 1 ≤ i → i ≤ n + 1 → 1 ≤ a' i :=
      fun i hi1 hin ↦ hm0.trans_le (ha' i hi1 hin)
    obtain ⟨hz_ioo, hz_cyl, hz_iter⟩ :=
      mobiusEval_mem_Ioo_of_mem_Ioo hθ0 hm0 hθm (n + 1) (by omega) a' ha' y hy
    set z := mobiusEval θ a' (n + 1) y
    have hshift : mobiusEval θ a (n + 2) y = 1 / ((a 1 : ℝ) * θ + z) :=
      mobiusEval_succ_shift hθ0 a (n + 1) ha'1 hy.1.le
    rw [hshift]
    have ha1 : m ≤ a 1 := ha 1 le_rfl (by omega)
    obtain ⟨hx_ioc, hdig1, hmap⟩ :=
      digit_one_and_gaussMap_of_inv_add hθ0 hm0 hθm ha1 hz_ioo.1.le hz_ioo.2
    have ha1_pos : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (hm0.trans_le ha1)
    have hx_lt : 1 / ((a 1 : ℝ) * θ + z) < θ := by
      calc
        1 / ((a 1 : ℝ) * θ + z) < 1 / ((a 1 : ℝ) * θ) :=
          one_div_lt_one_div_of_lt (mul_pos ha1_pos hθ0) (by linarith [hz_ioo.1])
        _ ≤ θ := one_div_le_self_of_sq hθ0 hm0 hθm ha1
    refine ⟨⟨hx_ioc.1, hx_lt⟩, ?_, ?_⟩
    · rw [mem_fullCylinder_iff]
      refine ⟨hx_ioc.1.le, hx_lt.le, fun i hi1 hin ↦ ?_⟩
      cases i with
      | zero => omega
      | succ k =>
        cases k with
        | zero => exact hdig1
        | succ j =>
          rw [digit_succ_succ, hmap]
          rw [mem_fullCylinder_iff] at hz_cyl
          exact hz_cyl.2.2 (j + 1) (by omega) (by omega)
    · rw [Function.iterate_succ_apply, hmap, hz_iter]

private lemma mobiusEval_theta_not_mem_fullCylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    mobiusEval θ a n θ ∉ fullCylinder θ n a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hak : m ≤ a (k + 1) := ha (k + 1) (Nat.succ_pos k) le_rfl
  have hy_pos : 0 < (a (k + 1) : ℝ) * θ + θ := by
    have : (0 : ℝ) < a (k + 1) := Nat.cast_pos.mpr (hm0.trans_le hak)
    positivity
  rw [mobiusEval_succ θ a k hy_pos]
  set y := 1 / ((a (k + 1) : ℝ) * θ + θ)
  have hy_eq : y = 1 / (((a (k + 1) + 1 : ℕ) : ℝ) * θ) := by
    simp only [y, Nat.cast_add, Nat.cast_one]
    ring
  have hy_ioo : y ∈ Set.Ioo 0 θ := by
    rw [hy_eq]
    exact ⟨by positivity, one_div_lt_self_of_sq hθ0 hm0 hθm (by omega)⟩
  have hdig_y : digit θ y 1 = ((a (k + 1) + 1 : ℕ) : ℕ∞) := by
    have h := (digit_one_and_gaussMap_of_inv_add hθ0 hm0 hθm
      (d := a (k + 1) + 1) (by omega) le_rfl hθ0).2.1
    rwa [add_zero, ← hy_eq] at h
  intro hmem
  rw [mem_fullCylinder_iff] at hmem
  have hdig_n := hmem.2.2 (k + 1) (Nat.succ_pos k) le_rfl
  have hiter : (gaussMap θ)^[k] (mobiusEval θ a k y) = y := by
    cases k with
    | zero => simp
    | succ j =>
      exact (mobiusEval_mem_Ioo_of_mem_Ioo hθ0 hm0 hθm (j + 1) (by omega) a
        (fun i hi1 hij ↦ ha i hi1 (by omega)) y hy_ioo).2.2
  have hdig_eq : digit θ (mobiusEval θ a k y) (k + 1) = digit θ y 1 := by
    rw [digit_succ, hiter, digit_succ, Function.iterate_zero_apply]
  rw [hdig_eq, hdig_y, Nat.cast_inj] at hdig_n
  omega

/-- Counterexample showing that for `n ≥ 2` and `a n = m`, the left/right endpoint
`mobiusEval θ a n 0` does not belong to `ThetaExpansion.fullCylinder θ n a`. -/
theorem fullCylinder_not_mem_mobiusEval_zero {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (h_end : a n = m) :
    mobiusEval θ a n 0 ∉ fullCylinder θ n a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hy_pos : 0 < (a (k + 2) : ℝ) * θ + 0 := by
    have : (0 : ℝ) < a (k + 2) := Nat.cast_pos.mpr (hm0.trans_le (ha (k + 2) (by omega) le_rfl))
    positivity
  rw [mobiusEval_succ θ a (k + 1) hy_pos, add_zero, h_end]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hθ_ne : θ ≠ 0 := hθ0.ne'
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
  have hinv : 1 / ((m : ℝ) * θ) = θ := by
    field_simp
    linarith
  rw [hinv]
  intro hmem
  exact mobiusEval_theta_not_mem_fullCylinder hθ0 hm0 hθm (Nat.succ_pos k)
    (fun i hi1 hik ↦ ha i hi1 (by omega))
    (fullCylinder_antitone θ a (Nat.le_succ (k + 1)) hmem)

private lemma mobiusEval_zero_mem_fullCylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (h_end : n = 1 ∨ m < a n) :
    mobiusEval θ a n 0 ∈ fullCylinder θ n a := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have ha1 : m ≤ a 1 := ha 1 le_rfl le_rfl
    have h1 : mobiusEval θ a 1 0 = 1 / ((a 1 : ℝ) * θ) := by simp [mobiusEval_def]
    rw [h1]
    obtain ⟨hx_ioc, hdig, _⟩ := digit_one_and_gaussMap_of_inv_add hθ0 hm0 hθm ha1 le_rfl hθ0
    rw [mem_fullCylinder_iff]
    refine ⟨?_, ?_, fun i hi1 hil ↦ ?_⟩
    · simpa using hx_ioc.1.le
    · simpa using hx_ioc.2
    · have hi_eq : i = 1 := by omega
      subst hi_eq
      simpa using hdig
  · have hm_lt : m < a n := h_end.resolve_left (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have ha_pos : (0 : ℝ) < a (k + 2) := Nat.cast_pos.mpr (hm0.trans hm_lt)
    have hy_pos : 0 < (a (k + 2) : ℝ) * θ + 0 := by positivity
    rw [mobiusEval_succ θ a (k + 1) hy_pos, add_zero]
    set y := 1 / ((a (k + 2) : ℝ) * θ)
    have hy_ioo : y ∈ Set.Ioo 0 θ :=
      ⟨one_div_pos.mpr (mul_pos ha_pos hθ0), one_div_lt_self_of_sq hθ0 hm0 hθm hm_lt⟩
    obtain ⟨hx_ioo, hx_cyl, hx_iter⟩ :=
      mobiusEval_mem_Ioo_of_mem_Ioo hθ0 hm0 hθm (k + 1) (by omega) a
        (fun i hi1 hik ↦ ha i hi1 (by omega)) y hy_ioo
    have hdig_y : digit θ y 1 = (a (k + 2) : ℕ∞) := by
      have h := (digit_one_and_gaussMap_of_inv_add hθ0 hm0 hθm hm_lt.le le_rfl hθ0).2.1
      rwa [add_zero] at h
    rw [fullCylinder_succ]
    refine ⟨hx_cyl, ?_⟩
    rw [digit_succ, hx_iter, ← Function.iterate_zero_apply (gaussMap θ) y, ← digit_succ, hdig_y]

private lemma exists_mobiusEval_Ico_of_mem_fullCylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ n → m ≤ a i) →
      ∀ x ∈ fullCylinder θ n a, ∃ y ∈ Set.Ico 0 θ, x = mobiusEval θ a n y
  | 0, hn, _, _, _, _ => by omega
  | 1, _, a, ha, x, hx => by
    rw [mem_fullCylinder_iff] at hx
    have hx_icc : x ∈ Set.Icc 0 θ := ⟨hx.1, hx.2.1⟩
    have ha1 : m ≤ a 1 := ha 1 le_rfl le_rfl
    have hdig1 : digit θ x 1 = (a 1 : ℕ∞) := hx.2.2 1 le_rfl le_rfl
    have hx_ioc := (digit_eq_iff_iterate_mem hθ0 hx_icc 0 (hm0.trans_le ha1)).mp hdig1
    rw [Function.iterate_zero_apply, Set.mem_Ioc] at hx_ioc
    have ha1_pos : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (hm0.trans_le ha1)
    have hx_pos : 0 < x := lt_trans (by positivity) hx_ioc.1
    refine ⟨1 / x - (a 1 : ℝ) * θ, ⟨?_, ?_⟩, ?_⟩
    · have hle : (a 1 : ℝ) * θ ≤ 1 / x :=
        (le_one_div hx_pos (mul_pos ha1_pos hθ0)).mp hx_ioc.2
      linarith
    · have hlt : 1 / x < ((a 1 : ℝ) + 1) * θ :=
        (one_div_lt (mul_pos (by positivity) hθ0) hx_pos).mp hx_ioc.1
      linarith
    · simp only [mobiusEval_def, convNum_one, convNumPrev_succ, convNum_zero,
        convDen_one, convDenPrev_succ, convDen_zero]
      have hx_ne : x ≠ 0 := hx_pos.ne'
      field_simp
      ring
  | n + 2, _, a, ha, x, hx => by
    rw [mem_fullCylinder_iff] at hx
    have hx_icc : x ∈ Set.Icc 0 θ := ⟨hx.1, hx.2.1⟩
    have ha1 : m ≤ a 1 := ha 1 le_rfl (by omega)
    have hdig1 : digit θ x 1 = (a 1 : ℕ∞) := hx.2.2 1 le_rfl (by omega)
    have hx_ioc := (digit_eq_iff_iterate_mem hθ0 hx_icc 0 (hm0.trans_le ha1)).mp hdig1
    rw [Function.iterate_zero_apply, Set.mem_Ioc] at hx_ioc
    have ha1_pos : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (hm0.trans_le ha1)
    have hx_pos : 0 < x := lt_trans (by positivity) hx_ioc.1
    have hx_le : x ≤ θ := hx.2.1
    set z := gaussMap θ x
    have hz_eq : z = 1 / x - (a 1 : ℝ) * θ := by
      have hfl : ⌊1 / (θ * x)⌋ = (a 1 : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        have h1 : (a 1 : ℝ) * θ * x ≤ 1 := by
          have h := (le_one_div hx_pos (mul_pos ha1_pos hθ0)).mp hx_ioc.2
          exact (le_div_iff₀ hx_pos).mp h
        have h2 : 1 < ((a 1 : ℝ) + 1) * θ * x := by
          have h := (one_div_lt (mul_pos (by positivity) hθ0) hx_pos).mp hx_ioc.1
          exact (div_lt_iff₀ hx_pos).mp h
        refine ⟨(le_div_iff₀ (mul_pos hθ0 hx_pos)).mpr (by linarith),
          (div_lt_iff₀ (mul_pos hθ0 hx_pos)).mpr (by linarith)⟩
      change gaussMap θ x = 1 / x - (a 1 : ℝ) * θ
      rw [gaussMap_of_mem ⟨hx_pos, hx_le⟩, hfl, Int.cast_natCast]
      ring
    let a' : ℕ → ℕ := fun i ↦ a (i + 1)
    have hz_cyl : z ∈ fullCylinder θ (n + 1) a' := by
      rw [mem_fullCylinder_iff]
      refine ⟨gaussMap_nonneg hθ0 x, (gaussMap_lt hθ0 x).le, fun i hi1 hin ↦ ?_⟩
      cases i with
      | zero => omega
      | succ k =>
        change digit θ (gaussMap θ x) (k + 1) = (a (k + 2) : ℕ∞)
        rw [← digit_succ_succ]
        exact hx.2.2 (k + 2) (by omega) (by omega)
    have ha' : ∀ i, 1 ≤ i → i ≤ n + 1 → m ≤ a' i :=
      fun i hi1 hin ↦ ha (i + 1) (by omega) (by omega)
    obtain ⟨y, hy, hy_eq⟩ :=
      exists_mobiusEval_Ico_of_mem_fullCylinder hθ0 hm0 hθm (n + 1) (by omega) a' ha' z hz_cyl
    refine ⟨y, hy, ?_⟩
    have ha'1 : ∀ i, 1 ≤ i → i ≤ n + 1 → 1 ≤ a' i :=
      fun i hi1 hin ↦ hm0.trans_le (ha' i hi1 hin)
    rw [mobiusEval_succ_shift hθ0 a (n + 1) ha'1 hy.1, ← hy_eq, hz_eq]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp
    ring

/-- M\"obius interval characterization of `ThetaExpansion.fullCylinder θ n a` when `n = 1` or
`m < a n`. -/
theorem mem_fullCylinder_iff_exists_mobiusEval {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (h_end : n = 1 ∨ m < a n) (x : ℝ) :
    x ∈ fullCylinder θ n a ↔ ∃ y ∈ Set.Ico 0 θ, x = mobiusEval θ a n y := by
  constructor
  · exact exists_mobiusEval_Ico_of_mem_fullCylinder hθ0 hm0 hθm n hn a ha x
  · rintro ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · exact mobiusEval_zero_mem_fullCylinder hθ0 hm0 hθm hn ha h_end
    · exact (mobiusEval_mem_Ioo_of_mem_Ioo hθ0 hm0 hθm n hn a ha y ⟨hy_pos, hy.2⟩).2.1

/-- M\"obius interval characterization of `ThetaExpansion.fullCylinder θ n a` when `n ≥ 2` and
`a n = m`. -/
theorem mem_fullCylinder_iff_exists_mobiusEval_of_eq {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ}
    (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (h_end : a n = m) (x : ℝ) :
    x ∈ fullCylinder θ n a ↔ ∃ y ∈ Set.Ioo 0 θ, x = mobiusEval θ a n y := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ :=
      exists_mobiusEval_Ico_of_mem_fullCylinder hθ0 hm0 hθm n (by omega) a ha x hx
    refine ⟨y, ⟨?_, hy.2⟩, rfl⟩
    refine lt_of_le_of_ne hy.1 (fun hy0 ↦ ?_)
    rw [← hy0] at hx
    exact fullCylinder_not_mem_mobiusEval_zero hθ0 hm0 hθm hn ha h_end hx
  · rintro ⟨y, hy, rfl⟩
    exact (mobiusEval_mem_Ioo_of_mem_Ioo hθ0 hm0 hθm n (by omega) a ha y hy).2.1

private lemma continuousOn_mobiusEval {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    ContinuousOn (mobiusEval θ a n) (Set.Icc 0 θ) := by
  have hfun : mobiusEval θ a n =
      fun y ↦ (convNum θ a n + y * convNumPrev θ a n) /
        (convDen θ a n + y * convDenPrev θ a n) :=
    funext (mobiusEval_def θ a n)
  rw [hfun]
  refine ContinuousOn.div
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    (fun y hy ↦ ?_)
  have hq : 0 < convDen θ a n := convDen_pos hθ0 ha
  have hqp : 0 ≤ convDenPrev θ a n := convDenPrev_nonneg hθ0 ha
  have hy0 : 0 ≤ y := hy.1
  positivity

/-- Half-open interval formula for `ThetaExpansion.fullCylinder θ n a` when `n ≥ 1` is even and
`m < a n`. -/
theorem fullCylinder_eq_Ico_of_even {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) (hn_even : Even n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (h_end : m < a n) :
    fullCylinder θ n a = Set.Ico (mobiusEval θ a n 0) (mobiusEval θ a n θ) := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  have hmono : StrictMonoOn (mobiusEval θ a n) (Set.Ici 0) :=
    fun _ hy₁ _ hy₂ hy ↦ mobiusEval_strictMono_of_even hθ0 hn_even ha1 hy₁ hy
  ext x
  rw [mem_fullCylinder_iff_exists_mobiusEval hθ0 hm0 hθm hn ha (Or.inr h_end)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hmono.monotoneOn le_rfl hy.1 hy.1, hmono hy.1 hθ0.le hy.2⟩
  · rintro ⟨hx0, hxθ⟩
    obtain ⟨y, hy_icc, rfl⟩ :=
      intermediate_value_Icc hθ0.le (continuousOn_mobiusEval hθ0 ha1) ⟨hx0, hxθ.le⟩
    refine ⟨y, ⟨hy_icc.1, lt_of_le_of_ne hy_icc.2 (fun hyθ ↦ ?_)⟩, rfl⟩
    rw [hyθ] at hxθ
    exact lt_irrefl _ hxθ

/-- Half-open interval formula for `ThetaExpansion.fullCylinder θ n a` when `n` is odd and
`n = 1 ∨ m < a n`. -/
theorem fullCylinder_eq_Ioc_of_odd {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn_odd : Odd n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (h_end : n = 1 ∨ m < a n) :
    fullCylinder θ n a = Set.Ioc (mobiusEval θ a n θ) (mobiusEval θ a n 0) := by
  have hn : 1 ≤ n := hn_odd.pos
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  have hanti : StrictAntiOn (mobiusEval θ a n) (Set.Ici 0) :=
    fun _ hy₁ _ hy₂ hy ↦ mobiusEval_strictAnti_of_odd hθ0 hn_odd ha1 hy₁ hy
  ext x
  rw [mem_fullCylinder_iff_exists_mobiusEval hθ0 hm0 hθm hn ha h_end]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hanti hy.1 hθ0.le hy.2, hanti.antitoneOn le_rfl hy.1 hy.1⟩
  · rintro ⟨hxθ, hx0⟩
    obtain ⟨y, hy_icc, rfl⟩ :=
      intermediate_value_Icc' hθ0.le (continuousOn_mobiusEval hθ0 ha1) ⟨hxθ.le, hx0⟩
    refine ⟨y, ⟨hy_icc.1, lt_of_le_of_ne hy_icc.2 (fun hyθ ↦ ?_)⟩, rfl⟩
    rw [hyθ] at hxθ
    exact lt_irrefl _ hxθ

/-- Open interval formula for `ThetaExpansion.fullCylinder θ n a` when `n ≥ 2` is even and
`a n = m`. -/
theorem fullCylinder_eq_Ioo_of_even {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 2 ≤ n) (hn_even : Even n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (h_end : a n = m) :
    fullCylinder θ n a = Set.Ioo (mobiusEval θ a n 0) (mobiusEval θ a n θ) := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  have hmono : StrictMonoOn (mobiusEval θ a n) (Set.Ici 0) :=
    fun _ hy₁ _ hy₂ hy ↦ mobiusEval_strictMono_of_even hθ0 hn_even ha1 hy₁ hy
  ext x
  rw [mem_fullCylinder_iff_exists_mobiusEval_of_eq hθ0 hm0 hθm hn ha h_end]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hmono le_rfl hy.1.le hy.1, hmono hy.1.le hθ0.le hy.2⟩
  · rintro ⟨hx0, hxθ⟩
    obtain ⟨y, hy_icc, rfl⟩ :=
      intermediate_value_Icc hθ0.le (continuousOn_mobiusEval hθ0 ha1) ⟨hx0.le, hxθ.le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_icc.1 (fun hy0 ↦ ?_),
      lt_of_le_of_ne hy_icc.2 (fun hyθ ↦ ?_)⟩, rfl⟩
    · rw [← hy0] at hx0
      exact lt_irrefl _ hx0
    · rw [hyθ] at hxθ
      exact lt_irrefl _ hxθ

/-- Open interval formula for `ThetaExpansion.fullCylinder θ n a` when `n ≥ 2` is odd and
`a n = m`. -/
theorem fullCylinder_eq_Ioo_of_odd {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 2 ≤ n) (hn_odd : Odd n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (h_end : a n = m) :
    fullCylinder θ n a = Set.Ioo (mobiusEval θ a n θ) (mobiusEval θ a n 0) := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  have hanti : StrictAntiOn (mobiusEval θ a n) (Set.Ici 0) :=
    fun _ hy₁ _ hy₂ hy ↦ mobiusEval_strictAnti_of_odd hθ0 hn_odd ha1 hy₁ hy
  ext x
  rw [mem_fullCylinder_iff_exists_mobiusEval_of_eq hθ0 hm0 hθm hn ha h_end]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hanti hy.1.le hθ0.le hy.2, hanti le_rfl hy.1.le hy.1⟩
  · rintro ⟨hxθ, hx0⟩
    obtain ⟨y, hy_icc, rfl⟩ :=
      intermediate_value_Icc' hθ0.le (continuousOn_mobiusEval hθ0 ha1) ⟨hxθ.le, hx0.le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_icc.1 (fun hy0 ↦ ?_),
      lt_of_le_of_ne hy_icc.2 (fun hyθ ↦ ?_)⟩, rfl⟩
    · rw [← hy0] at hx0
      exact lt_irrefl _ hx0
    · rw [hyθ] at hxθ
      exact lt_irrefl _ hxθ

/-- Every full cylinder of order `n ≥ 1` contains the open interval between its endpoints. -/
theorem Ioo_subset_fullCylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    Set.Ioo (min (mobiusEval θ a n 0) (mobiusEval θ a n θ))
      (max (mobiusEval θ a n 0) (mobiusEval θ a n θ)) ⊆ fullCylinder θ n a := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  intro x hx
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hle : mobiusEval θ a n 0 ≤ mobiusEval θ a n θ :=
      (mobiusEval_strictMono_of_even hθ0 hn_even ha1 le_rfl hθ0).le
    rw [min_eq_left hle, max_eq_right hle] at hx
    obtain ⟨y, hy_icc, rfl⟩ :=
      intermediate_value_Icc hθ0.le (continuousOn_mobiusEval hθ0 ha1) (Set.Ioo_subset_Icc_self hx)
    have hy_ioo : y ∈ Set.Ioo 0 θ := by
      refine ⟨lt_of_le_of_ne hy_icc.1 (fun hy0 ↦ ?_), lt_of_le_of_ne hy_icc.2 (fun hyθ ↦ ?_)⟩
      · rw [← hy0] at hx
        exact lt_irrefl _ hx.1
      · rw [hyθ] at hx
        exact lt_irrefl _ hx.2
    exact (mobiusEval_mem_Ioo_of_mem_Ioo hθ0 hm0 hθm n hn a ha y hy_ioo).2.1
  · have hle : mobiusEval θ a n θ ≤ mobiusEval θ a n 0 :=
      (mobiusEval_strictAnti_of_odd hθ0 hn_odd ha1 le_rfl hθ0).le
    rw [min_eq_right hle, max_eq_left hle] at hx
    obtain ⟨y, hy_icc, rfl⟩ :=
      intermediate_value_Icc' hθ0.le (continuousOn_mobiusEval hθ0 ha1) (Set.Ioo_subset_Icc_self hx)
    have hy_ioo : y ∈ Set.Ioo 0 θ := by
      refine ⟨lt_of_le_of_ne hy_icc.1 (fun hy0 ↦ ?_), lt_of_le_of_ne hy_icc.2 (fun hyθ ↦ ?_)⟩
      · rw [← hy0] at hx
        exact lt_irrefl _ hx.2
      · rw [hyθ] at hx
        exact lt_irrefl _ hx.1
    exact (mobiusEval_mem_Ioo_of_mem_Ioo hθ0 hm0 hθm n hn a ha y hy_ioo).2.1

/-- Every full cylinder is contained in the closed interval between its M\"obius endpoints. -/
theorem fullCylinder_subset_Icc {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (n : ℕ) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    fullCylinder θ n a ⊆
      Set.Icc (min (mobiusEval θ a n 0) (mobiusEval θ a n θ))
        (max (mobiusEval θ a n 0) (mobiusEval θ a n θ)) := by
  cases n with
  | zero =>
    rw [fullCylinder_zero, mobiusEval_zero, mobiusEval_zero, min_eq_left hθ0.le,
      max_eq_right hθ0.le]
  | succ k =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ :=
      exists_mobiusEval_Ico_of_mem_fullCylinder hθ0 hm0 hθm (k + 1) (Nat.succ_pos k) a ha x hx
    have ha1 : ∀ i, 1 ≤ i → i ≤ k + 1 → 1 ≤ a i := fun i hi1 hik ↦ hm0.trans_le (ha i hi1 hik)
    rcases Nat.even_or_odd (k + 1) with hk_even | hk_odd
    · have hmono : StrictMonoOn (mobiusEval θ a (k + 1)) (Set.Ici 0) :=
        fun _ hy₁ _ hy₂ hy_lt ↦ mobiusEval_strictMono_of_even hθ0 hk_even ha1 hy₁ hy_lt
      have h0 : mobiusEval θ a (k + 1) 0 ≤ mobiusEval θ a (k + 1) y :=
        hmono.monotoneOn le_rfl hy.1 hy.1
      have hθ : mobiusEval θ a (k + 1) y ≤ mobiusEval θ a (k + 1) θ :=
        (hmono hy.1 hθ0.le hy.2).le
      exact ⟨le_trans (min_le_left _ _) h0, le_trans hθ (le_max_right _ _)⟩
    · have hanti : StrictAntiOn (mobiusEval θ a (k + 1)) (Set.Ici 0) :=
        fun _ hy₁ _ hy₂ hy_lt ↦ mobiusEval_strictAnti_of_odd hθ0 hk_odd ha1 hy₁ hy_lt
      have hθ : mobiusEval θ a (k + 1) θ ≤ mobiusEval θ a (k + 1) y :=
        (hanti hy.1 hθ0.le hy.2).le
      have h0 : mobiusEval θ a (k + 1) y ≤ mobiusEval θ a (k + 1) 0 :=
        hanti.antitoneOn le_rfl hy.1 hy.1
      exact ⟨le_trans (min_le_right _ _) hθ, le_trans h0 (le_max_left _ _)⟩

private lemma mobiusEval_zero_lt_or_gt_theta {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    min (mobiusEval θ a n 0) (mobiusEval θ a n θ) <
      max (mobiusEval θ a n 0) (mobiusEval θ a n θ) := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · exact min_lt_max.mpr
      (mobiusEval_strictMono_of_even hθ0 hn_even ha1 le_rfl hθ0).ne
  · exact min_lt_max.mpr
      (mobiusEval_strictAnti_of_odd hθ0 hn_odd ha1 le_rfl hθ0).ne'

/-- The topological closure of any irrational cylinder of order `n ≥ 1` is the closed interval
between its M\"obius endpoints. -/
theorem closure_cylinder_eq_Icc {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    closure (cylinder θ n a) =
      Set.Icc (min (mobiusEval θ a n 0) (mobiusEval θ a n θ))
        (max (mobiusEval θ a n 0) (mobiusEval θ a n θ)) := by
  set u := min (mobiusEval θ a n 0) (mobiusEval θ a n θ)
  set v := max (mobiusEval θ a n 0) (mobiusEval θ a n θ)
  have huv : u < v := mobiusEval_zero_lt_or_gt_theta hθ0 hm0 ha
  refine le_antisymm ?_ ?_
  · exact closure_minimal
      ((cylinder_subset_fullCylinder θ n a).trans (fullCylinder_subset_Icc hθ0 hm0 hθm n ha))
      isClosed_Icc
  · rw [← closure_Ioo huv.ne]
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hu'v' : max u (x - ε) < min v (x + ε) :=
      lt_min (max_lt huv (by linarith [hx.2])) (max_lt (lt_trans hx.1 (by linarith)) (by linarith))
    obtain ⟨r, hr_irr, hr_low, hr_high⟩ := exists_irrational_btwn hu'v'
    have hr_ioo : r ∈ Set.Ioo u v :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hr_low, lt_of_lt_of_le hr_high (min_le_left _ _)⟩
    have hr_full : r ∈ fullCylinder θ n a := Ioo_subset_fullCylinder hθ0 hm0 hθm hn ha hr_ioo
    rw [mem_fullCylinder_iff] at hr_full
    refine ⟨r, ?_, ?_⟩
    · rw [mem_cylinder_iff]
      exact ⟨hr_full.1, hr_full.2.1, hr_irr, hr_full.2.2⟩
    · rw [Real.dist_eq, abs_sub_lt_iff]
      constructor
      · linarith [le_max_right u (x - ε)]
      · linarith [min_le_right v (x + ε)]

end Cylinders

section LengthBounds

private lemma abs_mobiusEval_zero_sub_theta {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    |mobiusEval θ a n 0 - mobiusEval θ a n θ| =
      θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n)) := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  rw [abs_mobiusEval_sub hθ0 ha1 le_rfl hθ0.le]
  simp only [zero_sub, abs_neg, abs_of_pos hθ0, zero_mul, add_zero]

/-- Exact diameter of an irrational cylinder of order `n ≥ 1`. -/
theorem diam_cylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    Metric.diam (cylinder θ n a) =
      θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n)) := by
  have huv : min (mobiusEval θ a n 0) (mobiusEval θ a n θ) ≤
      max (mobiusEval θ a n 0) (mobiusEval θ a n θ) :=
    (mobiusEval_zero_lt_or_gt_theta hθ0 hm0 ha).le
  rw [← Metric.diam_closure, closure_cylinder_eq_Icc hθ0 hm0 hθm hn ha,
    Real.diam_Icc huv, max_sub_min_eq_abs, abs_sub_comm,
    abs_mobiusEval_zero_sub_theta hθ0 hm0 ha]

/-- Exact extended diameter of an irrational cylinder of order `n ≥ 1`. -/
theorem ediam_cylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    Metric.ediam (cylinder θ n a) =
      ENNReal.ofReal (θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n))) := by
  rw [← Metric.ediam_closure, closure_cylinder_eq_Icc hθ0 hm0 hθm hn ha,
    Real.ediam_Icc, max_sub_min_eq_abs, abs_sub_comm,
    abs_mobiusEval_zero_sub_theta hθ0 hm0 ha]

/-- Exact Lebesgue measure of an irrational cylinder of order `n ≥ 1`. -/
theorem volume_cylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    MeasureTheory.volume (cylinder θ n a) =
      ENNReal.ofReal (θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n))) := by
  set u := min (mobiusEval θ a n 0) (mobiusEval θ a n θ)
  set v := max (mobiusEval θ a n 0) (mobiusEval θ a n θ)
  have hlen : v - u = θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n)) := by
    rw [max_sub_min_eq_abs, abs_sub_comm, abs_mobiusEval_zero_sub_theta hθ0 hm0 ha]
  rw [← hlen]
  refine le_antisymm ?_ ?_
  · calc
      MeasureTheory.volume (cylinder θ n a) ≤ MeasureTheory.volume (Set.Icc u v) :=
        MeasureTheory.measure_mono
          ((cylinder_subset_fullCylinder θ n a).trans (fullCylinder_subset_Icc hθ0 hm0 hθm n ha))
      _ = ENNReal.ofReal (v - u) := Real.volume_Icc
  · have hsub : Set.Ioo u v ⊆ cylinder θ n a ∪ Set.range ((↑) : ℚ → ℝ) := by
      intro x hx
      by_cases hirr : Irrational x
      · left
        have hfull := Ioo_subset_fullCylinder hθ0 hm0 hθm hn ha hx
        rw [mem_fullCylinder_iff] at hfull
        rw [mem_cylinder_iff]
        exact ⟨hfull.1, hfull.2.1, hirr, hfull.2.2⟩
      · right
        rw [Irrational, not_not] at hirr
        exact hirr
    have hq_null : MeasureTheory.volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
      (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero MeasureTheory.volume
    calc
      ENNReal.ofReal (v - u) = MeasureTheory.volume (Set.Ioo u v) := Real.volume_Ioo.symm
      _ ≤ MeasureTheory.volume (cylinder θ n a ∪ Set.range ((↑) : ℚ → ℝ)) :=
        MeasureTheory.measure_mono hsub
      _ ≤ MeasureTheory.volume (cylinder θ n a) +
            MeasureTheory.volume (Set.range ((↑) : ℚ → ℝ)) :=
        MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume (cylinder θ n a) := by rw [hq_null, add_zero]

/-- Exact real-valued Lebesgue measure of an irrational cylinder of order `n ≥ 1`. -/
theorem volume_real_cylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    MeasureTheory.volume.real (cylinder θ n a) =
      θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n)) := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  have hq : 0 < convDen θ a n := convDen_pos hθ0 ha1
  have hqp : 0 ≤ convDenPrev θ a n := convDenPrev_nonneg hθ0 ha1
  have hnonneg : 0 ≤ θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n)) := by
    positivity
  rw [MeasureTheory.Measure.real, volume_cylinder hθ0 hm0 hθm hn ha,
    ENNReal.toReal_ofReal hnonneg]

/-- Two-sided `Q_n⁻²` diameter bounds for an irrational cylinder of order `n ≥ 1`. -/
theorem cylinder_diam_bounds {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    θ / ((1 + θ ^ 2) * convDen θ a n ^ 2) ≤ Metric.diam (cylinder θ n a) ∧
      Metric.diam (cylinder θ n a) ≤ θ / convDen θ a n ^ 2 := by
  rw [diam_cylinder hθ0 hm0 hθm hn ha]
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i := fun i hi1 hin ↦ hm0.trans_le (ha i hi1 hin)
  have hq : 0 < convDen θ a n := convDen_pos hθ0 ha1
  have hqp : 0 ≤ convDenPrev θ a n := convDenPrev_nonneg hθ0 ha1
  have hqp_le : convDenPrev θ a n ≤ θ * convDen θ a n :=
    convDenPrev_le_mul_convDen hθ0 hm0 hθm ha
  have hlow_den : convDen θ a n ^ 2 ≤
      convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n) := by
    have h1 : convDen θ a n ≤ convDen θ a n + θ * convDenPrev θ a n := by
      linarith [mul_nonneg hθ0.le hqp]
    calc
      convDen θ a n ^ 2 = convDen θ a n * convDen θ a n := sq _
      _ ≤ convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n) := by gcongr
  have hhigh_den : convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n) ≤
      (1 + θ ^ 2) * convDen θ a n ^ 2 := by
    calc
      convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n)
        ≤ convDen θ a n * (convDen θ a n + θ * (θ * convDen θ a n)) := by gcongr
      _ = (1 + θ ^ 2) * convDen θ a n ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_left hθ0.le (by positivity) hhigh_den
  · exact div_le_div_of_nonneg_left hθ0.le (by positivity) hlow_den

/-- Distance bound between any two elements of a full cylinder of order `n ≥ 1`. -/
theorem dist_le_of_mem_fullCylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ fullCylinder θ n a) (hx₂ : x₂ ∈ fullCylinder θ n a) :
    |x₁ - x₂| ≤ θ / convDen θ a n ^ 2 := by
  have hsub := fullCylinder_subset_Icc hθ0 hm0 hθm n ha
  have h1 := hsub hx₁
  have h2 := hsub hx₂
  set u := min (mobiusEval θ a n 0) (mobiusEval θ a n θ)
  set v := max (mobiusEval θ a n 0) (mobiusEval θ a n θ)
  have habs : |x₁ - x₂| ≤ v - u := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hlen : v - u = Metric.diam (cylinder θ n a) := by
    rw [diam_cylinder hθ0 hm0 hθm hn ha, max_sub_min_eq_abs, abs_sub_comm,
      abs_mobiusEval_zero_sub_theta hθ0 hm0 ha]
  exact habs.trans (hlen ▸ (cylinder_diam_bounds hθ0 hm0 hθm hn ha).2)

end LengthBounds

section SequenceCoding

/-- Canonical infinite sequence coding map $w \mapsto \lim_{n \to \infty} \psi_n(\theta; w; 0)$. -/
noncomputable def evalSeq (θ : ℝ) (w : ℕ → ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ mobiusEval θ w n 0)

/-- Definitional unfolding of `ThetaExpansion.evalSeq`. -/
theorem evalSeq_def (θ : ℝ) (w : ℕ → ℕ) :
    evalSeq θ w = Filter.limUnder Filter.atTop (fun n ↦ mobiusEval θ w n 0) := rfl

/-- `ThetaExpansion.evalSeq θ w` depends only on the 1-based digits `(w n)_{n ≥ 1}`. -/
theorem evalSeq_congr {θ : ℝ} {w₁ w₂ : ℕ → ℕ} (h : ∀ n, 1 ≤ n → w₁ n = w₂ n) :
    evalSeq θ w₁ = evalSeq θ w₂ := by
  rw [evalSeq_def, evalSeq_def]
  congr 1
  ext n
  exact mobiusEval_congr θ 0 (fun i hi1 _ ↦ h i hi1)

private noncomputable def endMin (θ : ℝ) (w : ℕ → ℕ) (n : ℕ) : ℝ :=
  min (mobiusEval θ w n 0) (mobiusEval θ w n θ)

private noncomputable def endMax (θ : ℝ) (w : ℕ → ℕ) (n : ℕ) : ℝ :=
  max (mobiusEval θ w n 0) (mobiusEval θ w n θ)

private lemma mobiusEval_succ_mem_Icc {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k)
    (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 θ) :
    mobiusEval θ w (n + 1) y ∈ Set.Icc (endMin θ w n) (endMax θ w n) := by
  have hw1 : m ≤ w (n + 1) := hw (n + 1) (Nat.succ_pos n)
  have hw_pos : (0 : ℝ) < w (n + 1) := Nat.cast_pos.mpr (hm0.trans_le hw1)
  have hden_pos : 0 < (w (n + 1) : ℝ) * θ + y := by
    have hy0 : 0 ≤ y := hy.1
    positivity
  rw [mobiusEval_succ θ w n hden_pos]
  set z := 1 / ((w (n + 1) : ℝ) * θ + y)
  have hz0 : 0 ≤ z := one_div_nonneg.mpr hden_pos.le
  have hzθ : z ≤ θ := by
    calc
      z ≤ 1 / ((w (n + 1) : ℝ) * θ) :=
        one_div_le_one_div_of_le (mul_pos hw_pos hθ0) (by linarith [hy.1])
      _ ≤ θ := one_div_le_self_of_sq hθ0 hm0 hθm hw1
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ w i :=
    fun i hi1 _ ↦ hm0.trans_le (hw i hi1)
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hmono : StrictMonoOn (mobiusEval θ w n) (Set.Ici 0) :=
      fun _ hy₁ _ hy₂ hy_lt ↦ mobiusEval_strictMono_of_even hθ0 hn_even ha1 hy₁ hy_lt
    exact ⟨le_trans (min_le_left _ _) (hmono.monotoneOn le_rfl hz0 hz0),
      le_trans (hmono.monotoneOn hz0 hθ0.le hzθ) (le_max_right _ _)⟩
  · have hanti : StrictAntiOn (mobiusEval θ w n) (Set.Ici 0) :=
      fun _ hy₁ _ hy₂ hy_lt ↦ mobiusEval_strictAnti_of_odd hθ0 hn_odd ha1 hy₁ hy_lt
    exact ⟨le_trans (min_le_right _ _) (hanti.antitoneOn hz0 hθ0.le hzθ),
      le_trans (hanti.antitoneOn le_rfl hz0 hz0) (le_max_left _ _)⟩

private lemma mobiusEval_add_two_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k)
    (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) :
    mobiusEval θ w (n + 2) y ∈ Set.Ioo (endMin θ w n) (endMax θ w n) := by
  have hw2 : m ≤ w (n + 2) := hw (n + 2) (by omega)
  have hw2_pos : (0 : ℝ) < w (n + 2) := Nat.cast_pos.mpr (hm0.trans_le hw2)
  have hden2_pos : 0 < (w (n + 2) : ℝ) * θ + y := by positivity
  rw [mobiusEval_succ θ w (n + 1) hden2_pos]
  set z₁ := 1 / ((w (n + 2) : ℝ) * θ + y)
  have hz₁_pos : 0 < z₁ := one_div_pos.mpr hden2_pos
  have hw1 : m ≤ w (n + 1) := hw (n + 1) (by omega)
  have hw1_pos : (0 : ℝ) < w (n + 1) := Nat.cast_pos.mpr (hm0.trans_le hw1)
  have hden1_pos : 0 < (w (n + 1) : ℝ) * θ + z₁ := by positivity
  rw [mobiusEval_succ θ w n hden1_pos]
  set z₂ := 1 / ((w (n + 1) : ℝ) * θ + z₁)
  have hz₂_pos : 0 < z₂ := one_div_pos.mpr hden1_pos
  have hz₂_lt : z₂ < θ := by
    calc
      z₂ < 1 / ((w (n + 1) : ℝ) * θ) :=
        one_div_lt_one_div_of_lt (mul_pos hw1_pos hθ0) (by linarith)
      _ ≤ θ := one_div_le_self_of_sq hθ0 hm0 hθm hw1
  have ha1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ w i :=
    fun i hi1 _ ↦ hm0.trans_le (hw i hi1)
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hmono : StrictMonoOn (mobiusEval θ w n) (Set.Ici 0) :=
      fun _ hy₁ _ hy₂ hy ↦ mobiusEval_strictMono_of_even hθ0 hn_even ha1 hy₁ hy
    exact ⟨lt_of_le_of_lt (min_le_left _ _) (hmono le_rfl hz₂_pos.le hz₂_pos),
      lt_of_lt_of_le (hmono hz₂_pos.le hθ0.le hz₂_lt) (le_max_right _ _)⟩
  · have hanti : StrictAntiOn (mobiusEval θ w n) (Set.Ici 0) :=
      fun _ hy₁ _ hy₂ hy ↦ mobiusEval_strictAnti_of_odd hθ0 hn_odd ha1 hy₁ hy
    exact ⟨lt_of_le_of_lt (min_le_right _ _) (hanti hz₂_pos.le hθ0.le hz₂_lt),
      lt_of_lt_of_le (hanti le_rfl hz₂_pos.le hz₂_pos) (le_max_left _ _)⟩

private lemma monotone_endMin {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) :
    Monotone (endMin θ w) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h0 := (mobiusEval_succ_mem_Icc hθ0 hm0 hθm hw n ⟨le_rfl, hθ0.le⟩).1
  have hθ := (mobiusEval_succ_mem_Icc hθ0 hm0 hθm hw n ⟨hθ0.le, le_rfl⟩).1
  exact le_min h0 hθ

private lemma antitone_endMax {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) :
    Antitone (endMax θ w) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h0 := (mobiusEval_succ_mem_Icc hθ0 hm0 hθm hw n ⟨le_rfl, hθ0.le⟩).2
  have hθ := (mobiusEval_succ_mem_Icc hθ0 hm0 hθm hw n ⟨hθ0.le, le_rfl⟩).2
  exact max_le h0 hθ

private lemma endMin_lt_add_two {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) (n : ℕ) :
    endMin θ w n < endMin θ w (n + 2) := by
  have h0 := (mobiusEval_add_two_mem_Ioo hθ0 hm0 hθm hw n le_rfl).1
  have hθ := (mobiusEval_add_two_mem_Ioo hθ0 hm0 hθm hw n hθ0.le).1
  exact lt_min h0 hθ

private lemma endMax_add_two_lt {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) (n : ℕ) :
    endMax θ w (n + 2) < endMax θ w n := by
  have h0 := (mobiusEval_add_two_mem_Ioo hθ0 hm0 hθm hw n le_rfl).2
  have hθ := (mobiusEval_add_two_mem_Ioo hθ0 hm0 hθm hw n hθ0.le).2
  exact max_lt h0 hθ

private lemma tendsto_mul_inv_add_one_pow (θ : ℝ) {m : ℕ} (hm0 : 0 < m) :
    Filter.Tendsto (fun k : ℕ ↦ θ * ((m : ℝ) + 1)⁻¹ ^ k) Filter.atTop (𝓝 0) := by
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    linarith
  have h0 : Filter.Tendsto (fun k : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hm1)
  simpa using h0.const_mul θ

private lemma div_convDen_odd_sq_le {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) (k : ℕ) :
    θ / convDen θ w (2 * k + 1) ^ 2 ≤ θ * ((m : ℝ) + 1)⁻¹ ^ k := by
  have hexp := exponential_growth hθ0 hm0 hθm (by omega : 1 ≤ 2 * k + 1)
    (fun i hi1 _ ↦ hw i hi1)
  have hk_eq : (((2 * k + 1 : ℕ) : ℝ) - 1) / 2 = (k : ℝ) := by
    push_cast
    ring
  rw [hk_eq, Real.rpow_natCast] at hexp
  have hpow_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ k := by positivity
  have hpow_sq : ((m : ℝ) + 1) ^ k ≤ convDen θ w (2 * k + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k := by
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      exact one_le_pow₀ this
    calc
      ((m : ℝ) + 1) ^ k = 1 * ((m : ℝ) + 1) ^ k := (one_mul _).symm
      _ ≤ ((m : ℝ) + 1) ^ k * ((m : ℝ) + 1) ^ k := by gcongr
      _ = (((m : ℝ) + 1) ^ k) ^ 2 := (sq _).symm
      _ ≤ convDen θ w (2 * k + 1) ^ 2 := by gcongr
  rw [inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hθ0.le hpow_pos hpow_sq

private lemma tendsto_endMax_sub_endMin {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) :
    Filter.Tendsto (fun n ↦ endMax θ w n - endMin θ w n) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_mul_inv_add_one_pow θ hm0)) ε hε
  refine ⟨2 * K + 1, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ endMax θ w n - endMin θ w n := sub_nonneg.mpr min_le_max
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hle_odd : endMax θ w n - endMin θ w n ≤
      endMax θ w (2 * K + 1) - endMin θ w (2 * K + 1) := by
    have hmax := antitone_endMax hθ0 hm0 hθm hw hn
    have hmin := monotone_endMin hθ0 hm0 hθm hw hn
    linarith
  have hlen : endMax θ w (2 * K + 1) - endMin θ w (2 * K + 1) =
      Metric.diam (cylinder θ (2 * K + 1) w) := by
    rw [diam_cylinder hθ0 hm0 hθm (by omega) (fun i hi1 _ ↦ hw i hi1),
      endMax, endMin, max_sub_min_eq_abs, abs_sub_comm,
      abs_mobiusEval_zero_sub_theta hθ0 hm0 (fun i hi1 _ ↦ hw i hi1)]
  have hbound : Metric.diam (cylinder θ (2 * K + 1) w) ≤
      θ / convDen θ w (2 * K + 1) ^ 2 :=
    (cylinder_diam_bounds hθ0 hm0 hθm (by omega) (fun i hi1 _ ↦ hw i hi1)).2
  have hdiv_le := div_convDen_odd_sq_le hθ0 hm0 hθm hw K
  have hK_lt := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK_lt
  linarith

private lemma tendsto_mobiusEval_zero {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) :
    Filter.Tendsto (fun n ↦ mobiusEval θ w n 0) Filter.atTop (𝓝 (evalSeq θ w)) ∧
      ∀ n : ℕ, evalSeq θ w ∈ Set.Ioo (endMin θ w n) (endMax θ w n) := by
  have hmono := monotone_endMin hθ0 hm0 hθm hw
  have hanti := antitone_endMax hθ0 hm0 hθm hw
  have hbdd_above : BddAbove (Set.range (endMin θ w)) := by
    refine ⟨endMax θ w 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact min_le_max.trans (hanti (Nat.zero_le n))
  have hbdd_below : BddBelow (Set.range (endMax θ w)) := by
    refine ⟨endMin θ w 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hmono (Nat.zero_le n)).trans min_le_max
  have ht_min : Filter.Tendsto (endMin θ w) Filter.atTop (𝓝 (⨆ k, endMin θ w k)) :=
    tendsto_atTop_ciSup hmono hbdd_above
  have ht_max : Filter.Tendsto (endMax θ w) Filter.atTop (𝓝 (⨅ k, endMax θ w k)) :=
    tendsto_atTop_ciInf hanti hbdd_below
  have hlim_eq : ⨅ k, endMax θ w k = ⨆ k, endMin θ w k := by
    have hsub := ht_max.sub ht_min
    have hzero := tendsto_endMax_sub_endMin hθ0 hm0 hθm hw
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub hzero)
  rw [hlim_eq] at ht_max
  have ht_mob : Filter.Tendsto (fun n ↦ mobiusEval θ w n 0) Filter.atTop
      (𝓝 (⨆ k, endMin θ w k)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht_min ht_max
      (fun _ ↦ min_le_left _ _) (fun _ ↦ le_max_left _ _)
  have heval : evalSeq θ w = ⨆ k, endMin θ w k := by
    rw [evalSeq_def]
    exact ht_mob.limUnder_eq
  rw [← heval] at ht_mob
  refine ⟨ht_mob, fun n ↦ ?_⟩
  have h1 : endMin θ w (n + 2) ≤ evalSeq θ w := by
    rw [heval]
    exact le_ciSup hbdd_above (n + 2)
  have h2 : evalSeq θ w ≤ endMax θ w (n + 2) := by
    rw [heval, ← hlim_eq]
    exact ciInf_le hbdd_below (n + 2)
  exact ⟨lt_of_lt_of_le (endMin_lt_add_two hθ0 hm0 hθm hw n) h1,
    lt_of_le_of_lt h2 (endMax_add_two_lt hθ0 hm0 hθm hw n)⟩

/-- Every canonical sequence coding point `evalSeq θ w` lies strictly inside `(0, θ)`. -/
theorem evalSeq_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) :
    evalSeq θ w ∈ Set.Ioo 0 θ := by
  have h := (tendsto_mobiusEval_zero hθ0 hm0 hθm hw).2 0
  simpa [endMin, endMax, min_eq_left hθ0.le, max_eq_right hθ0.le] using h

/-- Every canonical sequence coding point `evalSeq θ w` belongs to every cylinder
`fullCylinder θ n w`. -/
theorem evalSeq_mem_fullCylinder {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) (n : ℕ) :
    evalSeq θ w ∈ fullCylinder θ n w := by
  cases n with
  | zero =>
    rw [fullCylinder_zero]
    exact Set.Ioo_subset_Icc_self (evalSeq_mem_Ioo hθ0 hm0 hθm hw)
  | succ k =>
    exact Ioo_subset_fullCylinder hθ0 hm0 hθm (Nat.succ_pos k)
      (fun i hi1 _ ↦ hw i hi1) ((tendsto_mobiusEval_zero hθ0 hm0 hθm hw).2 (k + 1))

/-- The `n`-th extended digit of `evalSeq θ w` equals `w n` for all `n ≥ 1`. -/
theorem digit_evalSeq {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k)
    {n : ℕ} (hn : 1 ≤ n) :
    digit θ (evalSeq θ w) n = (w n : ℕ∞) := by
  have hmem := evalSeq_mem_fullCylinder hθ0 hm0 hθm hw n
  rw [mem_fullCylinder_iff] at hmem
  exact hmem.2.2 n hn le_rfl

/-- Every canonical sequence coding point `evalSeq θ w` has a non-terminating $\theta$-expansion. -/
theorem infiniteExpansion_evalSeq {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k) :
    InfiniteExpansion θ (evalSeq θ w) := by
  rw [infiniteExpansion_def]
  intro n hn
  rw [digit_evalSeq hθ0 hm0 hθm hw hn]
  exact ENat.natCast_ne_top _

/-- The `n`-th natural-number digit of `evalSeq θ w` equals `w n` for all `n ≥ 1`. -/
theorem natDigit_evalSeq {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ k, 1 ≤ k → m ≤ w k)
    {n : ℕ} (hn : 1 ≤ n) :
    natDigit θ (evalSeq θ w) n = w n := by
  rw [natDigit_def, digit_evalSeq hθ0 hm0 hθm hw hn]
  rfl

/-- Reconstruction identity: any `x ∈ [0, θ]` with a non-terminating $\theta$-expansion equals the
canonical coding of its digit sequence `natDigit θ x`. -/
theorem evalSeq_natDigit_eq {θ x : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hx : x ∈ Set.Icc 0 θ) (hinf : InfiniteExpansion θ x) :
    evalSeq θ (natDigit θ x) = x := by
  let w : ℕ → ℕ := natDigit θ x
  have hw : ∀ k, 1 ≤ k → m ≤ w k :=
    fun k hk ↦ le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hx hinf hk
  have hle_geo : ∀ k : ℕ, |evalSeq θ w - x| ≤ θ * ((m : ℝ) + 1)⁻¹ ^ k := by
    intro k
    have hx_cyl : x ∈ fullCylinder θ (2 * k + 1) w := by
      rw [mem_fullCylinder_iff]
      exact ⟨hx.1, hx.2, fun i hi1 _ ↦ (coe_natDigit_eq_digit hinf hi1).symm⟩
    have heval_cyl : evalSeq θ w ∈ fullCylinder θ (2 * k + 1) w :=
      evalSeq_mem_fullCylinder hθ0 hm0 hθm hw (2 * k + 1)
    have hdist := dist_le_of_mem_fullCylinder hθ0 hm0 hθm (by omega : 1 ≤ 2 * k + 1)
      (fun i hi1 _ ↦ hw i hi1) heval_cyl hx_cyl
    exact hdist.trans (div_convDen_odd_sq_le hθ0 hm0 hθm hw k)
  have habs_le : |evalSeq θ w - x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_mul_inv_add_one_pow θ hm0) hle_geo
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs_le)

/-- Continuity of the canonical sequence coding map on the product space of sequences with digits
bounded between `m` and `M`. -/
theorem continuous_evalSeq_subtype {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (M : ℕ) :
    Continuous
      (fun w : ℕ → {d : ℕ // m ≤ d ∧ d ≤ M} ↦
        evalSeq θ (fun n ↦ if n = 0 then m else (w (n - 1)).val)) := by
  let seq : (ℕ → {d : ℕ // m ≤ d ∧ d ≤ M}) → ℕ → ℕ :=
    fun w n ↦ if n = 0 then m else (w (n - 1)).val
  have hseq_ge : ∀ w k, 1 ≤ k → m ≤ seq w k := by
    intro w k hk
    have hk0 : k ≠ 0 := by omega
    simp only [seq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    exact (w (k - 1)).property.1
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_mul_inv_add_one_pow θ hm0)) ε hε
  have hK_lt : θ * ((m : ℝ) + 1)⁻¹ ^ K < ε := by
    have h := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  let S : Finset ℕ := Finset.range (2 * K + 1)
  let U : Set (ℕ → {d : ℕ // m ≤ d ∧ d ≤ M}) :=
    {w | ∀ i ∈ S, w i = w₀ i}
  have hU_open : IsOpen U := by
    have hU_eq : U = Set.pi (S : Set ℕ) (fun i ↦ ({w₀ i} : Set {d : ℕ // m ≤ d ∧ d ≤ M})) := by
      ext w
      simp [U]
    rw [hU_eq]
    exact isOpen_set_pi S.finite_toSet (fun i _ ↦ isOpen_discrete _)
  have hw₀_mem : w₀ ∈ U := fun _ _ ↦ rfl
  refine eventually_nhds_iff.mpr ⟨U, fun w hw ↦ ?_, hU_open, hw₀_mem⟩
  have hcongr : ∀ i, 1 ≤ i → i ≤ 2 * K + 1 → seq w i = seq w₀ i := by
    intro i hi1 hiN
    have hi0 : i ≠ 0 := by omega
    have hi_mem : i - 1 ∈ S := Finset.mem_range.mpr (by omega)
    simp only [seq, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), hw (i - 1) hi_mem]
  have hw_cyl : evalSeq θ (seq w) ∈ fullCylinder θ (2 * K + 1) (seq w₀) := by
    rw [← fullCylinder_congr θ hcongr]
    exact evalSeq_mem_fullCylinder hθ0 hm0 hθm (hseq_ge w) (2 * K + 1)
  have hw₀_cyl : evalSeq θ (seq w₀) ∈ fullCylinder θ (2 * K + 1) (seq w₀) :=
    evalSeq_mem_fullCylinder hθ0 hm0 hθm (hseq_ge w₀) (2 * K + 1)
  have hdist := dist_le_of_mem_fullCylinder hθ0 hm0 hθm (by omega : 1 ≤ 2 * K + 1)
    (fun i hi1 _ ↦ hseq_ge w₀ i hi1) hw_cyl hw₀_cyl
  rw [Real.dist_eq]
  exact (hdist.trans (div_convDen_odd_sq_le hθ0 hm0 hθm (hseq_ge w₀) K)).trans_lt hK_lt

end SequenceCoding

section HolderDimension

private lemma holderOnWith_of_abs_le {F : Set ℝ} {f : ℝ → ℝ} {c γ : ℝ}
    (hc : 0 < c) (hγ0 : 0 < γ)
    (hf : ∀ x ∈ F, ∀ y ∈ F, |f x - f y| ≤ c * |x - y| ^ γ) :
    HolderOnWith (NNReal.mk c hc.le) (NNReal.mk γ hγ0.le) f F := by
  intro x hx y hy
  have hrpow : ENNReal.ofReal |x - y| ^ γ = ENNReal.ofReal (|x - y| ^ γ) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x - y)) hγ0.le
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, NNReal.coe_mk, hrpow,
    ← ENNReal.ofReal_eq_coe_nnreal hc.le, ← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal (hf x hx y hy)

/-- Hausdorff dimension upper bound for the image of `F ⊆ ℝ` under a `(c, γ)`-H\"older map:
$\dim_{\mathrm{H}}(f(F)) \le \frac{1}{\gamma} \dim_{\mathrm{H}}(F)$. -/
theorem dimH_image_holder_le {F : Set ℝ} {f : ℝ → ℝ} {c γ : ℝ}
    (hc : 0 < c) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hf : ∀ x ∈ F, ∀ y ∈ F, |f x - f y| ≤ c * |x - y| ^ γ) :
    dimH (f '' F) ≤ ENNReal.ofReal (1 / γ) * dimH F := by
  rcases eq_or_lt_of_le hγ1 with rfl | _
  · have hhold : HolderOnWith (NNReal.mk c hc.le) 1 f F := by
      have h := holderOnWith_of_abs_le hc hγ0 hf
      have h1 : NNReal.mk 1 hγ0.le = 1 := NNReal.mk_one
      rwa [h1] at h
    have hlip : LipschitzOnWith (NNReal.mk c hc.le) f F := holderOnWith_one.mp hhold
    simpa using hlip.dimH_image_le
  · have hhold : HolderOnWith (NNReal.mk c hc.le) (NNReal.mk γ hγ0.le) f F :=
      holderOnWith_of_abs_le hc hγ0 hf
    have hdim := hhold.dimH_image_le (NNReal.coe_lt_coe.mp hγ0)
    have hdiv : dimH F / ((NNReal.mk γ hγ0.le : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (1 / γ) * dimH F := by
      rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_div_of_pos hγ0, ENNReal.ofReal_one,
        one_div, ENNReal.ofReal_eq_coe_nnreal hγ0.le]
    exact hdim.trans_eq hdiv

end HolderDimension

end ThetaExpansion

end
