module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Missing-Digit Fractals, Cantor–Lebesgue Measures, and Metric Approximation Sets

This module develops the foundational symbolic, measure-theoretic, geometric, and Diophantine
infrastructure for missing-digit fractals and missing-digit probability measures on $\mathbb{R}^k$
(`Fin k → ℝ`):

- The base-$b$ digit evaluation map `DiophantineApproximation.missingDigitEval`, its summability,
  continuity,
  measurability, unit-cube inclusion, shift recurrence, finite-prefix supremum-distance bound, and
  constant-stream evaluation formula.
- Missing-digit pushforward probability measures `DiophantineApproximation.missingDigitMeasure`,
  compact
  missing-digit fractals `DiophantineApproximation.missingDigitFractal`, uniform digit distributions
  `DiophantineApproximation.uniformDigitMeasure`, and self-similar Cantor–Lebesgue measures
  `DiophantineApproximation.cantorLebesgueMeasure`.
- Topological support characterizations (`DiophantineApproximation.support_missingDigitMeasure`,
  `DiophantineApproximation.support_cantorLebesgueMeasure`), full-alphabet surjectivity onto $[0,
  1]^k$
  (`DiophantineApproximation.missingDigitFractal_eq_unitCube`), combinatorial characterization of
  proper
  missing-digit fractals and measures
  (`DiophantineApproximation.isProperMissingDigitFractal_missingDigitFractal_iff_card`,
  `DiophantineApproximation.isProperMissingDigitMeasure_cantorLebesgueMeasure_iff`), affine-subspace
  support and
  hyperplane equivalences
  (`DiophantineApproximation.measure_coe_affineSubspace_eq_one_iff_support_subset`,
  `DiophantineApproximation.forall_affineSubspace_not_subset_iff_forall_hyperplane`), and
  identification of the
  $1$-dimensional base-$3$ fractal $\mathcal{K}_{3,\{0,2\}}$ with Mathlib's `cantorSet`
  (`DiophantineApproximation.cantorSet_eq_missingDigitFractal`).
- Simultaneous, multiplicative, and intrinsic Diophantine $\limsup$ sets in $[0, 1)^k$
  (`DiophantineApproximation.inhomSimulApproxSet`, `DiophantineApproximation.simulApproxSet`,
  `DiophantineApproximation.inhomMultApproxSet`,
  `DiophantineApproximation.multApproxSet`, `DiophantineApproximation.intrinsicApproxSet`,
  `DiophantineApproximation.intrinsicPowerApproxSet`),
  admissible approximation functions (`DiophantineApproximation.IsApproximationFunction`), Khinchin
  and Gallagher
  homogeneous and inhomogeneous measure predicates, and split product probability measures
  (`DiophantineApproximation.IsSplitMeasure`).

## Main declarations

- `DiophantineApproximation.missingDigitEval`, `DiophantineApproximation.missingDigitMeasure`,
  `DiophantineApproximation.missingDigitFractal`,
  `DiophantineApproximation.uniformDigitMeasure`, `DiophantineApproximation.cantorLebesgueMeasure`.
- `DiophantineApproximation.IsMissingDigitFractal`,
  `DiophantineApproximation.IsProperMissingDigitFractal`,
  `DiophantineApproximation.IsMissingDigitMeasure`,
  `DiophantineApproximation.IsProperMissingDigitMeasure`.
- `DiophantineApproximation.support_missingDigitMeasure`,
  `DiophantineApproximation.support_cantorLebesgueMeasure`,
  `DiophantineApproximation.isProperMissingDigitFractal_missingDigitFractal_iff_card`,
  `DiophantineApproximation.cantorSet_eq_missingDigitFractal`.
- `DiophantineApproximation.measure_coe_affineSubspace_eq_one_iff_support_subset`,
  `DiophantineApproximation.forall_affineSubspace_not_subset_iff_forall_hyperplane`.
- `DiophantineApproximation.unitHalfOpenCube`, `DiophantineApproximation.unitClosedCube`,
  `DiophantineApproximation.inhomSimulApproxSet`,
  `DiophantineApproximation.simulApproxSet`, `DiophantineApproximation.inhomMultApproxSet`,
  `DiophantineApproximation.multApproxSet`,
  `DiophantineApproximation.intrinsicApproxSet`, `DiophantineApproximation.intrinsicPowerApproxSet`.
- `DiophantineApproximation.IsApproximationFunction`, `DiophantineApproximation.IsKhinchinMeasure`,
  `DiophantineApproximation.IsGallagherMeasure`,
  `DiophantineApproximation.IsInhomConvergentKhinchin`,
  `DiophantineApproximation.IsInhomDivergentKhinchin`,
  `DiophantineApproximation.IsInhomConvergentGallagher`,
  `DiophantineApproximation.IsInhomDivergentGallagher`,
  `DiophantineApproximation.IsSplitMeasure`.

## References

* Sam Chow, Han Yu, *Simultaneous and multiplicative Diophantine approximation on missing-digit
  fractals*, arXiv:2412.12070 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace DiophantineApproximation

/-! ### Base-$b$ digit evaluation map -/

/-- Base-$b$ digit evaluation map $\Phi_{k,b} : (\{0,\dots,b-1\}^k)^{\mathbb{N}} \to \mathbb{R}^k$
sending a digit stream $\omega$ to $\Phi_{k,b}(\omega)_j = \sum_{m=0}^\infty \omega_m(j) / b^{m+1}$.
-/
noncomputable def missingDigitEval (k b : ℕ) (ω : ℕ → Fin k → Fin b) : Fin k → ℝ :=
  fun j ↦ ∑' m : ℕ, ((ω m j : ℕ) : ℝ) / (b : ℝ) ^ (m + 1)

/-- Definitional formula for `DiophantineApproximation.missingDigitEval`. -/
theorem missingDigitEval_def (k b : ℕ) (ω : ℕ → Fin k → Fin b) :
    missingDigitEval k b ω = fun j ↦ ∑' m : ℕ, ((ω m j : ℕ) : ℝ) / (b : ℝ) ^ (m + 1) := by
  rfl

/-- Coordinatewise evaluation of `DiophantineApproximation.missingDigitEval`. -/
@[simp, grind =]
theorem missingDigitEval_apply (k b : ℕ) (ω : ℕ → Fin k → Fin b) (j : Fin k) :
    missingDigitEval k b ω j = ∑' m : ℕ, ((ω m j : ℕ) : ℝ) / (b : ℝ) ^ (m + 1) := by
  rfl

/-- Each coordinate of `DiophantineApproximation.missingDigitEval` coincides with `Real.ofDigits`
applied to the
corresponding coordinate digit stream. -/
theorem missingDigitEval_apply_eq_ofDigits (k b : ℕ) (ω : ℕ → Fin k → Fin b) (j : Fin k) :
    missingDigitEval k b ω j = Real.ofDigits (fun m ↦ ω m j) := by
  simp only [missingDigitEval_apply, Real.ofDigits, Real.ofDigitsTerm, div_eq_mul_inv]

/-- The series $\sum_{m=0}^\infty \omega_m(j) / b^{m+1}$ defining each coordinate of
`DiophantineApproximation.missingDigitEval` is summable. -/
theorem summable_missingDigitTerm {k b : ℕ} (ω : ℕ → Fin k → Fin b) (j : Fin k) :
    Summable (fun m : ℕ ↦ ((ω m j : ℕ) : ℝ) / (b : ℝ) ^ (m + 1)) := by
  refine (Real.summable_ofDigitsTerm (digits := fun m ↦ ω m j)).congr fun m ↦ ?_
  simp [Real.ofDigitsTerm, div_eq_mul_inv]

/-- The zero digit stream evaluates to $0 \in \mathbb{R}^k$. -/
@[simp, grind =]
theorem missingDigitEval_zero (k b : ℕ) [NeZero b] :
    missingDigitEval k b (0 : ℕ → Fin k → Fin b) = 0 := by
  ext j
  simp [missingDigitEval_apply]

/-- Continuity of `DiophantineApproximation.missingDigitEval` with respect to the product topology
on
$(\{0,\dots,b-1\}^k)^{\mathbb{N}}$ and $\mathbb{R}^k$. -/
@[fun_prop]
theorem continuous_missingDigitEval (k b : ℕ) : Continuous (missingDigitEval k b) := by
  refine continuous_pi fun j ↦ ?_
  have heq : (fun ω : ℕ → Fin k → Fin b ↦ missingDigitEval k b ω j) =
      fun ω ↦ Real.ofDigits (fun m ↦ ω m j) :=
    funext fun ω ↦ missingDigitEval_apply_eq_ofDigits k b ω j
  rw [heq]
  exact Real.continuous_ofDigits.comp (continuous_pi fun m ↦ (continuous_apply j).comp
    (continuous_apply m))

/-- Borel measurability of `DiophantineApproximation.missingDigitEval`. -/
@[fun_prop]
theorem measurable_missingDigitEval (k b : ℕ) : Measurable (missingDigitEval k b) :=
  (continuous_missingDigitEval k b).measurable

/-- Every value of `DiophantineApproximation.missingDigitEval` lies in the closed unit cube $[0,
1]^k$. -/
theorem missingDigitEval_mem_Icc (k b : ℕ) (ω : ℕ → Fin k → Fin b) :
    missingDigitEval k b ω ∈ Set.Icc (0 : Fin k → ℝ) 1 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> rw [missingDigitEval_apply_eq_ofDigits]
  · exact Real.ofDigits_nonneg _
  · exact Real.ofDigits_le_one _

/-- Coordinatewise nonnegativity of `DiophantineApproximation.missingDigitEval`. -/
theorem missingDigitEval_apply_nonneg (k b : ℕ) (ω : ℕ → Fin k → Fin b) (j : Fin k) :
    0 ≤ missingDigitEval k b ω j :=
  (missingDigitEval_mem_Icc k b ω).1 j

/-- Coordinatewise upper bound $\Phi_{k,b}(\omega)_j \le 1$. -/
theorem missingDigitEval_apply_le_one (k b : ℕ) (ω : ℕ → Fin k → Fin b) (j : Fin k) :
    missingDigitEval k b ω j ≤ 1 :=
  (missingDigitEval_mem_Icc k b ω).2 j

/-- One-step shift recurrence $\Phi_{k,b}(\omega)_j = \omega_0(j)/b + \Phi_{k,b}(\sigma\omega)_j/b$
for `DiophantineApproximation.missingDigitEval`. -/
theorem missingDigitEval_shift (k b : ℕ) (ω : ℕ → Fin k → Fin b) (j : Fin k) :
    missingDigitEval k b ω j =
      ((ω 0 j : ℕ) : ℝ) / (b : ℝ) + missingDigitEval k b (fun m ↦ ω (m + 1)) j / (b : ℝ) := by
  rw [missingDigitEval_apply_eq_ofDigits, missingDigitEval_apply_eq_ofDigits,
    Real.ofDigits_eq_sum_add_ofDigits (fun m ↦ ω m j) 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, zero_add, pow_one]
  ring_nf

/-- Finite-prefix supremum-distance bound: if two digit streams agree on indices $m < n$,
their images under `DiophantineApproximation.missingDigitEval` have distance at most $b^{-n}$. -/
theorem dist_missingDigitEval_le_of_eq_lt {k b n : ℕ}
    {ω₁ ω₂ : ℕ → Fin k → Fin b} (h : ∀ m < n, ω₁ m = ω₂ m) :
    dist (missingDigitEval k b ω₁) (missingDigitEval k b ω₂) ≤ ((b : ℝ) ^ n)⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_
  rw [Real.dist_eq, missingDigitEval_apply_eq_ofDigits, missingDigitEval_apply_eq_ofDigits]
  exact Real.abs_ofDigits_sub_ofDigits_le fun m hm ↦ congrFun (h m hm) j

/-- Constant digit stream evaluation: for $b \ge 2$ and $d \in \{0,\dots,b-1\}^k$, the constant
stream $(d, d, \dots)$ evaluates to $d / (b - 1)$. -/
theorem missingDigitEval_const {k b : ℕ} (hb : 2 ≤ b) (d : Fin k → Fin b) (j : Fin k) :
    missingDigitEval k b (fun _ ↦ d) j = ((d j : ℕ) : ℝ) / ((b : ℝ) - 1) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  have hinv_nn : 0 ≤ (b : ℝ)⁻¹ := by positivity
  have heq : (fun m : ℕ ↦ ((d j : ℕ) : ℝ) / (b : ℝ) ^ (m + 1)) =
      fun m : ℕ ↦ (((d j : ℕ) : ℝ) / (b : ℝ)) * ((b : ℝ)⁻¹) ^ m := by
    ext m
    rw [pow_succ', div_mul_eq_div_div, div_eq_mul_inv, inv_pow]
  rw [missingDigitEval_apply, heq, tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt]
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hb_sub : (b : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hb1.ne'
  field_simp

/-! ### Missing-digit measures, fractals, and Cantor–Lebesgue measure -/

/-- Missing-digit pushforward measure $\mu_{b,\mathbb{P}} = (\Phi_{k,b})_*(\mathbb{P}^{\otimes
\mathbb{N}})$ on $\mathbb{R}^k$ associated to a single-digit measure $\mathbb{P}$ on
$\{0,\dots,b-1\}^k$. -/
noncomputable def missingDigitMeasure {k b : ℕ} (P : Measure (Fin k → Fin b)) :
    Measure (Fin k → ℝ) :=
  (Measure.infinitePi fun _ : ℕ ↦ P).map (missingDigitEval k b)

/-- Definitional formula for `DiophantineApproximation.missingDigitMeasure`. -/
theorem missingDigitMeasure_def {k b : ℕ} (P : Measure (Fin k → Fin b)) :
    missingDigitMeasure P = (Measure.infinitePi fun _ : ℕ ↦ P).map (missingDigitEval k b) := by
  rfl

/-- When $P$ is a probability measure on $\{0,\dots,b-1\}^k$,
`DiophantineApproximation.missingDigitMeasure P` is a
Borel probability measure on $\mathbb{R}^k$. -/
instance isProbabilityMeasure_missingDigitMeasure {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (missingDigitMeasure P) where
  measure_univ := by
    rw [missingDigitMeasure_def,
      Measure.map_apply (measurable_missingDigitEval k b) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- At the zero measure, `DiophantineApproximation.missingDigitMeasure` vanishes. -/
@[simp, grind =]
theorem missingDigitMeasure_zero (k b : ℕ) :
    missingDigitMeasure (0 : Measure (Fin k → Fin b)) = 0 := by
  have hnot : ¬(∀ _ : ℕ, IsProbabilityMeasure (0 : Measure (Fin k → Fin b))) := by
    intro h
    have h0 := (h 0).measure_univ
    simp at h0
  have hpi : (Measure.infinitePi fun _ : ℕ ↦ (0 : Measure (Fin k → Fin b))) = 0 := by
    classical
    rw [Measure.infinitePi]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [missingDigitMeasure_def, hpi, Measure.map_zero]

/-- Missing-digit fractal $\mathcal{K}_{b,\mathcal{D}} = \Phi_{k,b}(\mathcal{D}^{\mathbb{N}})
\subseteq \mathbb{R}^k$ associated to a digit subset $\mathcal{D} \subseteq \{0,\dots,b-1\}^k$. -/
noncomputable def missingDigitFractal {k b : ℕ} (D : Finset (Fin k → Fin b)) :
    Set (Fin k → ℝ) :=
  missingDigitEval k b '' {ω : ℕ → Fin k → Fin b | ∀ m, ω m ∈ D}

/-- Definitional formula for `DiophantineApproximation.missingDigitFractal`. -/
theorem missingDigitFractal_def {k b : ℕ} (D : Finset (Fin k → Fin b)) :
    missingDigitFractal D = missingDigitEval k b '' {ω : ℕ → Fin k → Fin b | ∀ m, ω m ∈ D} := by
  rfl

/-- Membership characterization for `DiophantineApproximation.missingDigitFractal`. -/
@[grind =]
theorem mem_missingDigitFractal {k b : ℕ} {D : Finset (Fin k → Fin b)} {x : Fin k → ℝ} :
    x ∈ missingDigitFractal D ↔
      ∃ ω : ℕ → Fin k → Fin b, (∀ m, ω m ∈ D) ∧ missingDigitEval k b ω = x := by
  rfl

/-- The empty digit alphabet produces the empty fractal. -/
@[simp, grind =]
theorem missingDigitFractal_empty (k b : ℕ) :
    missingDigitFractal (∅ : Finset (Fin k → Fin b)) = ∅ := by
  ext x
  simp [mem_missingDigitFractal]

/-- Inclusion of digit alphabets induces inclusion of missing-digit fractals. -/
theorem missingDigitFractal_mono {k b : ℕ} {D₁ D₂ : Finset (Fin k → Fin b)} (h : D₁ ⊆ D₂) :
    missingDigitFractal D₁ ⊆ missingDigitFractal D₂ := by
  rw [missingDigitFractal_def, missingDigitFractal_def]
  exact Set.image_mono fun _ hω m ↦ h (hω m)

/-- Every missing-digit fractal $\mathcal{K}_{b,\mathcal{D}}$ is compact in $\mathbb{R}^k$. -/
theorem isCompact_missingDigitFractal {k b : ℕ} (D : Finset (Fin k → Fin b)) :
    IsCompact (missingDigitFractal D) := by
  rw [missingDigitFractal_def]
  have hclosed : IsClosed {ω : ℕ → Fin k → Fin b | ∀ m, ω m ∈ D} := by
    have heq : {ω : ℕ → Fin k → Fin b | ∀ m, ω m ∈ D} =
        Set.pi Set.univ (fun _ : ℕ ↦ (D : Set (Fin k → Fin b))) := by
      ext ω; simp
    rw [heq]
    exact isClosed_set_pi fun _ _ ↦ D.finite_toSet.isClosed
  exact hclosed.isCompact.image (continuous_missingDigitEval k b)

/-- Every missing-digit fractal $\mathcal{K}_{b,\mathcal{D}}$ is closed in $\mathbb{R}^k$. -/
theorem isClosed_missingDigitFractal {k b : ℕ} (D : Finset (Fin k → Fin b)) :
    IsClosed (missingDigitFractal D) :=
  (isCompact_missingDigitFractal D).isClosed

/-- A missing-digit fractal $\mathcal{K}_{b,\mathcal{D}}$ is nonempty whenever $\mathcal{D}$ is
nonempty. -/
theorem missingDigitFractal_nonempty {k b : ℕ} {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) :
    (missingDigitFractal D).Nonempty := by
  obtain ⟨d, hd⟩ := hD
  exact ⟨missingDigitEval k b (fun _ ↦ d), mem_missingDigitFractal.mpr
    ⟨fun _ ↦ d, fun _ ↦ hd, rfl⟩⟩

/-- Nonemptiness equivalence for `DiophantineApproximation.missingDigitFractal`. -/
@[simp, grind =]
theorem missingDigitFractal_nonempty_iff {k b : ℕ} {D : Finset (Fin k → Fin b)} :
    (missingDigitFractal D).Nonempty ↔ D.Nonempty :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨ω, hω, _⟩ := mem_missingDigitFractal.mp hx; ⟨ω 0, hω 0⟩,
    missingDigitFractal_nonempty⟩

/-- Every missing-digit fractal $\mathcal{K}_{b,\mathcal{D}}$ is contained in $[0, 1]^k$. -/
theorem missingDigitFractal_subset_Icc {k b : ℕ} (D : Finset (Fin k → Fin b)) :
    missingDigitFractal D ⊆ Set.Icc (0 : Fin k → ℝ) 1 := by
  intro x hx
  obtain ⟨ω, _, rfl⟩ := mem_missingDigitFractal.mp hx
  exact missingDigitEval_mem_Icc k b ω

/-- The missing-digit fractal for the singleton zero digit $\{0\}$ is $\{0\}$. -/
@[simp, grind =]
theorem missingDigitFractal_singleton_zero (k b : ℕ) [NeZero b] :
    missingDigitFractal ({0} : Finset (Fin k → Fin b)) = {0} := by
  ext x
  simp only [mem_missingDigitFractal, Finset.mem_singleton, Set.mem_singleton_iff]
  refine ⟨fun ⟨ω, hω, hx⟩ ↦ ?_, fun hx ↦ ⟨0, fun _ ↦ rfl, by simp [hx]⟩⟩
  have h0 : ω = 0 := funext hω
  rw [← hx, h0, missingDigitEval_zero]

/-- For $b \ge 2$, the full digit alphabet $\{0,\dots,b-1\}^k$ generates the entire unit cube
$[0, 1]^k$. -/
theorem missingDigitFractal_eq_unitCube {k b : ℕ} (hb : 2 ≤ b) :
    missingDigitFractal (Finset.univ : Finset (Fin k → Fin b)) = Set.Icc (0 : Fin k → ℝ) 1 := by
  refine Subset.antisymm (missingDigitFractal_subset_Icc _) fun x hx ↦ ?_
  have hsurj : ∀ j : Fin k, ∃ a : ℕ → Fin b, Real.ofDigits a = x j := fun j ↦ by
    obtain ⟨a, -, ha⟩ := Real.ofDigits_SurjOn (b := b) (by omega) ⟨hx.1 j, hx.2 j⟩
    exact ⟨a, ha⟩
  choose a ha using hsurj
  refine mem_missingDigitFractal.mpr ⟨fun m j ↦ a j m, fun _ ↦ Finset.mem_univ _, ?_⟩
  ext j
  rw [missingDigitEval_apply_eq_ofDigits, ha j]

/-- Uniform probability distribution $\mathbb{U}_{\mathcal{D}} = (\#\mathcal{D})^{-1}
\sum_{d \in \mathcal{D}} \delta_d$ on a nonempty finite set $\mathcal{D}$ (and $0$ when
$\mathcal{D} = \emptyset$). -/
noncomputable def uniformDigitMeasure {α : Type*} [MeasurableSpace α] (D : Finset α) :
    Measure α :=
  if D.Nonempty then (D.card : ℝ≥0∞)⁻¹ • ∑ d ∈ D, Measure.dirac d else 0

/-- Definitional formula for `DiophantineApproximation.uniformDigitMeasure`. -/
theorem uniformDigitMeasure_def {α : Type*} [MeasurableSpace α] (D : Finset α) :
    uniformDigitMeasure D =
      if D.Nonempty then (D.card : ℝ≥0∞)⁻¹ • ∑ d ∈ D, Measure.dirac d else 0 := by
  rfl

/-- At the empty finset, `DiophantineApproximation.uniformDigitMeasure` is the zero measure. -/
@[simp, grind =]
theorem uniformDigitMeasure_empty {α : Type*} [MeasurableSpace α] :
    uniformDigitMeasure (∅ : Finset α) = 0 := by
  simp [uniformDigitMeasure_def]

/-- Formula for `DiophantineApproximation.uniformDigitMeasure` on a nonempty finset. -/
theorem uniformDigitMeasure_of_nonempty {α : Type*} [MeasurableSpace α] {D : Finset α}
    (hD : D.Nonempty) :
    uniformDigitMeasure D = (D.card : ℝ≥0∞)⁻¹ • ∑ d ∈ D, Measure.dirac d := by
  simp [uniformDigitMeasure_def, hD]

/-- For every nonempty finset $\mathcal{D}$, `DiophantineApproximation.uniformDigitMeasure D` is a
probability
measure. -/
theorem isProbabilityMeasure_uniformDigitMeasure {α : Type*} [MeasurableSpace α] {D : Finset α}
    (hD : D.Nonempty) : IsProbabilityMeasure (uniformDigitMeasure D) where
  measure_univ := by
    rw [uniformDigitMeasure_of_nonempty hD]
    simp only [smul_apply, _root_.sum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hD.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Evaluation of `DiophantineApproximation.uniformDigitMeasure D` on a singleton `{d}`. -/
theorem uniformDigitMeasure_singleton {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (D : Finset α) (d : α) :
    uniformDigitMeasure D {d} = if d ∈ D then (D.card : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hD : D.Nonempty
  · rw [uniformDigitMeasure_of_nonempty hD]
    simp only [smul_apply, _root_.sum_apply, Measure.dirac_apply' _ (measurableSet_singleton d),
      Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
    split_ifs with hd
    · rw [Finset.sum_eq_single d]
      · simp
      · intro x _ hxd; exact ite_eq_right_iff.mpr fun hxd_eq ↦ absurd hxd_eq hxd
      · intro h; exact absurd hd h
    · have h0 : ∑ x ∈ D, (if x = d then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hxd_eq ↦ absurd (hxd_eq ▸ hx) hd
      rw [h0, mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
    simp

/-- Singleton mass under `DiophantineApproximation.uniformDigitMeasure D` vanishes if and only if $d
\notin D$. -/
@[simp, grind =]
theorem uniformDigitMeasure_singleton_eq_zero_iff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {D : Finset α} {d : α} :
    uniformDigitMeasure D {d} = 0 ↔ d ∉ D := by
  classical
  rw [uniformDigitMeasure_singleton]
  split_ifs with hd
  · simp [ENNReal.natCast_ne_top, hd]
  · simp [hd]

/-- Singleton mass under `DiophantineApproximation.uniformDigitMeasure D` is nonzero if and only if
$d \in D$. -/
@[grind =]
theorem uniformDigitMeasure_singleton_ne_zero_iff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {D : Finset α} {d : α} :
    uniformDigitMeasure D {d} ≠ 0 ↔ d ∈ D := by
  rw [ne_eq, uniformDigitMeasure_singleton_eq_zero_iff, not_not]

/-- Self-similar Cantor–Lebesgue measure $\mu_{b,\mathcal{D}} =
\mu_{b,\mathbb{U}_{\mathcal{D}}}$ associated to a finite digit alphabet $\mathcal{D} \subseteq
\{0,\dots,b-1\}^k$. -/
noncomputable def cantorLebesgueMeasure {k b : ℕ} (D : Finset (Fin k → Fin b)) :
    Measure (Fin k → ℝ) :=
  missingDigitMeasure (uniformDigitMeasure D)

/-- Definitional formula for `DiophantineApproximation.cantorLebesgueMeasure`. -/
theorem cantorLebesgueMeasure_def {k b : ℕ} (D : Finset (Fin k → Fin b)) :
    cantorLebesgueMeasure D = missingDigitMeasure (uniformDigitMeasure D) := by
  rfl

/-- At the empty digit set, `DiophantineApproximation.cantorLebesgueMeasure` is the zero measure. -/
@[simp, grind =]
theorem cantorLebesgueMeasure_empty (k b : ℕ) :
    cantorLebesgueMeasure (∅ : Finset (Fin k → Fin b)) = 0 := by
  simp [cantorLebesgueMeasure_def]

/-- For every nonempty digit set $\mathcal{D}$, `DiophantineApproximation.cantorLebesgueMeasure D`
is a Borel
probability measure on $\mathbb{R}^k$. -/
theorem isProbabilityMeasure_cantorLebesgueMeasure {k b : ℕ} {D : Finset (Fin k → Fin b)}
    (hD : D.Nonempty) : IsProbabilityMeasure (cantorLebesgueMeasure D) := by
  let _ : IsProbabilityMeasure (uniformDigitMeasure D) :=
    isProbabilityMeasure_uniformDigitMeasure hD
  rw [cantorLebesgueMeasure_def]
  infer_instance

/-! ### Support identities and properness characterizations -/

/-- For an infinite product probability measure $\mathbb{P}^{\otimes \mathbb{N}}$ on
$(\{0,\dots,b-1\}^k)^{\mathbb{N}}$, streams using at least one zero-probability digit form a null
set. -/
theorem infinitePi_compl_positiveDigits_eq_zero {k b : ℕ}
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] :
    (Measure.infinitePi fun _ : ℕ ↦ P)
        {ω : ℕ → Fin k → Fin b |
          ¬∀ m, ω m ∈ Finset.univ.filter fun d ↦ P {d} ≠ 0} = 0 := by
  let S : Finset (Fin k → Fin b) := Finset.univ.filter fun d ↦ P {d} ≠ 0
  have hsub : {ω : ℕ → Fin k → Fin b | ¬∀ m, ω m ∈ S} ⊆
      ⋃ m : ℕ, ⋃ d ∈ (Sᶜ : Finset (Fin k → Fin b)),
        (fun ω : ℕ → Fin k → Fin b ↦ ω m) ⁻¹' {d} := by
    intro ω hω
    change ¬∀ m, ω m ∈ S at hω
    push Not at hω
    obtain ⟨m, hm⟩ := hω
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_biUnion (Finset.mem_compl.mpr hm) rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun m ↦ ?_)
  refine (measure_biUnion_null_iff Sᶜ.countable_toSet).mpr fun d hd ↦ ?_
  have hd0 : P {d} = 0 := by
    simpa [S, Finset.mem_compl, Finset.mem_filter] using hd
  have hpi : ((fun ω : ℕ → Fin k → Fin b ↦ ω m) ⁻¹' {d}) =
      Set.pi ({m} : Finset ℕ) (fun _ ↦ ({d} : Set (Fin k → Fin b))) := by
    ext ω; simp
  rw [hpi, Measure.infinitePi_pi (fun _ ↦ P) (fun _ _ ↦ measurableSet_singleton d),
    Finset.prod_singleton, hd0]

/-- Topological support of a missing-digit probability measure: $\mathrm{supp}(\mu_{b,\mathbb{P}})$
is the missing-digit fractal generated by the positive-probability digits of $\mathbb{P}$. -/
@[simp, grind =]
theorem support_missingDigitMeasure {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] :
    (missingDigitMeasure P).support =
      missingDigitFractal (Finset.univ.filter fun d ↦ P {d} ≠ 0) := by
  let S : Finset (Fin k → Fin b) := Finset.univ.filter fun d ↦ P {d} ≠ 0
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed (isClosed_missingDigitFractal S) ?_
    rw [mem_ae_iff, missingDigitMeasure_def,
      Measure.map_apply (measurable_missingDigitEval k b)
        (isClosed_missingDigitFractal S).isOpen_compl.measurableSet]
    refine measure_mono_null ?_ (infinitePi_compl_positiveDigits_eq_zero P)
    intro ω hω hall
    exact hω (mem_missingDigitFractal.mpr ⟨ω, hall, rfl⟩)
  · rw [Measure.support_eq_forall_isOpen]
    intro x hx U hxU hU
    obtain ⟨ω, hω, rfl⟩ := mem_missingDigitFractal.mp hx
    have hVopen : IsOpen (missingDigitEval k b ⁻¹' U) :=
      hU.preimage (continuous_missingDigitEval k b)
    obtain ⟨n, hn⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hVopen hxU
    rw [missingDigitMeasure_def,
      Measure.map_apply (measurable_missingDigitEval k b) hU.measurableSet]
    refine lt_of_lt_of_le ?_ (measure_mono hn)
    rw [MeasureTheory.infinitePi_wordCylinder (fun _ : ℕ ↦ P) (List.ofFn fun i : Fin n ↦ ω i)]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hmem : ω i.val ∈ S := hω i.val
    simpa [List.getElem_ofFn, S] using hmem

/-- Topological support of the Cantor–Lebesgue measure: for every nonempty digit set $\mathcal{D}$,
$\mathrm{supp}(\mu_{b,\mathcal{D}}) = \mathcal{K}_{b,\mathcal{D}}$. -/
theorem support_cantorLebesgueMeasure {k b : ℕ} {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) :
    (cantorLebesgueMeasure D).support = missingDigitFractal D := by
  let _ : IsProbabilityMeasure (uniformDigitMeasure D) :=
    isProbabilityMeasure_uniformDigitMeasure hD
  rw [cantorLebesgueMeasure_def, support_missingDigitMeasure]
  congr 1
  ext d
  simp

/-- Predicate asserting that $K \subseteq \mathbb{R}^k$ is a missing-digit fractal
$\mathcal{K}_{b,\mathcal{D}}$ for some integer base $b \ge 2$ and nonempty digit set $\mathcal{D}
\subseteq \{0,\dots,b-1\}^k$. -/
def IsMissingDigitFractal {k : ℕ} (K : Set (Fin k → ℝ)) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ ∃ D : Finset (Fin k → Fin b), D.Nonempty ∧ K = missingDigitFractal D

/-- Definitional expansion of `DiophantineApproximation.IsMissingDigitFractal`. -/
theorem isMissingDigitFractal_def {k : ℕ} (K : Set (Fin k → ℝ)) :
    IsMissingDigitFractal K ↔
      ∃ b : ℕ, 2 ≤ b ∧ ∃ D : Finset (Fin k → Fin b), D.Nonempty ∧ K = missingDigitFractal D := by
  rfl

/-- Every missing-digit fractal is nonempty. -/
theorem IsMissingDigitFractal.nonempty {k : ℕ} {K : Set (Fin k → ℝ)}
    (hK : IsMissingDigitFractal K) : K.Nonempty := by
  obtain ⟨_, _, D, hD, rfl⟩ := isMissingDigitFractal_def K |>.mp hK
  exact missingDigitFractal_nonempty hD

/-- Predicate asserting that $K \subseteq \mathbb{R}^k$ is a *proper* missing-digit fractal: $K$ is
a missing-digit fractal containing at least two distinct points ($\#K \ge 2$) and not equal to the
full unit cube $[0, 1]^k$. -/
def IsProperMissingDigitFractal {k : ℕ} (K : Set (Fin k → ℝ)) : Prop :=
  IsMissingDigitFractal K ∧ K.Nontrivial ∧ K ≠ Set.Icc (0 : Fin k → ℝ) 1

/-- Definitional expansion of `DiophantineApproximation.IsProperMissingDigitFractal`. -/
theorem isProperMissingDigitFractal_def {k : ℕ} (K : Set (Fin k → ℝ)) :
    IsProperMissingDigitFractal K ↔
      IsMissingDigitFractal K ∧ K.Nontrivial ∧ K ≠ Set.Icc (0 : Fin k → ℝ) 1 := by
  rfl

/-- Predicate asserting that $\mu$ is a missing-digit probability measure $\mu_{b,\mathbb{P}}$ on
$\mathbb{R}^k$ for some integer base $b \ge 2$ and probability measure $\mathbb{P}$ on
$\{0,\dots,b-1\}^k$. -/
def IsMissingDigitMeasure {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧
    ∃ P : Measure (Fin k → Fin b), IsProbabilityMeasure P ∧ μ = missingDigitMeasure P

/-- Definitional expansion of `DiophantineApproximation.IsMissingDigitMeasure`. -/
theorem isMissingDigitMeasure_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsMissingDigitMeasure μ ↔
      ∃ b : ℕ, 2 ≤ b ∧ ∃ P : Measure (Fin k → Fin b),
        IsProbabilityMeasure P ∧ μ = missingDigitMeasure P := by
  rfl

/-- Every missing-digit measure is a Borel probability measure on $\mathbb{R}^k$. -/
theorem IsMissingDigitMeasure.isProbabilityMeasure {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hμ : IsMissingDigitMeasure μ) : IsProbabilityMeasure μ := by
  obtain ⟨b, _, P, hP, rfl⟩ := (isMissingDigitMeasure_def μ).mp hμ
  exact @isProbabilityMeasure_missingDigitMeasure k b P hP

/-- The topological support of any missing-digit measure is a missing-digit fractal. -/
theorem IsMissingDigitMeasure.isMissingDigitFractal_support {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hμ : IsMissingDigitMeasure μ) : IsMissingDigitFractal μ.support := by
  obtain ⟨b, hb, P, hP, rfl⟩ := (isMissingDigitMeasure_def μ).mp hμ
  let _ : IsProbabilityMeasure P := hP
  rw [isMissingDigitFractal_def]
  refine ⟨b, hb, Finset.univ.filter fun d ↦ P {d} ≠ 0, ?_, support_missingDigitMeasure P⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hall : ∀ d : Fin k → Fin b, P {d} = 0 := fun d ↦ by
    by_contra hne
    have hd : d ∈ Finset.univ.filter (fun x ↦ P {x} ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, hne⟩
    rw [hempty] at hd
    exact Finset.notMem_empty d hd
  have huniv : P Set.univ = 0 := by
    have heq : (Set.univ : Set (Fin k → Fin b)) = ⋃ d : Fin k → Fin b, {d} := by
      ext d; simp
    rw [heq]
    exact measure_iUnion_null hall
  have h1 : P Set.univ = 1 := measure_univ
  exact zero_ne_one (huniv.symm.trans h1)

/-- For $b \ge 2$ and nonempty $\mathcal{D}$, the Cantor–Lebesgue measure $\mu_{b,\mathcal{D}}$ is
a missing-digit measure. -/
theorem isMissingDigitMeasure_cantorLebesgueMeasure {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) :
    IsMissingDigitMeasure (cantorLebesgueMeasure D) := by
  rw [isMissingDigitMeasure_def, cantorLebesgueMeasure_def]
  exact ⟨b, hb, uniformDigitMeasure D, isProbabilityMeasure_uniformDigitMeasure hD, rfl⟩

/-- Predicate asserting that $\mu$ is a *proper* missing-digit measure: $\mu$ is a missing-digit
measure whose support is a proper missing-digit fractal. -/
def IsProperMissingDigitMeasure {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  IsMissingDigitMeasure μ ∧ IsProperMissingDigitFractal μ.support

/-- Definitional expansion of `DiophantineApproximation.IsProperMissingDigitMeasure`. -/
theorem isProperMissingDigitMeasure_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsProperMissingDigitMeasure μ ↔
      IsMissingDigitMeasure μ ∧ IsProperMissingDigitFractal μ.support := by
  rfl

/-- Characterization of `DiophantineApproximation.IsProperMissingDigitMeasure` directly in terms of
nontriviality and
properness of `μ.support`. -/
theorem isProperMissingDigitMeasure_iff {k : ℕ} {μ : Measure (Fin k → ℝ)} :
    IsProperMissingDigitMeasure μ ↔
      IsMissingDigitMeasure μ ∧ μ.support.Nontrivial ∧ μ.support ≠ Set.Icc (0 : Fin k → ℝ) 1 := by
  rw [isProperMissingDigitMeasure_def, isProperMissingDigitFractal_def]
  exact ⟨fun ⟨hμ, _, hnt, hne⟩ ↦ ⟨hμ, hnt, hne⟩,
    fun ⟨hμ, hnt, hne⟩ ↦ ⟨hμ, hμ.isMissingDigitFractal_support, hnt, hne⟩⟩

/-- For $b \ge 2$, $\mathcal{K}_{b,\mathcal{D}}$ is a proper missing-digit fractal if and only if
it is nontrivial and distinct from $[0, 1]^k$. -/
theorem isProperMissingDigitFractal_missingDigitFractal_iff {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} :
    IsProperMissingDigitFractal (missingDigitFractal D) ↔
      (missingDigitFractal D).Nontrivial ∧ missingDigitFractal D ≠ Set.Icc (0 : Fin k → ℝ) 1 := by
  rw [isProperMissingDigitFractal_def]
  refine ⟨fun ⟨_, hnt, hne⟩ ↦ ⟨hnt, hne⟩, fun ⟨hnt, hne⟩ ↦ ?_⟩
  have hD : D.Nonempty := missingDigitFractal_nonempty_iff.mp hnt.nonempty
  exact ⟨(isMissingDigitFractal_def _).mpr ⟨b, hb, D, hD, rfl⟩, hnt, hne⟩

/-- Combinatorial characterization of proper missing-digit fractals: for $b \ge 2$ and
$\mathcal{D} \subseteq \{0,\dots,b-1\}^k$, $\mathcal{K}_{b,\mathcal{D}}$ is a proper missing-digit
fractal if and only if $2 \le \#\mathcal{D} < b^k$. -/
theorem isProperMissingDigitFractal_missingDigitFractal_iff_card {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} :
    IsProperMissingDigitFractal (missingDigitFractal D) ↔ 2 ≤ D.card ∧ D.card < b ^ k := by
  rw [isProperMissingDigitFractal_missingDigitFractal_iff hb]
  refine ⟨fun ⟨hnt, hne⟩ ↦ ⟨?_, ?_⟩, fun ⟨hcard2, hcardlt⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt2
    have hle1 : D.card ≤ 1 := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    obtain ⟨ω₁, hω₁, rfl⟩ := mem_missingDigitFractal.mp hx
    obtain ⟨ω₂, hω₂, rfl⟩ := mem_missingDigitFractal.mp hy
    apply hxy
    congr 1
    exact funext fun m ↦ Finset.card_le_one.mp hle1 (ω₁ m) (hω₁ m) (ω₂ m) (hω₂ m)
  · have hle : D.card ≤ b ^ k := by
      simpa [Fintype.card_fun, Fintype.card_fin] using D.card_le_univ
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have huniv : D = Finset.univ := Finset.eq_univ_of_card D
      (by simpa [Fintype.card_fun, Fintype.card_fin] using heq)
    rw [huniv, missingDigitFractal_eq_unitCube hb]
  · obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
    refine ⟨missingDigitEval k b (fun _ ↦ d₁),
      mem_missingDigitFractal.mpr ⟨fun _ ↦ d₁, fun _ ↦ hd₁, rfl⟩,
      missingDigitEval k b (fun _ ↦ d₂),
      mem_missingDigitFractal.mpr ⟨fun _ ↦ d₂, fun _ ↦ hd₂, rfl⟩,
      fun heq ↦ hd12 ?_⟩
    ext j
    have hj := congrFun heq j
    rw [missingDigitEval_const hb, missingDigitEval_const hb] at hj
    have hb1 : ((b : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    have hval : ((d₁ j : ℕ) : ℝ) = ((d₂ j : ℕ) : ℝ) := (div_left_inj₀ hb1).mp hj
    exact Nat.cast_injective hval
  · have hnotuniv : D ≠ Finset.univ := by
      intro huniv
      rw [huniv] at hcardlt
      simp [Fintype.card_fin] at hcardlt
    obtain ⟨d₀, hd₀⟩ : ∃ d₀ : Fin k → Fin b, d₀ ∉ D := by
      by_contra hall
      push Not at hall
      exact hnotuniv (Finset.eq_univ_iff_forall.mpr hall)
    let x₀ : Fin k → ℝ := fun j ↦ (((d₀ j : ℕ) : ℝ) + 1 / 2) / (b : ℝ)
    have hx₀_cube : x₀ ∈ Set.Icc (0 : Fin k → ℝ) 1 := by
      have hb_pos : (0 : ℝ) < b := by positivity
      refine ⟨fun j ↦ div_nonneg (by positivity) hb_pos.le, fun j ↦ (div_le_one hb_pos).mpr ?_⟩
      have hdj : ((d₀ j : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast (d₀ j).is_lt
      linarith
    intro heq
    have hx₀_mem : x₀ ∈ missingDigitFractal D := heq.symm ▸ hx₀_cube
    obtain ⟨ω, hω, hωx⟩ := mem_missingDigitFractal.mp hx₀_mem
    have hne0 : ω 0 ≠ d₀ := fun h0 ↦ hd₀ (h0 ▸ hω 0)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne0
    have hshift := congrFun hωx j
    rw [missingDigitEval_shift] at hshift
    let r : ℝ := missingDigitEval k b (fun m ↦ ω (m + 1)) j
    have hr0 : 0 ≤ r := missingDigitEval_apply_nonneg k b _ j
    have hr1 : r ≤ 1 := missingDigitEval_apply_le_one k b _ j
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hlin : ((ω 0 j : ℕ) : ℝ) + r = ((d₀ j : ℕ) : ℝ) + 1 / 2 := by
      dsimp only [x₀, r] at hshift ⊢
      field_simp at hshift
      linarith
    have hval_ne : (ω 0 j : ℕ) ≠ (d₀ j : ℕ) := Fin.val_ne_of_ne hj
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : ((ω 0 j : ℕ) : ℝ) + 1 ≤ (d₀ j : ℕ) := by exact_mod_cast hlt
      linarith
    · have hle : ((d₀ j : ℕ) : ℝ) + 1 ≤ (ω 0 j : ℕ) := by exact_mod_cast hgt
      linarith

/-- Combinatorial characterization of proper Cantor–Lebesgue measures: for $b \ge 2$ and nonempty
$\mathcal{D} \subseteq \{0,\dots,b-1\}^k$, $\mu_{b,\mathcal{D}}$ is a proper missing-digit measure
if and only if $2 \le \#\mathcal{D} < b^k$. -/
theorem isProperMissingDigitMeasure_cantorLebesgueMeasure_iff {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) :
    IsProperMissingDigitMeasure (cantorLebesgueMeasure D) ↔ 2 ≤ D.card ∧ D.card < b ^ k := by
  rw [isProperMissingDigitMeasure_def, support_cantorLebesgueMeasure hD,
    isProperMissingDigitFractal_missingDigitFractal_iff_card hb]
  exact and_iff_right (isMissingDigitMeasure_cantorLebesgueMeasure hb hD)

/-- Identification of the $1$-dimensional base-$3$ missing-digit fractal $\mathcal{K}_{3,\{0,2\}}$
with Mathlib's classical ternary `cantorSet`. -/
theorem cantorSet_eq_missingDigitFractal :
    (fun x : Fin 1 → ℝ ↦ x 0) ''
        missingDigitFractal ({![0], ![2]} : Finset (Fin 1 → Fin 3)) = cantorSet := by
  have hv : ∀ v : Fin 3,
      ![v] ∈ ({![0], ![2]} : Finset (Fin 1 → Fin 3)) ↔ v ≠ 1 := fun v ↦ by
    fin_cases v <;> simp
  have hdigit : ∀ d : Fin 1 → Fin 3,
      d ∈ ({![0], ![2]} : Finset (Fin 1 → Fin 3)) ↔ d 0 ≠ 1 := fun d ↦ by
    have hd : d = ![d 0] := by ext i; fin_cases i; rfl
    rw [hd]
    exact hv (d 0)
  rw [cantorSet_eq_zero_two_ofDigits]
  ext y
  simp only [Set.mem_image, mem_missingDigitFractal, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨ω, hω, rfl⟩, rfl⟩
    exact ⟨fun m ↦ ω m 0, fun m ↦ (hdigit (ω m)).mp (hω m),
      (missingDigitEval_apply_eq_ofDigits 1 3 ω 0).symm⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨missingDigitEval 1 3 (fun m _ ↦ a m), ⟨fun m _ ↦ a m, fun m ↦ ?_, rfl⟩,
      missingDigitEval_apply_eq_ofDigits 1 3 (fun m _ ↦ a m) 0⟩
    exact (hdigit _).mpr (ha m)

/-! ### Affine subspaces, hyperplanes, and measure support -/

/-- For a Borel probability measure $\mu$ on $\mathbb{R}^k$ and an affine subspace
$S \subseteq \mathbb{R}^k$, $\mu(S) = 1$ if and only if $\mathrm{supp}(\mu) \subseteq S$. -/
theorem measure_coe_affineSubspace_eq_one_iff_support_subset {k : ℕ}
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ] (S : AffineSubspace ℝ (Fin k → ℝ)) :
    μ (S : Set (Fin k → ℝ)) = 1 ↔ μ.support ⊆ (S : Set (Fin k → ℝ)) := by
  have hclosed : IsClosed (S : Set (Fin k → ℝ)) := S.isClosed_of_finiteDimensional
  rw [← prob_compl_eq_zero_iff hclosed.measurableSet]
  refine ⟨fun hnull ↦ Measure.support_subset_of_isClosed hclosed (mem_ae_iff.mpr hnull),
    fun hsub ↦ measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support⟩

/-- For a Borel probability measure $\mu$ on $\mathbb{R}^k$ and an affine subspace
$S \subseteq \mathbb{R}^k$, $\mu(S) < 1$ if and only if $\mathrm{supp}(\mu) \not\subseteq S$. -/
theorem measure_coe_affineSubspace_lt_one_iff_not_support_subset {k : ℕ}
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ] (S : AffineSubspace ℝ (Fin k → ℝ)) :
    μ (S : Set (Fin k → ℝ)) < 1 ↔ ¬(μ.support ⊆ (S : Set (Fin k → ℝ))) := by
  rw [← measure_coe_affineSubspace_eq_one_iff_support_subset]
  exact ⟨fun hlt heq ↦ hlt.ne heq, fun hne ↦ lt_of_le_of_ne prob_le_one hne⟩

/-- Equivalence between non-containment in proper affine subspaces of $\mathbb{R}^k$ and
non-containment in affine hyperplanes $\{x \in \mathbb{R}^k : \sum_j c_j x_j = t\}$ ($c \neq 0$)
for any nonempty subset $E \subseteq \mathbb{R}^k$. -/
theorem forall_affineSubspace_not_subset_iff_forall_hyperplane {k : ℕ} {E : Set (Fin k → ℝ)}
    (hE : E.Nonempty) :
    (∀ S : AffineSubspace ℝ (Fin k → ℝ), S ≠ ⊤ → ¬(E ⊆ (S : Set (Fin k → ℝ)))) ↔
      ∀ (c : Fin k → ℝ) (t : ℝ), c ≠ 0 → ¬(E ⊆ {x : Fin k → ℝ | ∑ j : Fin k, c j * x j = t}) := by
  classical
  refine ⟨fun hS c t hc hsub ↦ ?_, fun hhyp S hSne hsub ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
    let L : (Fin k → ℝ) →ₗ[ℝ] ℝ := ∑ j : Fin k, c j • LinearMap.proj j
    have hL_apply : ∀ x : Fin k → ℝ, L x = ∑ j : Fin k, c j * x j := fun x ↦ by
      simp [L, LinearMap.sum_apply]
    let x₀ : Fin k → ℝ := Pi.single j₀ (t / c j₀)
    have hx₀ : L x₀ = t := by
      rw [hL_apply, Finset.sum_eq_single j₀]
      · simp [x₀, mul_div_cancel₀ _ hj₀]
      · intro j _ hne; simp [x₀, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    let S : AffineSubspace ℝ (Fin k → ℝ) := AffineSubspace.mk' x₀ (LinearMap.ker L)
    have hS_mem : ∀ x : Fin k → ℝ, x ∈ (S : Set (Fin k → ℝ)) ↔ ∑ j : Fin k, c j * x j = t := by
      intro x
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
        hx₀, sub_eq_zero, hL_apply]
    have hSne : S ≠ ⊤ := by
      intro htop
      let x₁ : Fin k → ℝ := Pi.single j₀ ((t + 1) / c j₀)
      have hx₁ : x₁ ∈ (S : Set (Fin k → ℝ)) := by rw [htop]; trivial
      rw [hS_mem, ← hL_apply] at hx₁
      have hx₁_val : L x₁ = t + 1 := by
        rw [hL_apply, Finset.sum_eq_single j₀]
        · simp [x₁, mul_div_cancel₀ _ hj₀]
        · intro j _ hne; simp [x₁, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      linarith
    exact hS S hSne fun x hx ↦ (hS_mem x).mpr (hsub hx)
  · obtain ⟨x₀, hx₀E⟩ := hE
    have hx₀S : x₀ ∈ S := hsub hx₀E
    have hdir_lt : S.direction < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun hdir_top ↦ hSne ?_
      rw [← AffineSubspace.mk'_eq hx₀S, hdir_top]
      ext x
      simp
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hdir_lt inferInstance
    let c : Fin k → ℝ := fun j ↦ φ (Pi.single j 1)
    have hφ_eq : ∀ x : Fin k → ℝ, φ x = ∑ j : Fin k, c j * x j := fun x ↦ by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsingle : Pi.single j (x j) = x j • Pi.single (M := fun _ : Fin k ↦ ℝ) j 1 := by
        ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      refine LinearMap.ext fun x ↦ ?_
      rw [hφ_eq, hc0]
      simp
    refine hhyp c (φ x₀) hc_ne fun x hxE ↦ ?_
    have hsub_dir : x -ᵥ x₀ ∈ S.direction := AffineSubspace.vsub_mem_direction (hsub hxE) hx₀S
    have hφ_sub : φ (x - x₀) = 0 := by
      have hmem : φ (x -ᵥ x₀) ∈ S.direction.map φ := Submodule.mem_map_of_mem hsub_dir
      rw [hφ_ker, Submodule.mem_bot] at hmem
      exact hmem
    rw [Set.mem_ofPred_eq, ← hφ_eq]
    rwa [map_sub, sub_eq_zero] at hφ_sub

/-! ### Unit cubes, Diophantine approximation sets, and Khinchin–Gallagher predicates -/

/-- Half-open unit cube $[0, 1)^k \subseteq \mathbb{R}^k$. -/
def unitHalfOpenCube (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ j : Fin k, x j ∈ Set.Ico (0 : ℝ) 1}

/-- Definitional expansion of `DiophantineApproximation.unitHalfOpenCube`. -/
theorem unitHalfOpenCube_def (k : ℕ) :
    unitHalfOpenCube k = {x | ∀ j : Fin k, x j ∈ Set.Ico (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `DiophantineApproximation.unitHalfOpenCube`. -/
@[simp, grind =]
theorem mem_unitHalfOpenCube {k : ℕ} {x : Fin k → ℝ} :
    x ∈ unitHalfOpenCube k ↔ ∀ j : Fin k, 0 ≤ x j ∧ x j < 1 := by
  rfl

/-- The origin belongs to $[0, 1)^k$. -/
theorem zero_mem_unitHalfOpenCube (k : ℕ) : (0 : Fin k → ℝ) ∈ unitHalfOpenCube k :=
  mem_unitHalfOpenCube.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩

/-- Borel measurability of $[0, 1)^k$. -/
theorem measurableSet_unitHalfOpenCube (k : ℕ) : MeasurableSet (unitHalfOpenCube k) := by
  have heq : unitHalfOpenCube k = Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (0 : ℝ) 1) := by
    ext x; simp [mem_unitHalfOpenCube]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Closed unit cube $[0, 1]^k \subseteq \mathbb{R}^k$. -/
def unitClosedCube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.Icc (0 : Fin k → ℝ) 1

/-- Definitional expansion of `DiophantineApproximation.unitClosedCube`. -/
theorem unitClosedCube_def (k : ℕ) :
    unitClosedCube k = Set.Icc (0 : Fin k → ℝ) 1 := by
  rfl

/-- Membership characterization for `DiophantineApproximation.unitClosedCube`. -/
@[simp, grind =]
theorem mem_unitClosedCube {k : ℕ} {x : Fin k → ℝ} :
    x ∈ unitClosedCube k ↔ 0 ≤ x ∧ x ≤ 1 := by
  rfl

/-- Inclusion $[0, 1)^k \subseteq [0, 1]^k$. -/
theorem unitHalfOpenCube_subset_unitClosedCube (k : ℕ) :
    unitHalfOpenCube k ⊆ unitClosedCube k := by
  intro x hx
  rw [mem_unitHalfOpenCube] at hx
  exact mem_unitClosedCube.mpr ⟨fun j ↦ (hx j).1, fun j ↦ (hx j).2.le⟩

/-- Inhomogeneous simultaneous $\psi$-approximable set $W_k(\psi, \mathbf{y}) \subseteq [0, 1)^k$
consisting of points $\mathbf{x} \in [0, 1)^k$ admitting infinitely many integers $n \ge 1$ such
that $\|n x_j - y_j\| < \psi(n)$ for every $j$. -/
def inhomSimulApproxSet (k : ℕ) (ψ : ℕ → ℝ) (y : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {x ∈ unitHalfOpenCube k |
    {n : ℕ | 1 ≤ n ∧ ∀ j : Fin k, Real.distInt ((n : ℝ) * x j - y j) < ψ n}.Infinite}

/-- Definitional expansion of `DiophantineApproximation.inhomSimulApproxSet`. -/
theorem inhomSimulApproxSet_def (k : ℕ) (ψ : ℕ → ℝ) (y : Fin k → ℝ) :
    inhomSimulApproxSet k ψ y =
      {x ∈ unitHalfOpenCube k |
        {n : ℕ | 1 ≤ n ∧ ∀ j : Fin k, Real.distInt ((n : ℝ) * x j - y j) < ψ n}.Infinite} := by
  rfl

/-- Membership characterization for `DiophantineApproximation.inhomSimulApproxSet`. -/
@[grind =]
theorem mem_inhomSimulApproxSet {k : ℕ} {ψ : ℕ → ℝ} {y x : Fin k → ℝ} :
    x ∈ inhomSimulApproxSet k ψ y ↔
      x ∈ unitHalfOpenCube k ∧
        {n : ℕ | 1 ≤ n ∧ ∀ j : Fin k, Real.distInt ((n : ℝ) * x j - y j) < ψ n}.Infinite := by
  rfl

/-- Filter-frequent characterization of `DiophantineApproximation.inhomSimulApproxSet`. -/
theorem mem_inhomSimulApproxSet_iff_frequently {k : ℕ} {ψ : ℕ → ℝ} {y x : Fin k → ℝ} :
    x ∈ inhomSimulApproxSet k ψ y ↔
      x ∈ unitHalfOpenCube k ∧
        ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ ∀ j : Fin k, Real.distInt ((n : ℝ) * x j - y j) < ψ n := by
  rw [mem_inhomSimulApproxSet, ← Nat.frequently_atTop_iff_infinite]

/-- Homogeneous simultaneous $\psi$-approximable set $W_k(\psi) = W_k(\psi, \mathbf{0}) \subseteq
[0, 1)^k$. -/
def simulApproxSet (k : ℕ) (ψ : ℕ → ℝ) : Set (Fin k → ℝ) :=
  inhomSimulApproxSet k ψ 0

/-- Definitional expansion of `DiophantineApproximation.simulApproxSet`. -/
theorem simulApproxSet_def (k : ℕ) (ψ : ℕ → ℝ) :
    simulApproxSet k ψ = inhomSimulApproxSet k ψ 0 := by
  rfl

/-- Membership characterization for `DiophantineApproximation.simulApproxSet`. -/
@[grind =]
theorem mem_simulApproxSet {k : ℕ} {ψ : ℕ → ℝ} {x : Fin k → ℝ} :
    x ∈ simulApproxSet k ψ ↔
      x ∈ unitHalfOpenCube k ∧
        {n : ℕ | 1 ≤ n ∧ ∀ j : Fin k, Real.distInt ((n : ℝ) * x j) < ψ n}.Infinite := by
  simp [simulApproxSet_def, mem_inhomSimulApproxSet]

/-- Monotonicity of `DiophantineApproximation.inhomSimulApproxSet` in $\psi$. -/
theorem inhomSimulApproxSet_mono {k : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} (hψ : ∀ n, 1 ≤ n → ψ₁ n ≤ ψ₂ n)
    (y : Fin k → ℝ) :
    inhomSimulApproxSet k ψ₁ y ⊆ inhomSimulApproxSet k ψ₂ y := by
  intro x hx
  obtain ⟨hxc, hinf⟩ := mem_inhomSimulApproxSet.mp hx
  refine mem_inhomSimulApproxSet.mpr ⟨hxc, Set.Infinite.mono ?_ hinf⟩
  rintro n ⟨hn, hj⟩
  exact ⟨hn, fun j ↦ (hj j).trans_le (hψ n hn)⟩

/-- Monotonicity of `DiophantineApproximation.simulApproxSet` in $\psi$. -/
theorem simulApproxSet_mono {k : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} (hψ : ∀ n, 1 ≤ n → ψ₁ n ≤ ψ₂ n) :
    simulApproxSet k ψ₁ ⊆ simulApproxSet k ψ₂ := by
  rw [simulApproxSet_def, simulApproxSet_def]
  exact inhomSimulApproxSet_mono hψ 0

/-- Inhomogeneous multiplicative $\psi$-approximable set $W_k^\times(\psi, \mathbf{y}) \subseteq
[0, 1)^k$ consisting of points $\mathbf{x} \in [0, 1)^k$ admitting infinitely many integers
$n \ge 1$ such that $\prod_{j=1}^k \|n x_j - y_j\| < \psi(n)$. -/
def inhomMultApproxSet (k : ℕ) (ψ : ℕ → ℝ) (y : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {x ∈ unitHalfOpenCube k |
    {n : ℕ | 1 ≤ n ∧ (∏ j : Fin k, Real.distInt ((n : ℝ) * x j - y j)) < ψ n}.Infinite}

/-- Definitional expansion of `DiophantineApproximation.inhomMultApproxSet`. -/
theorem inhomMultApproxSet_def (k : ℕ) (ψ : ℕ → ℝ) (y : Fin k → ℝ) :
    inhomMultApproxSet k ψ y =
      {x ∈ unitHalfOpenCube k |
        {n : ℕ | 1 ≤ n ∧ (∏ j : Fin k, Real.distInt ((n : ℝ) * x j - y j)) < ψ n}.Infinite} := by
  rfl

/-- Membership characterization for `DiophantineApproximation.inhomMultApproxSet`. -/
@[grind =]
theorem mem_inhomMultApproxSet {k : ℕ} {ψ : ℕ → ℝ} {y x : Fin k → ℝ} :
    x ∈ inhomMultApproxSet k ψ y ↔
      x ∈ unitHalfOpenCube k ∧
        {n : ℕ | 1 ≤ n ∧ (∏ j : Fin k, Real.distInt ((n : ℝ) * x j - y j)) < ψ n}.Infinite := by
  rfl

/-- Borel measurability of `DiophantineApproximation.inhomMultApproxSet`. -/
theorem measurableSet_inhomMultApproxSet (k : ℕ) (ψ : ℕ → ℝ) (y : Fin k → ℝ) :
    MeasurableSet (inhomMultApproxSet k ψ y) := by
  have heq : inhomMultApproxSet k ψ y =
      unitHalfOpenCube k ∩
        ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n),
          {x : Fin k → ℝ | 1 ≤ n ∧
            (∏ j : Fin k, Real.distInt ((n : ℝ) * x j - y j)) < ψ n} := by
    ext x
    simp only [mem_inhomMultApproxSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      exists_prop, Set.mem_ofPred_eq, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]
  rw [heq]
  refine (measurableSet_unitHalfOpenCube k).inter
    (MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ ?_)
  by_cases hn : 1 ≤ n
  · simp only [hn, true_and]
    have hcont : Continuous (fun x : Fin k → ℝ ↦
        ∏ j : Fin k, Real.distInt ((n : ℝ) * x j - y j)) := by
      fun_prop
    exact (isOpen_Iio.preimage hcont).measurableSet
  · simp [hn]

/-- Homogeneous multiplicative $\psi$-approximable set $W_k^\times(\psi) =
W_k^\times(\psi, \mathbf{0}) \subseteq [0, 1)^k$. -/
def multApproxSet (k : ℕ) (ψ : ℕ → ℝ) : Set (Fin k → ℝ) :=
  inhomMultApproxSet k ψ 0

/-- Definitional expansion of `DiophantineApproximation.multApproxSet`. -/
theorem multApproxSet_def (k : ℕ) (ψ : ℕ → ℝ) :
    multApproxSet k ψ = inhomMultApproxSet k ψ 0 := by
  rfl

/-- Membership characterization for `DiophantineApproximation.multApproxSet`. -/
@[grind =]
theorem mem_multApproxSet {k : ℕ} {ψ : ℕ → ℝ} {x : Fin k → ℝ} :
    x ∈ multApproxSet k ψ ↔
      x ∈ unitHalfOpenCube k ∧
        {n : ℕ | 1 ≤ n ∧ (∏ j : Fin k, Real.distInt ((n : ℝ) * x j)) < ψ n}.Infinite := by
  simp [multApproxSet_def, mem_inhomMultApproxSet]

/-- Borel measurability of `DiophantineApproximation.multApproxSet`. -/
theorem measurableSet_multApproxSet (k : ℕ) (ψ : ℕ → ℝ) :
    MeasurableSet (multApproxSet k ψ) := by
  rw [multApproxSet_def]
  exact measurableSet_inhomMultApproxSet k ψ 0

/-- Monotonicity of `DiophantineApproximation.inhomMultApproxSet` in $\psi$. -/
theorem inhomMultApproxSet_mono {k : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} (hψ : ∀ n, 1 ≤ n → ψ₁ n ≤ ψ₂ n)
    (y : Fin k → ℝ) :
    inhomMultApproxSet k ψ₁ y ⊆ inhomMultApproxSet k ψ₂ y := by
  intro x hx
  obtain ⟨hxc, hinf⟩ := mem_inhomMultApproxSet.mp hx
  refine mem_inhomMultApproxSet.mpr ⟨hxc, Set.Infinite.mono ?_ hinf⟩
  rintro n ⟨hn, hp⟩
  exact ⟨hn, hp.trans_le (hψ n hn)⟩

/-- Monotonicity of `DiophantineApproximation.multApproxSet` in $\psi$. -/
theorem multApproxSet_mono {k : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} (hψ : ∀ n, 1 ≤ n → ψ₁ n ≤ ψ₂ n) :
    multApproxSet k ψ₁ ⊆ multApproxSet k ψ₂ := by
  rw [multApproxSet_def, multApproxSet_def]
  exact inhomMultApproxSet_mono hψ 0

/-- In dimension $k = 1$, inhomogeneous multiplicative and simultaneous approximation sets
coincide. -/
@[simp, grind =]
theorem inhomMultApproxSet_one (ψ : ℕ → ℝ) (y : Fin 1 → ℝ) :
    inhomMultApproxSet 1 ψ y = inhomSimulApproxSet 1 ψ y := by
  ext x
  simp [mem_inhomMultApproxSet, mem_inhomSimulApproxSet, Unique.forall_iff]

/-- In dimension $k = 1$, homogeneous multiplicative and simultaneous approximation sets
coincide. -/
@[simp, grind =]
theorem multApproxSet_one (ψ : ℕ → ℝ) :
    multApproxSet 1 ψ = simulApproxSet 1 ψ := by
  simp [multApproxSet_def, simulApproxSet_def]

/-- For $k \ge 1$, coordinatewise simultaneous $\psi$-approximability implies multiplicative
$\psi^k$-approximability: $W_k(\psi, \mathbf{y}) \subseteq W_k^\times(\psi^k, \mathbf{y})$. -/
theorem inhomSimulApproxSet_subset_inhomMultApproxSet_pow {k : ℕ} (hk : 1 ≤ k) (ψ : ℕ → ℝ)
    (y : Fin k → ℝ) :
    inhomSimulApproxSet k ψ y ⊆ inhomMultApproxSet k (fun n ↦ ψ n ^ k) y := by
  intro x hx
  obtain ⟨hxc, hinf⟩ := mem_inhomSimulApproxSet.mp hx
  refine mem_inhomMultApproxSet.mpr ⟨hxc, Set.Infinite.mono ?_ hinf⟩
  rintro n ⟨hn, hj⟩
  refine ⟨hn, ?_⟩
  let j₀ : Fin k := ⟨0, hk⟩
  have hψ_pos : 0 < ψ n := (Real.distInt_nonneg _).trans_lt (hj j₀)
  have herase_le : (∏ j ∈ Finset.univ.erase j₀, Real.distInt ((n : ℝ) * x j - y j)) ≤
      ∏ _j ∈ Finset.univ.erase j₀, ψ n := by
    gcongr with j
    · exact fun _ _ ↦ Real.distInt_nonneg _
    · exact (hj j).le
  have herase_pos : 0 < ∏ _j ∈ Finset.univ.erase j₀, ψ n :=
    Finset.prod_pos fun _ _ ↦ hψ_pos
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  calc Real.distInt ((n : ℝ) * x j₀ - y j₀) *
        (∏ j ∈ Finset.univ.erase j₀, Real.distInt ((n : ℝ) * x j - y j))
      ≤ Real.distInt ((n : ℝ) * x j₀ - y j₀) * (∏ _j ∈ Finset.univ.erase j₀, ψ n) :=
        mul_le_mul_of_nonneg_left herase_le (Real.distInt_nonneg _)
    _ < ψ n * (∏ _j ∈ Finset.univ.erase j₀, ψ n) :=
        mul_lt_mul_of_pos_right (hj j₀) herase_pos
    _ = ∏ _j : Fin k, ψ n := Finset.mul_prod_erase Finset.univ (fun _ ↦ ψ n) (Finset.mem_univ j₀)
    _ = ψ n ^ k := by simp

/-- Intrinsic $\psi$-approximable set $W_k^{\mathcal{K}}(\psi) \subseteq [0, 1)^k$ consisting of
points $\mathbf{x} \in [0, 1)^k$ admitting infinitely many rational pairs
$(\mathbf{a}, n) \in \mathbb{Z}^k \times \mathbb{N}_{\ge 1}$ with $\mathbf{a}/n \in \mathcal{K}$
and $|x_j - a_j/n| < \psi(n)/n$ for every $j$. -/
def intrinsicApproxSet (k : ℕ) (K : Set (Fin k → ℝ)) (ψ : ℕ → ℝ) : Set (Fin k → ℝ) :=
  {x ∈ unitHalfOpenCube k |
    {p : (Fin k → ℤ) × ℕ |
      1 ≤ p.2 ∧
        (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) ∈ K ∧
          ∀ j : Fin k, |x j - (p.1 j : ℝ) / (p.2 : ℝ)| < ψ p.2 / (p.2 : ℝ)}.Infinite}

/-- Definitional expansion of `DiophantineApproximation.intrinsicApproxSet`. -/
theorem intrinsicApproxSet_def (k : ℕ) (K : Set (Fin k → ℝ)) (ψ : ℕ → ℝ) :
    intrinsicApproxSet k K ψ =
      {x ∈ unitHalfOpenCube k |
        {p : (Fin k → ℤ) × ℕ |
          1 ≤ p.2 ∧
            (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) ∈ K ∧
              ∀ j : Fin k, |x j - (p.1 j : ℝ) / (p.2 : ℝ)| < ψ p.2 / (p.2 : ℝ)}.Infinite} := by
  rfl

/-- Membership characterization for `DiophantineApproximation.intrinsicApproxSet`. -/
@[grind =]
theorem mem_intrinsicApproxSet {k : ℕ} {K : Set (Fin k → ℝ)} {ψ : ℕ → ℝ} {x : Fin k → ℝ} :
    x ∈ intrinsicApproxSet k K ψ ↔
      x ∈ unitHalfOpenCube k ∧
        {p : (Fin k → ℤ) × ℕ |
          1 ≤ p.2 ∧
            (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) ∈ K ∧
              ∀ j : Fin k, |x j - (p.1 j : ℝ) / (p.2 : ℝ)| < ψ p.2 / (p.2 : ℝ)}.Infinite := by
  rfl

/-- Monotonicity of `DiophantineApproximation.intrinsicApproxSet` in the fractal set $K$ and
approximation function
$\psi$. -/
theorem intrinsicApproxSet_mono {k : ℕ} {K₁ K₂ : Set (Fin k → ℝ)} {ψ₁ ψ₂ : ℕ → ℝ}
    (hK : K₁ ⊆ K₂) (hψ : ∀ n, 1 ≤ n → ψ₁ n ≤ ψ₂ n) :
    intrinsicApproxSet k K₁ ψ₁ ⊆ intrinsicApproxSet k K₂ ψ₂ := by
  intro x hx
  obtain ⟨hxc, hinf⟩ := mem_intrinsicApproxSet.mp hx
  refine mem_intrinsicApproxSet.mpr ⟨hxc, Set.Infinite.mono ?_ hinf⟩
  rintro p ⟨hn, hpK, hp⟩
  refine ⟨hn, hK hpK, fun j ↦ ?_⟩
  have hn_pos : (0 : ℝ) < p.2 := by exact_mod_cast hn
  exact (hp j).trans_le (div_le_div_of_nonneg_right (hψ p.2 hn) hn_pos.le)

/-- Power-law intrinsic approximable set $W_k^{\mathcal{K}}(\tau) =
W_k^{\mathcal{K}}(n \mapsto n^{-\tau}) \subseteq [0, 1)^k$. -/
noncomputable def intrinsicPowerApproxSet (k : ℕ) (K : Set (Fin k → ℝ)) (τ : ℝ) :
    Set (Fin k → ℝ) :=
  intrinsicApproxSet k K (fun n ↦ (n : ℝ) ^ (-τ))

/-- Definitional expansion of `DiophantineApproximation.intrinsicPowerApproxSet`. -/
theorem intrinsicPowerApproxSet_def (k : ℕ) (K : Set (Fin k → ℝ)) (τ : ℝ) :
    intrinsicPowerApproxSet k K τ = intrinsicApproxSet k K (fun n ↦ (n : ℝ) ^ (-τ)) := by
  rfl

/-- Membership characterization for `DiophantineApproximation.intrinsicPowerApproxSet`. -/
@[grind =]
theorem mem_intrinsicPowerApproxSet {k : ℕ} {K : Set (Fin k → ℝ)} {τ : ℝ} {x : Fin k → ℝ} :
    x ∈ intrinsicPowerApproxSet k K τ ↔
      x ∈ unitHalfOpenCube k ∧
        {p : (Fin k → ℤ) × ℕ |
          1 ≤ p.2 ∧
            (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) ∈ K ∧
              ∀ j : Fin k,
                |x j - (p.1 j : ℝ) / (p.2 : ℝ)| < (p.2 : ℝ) ^ (-τ) / (p.2 : ℝ)}.Infinite := by
  rw [intrinsicPowerApproxSet_def, mem_intrinsicApproxSet]

/-- Admissible Diophantine approximation function $\psi : \mathbb{N} \to \mathbb{R}$, non-increasing
on $\mathbb{N}_{\ge 1}$ with values in $[0, 1)$ for all $n \ge 1$. -/
def IsApproximationFunction (ψ : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → 0 ≤ ψ n ∧ ψ n < 1) ∧ AntitoneOn ψ (Set.Ici 1)

/-- Definitional expansion of `DiophantineApproximation.IsApproximationFunction`. -/
theorem isApproximationFunction_def (ψ : ℕ → ℝ) :
    IsApproximationFunction ψ ↔
      (∀ n, 1 ≤ n → 0 ≤ ψ n ∧ ψ n < 1) ∧ AntitoneOn ψ (Set.Ici 1) := by
  rfl

/-- Nonnegativity of an admissible approximation function for $n \ge 1$. -/
theorem IsApproximationFunction.nonneg {ψ : ℕ → ℝ} (hψ : IsApproximationFunction ψ) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ ψ n :=
  (((isApproximationFunction_def ψ).mp hψ).1 n hn).1

/-- Strict upper bound $\psi(n) < 1$ of an admissible approximation function for $n \ge 1$. -/
theorem IsApproximationFunction.lt_one {ψ : ℕ → ℝ} (hψ : IsApproximationFunction ψ) {n : ℕ}
    (hn : 1 ≤ n) : ψ n < 1 :=
  (((isApproximationFunction_def ψ).mp hψ).1 n hn).2

/-- Monotonicity $\psi(n) \le \psi(m)$ for $1 \le m \le n$. -/
theorem IsApproximationFunction.antitoneOn {ψ : ℕ → ℝ} (hψ : IsApproximationFunction ψ) :
    AntitoneOn ψ (Set.Ici 1) :=
  ((isApproximationFunction_def ψ).mp hψ).2

/-- The geometric sequence $n \mapsto 2^{-n}$ is an admissible approximation function. -/
theorem isApproximationFunction_inv_two_pow :
    IsApproximationFunction (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := by
  rw [isApproximationFunction_def]
  refine ⟨fun n hn ↦ ⟨by positivity, ?_⟩, fun m _ n _ hmn ↦ ?_⟩
  · calc (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      _ < 1 := by norm_num
  · exact pow_le_pow_of_le_one (by positivity) (by norm_num) hmn

/-- Predicate asserting that a Borel measure $\mu$ on $\mathbb{R}^k$ satisfies Khinchin's
homogeneous zero–one law for every admissible approximation function $\psi$. -/
def IsKhinchinMeasure {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
    ((Summable fun n : ℕ ↦ ψ (n + 1) ^ k) → μ (simulApproxSet k ψ) = 0) ∧
      (¬(Summable fun n : ℕ ↦ ψ (n + 1) ^ k) → μ (simulApproxSet k ψ) = 1)

/-- Definitional expansion of `DiophantineApproximation.IsKhinchinMeasure`. -/
theorem isKhinchinMeasure_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsKhinchinMeasure μ ↔
      ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
        ((Summable fun n : ℕ ↦ ψ (n + 1) ^ k) → μ (simulApproxSet k ψ) = 0) ∧
          (¬(Summable fun n : ℕ ↦ ψ (n + 1) ^ k) → μ (simulApproxSet k ψ) = 1) := by
  rfl

/-- Predicate asserting that a Borel measure $\mu$ on $\mathbb{R}^k$ satisfies Gallagher's
homogeneous multiplicative zero–one law for every admissible approximation function $\psi$. -/
def IsGallagherMeasure {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
    ((Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) →
        μ (multApproxSet k ψ) = 0) ∧
      (¬(Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) →
        μ (multApproxSet k ψ) = 1)

/-- Definitional expansion of `DiophantineApproximation.IsGallagherMeasure`. -/
theorem isGallagherMeasure_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsGallagherMeasure μ ↔
      ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
        ((Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) →
            μ (multApproxSet k ψ) = 0) ∧
          (¬(Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) →
            μ (multApproxSet k ψ) = 1) := by
  rfl

/-- In dimension $k = 1$, `DiophantineApproximation.IsGallagherMeasure` and
`DiophantineApproximation.IsKhinchinMeasure` coincide. -/
theorem isGallagherMeasure_one_iff_isKhinchinMeasure (μ : Measure (Fin 1 → ℝ)) :
    IsGallagherMeasure μ ↔ IsKhinchinMeasure μ := by
  simp [isGallagherMeasure_def, isKhinchinMeasure_def]

/-- Predicate asserting that $\mu$ satisfies the inhomogeneous *convergent* Khinchin law for all
shifts $\mathbf{y} \in \mathbb{R}^k$. -/
def IsInhomConvergentKhinchin {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
    (Summable fun n : ℕ ↦ ψ (n + 1) ^ k) →
      ∀ y : Fin k → ℝ, μ (inhomSimulApproxSet k ψ y) = 0

/-- Definitional expansion of `DiophantineApproximation.IsInhomConvergentKhinchin`. -/
theorem isInhomConvergentKhinchin_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsInhomConvergentKhinchin μ ↔
      ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
        (Summable fun n : ℕ ↦ ψ (n + 1) ^ k) →
          ∀ y : Fin k → ℝ, μ (inhomSimulApproxSet k ψ y) = 0 := by
  rfl

/-- Predicate asserting that $\mu$ satisfies the inhomogeneous *divergent* Khinchin law for all
shifts $\mathbf{y} \in \mathbb{R}^k$. -/
def IsInhomDivergentKhinchin {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
    ¬(Summable fun n : ℕ ↦ ψ (n + 1) ^ k) →
      ∀ y : Fin k → ℝ, μ (inhomSimulApproxSet k ψ y) = 1

/-- Definitional expansion of `DiophantineApproximation.IsInhomDivergentKhinchin`. -/
theorem isInhomDivergentKhinchin_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsInhomDivergentKhinchin μ ↔
      ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
        ¬(Summable fun n : ℕ ↦ ψ (n + 1) ^ k) →
          ∀ y : Fin k → ℝ, μ (inhomSimulApproxSet k ψ y) = 1 := by
  rfl

/-- Predicate asserting that $\mu$ satisfies the inhomogeneous *convergent* Gallagher law for all
shifts $\mathbf{y} \in \mathbb{R}^k$. -/
def IsInhomConvergentGallagher {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
    (Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) →
      ∀ y : Fin k → ℝ, μ (inhomMultApproxSet k ψ y) = 0

/-- Definitional expansion of `DiophantineApproximation.IsInhomConvergentGallagher`. -/
theorem isInhomConvergentGallagher_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsInhomConvergentGallagher μ ↔
      ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
        (Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) →
          ∀ y : Fin k → ℝ, μ (inhomMultApproxSet k ψ y) = 0 := by
  rfl

/-- Predicate asserting that $\mu$ satisfies the inhomogeneous *divergent* Gallagher law for all
shifts $\mathbf{y} \in \mathbb{R}^k$. -/
def IsInhomDivergentGallagher {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
    ¬(Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) →
      ∀ y : Fin k → ℝ, μ (inhomMultApproxSet k ψ y) = 1

/-- Definitional expansion of `DiophantineApproximation.IsInhomDivergentGallagher`. -/
theorem isInhomDivergentGallagher_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsInhomDivergentGallagher μ ↔
      ∀ ψ : ℕ → ℝ, IsApproximationFunction ψ →
        ¬(Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) →
          ∀ y : Fin k → ℝ, μ (inhomMultApproxSet k ψ y) = 1 := by
  rfl

/-- Any measure that is both inhomogeneously convergent Khinchin and inhomogeneously divergent
Khinchin is a Khinchin measure. -/
theorem isKhinchinMeasure_of_inhom {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hc : IsInhomConvergentKhinchin μ) (hd : IsInhomDivergentKhinchin μ) :
    IsKhinchinMeasure μ := by
  rw [isKhinchinMeasure_def]
  rw [isInhomConvergentKhinchin_def] at hc
  rw [isInhomDivergentKhinchin_def] at hd
  intro ψ hψ
  rw [simulApproxSet_def]
  exact ⟨fun hs ↦ hc ψ hψ hs 0, fun hns ↦ hd ψ hψ hns 0⟩

/-- Any measure that is both inhomogeneously convergent Gallagher and inhomogeneously divergent
Gallagher is a Gallagher measure. -/
theorem isGallagherMeasure_of_inhom {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hc : IsInhomConvergentGallagher μ) (hd : IsInhomDivergentGallagher μ) :
    IsGallagherMeasure μ := by
  rw [isGallagherMeasure_def]
  rw [isInhomConvergentGallagher_def] at hc
  rw [isInhomDivergentGallagher_def] at hd
  intro ψ hψ
  rw [multApproxSet_def]
  exact ⟨fun hs ↦ hc ψ hψ hs 0, fun hns ↦ hd ψ hψ hns 0⟩

/-- Predicate asserting that a Borel measure $\mu$ on $\mathbb{R}^k$ splits as a product
$\nu_1 \otimes \cdots \otimes \nu_k$ of $1$-dimensional Borel probability measures. -/
def IsSplitMeasure {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∃ ν : Fin k → Measure ℝ, (∀ j, IsProbabilityMeasure (ν j)) ∧ μ = Measure.pi ν

/-- Definitional expansion of `DiophantineApproximation.IsSplitMeasure`. -/
theorem isSplitMeasure_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    IsSplitMeasure μ ↔
      ∃ ν : Fin k → Measure ℝ, (∀ j, IsProbabilityMeasure (ν j)) ∧ μ = Measure.pi ν := by
  rfl

/-- Every split measure on $\mathbb{R}^k$ is a Borel probability measure. -/
theorem IsSplitMeasure.isProbabilityMeasure {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hμ : IsSplitMeasure μ) : IsProbabilityMeasure μ := by
  obtain ⟨ν, hν, rfl⟩ := (isSplitMeasure_def μ).mp hμ
  let _ : ∀ j, IsProbabilityMeasure (ν j) := hν
  infer_instance

end DiophantineApproximation
