module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.Matrix.SpectralMeasure.SingularValues

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.SpectralMeasure.RankPerturbation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Asymptotic Matrix-Sequence Distributions, Hermitian Dilations, and Approximating Classes (a.c.s.)

This module develops reusable asymptotic spectral/singular-value distribution infrastructure and the
Tyrtyshnikov–Garoni–Serra-Capizzano approximating class of sequences (a.c.s.) calculus for
matrix-sequences over `ℂ`:

1. **Multi-index filters and symbol integral functionals**:
   - `Filter.multiIndexAtTop` (`_def`, `instNeBot`, `tendsto_multiIndexAtTop_iff_min_le`):
     simultaneous `atTop` filter on `Fin k → ℕ`.
   - `MeasureTheory.symbolIntegralFunctional` (`_def`, `_apply`, `_ofReal`,
     `norm_symbolIntegralFunctional_le`): normalized symbol integral functional
     `(volume.real D)⁻¹ * ∫ x in D, F (g x)`.
   - `MeasureTheory.AreEquidistributed` (`_def`, `_symm`, `_trans`, `comp_abs`):
     equidistribution / rearrangement equivalence of symbol functions on measurable domains.
2. **Asymptotic singular-value and eigenvalue distributions**:
   - `Matrix.HasFunctionalSingularValueDist`, `Matrix.HasSymbolSingularValueDist`,
     `Matrix.HasFunctionalEigenvalueDist`, `Matrix.HasSymbolEigenvalueDist`, and bridges to
     `TauCeti`'s `Matrix.singularValueMeasure`, `Matrix.eigenvalueMeasure`, and
     `Matrix.spectralMeasure` (`Matrix.avg_singularValues_eq_integral_singularValueMeasure`,
     `Matrix.avg_charpoly_roots_eq_integral_eigenvalueMeasure`,
     `Matrix.avg_charpoly_roots_eq_sum_eigenvalues₀`,
     `Matrix.avg_charpoly_roots_eq_integral_spectralMeasure`,
     `Matrix.hasFunctionalEigenvalueDist_iff_real_test`,
     `Matrix.HasSymbolEigenvalueDist.of_hermitian_real_test`).
   - Equidistribution invariance, Hermitian singular-value reduction, and two-sided unitary
     invariance (`Matrix.HasSymbolEigenvalueDist.of_areEquidistributed`,
     `Matrix.HasSymbolSingularValueDist.of_areEquidistributed`,
     `Matrix.HasSymbolSingularValueDist.of_hermitian_hasSymbolEigenvalueDist`,
     `Matrix.HasSymbolSingularValueDist.unitary_mul`,
     `Matrix.HasSymbolSingularValueDist.mul_unitary`).
3. **Hermitian dilation spectrum (`[[0, A], [Aᴴ, 0]]`)**:
   - `Matrix.hermitianDilationBlock`, `Matrix.hermitianDilationFin`, Hermiticity, unitary similarity
     to `diagonal (Sum.elim σ (-σ))`, exact characteristic polynomial
     (`Matrix.charpoly_hermitianDilationBlock`, `Matrix.charpoly_hermitianDilationFin`), and
     root-sum identities (`Matrix.sum_roots_hermitianDilationBlock`,
     `Matrix.sum_roots_hermitianDilationFin`).
4. **Approximating Class of Sequences (a.c.s.)**:
- `Matrix.IsApproxClassOfSeq`, Schatten-1 criterion
  (`Matrix.isApproxClassOfSeq_of_schattenNorm_one`), dilation stability
  (`Matrix.isApproxClassOfSeq_hermitianDilationFin`), and the **Fundamental a.c.s. Convergence
  Theorems** (`Matrix.hasSymbolSingularValueDist_of_isApproxClassOfSeq` and
  `Matrix.hasSymbolEigenvalueDist_of_isApproxClassOfSeq_hermitian`).

## Main declarations

- `Filter.multiIndexAtTop`, `Filter.multiIndexAtTop_def`, `Filter.instNeBotMultiIndexAtTop`,
  `Filter.tendsto_multiIndexAtTop_iff_min_le`.
- `MeasureTheory.symbolIntegralFunctional`, `MeasureTheory.symbolIntegralFunctional_def`,
  `MeasureTheory.symbolIntegralFunctional_apply`, `MeasureTheory.symbolIntegralFunctional_ofReal`,
  `MeasureTheory.norm_symbolIntegralFunctional_le`.
- `MeasureTheory.AreEquidistributed`, `MeasureTheory.areEquidistributed_def`,
  `MeasureTheory.AreEquidistributed.symm`, `MeasureTheory.AreEquidistributed.trans`,
  `MeasureTheory.AreEquidistributed.comp_abs`.
- `Matrix.HasFunctionalSingularValueDist`, `Matrix.HasSymbolSingularValueDist`,
  `Matrix.HasFunctionalEigenvalueDist`, `Matrix.HasSymbolEigenvalueDist`,
  `Matrix.avg_singularValues_eq_integral_singularValueMeasure`,
  `Matrix.avg_charpoly_roots_eq_integral_eigenvalueMeasure`,
  `Matrix.avg_charpoly_roots_eq_sum_eigenvalues₀`,
  `Matrix.avg_charpoly_roots_eq_integral_spectralMeasure`,
  `Matrix.hasFunctionalEigenvalueDist_iff_real_test`,
  `Matrix.HasSymbolEigenvalueDist.of_hermitian_real_test`,
  `Matrix.HasSymbolEigenvalueDist.of_areEquidistributed`,
  `Matrix.HasSymbolSingularValueDist.of_areEquidistributed`,
  `Matrix.HasSymbolSingularValueDist.of_hermitian_hasSymbolEigenvalueDist`,
  `Matrix.HasSymbolSingularValueDist.unitary_mul`,
  `Matrix.HasSymbolSingularValueDist.mul_unitary`.
- `Matrix.hermitianDilationBlock`, `Matrix.hermitianDilationFin`,
  `Matrix.isHermitian_hermitianDilationBlock`, `Matrix.isHermitian_hermitianDilationFin`,
  `Matrix.exists_unitary_conj_hermitianDilationBlock_diagonal`,
  `Matrix.charpoly_hermitianDilationBlock`, `Matrix.charpoly_hermitianDilationFin`,
  `Matrix.sum_roots_hermitianDilationBlock`, `Matrix.sum_roots_hermitianDilationFin`.
- `Matrix.IsApproxClassOfSeq`, `Matrix.isApproxClassOfSeq_of_schattenNorm_one`,
  `Matrix.isApproxClassOfSeq_hermitianDilationFin`,
  `Matrix.hasSymbolSingularValueDist_of_isApproxClassOfSeq`,
  `Matrix.hasSymbolEigenvalueDist_of_isApproxClassOfSeq_hermitian`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Topology
open scoped BigOperators Matrix ComplexOrder ENNReal

/-! ### 1. Multi-Index Filter and Symbol Integral Functionals -/

namespace Filter

/-- The multi-index filter on `Fin k → ℕ` sending every coordinate simultaneously to `atTop`. -/
def multiIndexAtTop (k : ℕ) : Filter (Fin k → ℕ) :=
  Filter.pi fun _ ↦ Filter.atTop

/-- Definitional characterization of `Filter.multiIndexAtTop`. -/
theorem multiIndexAtTop_def (k : ℕ) :
    multiIndexAtTop k = Filter.pi fun _ ↦ Filter.atTop := rfl

/-- The multi-index filter `Filter.multiIndexAtTop k` is nontrivial (`NeBot`). -/
instance instNeBotMultiIndexAtTop (k : ℕ) : (multiIndexAtTop k).NeBot := by
  rw [multiIndexAtTop_def]
  infer_instance

/-- Eventuality along `Filter.multiIndexAtTop k` holds once all coordinates exceed some `N`. -/
theorem eventually_multiIndexAtTop_iff {k : ℕ} {P : (Fin k → ℕ) → Prop} :
    (∀ᶠ n in multiIndexAtTop k, P n) ↔ ∃ N : ℕ, ∀ n : Fin k → ℕ, (∀ j, N ≤ n j) → P n := by
  rw [multiIndexAtTop_def]
  constructor
  · intro h
    obtain ⟨I, t, ht, hsub⟩ := Filter.mem_pi'.mp h
    choose N hN using fun j : Fin k ↦ Filter.mem_atTop_sets.mp (ht j)
    refine ⟨Finset.univ.sup N, fun n hn ↦ hsub fun j _ ↦ ?_⟩
    exact hN j (n j) ((Finset.le_sup (f := N) (Finset.mem_univ j)).trans (hn j))
  · rintro ⟨N, hN⟩
    exact (Filter.eventually_pi (fun _ ↦ Filter.eventually_ge_atTop N)).mono fun n hn ↦ hN n hn

/-- Convergence along `Filter.multiIndexAtTop k` (`k ≠ 0`) holds iff every neighborhood of the
limit is entered once `min_j n_j ≥ N`. -/
theorem tendsto_multiIndexAtTop_iff_min_le {k : ℕ} [NeZero k] {α : Type*}
    {u : (Fin k → ℕ) → α} {l : Filter α} :
    Tendsto u (multiIndexAtTop k) l ↔
      ∀ s ∈ l, ∃ N : ℕ, ∀ n : Fin k → ℕ,
        N ≤ Finset.univ.inf' Finset.univ_nonempty n → u n ∈ s := by
  rw [Filter.tendsto_def]
  refine forall₂_congr fun s _ ↦ ?_
  change (∀ᶠ n in multiIndexAtTop k, u n ∈ s) ↔ _
  rw [eventually_multiIndexAtTop_iff]
  simp only [Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]

end Filter

namespace MeasureTheory

/-- Normalized integral functional `(volume.real D)⁻¹ * ∫ x in D, F (g x)` associated with a
symbol function `g : (Fin k → ℝ) → α` on a domain `D ⊆ Fin k → ℝ`. -/
def symbolIntegralFunctional {k : ℕ} (D : Set (Fin k → ℝ)) {α : Type*}
    (g : (Fin k → ℝ) → α) (F : α → ℂ) : ℂ :=
  (volume.real D : ℂ)⁻¹ * ∫ x in D, F (g x)

/-- Definitional formula for `MeasureTheory.symbolIntegralFunctional`. -/
theorem symbolIntegralFunctional_def {k : ℕ} (D : Set (Fin k → ℝ)) {α : Type*}
    (g : (Fin k → ℝ) → α) :
    symbolIntegralFunctional D g = fun F ↦ (volume.real D : ℂ)⁻¹ * ∫ x in D, F (g x) := rfl

@[simp, grind =]
theorem symbolIntegralFunctional_apply {k : ℕ} (D : Set (Fin k → ℝ)) {α : Type*}
    (g : (Fin k → ℝ) → α) (F : α → ℂ) :
    symbolIntegralFunctional D g F = (volume.real D : ℂ)⁻¹ * ∫ x in D, F (g x) := rfl

/-- Evaluation of `MeasureTheory.symbolIntegralFunctional` on real-valued test functions embedded
into `ℂ`. -/
theorem symbolIntegralFunctional_ofReal {k : ℕ} (D : Set (Fin k → ℝ)) {α : Type*}
    (g : (Fin k → ℝ) → α) (F : α → ℝ) :
    symbolIntegralFunctional D g (fun y ↦ (F y : ℂ)) =
      ((volume.real D)⁻¹ * ∫ x in D, F (g x) : ℝ) := by
  rw [symbolIntegralFunctional_apply, integral_complex_ofReal]
  push_cast
  rfl

/-- Uniform sup-bound on `MeasureTheory.symbolIntegralFunctional`: if `0 ≤ M` and
`∀ x ∈ D, ‖F (g x)‖ ≤ M`, then `‖symbolIntegralFunctional D g F‖ ≤ M`. -/
theorem norm_symbolIntegralFunctional_le {k : ℕ} (D : Set (Fin k → ℝ)) {α : Type*}
    (g : (Fin k → ℝ) → α) (F : α → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x ∈ D, ‖F (g x)‖ ≤ M) :
    ‖symbolIntegralFunctional D g F‖ ≤ M := by
  rw [symbolIntegralFunctional_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg measureReal_nonneg]
  by_cases hD0 : volume D = 0
  · simp [Measure.real, hD0, hM]
  by_cases hDtop : volume D = ⊤
  · simp [Measure.real, hDtop, hM]
  have hD_lt : volume D < ∞ := lt_top_iff_ne_top.mpr hDtop
  have hD_pos : 0 < volume.real D := ENNReal.toReal_pos hD0 hDtop
  calc (volume.real D)⁻¹ * ‖∫ x in D, F (g x)‖
      ≤ (volume.real D)⁻¹ * (M * volume.real D) := by
        gcongr
        exact norm_setIntegral_le_of_norm_le_const hD_lt hF
    _ = M := by field_simp [hD_pos.ne']

/-- Two complex-valued symbol functions `(D₁, g₁)` and `(D₂, g₂)` are **equidistributed** if
their symbol integral functionals agree on all continuous compactly supported `F : ℂ → ℂ`. -/
def AreEquidistributed {k₁ k₂ : ℕ} (D₁ : Set (Fin k₁ → ℝ)) (g₁ : (Fin k₁ → ℝ) → ℂ)
    (D₂ : Set (Fin k₂ → ℝ)) (g₂ : (Fin k₂ → ℝ) → ℂ) : Prop :=
  ∀ F : ℂ → ℂ, Continuous F → HasCompactSupport F →
    symbolIntegralFunctional D₁ g₁ F = symbolIntegralFunctional D₂ g₂ F

/-- Definitional characterization of `MeasureTheory.AreEquidistributed`. -/
theorem areEquidistributed_def {k₁ k₂ : ℕ} (D₁ : Set (Fin k₁ → ℝ)) (g₁ : (Fin k₁ → ℝ) → ℂ)
    (D₂ : Set (Fin k₂ → ℝ)) (g₂ : (Fin k₂ → ℝ) → ℂ) :
    AreEquidistributed D₁ g₁ D₂ g₂ ↔
      ∀ F : ℂ → ℂ, Continuous F → HasCompactSupport F →
        symbolIntegralFunctional D₁ g₁ F = symbolIntegralFunctional D₂ g₂ F := Iff.rfl

/-- Symmetry of `MeasureTheory.AreEquidistributed`. -/
theorem AreEquidistributed.symm {k₁ k₂ : ℕ} {D₁ : Set (Fin k₁ → ℝ)} {g₁ : (Fin k₁ → ℝ) → ℂ}
    {D₂ : Set (Fin k₂ → ℝ)} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (h : AreEquidistributed D₁ g₁ D₂ g₂) : AreEquidistributed D₂ g₂ D₁ g₁ :=
  fun F hFc hFs ↦ (h F hFc hFs).symm

/-- Transitivity of `MeasureTheory.AreEquidistributed`. -/
theorem AreEquidistributed.trans {k₁ k₂ k₃ : ℕ} {D₁ : Set (Fin k₁ → ℝ)}
    {g₁ : (Fin k₁ → ℝ) → ℂ} {D₂ : Set (Fin k₂ → ℝ)} {g₂ : (Fin k₂ → ℝ) → ℂ}
    {D₃ : Set (Fin k₃ → ℝ)} {g₃ : (Fin k₃ → ℝ) → ℂ}
    (h₁ : AreEquidistributed D₁ g₁ D₂ g₂) (h₂ : AreEquidistributed D₂ g₂ D₃ g₃) :
    AreEquidistributed D₁ g₁ D₃ g₃ :=
  fun F hFc hFs ↦ (h₁ F hFc hFs).trans (h₂ F hFc hFs)

private lemma exists_radius_hasCompactSupport {α : Type*} [NormedAddCommGroup α]
    {F : α → ℂ} (hF : HasCompactSupport F) : ∃ R > 0, ∀ x : α, R ≤ ‖x‖ → F x = 0 := by
  obtain ⟨R, hR⟩ := hF.isCompact.isBounded.subset_ball (0 : α)
  refine ⟨max R 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hFx
  have hmem : x ∈ Metric.ball (0 : α) R := hR (subset_tsupport F (Function.mem_support.mpr hFx))
  rw [Metric.mem_ball, dist_zero_right] at hmem
  exact (hmem.trans_le (le_max_left R 1)).not_ge hx

private lemma hasCompactSupport_of_vanish_outside {α : Type*} [NormedAddCommGroup α]
    [ProperSpace α] {F : α → ℂ} {R : ℝ} (hvanish : ∀ x : α, R < ‖x‖ → F x = 0) :
    HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : α) R) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact not_lt.mp fun hlt ↦ hx (hvanish x hlt)

private lemma hasCompactSupport_comp_norm_real {F : ℝ → ℂ} (hF : HasCompactSupport F) :
    HasCompactSupport fun z : ℂ ↦ F ‖z‖ := by
  obtain ⟨R, -, hR⟩ := exists_radius_hasCompactSupport hF
  exact hasCompactSupport_of_vanish_outside fun z hz ↦ hR ‖z‖ (by simpa using hz.le)

/-- Equidistribution is preserved when replacing `g₁, g₂` by their pointwise moduli `‖g₁‖, ‖g₂‖`. -/
theorem AreEquidistributed.comp_abs {k₁ k₂ : ℕ} {D₁ : Set (Fin k₁ → ℝ)}
    {g₁ : (Fin k₁ → ℝ) → ℂ} {D₂ : Set (Fin k₂ → ℝ)} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (h : AreEquidistributed D₁ g₁ D₂ g₂) :
    AreEquidistributed D₁ (fun x ↦ (‖g₁ x‖ : ℂ)) D₂ (fun x ↦ (‖g₂ x‖ : ℂ)) := by
  intro F hFc hFs
  obtain ⟨R, -, hR⟩ := exists_radius_hasCompactSupport hFs
  have hG_supp : HasCompactSupport fun z : ℂ ↦ F (‖z‖ : ℂ) :=
    hasCompactSupport_of_vanish_outside fun z hz ↦ hR (‖z‖ : ℂ) (by simpa using hz.le)
  exact h (fun z : ℂ ↦ F (‖z‖ : ℂ)) (hFc.comp (Complex.continuous_ofReal.comp continuous_norm))
    hG_supp

end MeasureTheory

/-! ### 2. Asymptotic Singular Value and Eigenvalue Distributions -/

namespace Matrix

section Distributions

variable {ι : Type*}

/-- Asymptotic singular-value distribution of a matrix-sequence `A` along filter `l` with
limiting functional `η : (ℝ → ℂ) → ℂ`. -/
def HasFunctionalSingularValueDist (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (η : (ℝ → ℂ) → ℂ) : Prop :=
  ∀ F : ℝ → ℂ, Continuous F → HasCompactSupport F →
    Tendsto (fun i ↦ (d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((A i).toEuclideanLin.singularValues j))
      l (𝓝 (η F))

/-- Definitional characterization of `Matrix.HasFunctionalSingularValueDist`. -/
theorem hasFunctionalSingularValueDist_def (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (η : (ℝ → ℂ) → ℂ) :
    HasFunctionalSingularValueDist l d A η ↔
      ∀ F : ℝ → ℂ, Continuous F → HasCompactSupport F →
        Tendsto (fun i ↦ (d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((A i).toEuclideanLin.singularValues j))
          l (𝓝 (η F)) := Iff.rfl

/-- Asymptotic singular-value distribution of a matrix-sequence `A` with symbol `f` on `D`. -/
def HasSymbolSingularValueDist (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → ℂ) : Prop :=
  HasFunctionalSingularValueDist l d A (symbolIntegralFunctional D fun x ↦ ‖f x‖)

/-- Definitional characterization of `Matrix.HasSymbolSingularValueDist`. -/
theorem hasSymbolSingularValueDist_def (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → ℂ) :
    HasSymbolSingularValueDist l d A D f ↔
      HasFunctionalSingularValueDist l d A (symbolIntegralFunctional D fun x ↦ ‖f x‖) :=
  Iff.rfl

/-- Asymptotic eigenvalue distribution of a matrix-sequence `A` along filter `l` with limiting
functional `η : (ℂ → ℂ) → ℂ`. -/
def HasFunctionalEigenvalueDist (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (η : (ℂ → ℂ) → ℂ) : Prop :=
  ∀ F : ℂ → ℂ, Continuous F → HasCompactSupport F →
    Tendsto (fun i ↦ (d i : ℂ)⁻¹ * ((A i).charpoly.roots.map F).sum) l (𝓝 (η F))

/-- Definitional characterization of `Matrix.HasFunctionalEigenvalueDist`. -/
theorem hasFunctionalEigenvalueDist_def (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (η : (ℂ → ℂ) → ℂ) :
    HasFunctionalEigenvalueDist l d A η ↔
      ∀ F : ℂ → ℂ, Continuous F → HasCompactSupport F →
        Tendsto (fun i ↦ (d i : ℂ)⁻¹ * ((A i).charpoly.roots.map F).sum) l (𝓝 (η F)) :=
  Iff.rfl

/-- Asymptotic eigenvalue distribution of a matrix-sequence `A` with symbol `g` on `D`. -/
def HasSymbolEigenvalueDist (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k : ℕ} (D : Set (Fin k → ℝ))
    (g : (Fin k → ℝ) → ℂ) : Prop :=
  HasFunctionalEigenvalueDist l d A (symbolIntegralFunctional D g)

/-- Definitional characterization of `Matrix.HasSymbolEigenvalueDist`. -/
theorem hasSymbolEigenvalueDist_def (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k : ℕ} (D : Set (Fin k → ℝ))
    (g : (Fin k → ℝ) → ℂ) :
    HasSymbolEigenvalueDist l d A D g ↔
      HasFunctionalEigenvalueDist l d A (symbolIntegralFunctional D g) := Iff.rfl

/-- Normalized singular-value average equals integration against `Matrix.singularValueMeasure`. -/
theorem avg_singularValues_eq_integral_singularValueMeasure {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℂ) (F : ℝ → ℂ) :
    (d : ℂ)⁻¹ * ∑ j : Fin d, F ((toEuclideanLin A).singularValues j) =
      ∫ x, F x ∂(A.singularValueMeasure : Measure ℝ) := by
  rw [integral_singularValueMeasure, Fintype.card_fin, Complex.real_smul]
  push_cast
  rfl

/-- Normalized characteristic-root average equals integration against `Matrix.eigenvalueMeasure`. -/
theorem avg_charpoly_roots_eq_integral_eigenvalueMeasure {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℂ) (F : ℂ → ℂ) :
    (d : ℂ)⁻¹ * (A.charpoly.roots.map F).sum =
      ∫ z, F z ∂(A.eigenvalueMeasure : Measure ℂ) := by
  rw [integral_eigenvalueMeasure, Fintype.card_fin, Complex.real_smul]
  push_cast
  rfl

/-- For a Hermitian matrix, the normalized characteristic-root average equals the average over
its decreasingly sorted real eigenvalues `hA.eigenvalues₀`. -/
theorem avg_charpoly_roots_eq_sum_eigenvalues₀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (F : ℂ → ℂ) :
    (d : ℂ)⁻¹ * (A.charpoly.roots.map F).sum =
      (d : ℂ)⁻¹ * ∑ j : Fin (Fintype.card (Fin d)), F (hA.eigenvalues₀ j : ℂ) := by
  congr 1
  rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, Function.comp_def,
    ← Finset.sum_eq_multiset_sum]
  rfl

/-- For a Hermitian matrix of positive dimension, the normalized characteristic-root average equals
integration against `Matrix.spectralMeasure`. -/
theorem avg_charpoly_roots_eq_integral_spectralMeasure {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (F : ℂ → ℂ) :
    (d : ℂ)⁻¹ * (A.charpoly.roots.map F).sum =
      ∫ x, F (x : ℂ) ∂(A.spectralMeasure hA : Measure ℝ) := by
  rw [avg_charpoly_roots_eq_sum_eigenvalues₀ hA, integral_spectralMeasure_eq_sum_eigenvalues₀,
    Complex.real_smul]
  congr 1
  simp [Fintype.card_fin]

private lemma hasCompactSupport_comp_ofReal {F : ℂ → ℂ} (hF : HasCompactSupport F) :
    HasCompactSupport fun t : ℝ ↦ F (t : ℂ) := by
  obtain ⟨R, -, hR⟩ := exists_radius_hasCompactSupport hF
  exact hasCompactSupport_of_vanish_outside fun t ht ↦ hR (t : ℂ) (by simpa using ht.le)

private lemma hasCompactSupport_extend_real_to_complex {G : ℝ → ℂ} (hG : HasCompactSupport G) :
    HasCompactSupport fun z : ℂ ↦ G z.re * ((max (0 : ℝ) (1 - |z.im|) : ℝ) : ℂ) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_radius_hasCompactSupport hG
  refine hasCompactSupport_of_vanish_outside (R := R + 1) fun z hz ↦ ?_
  by_cases hre : R ≤ |z.re|
  · simp [hR z.re hre]
  · push Not at hre
    have him : 1 ≤ |z.im| := by
      by_contra hlt
      push Not at hlt
      have hnorm : ‖z‖ ≤ |z.re| + |z.im| := by
        simpa [Complex.norm_real, Complex.norm_I] using norm_add_le (z.re : ℂ) (z.im * Complex.I)
      linarith
    simp [him]

/-- For a family of Hermitian matrices, functional eigenvalue distribution against `ℂ → ℂ` test
functions is equivalent to testing against real compactly supported functions `ℝ → ℂ`. -/
theorem hasFunctionalEigenvalueDist_iff_real_test
    (l : Filter ι) (d : ι → ℕ) (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (η : (ℂ → ℂ) → ℂ) (ηℝ : (ℝ → ℂ) → ℂ)
    (hη : ∀ F : ℂ → ℂ, Continuous F → HasCompactSupport F →
      η F = ηℝ (fun t : ℝ ↦ F t)) :
    HasFunctionalEigenvalueDist l d A η ↔
      ∀ G : ℝ → ℂ, Continuous G → HasCompactSupport G →
        Tendsto (fun i ↦ (d i : ℂ)⁻¹ *
          ∑ j : Fin (Fintype.card (Fin (d i))), G ((hA i).eigenvalues₀ j)) l (𝓝 (ηℝ G)) := by
  constructor
  · intro h G hGc hGs
    let F : ℂ → ℂ := fun z ↦ G z.re * ((max (0 : ℝ) (1 - |z.im|) : ℝ) : ℂ)
    have hFc : Continuous F :=
      (hGc.comp Complex.continuous_re).mul
        (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub
          (continuous_abs.comp Complex.continuous_im))))
    have hFs : HasCompactSupport F := hasCompactSupport_extend_real_to_complex hGs
    have hF_real (t : ℝ) : F (t : ℂ) = G t := by simp [F]
    have hlim := h F hFc hFs
    rw [hη F hFc hFs] at hlim
    simp_rw [hF_real] at hlim
    exact hlim.congr fun i ↦ by
      rw [avg_charpoly_roots_eq_sum_eigenvalues₀ (hA i) F]
      simp [F]
  · intro h F hFc hFs
    have hlim := h (fun t : ℝ ↦ F t) (hFc.comp Complex.continuous_ofReal)
      (hasCompactSupport_comp_ofReal hFs)
    rw [← hη F hFc hFs] at hlim
    exact hlim.congr fun i ↦ (avg_charpoly_roots_eq_sum_eigenvalues₀ (hA i) F).symm

/-- For Hermitian matrix-sequences with an a.e. real-valued symbol `g`, symbol eigenvalue
distribution follows from testing real compactly supported functions against `g.re`. -/
theorem HasSymbolEigenvalueDist.of_hermitian_real_test
    (l : Filter ι) (d : ι → ℕ) (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hA : ∀ i, (A i).IsHermitian) {k : ℕ} (D : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → ℂ)
    (hg_real : ∀ᵐ x ∂(volume.restrict D), (g x).im = 0)
    (htest : ∀ G : ℝ → ℂ, Continuous G → HasCompactSupport G →
      Tendsto (fun i ↦ (d i : ℂ)⁻¹ *
        ∑ j : Fin (Fintype.card (Fin (d i))), G ((hA i).eigenvalues₀ j)) l
        (𝓝 (symbolIntegralFunctional D (fun x ↦ (g x).re) G))) :
    HasSymbolEigenvalueDist l d A D g := by
  rw [hasSymbolEigenvalueDist_def]
  refine (hasFunctionalEigenvalueDist_iff_real_test l d A hA
    (symbolIntegralFunctional D g) (symbolIntegralFunctional D fun x ↦ (g x).re) ?_).mpr htest
  intro F _ _
  simp only [symbolIntegralFunctional_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg_real] with x hx
  have hgx : ((g x).re : ℂ) = g x := Complex.ext rfl hx.symm
  rw [hgx]

/-- Equidistribution invariance of asymptotic symbol eigenvalue distribution. -/
theorem HasSymbolEigenvalueDist.of_areEquidistributed
    {l : Filter ι} {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {k₁ k₂ : ℕ} {D₁ : Set (Fin k₁ → ℝ)} {g₁ : (Fin k₁ → ℝ) → ℂ}
    {D₂ : Set (Fin k₂ → ℝ)} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (h : HasSymbolEigenvalueDist l d A D₁ g₁) (heq : AreEquidistributed D₁ g₁ D₂ g₂) :
    HasSymbolEigenvalueDist l d A D₂ g₂ :=
  fun F hFc hFs ↦ heq F hFc hFs ▸ h F hFc hFs

/-- Equidistribution invariance of asymptotic symbol singular-value distribution. -/
theorem HasSymbolSingularValueDist.of_areEquidistributed
    {l : Filter ι} {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {k₁ k₂ : ℕ} {D₁ : Set (Fin k₁ → ℝ)} {f₁ : (Fin k₁ → ℝ) → ℂ}
    {D₂ : Set (Fin k₂ → ℝ)} {f₂ : (Fin k₂ → ℝ) → ℂ}
    (h : HasSymbolSingularValueDist l d A D₁ f₁) (heq : AreEquidistributed D₁ f₁ D₂ f₂) :
    HasSymbolSingularValueDist l d A D₂ f₂ := by
  intro F hFc hFs
  have heq' : symbolIntegralFunctional D₁ (fun x ↦ ‖f₁ x‖) F =
      symbolIntegralFunctional D₂ (fun x ↦ ‖f₂ x‖) F := by
    simpa [symbolIntegralFunctional_apply] using
      heq (fun z : ℂ ↦ F ‖z‖) (hFc.comp continuous_norm) (hasCompactSupport_comp_norm_real hFs)
  exact heq' ▸ h F hFc hFs

private lemma sum_singularValues_eq_sum_roots_norm_of_isHermitian {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (F : ℝ → ℂ) :
    ∑ j : Fin d, F ((toEuclideanLin A).singularValues j) =
      (A.charpoly.roots.map fun z : ℂ ↦ F ‖z‖).sum := by
  let σ : Fin d → ℝ := fun j ↦ ‖(hA.eigenvalues j : ℂ)‖
  let π : Equiv.Perm (Fin d) := Tuple.sortDesc σ
  have hanti : Antitone fun k : Fin d ↦ ‖(hA.eigenvalues (π k) : ℂ)‖ :=
    Tuple.antitone_sortDesc σ
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      diagonal (fun j ↦ (hA.eigenvalues j : ℂ)) *
      ((star hA.eigenvectorUnitary : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hsing (k : Fin d) : (toEuclideanLin A).singularValues k = ‖(hA.eigenvalues (π k) : ℂ)‖ := by
    conv_lhs => rw [hspec]
    rw [singularValues_toEuclideanLin_mul_unitary _ (star hA.eigenvectorUnitary),
      singularValues_toEuclideanLin_unitary_mul _ hA.eigenvectorUnitary]
    simpa only [toEuclideanLin_eq_toLin_orthonormal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin d) ℂ)
        (fun j ↦ (hA.eigenvalues j : ℂ)) π hanti k
  calc ∑ k : Fin d, F ((toEuclideanLin A).singularValues k)
      = ∑ k : Fin d, F ‖(hA.eigenvalues (π k) : ℂ)‖ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hsing k]
    _ = ∑ j : Fin d, F ‖(hA.eigenvalues j : ℂ)‖ :=
        Equiv.sum_comp π (fun j ↦ F ‖(hA.eigenvalues j : ℂ)‖)
    _ = (A.charpoly.roots.map fun z : ℂ ↦ F ‖z‖).sum := by
        rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, Function.comp_def,
          ← Finset.sum_eq_multiset_sum]
        rfl

/-- A Hermitian matrix-sequence with asymptotic eigenvalue distribution `(D, g)` automatically has
asymptotic singular-value distribution `(D, g)`. -/
theorem HasSymbolSingularValueDist.of_hermitian_hasSymbolEigenvalueDist
    {l : Filter ι} {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hA : ∀ i, (A i).IsHermitian) {k : ℕ} {D : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → ℂ}
    (h : HasSymbolEigenvalueDist l d A D g) :
    HasSymbolSingularValueDist l d A D g := by
  intro F hFc hFs
  have hlim := h (fun z : ℂ ↦ F ‖z‖) (hFc.comp continuous_norm)
    (hasCompactSupport_comp_norm_real hFs)
  simpa [symbolIntegralFunctional_apply] using hlim.congr fun i ↦ by
    rw [sum_singularValues_eq_sum_roots_norm_of_isHermitian (hA i) F]

/-- Left multiplication by unitary matrices preserves `Matrix.HasSymbolSingularValueDist`. -/
theorem HasSymbolSingularValueDist.unitary_mul
    {l : Filter ι} {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {k : ℕ} {D : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℂ}
    (h : HasSymbolSingularValueDist l d A D f)
    (U : ∀ i, unitaryGroup (Fin (d i)) ℂ) :
    HasSymbolSingularValueDist l d
      (fun i ↦ (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ) * A i) D f := by
  intro F hFc hFs
  simpa only [singularValues_toEuclideanLin_unitary_mul] using h F hFc hFs

/-- Right multiplication by unitary matrices preserves `Matrix.HasSymbolSingularValueDist`. -/
theorem HasSymbolSingularValueDist.mul_unitary
    {l : Filter ι} {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {k : ℕ} {D : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℂ}
    (h : HasSymbolSingularValueDist l d A D f)
    (U : ∀ i, unitaryGroup (Fin (d i)) ℂ) :
    HasSymbolSingularValueDist l d
      (fun i ↦ A i * (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ)) D f := by
  intro F hFc hFs
  simpa only [singularValues_toEuclideanLin_mul_unitary] using h F hFc hFs

end Distributions

/-! ### 3. Hermitian Dilation Spectrum (`[[0, A], [Aᴴ, 0]]`) -/

section HermitianDilation

/-- The `2 × 2` block Hermitian dilation `fromBlocks 0 A Aᴴ 0` of a square matrix `A`. -/
def hermitianDilationBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 A Aᴴ 0

/-- Definitional formula for `Matrix.hermitianDilationBlock`. -/
theorem hermitianDilationBlock_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilationBlock A = Matrix.fromBlocks 0 A Aᴴ 0 := rfl

@[simp]
theorem hermitianDilationBlock_zero (n : ℕ) :
    hermitianDilationBlock (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  ext (i | i) (j | j) <;> simp [hermitianDilationBlock_def]

@[simp]
theorem hermitianDilationBlock_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilationBlock (-A) = -hermitianDilationBlock A := by
  ext (i | i) (j | j) <;> simp [hermitianDilationBlock_def]

@[simp]
theorem hermitianDilationBlock_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilationBlock (A + B) = hermitianDilationBlock A + hermitianDilationBlock B := by
  ext (i | i) (j | j) <;> simp [hermitianDilationBlock_def]

@[simp]
theorem hermitianDilationBlock_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilationBlock (A - B) = hermitianDilationBlock A - hermitianDilationBlock B := by
  ext (i | i) (j | j) <;> simp [hermitianDilationBlock_def]

/-- `Matrix.hermitianDilationBlock A` is always Hermitian. -/
theorem isHermitian_hermitianDilationBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianDilationBlock A).IsHermitian := by
  rw [IsHermitian, hermitianDilationBlock_def, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_conjTranspose]

/-- Flattened `2n × 2n` Hermitian dilation indexed by `Fin (2 * n)`. -/
def hermitianDilationFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (hermitianDilationBlock A).submatrix
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm

/-- Definitional formula for `Matrix.hermitianDilationFin`. -/
theorem hermitianDilationFin_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilationFin A =
      (hermitianDilationBlock A).submatrix
        (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm
        (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm := rfl

@[simp]
theorem hermitianDilationFin_zero (n : ℕ) :
    hermitianDilationFin (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  rw [hermitianDilationFin_def, hermitianDilationBlock_zero]
  rfl

@[simp]
theorem hermitianDilationFin_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilationFin (-A) = -hermitianDilationFin A := by
  rw [hermitianDilationFin_def, hermitianDilationBlock_neg, submatrix_neg]
  rfl

@[simp]
theorem hermitianDilationFin_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilationFin (A + B) = hermitianDilationFin A + hermitianDilationFin B := by
  rw [hermitianDilationFin_def, hermitianDilationBlock_add, submatrix_add]
  rfl

@[simp]
theorem hermitianDilationFin_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilationFin (A - B) = hermitianDilationFin A - hermitianDilationFin B := by
  rw [hermitianDilationFin_def, hermitianDilationBlock_sub, submatrix_sub]
  rfl

/-- `Matrix.hermitianDilationFin A` is Hermitian. -/
theorem isHermitian_hermitianDilationFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianDilationFin A).IsHermitian := by
  rw [hermitianDilationFin_def]
  exact (isHermitian_submatrix_equiv
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm).mpr
    (isHermitian_hermitianDilationBlock A)

/-- **Unitary diagonalization of the Hermitian dilation**: `hermitianDilationBlock A` is unitarily
similar to `diagonal (Sum.elim (fun i ↦ (σᵢ : ℂ)) (fun i ↦ -(σᵢ : ℂ)))`. -/
theorem exists_unitary_conj_hermitianDilationBlock_diagonal {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ W : unitaryGroup (Fin n ⊕ Fin n) ℂ,
      hermitianDilationBlock A =
        (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
          diagonal (Sum.elim (fun i : Fin n ↦ (A.toEuclideanLin.singularValues i : ℂ))
            (fun i : Fin n ↦ -(A.toEuclideanLin.singularValues i : ℂ))) *
          (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ := by
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let σ : Fin n → ℝ := fun i ↦ A.toEuclideanLin.singularValues i
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (σ i : ℂ)
  let Vh : Matrix (Fin n) (Fin n) ℂ := (V : Matrix (Fin n) (Fin n) ℂ)ᴴ
  let Uh : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
  have hU1 : (U : Matrix (Fin n) (Fin n) ℂ) * Uh = 1 := Unitary.mul_star_self_of_mem U.property
  have hV1 : Vh * (V : Matrix (Fin n) (Fin n) ℂ) = 1 := Unitary.star_mul_self_of_mem V.property
  have hD : Dᴴ = D := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]
  have hAh : Aᴴ = Vh * D * Uh := by
    conv_lhs => rw [hA]
    simp only [conjTranspose_mul, Matrix.mul_assoc, Vh, Uh]
    congr 2
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs_sq : s * s = (2 : ℂ)⁻¹ := by
    simp only [s, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let W0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    s • Matrix.fromBlocks (U : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ) Vh (-Vh)
  have hW0h : W0ᴴ = s • Matrix.fromBlocks
      Uh (V : Matrix (Fin n) (Fin n) ℂ) Uh (-V : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [W0, conjTranspose_smul, fromBlocks_conjTranspose, conjTranspose_neg,
      conjTranspose_conjTranspose, Uh, Vh, RCLike.star_def]
    congr 1; simp [s]
  have hW0_unit : W0 ∈ unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hW0h, smul_mul_smul_comm, hs_sq,
      fromBlocks_multiply]
    have h11 : (U : Matrix (Fin n) (Fin n) ℂ) * Uh + (U : Matrix (Fin n) (Fin n) ℂ) * Uh =
        (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by rw [hU1, two_smul]
    have h22 : Vh * (V : Matrix (Fin n) (Fin n) ℂ) +
        (-Vh) * (-V : Matrix (Fin n) (Fin n) ℂ) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [neg_mul_neg, hV1, two_smul]
    rw [h11, h22]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  refine ⟨⟨W0, hW0_unit⟩, ?_⟩
  have hdiag : diagonal (Sum.elim (fun i : Fin n ↦ (σ i : ℂ)) (fun i : Fin n ↦ -(σ i : ℂ))) =
      Matrix.fromBlocks D 0 0 (-D) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [D, hij]
  rw [hdiag, hermitianDilationBlock_def]
  change Matrix.fromBlocks 0 A Aᴴ 0 = W0 * Matrix.fromBlocks D 0 0 (-D) * W0ᴴ
  rw [hW0h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs_sq,
    fromBlocks_multiply, fromBlocks_multiply]
  have hUDV : (U : Matrix (Fin n) (Fin n) ℂ) * D * (V : Matrix (Fin n) (Fin n) ℂ) = A := hA.symm
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_mul_neg,
    add_neg_cancel]
  rw [hUDV, ← hAh]
  ext (i | i) (j | j) <;> simp <;> ring

/-- Exact characteristic polynomial of `Matrix.hermitianDilationBlock`:
`∏ i, (X - C (σᵢ : ℂ)) * ∏ i, (X - C (-(σᵢ : ℂ)))`. -/
theorem charpoly_hermitianDilationBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianDilationBlock A).charpoly =
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (A.toEuclideanLin.singularValues i : ℂ))) *
        (∏ i : Fin n,
          (Polynomial.X - Polynomial.C (-(A.toEuclideanLin.singularValues i : ℂ)))) := by
  obtain ⟨W, hW⟩ := exists_unitary_conj_hermitianDilationBlock_diagonal A
  rw [hW, charpoly_mul_comm, ← Matrix.mul_assoc]
  have hunit : (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ *
      (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem W.property
  rw [hunit, Matrix.one_mul, charpoly_diagonal, Fintype.prod_sum_type]
  simp

/-- `Matrix.hermitianDilationFin A` has the same characteristic polynomial as
`Matrix.hermitianDilationBlock A`. -/
theorem charpoly_hermitianDilationFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianDilationFin A).charpoly = (hermitianDilationBlock A).charpoly := by
  let e := (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm
  have hchar : charmatrix (hermitianDilationFin A) =
      (charmatrix (hermitianDilationBlock A)).submatrix e e := by
    ext i j
    simp [hermitianDilationFin_def, charmatrix, e, Matrix.diagonal_apply]
  rw [charpoly, hchar, Matrix.det_submatrix_equiv_self]
  rfl

/-- Exact root-sum identity for `Matrix.hermitianDilationBlock`:
`((hermitianDilationBlock A).charpoly.roots.map F).sum = ∑ i, (F (σᵢ : ℂ) + F (-(σᵢ : ℂ)))`. -/
theorem sum_roots_hermitianDilationBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (F : ℂ → ℂ) :
    ((hermitianDilationBlock A).charpoly.roots.map F).sum =
      ∑ i : Fin n,
        (F (A.toEuclideanLin.singularValues i : ℂ) +
          F (-(A.toEuclideanLin.singularValues i : ℂ))) := by
  let f1 : Fin n → Polynomial ℂ :=
    fun i ↦ Polynomial.X - Polynomial.C (A.toEuclideanLin.singularValues i : ℂ)
  let f2 : Fin n → Polynomial ℂ :=
    fun i ↦ Polynomial.X - Polynomial.C (-(A.toEuclideanLin.singularValues i : ℂ))
  have hp1 : ∏ i : Fin n, f1 i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hp2 : ∏ i : Fin n, f2 i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [charpoly_hermitianDilationBlock, Polynomial.roots_mul (mul_ne_zero hp1 hp2),
    Polynomial.roots_prod f1 Finset.univ hp1,
    Polynomial.roots_prod f2 Finset.univ hp2]
  have hbind (g : Fin n → ℂ) :
      ((Finset.univ : Finset (Fin n)).val.bind fun i ↦ {g i}) =
        (Finset.univ : Finset (Fin n)).val.map g := by
    induction (Finset.univ : Finset (Fin n)).val using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.cons_bind, Multiset.map_cons, ih, Multiset.singleton_add]
  simp only [f1, f2, Multiset.map_add, Multiset.sum_add, Polynomial.roots_X_sub_C, hbind,
    Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum, Finset.sum_add_distrib]

/-- Exact root-sum identity for `Matrix.hermitianDilationFin`. -/
theorem sum_roots_hermitianDilationFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (F : ℂ → ℂ) :
    ((hermitianDilationFin A).charpoly.roots.map F).sum =
      ∑ i : Fin n,
        (F (A.toEuclideanLin.singularValues i : ℂ) +
          F (-(A.toEuclideanLin.singularValues i : ℂ))) := by
  rw [charpoly_hermitianDilationFin, sum_roots_hermitianDilationBlock]

end HermitianDilation

/-! ### 4. Approximating Class of Sequences (a.c.s.) -/

section ApproxClassOfSeq

/-- Approximating class of sequences (a.c.s.): `{B m}` is an a.c.s. for `A` along `l` if
there exist null sequences `c m → 0` and `ω m → 0` such that eventually in `l`,
`A i = B m i + R + N` with `rank R ≤ c m * d i` and `‖toEuclideanCLM N‖ ≤ ω m`. -/
def IsApproxClassOfSeq {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (B : ℕ → ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) : Prop :=
  ∃ c ω : ℕ → ℝ,
    Tendsto c atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) ∧
    ∀ m : ℕ, ∀ᶠ i in l,
      ∃ R N : Matrix (Fin (d i)) (Fin (d i)) ℂ,
        A i = B m i + R + N ∧ (R.rank : ℝ) ≤ c m * (d i : ℝ) ∧
          ‖Matrix.toEuclideanCLM (n := Fin (d i)) (𝕜 := ℂ) N‖ ≤ ω m

/-- Definitional characterization of `Matrix.IsApproxClassOfSeq`. -/
theorem isApproxClassOfSeq_def {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (B : ℕ → ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    IsApproxClassOfSeq l d B A ↔
      ∃ c ω : ℕ → ℝ,
        Tendsto c atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) ∧
        ∀ m : ℕ, ∀ᶠ i in l,
          ∃ R N : Matrix (Fin (d i)) (Fin (d i)) ℂ,
            A i = B m i + R + N ∧ (R.rank : ℝ) ≤ c m * (d i : ℝ) ∧
              ‖Matrix.toEuclideanCLM (n := Fin (d i)) (𝕜 := ℂ) N‖ ≤ ω m := Iff.rfl

private lemma exists_splitting_of_schattenNorm_one_le {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hbound : schattenNorm 1 M ≤ ε * (n : ℝ)) :
    ∃ R N : Matrix (Fin n) (Fin n) ℂ,
      M = R + N ∧ (R.rank : ℝ) ≤ √(max ε 0) * (n : ℝ) ∧
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N‖ ≤ √(max ε 0) := by
  let δ : ℝ := √(max ε 0)
  have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hδ_nonneg with hδ0 | hδ_pos
  · have hM0 : M = 0 := by
      have hmax0 : max ε 0 = 0 := by
        nlinarith [Real.mul_self_sqrt (le_max_right ε 0), le_max_right ε 0]
      have hε0 : ε ≤ 0 := hmax0 ▸ le_max_left ε 0
      have hle0 : schattenNorm 1 M ≤ 0 :=
        hbound.trans (mul_nonpos_of_nonpos_of_nonneg hε0 (Nat.cast_nonneg n))
      exact (schattenNorm_eq_zero_iff (one_pos) (A := M)).mp
        (le_antisymm hle0 (schattenNorm_nonneg 1 M))
    refine ⟨0, 0, by simp [hM0], ?_, ?_⟩
    · simp only [Matrix.rank_zero, Nat.cast_zero]; positivity
    · simp only [map_zero, norm_zero]; positivity
  obtain ⟨U, V, hM_svd⟩ := exists_unitary_mul_diagonal_mul_unitary M
  let σ : Fin n → ℝ := fun j ↦ M.toEuclideanLin.singularValues j
  let dR : Fin n → ℂ := fun j ↦ if δ < σ j then (σ j : ℂ) else 0
  let dN : Fin n → ℂ := fun j ↦ if δ < σ j then 0 else (σ j : ℂ)
  let R : Matrix (Fin n) (Fin n) ℂ :=
    (U : Matrix (Fin n) (Fin n) ℂ) * diagonal dR * (V : Matrix (Fin n) (Fin n) ℂ)
  let N : Matrix (Fin n) (Fin n) ℂ :=
    (U : Matrix (Fin n) (Fin n) ℂ) * diagonal dN * (V : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨R, N, ?_, ?_, ?_⟩
  · have hdiag : diagonal dR + diagonal dN = diagonal fun j ↦ (σ j : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hlt : δ < σ i <;> simp [dR, dN, hlt]
      · simp [hij]
    calc M = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun j ↦ (σ j : ℂ)) *
          (V : Matrix (Fin n) (Fin n) ℂ) := hM_svd
      _ = (U : Matrix (Fin n) (Fin n) ℂ) * (diagonal dR + diagonal dN) *
            (V : Matrix (Fin n) (Fin n) ℂ) := by rw [hdiag]
      _ = R + N := by simp only [R, N, Matrix.mul_add, Matrix.add_mul]
  · classical
    have hrank_R : R.rank = Fintype.card {j : Fin n // dR j ≠ 0} := by
      have hU_det : IsUnit (U : Matrix (Fin n) (Fin n) ℂ).det := UnitaryGroup.det_isUnit U
      have hV_det : IsUnit (V : Matrix (Fin n) (Fin n) ℂ).det := UnitaryGroup.det_isUnit V
      dsimp only [R]
      rw [rank_mul_eq_left_of_isUnit_det _ _ hV_det, rank_mul_eq_right_of_isUnit_det _ _ hU_det,
        rank_diagonal]
    have hcount_mul : δ * (R.rank : ℝ) ≤ schattenNorm 1 M := by
      rw [hrank_R, schattenNorm_one, Fintype.card_fin]
      have hsub : δ * (Fintype.card {j : Fin n // dR j ≠ 0} : ℝ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ dR j ≠ 0), δ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.card_filter, Fintype.card_subtype]
        simp [Finset.card_filter]
      rw [hsub]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ dR j ≠ 0), δ
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ dR j ≠ 0), σ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_filter] at hj
            by_cases hgt : δ < σ j
            · exact hgt.le
            · simp [dR, hgt] at hj
        _ ≤ ∑ j : Fin n, σ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
              M.toEuclideanLin.singularValues_nonneg j
    have hsq_pos : 0 < max ε 0 := by
      by_contra hle
      push Not at hle
      have h0 : δ = 0 := Real.sqrt_eq_zero_of_nonpos hle
      linarith
    have hδ_sq : δ * δ = max ε 0 := Real.mul_self_sqrt hsq_pos.le
    have hbound' : schattenNorm 1 M ≤ (δ * δ) * (n : ℝ) := by
      rw [hδ_sq]
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left ε 0) (Nat.cast_nonneg n))
    exact le_of_mul_le_mul_left (hcount_mul.trans (by simpa [mul_assoc] using hbound')) hδ_pos
  · open scoped Matrix.Norms.L2Operator in
    have hnorm : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N‖ = ‖diagonal dN‖ := by
      rw [l2_opNorm_toEuclideanCLM]
      dsimp only [N]
      rw [Matrix.mul_assoc, CStarRing.norm_coe_unitary_mul (U : unitaryGroup (Fin n) ℂ),
        CStarRing.norm_mul_coe_unitary _ V]
    open scoped Matrix.Norms.L2Operator in
    rw [hnorm, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hδ_nonneg).mpr fun j ↦ ?_
    by_cases hj : δ < σ j
    · simp [dN, hj, hδ_nonneg]
    · push Not at hj
      simp only [dN, hj.not_gt, ↓reduceIte, Complex.norm_real]
      rw [Real.norm_of_nonneg (M.toEuclideanLin.singularValues_nonneg j)]
      exact hj

/-- **Schatten-1 (trace-norm) criterion for a.c.s.**: if `‖A i - B m i‖_{S¹} ≤ ε m * d i`
eventually in `l` with `ε m → 0`, then `{B m}` is an a.c.s. for `A` along `l`. -/
theorem isApproxClassOfSeq_of_schattenNorm_one {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {B : ℕ → ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ m : ℕ, ∀ᶠ i in l, schattenNorm 1 (A i - B m i) ≤ ε m * (d i : ℝ)) :
    IsApproxClassOfSeq l d B A := by
  let δ : ℕ → ℝ := fun m ↦ √(max (ε m) 0)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hmax : Tendsto (fun m ↦ max (ε m) 0) atTop (𝓝 (max 0 0)) := hε.max tendsto_const_nhds
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hmax).trans_eq (by simp)
  refine ⟨δ, δ, hδ, hδ, fun m ↦ ?_⟩
  filter_upwards [hbound m] with i hi
  obtain ⟨R, N, hEq, hR, hN⟩ := exists_splitting_of_schattenNorm_one_le (A i - B m i) hi
  refine ⟨R, N, ?_, hR, hN⟩
  rw [add_assoc, ← hEq, add_sub_cancel]

private lemma rank_fromBlocks_zero_right {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) R
      (0 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ)).rank ≤ R.rank := by
  obtain ⟨L, R', hR⟩ := exists_eq_mul_fin_rank R
  have hprod : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) R
        (0 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.fromRows L 0 * Matrix.fromCols 0 R' := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, ← hR]
  rw [hprod]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin R.rank))

private lemma rank_hermitianDilationFin_le {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianDilationFin R).rank ≤ 2 * R.rank := by
  rw [hermitianDilationFin_def, Matrix.rank_submatrix]
  let B1 := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) R
    (0 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ)
  have hsum : hermitianDilationBlock R = B1 + B1ᴴ := by
    ext (i | i) (j | j) <;> simp [B1, hermitianDilationBlock_def]
  rw [hsum]
  calc (B1 + B1ᴴ).rank ≤ B1.rank + B1ᴴ.rank := Matrix.rank_add_le B1 B1ᴴ
    _ = 2 * B1.rank := by rw [Matrix.rank_conjTranspose_of_field B1, two_mul]
    _ ≤ 2 * R.rank := Nat.mul_le_mul_left 2 (rank_fromBlocks_zero_right R)

private lemma norm_toEuclideanCLM_hermitianDilationFin_le {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin (2 * n)) (𝕜 := ℂ) (hermitianDilationFin N)‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N‖ := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  have hsub (s u : Fin n ⊕ Fin n) :
      (hermitianDilationFin N) (e s) (e u) = (hermitianDilationBlock N) s u := by
    rw [hermitianDilationFin_def, Matrix.submatrix_apply]
    simp [e]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let x1 : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ x (e (Sum.inl j))
  let x2 : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ x (e (Sum.inr j))
  have hx_sq : ‖x‖ ^ 2 = ‖x1‖ ^ 2 + ‖x2‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← Equiv.sum_comp e (fun k ↦ ‖x k‖ ^ 2), Fintype.sum_sum_type]
  have hy_sq :
      ‖Matrix.toEuclideanCLM (n := Fin (2 * n)) (𝕜 := ℂ) (hermitianDilationFin N) x‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N x2‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Nᴴ x1‖ ^ 2 := by
    let T := Matrix.toEuclideanCLM (n := Fin (2 * n)) (𝕜 := ℂ) (hermitianDilationFin N)
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← Equiv.sum_comp e (fun k ↦ ‖(T x) k‖ ^ 2), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) <| congrArg norm <| by
        simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp e (fun k ↦ (hermitianDilationFin N) (e (Sum.inl j)) k * x k),
          Fintype.sum_sum_type]
        simp [hsub, hermitianDilationBlock_def, x2]
    · refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) <| congrArg norm <| by
        simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp e (fun k ↦ (hermitianDilationFin N) (e (Sum.inr j)) k * x k),
          Fintype.sum_sum_type]
        simp [hsub, hermitianDilationBlock_def, x1]
  open scoped Matrix.Norms.L2Operator in
  have hNh : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Nᴴ‖ =
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N‖ := by
    rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM, l2_opNorm_conjTranspose]
  have hbound_sq :
      ‖Matrix.toEuclideanCLM (n := Fin (2 * n)) (𝕜 := ℂ) (hermitianDilationFin N) x‖ ^ 2 ≤
        (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N‖ * ‖x‖) ^ 2 := by
    rw [hy_sq, mul_pow, hx_sq, mul_add]
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N).le_opNorm x2) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Nᴴ).le_opNorm x1) 2
    rw [hNh, mul_pow] at h2; rw [mul_pow] at h1; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hbound_sq

/-- Passing to `2 d(i) × 2 d(i)` Hermitian dilations preserves the a.c.s. relation. -/
theorem isApproxClassOfSeq_hermitianDilationFin {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {B : ℕ → ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (h : IsApproxClassOfSeq l d B A) :
    IsApproxClassOfSeq l (fun i ↦ 2 * d i) (fun m i ↦ hermitianDilationFin (B m i))
      (fun i ↦ hermitianDilationFin (A i)) := by
  obtain ⟨c, ω, hc, hω, happrox⟩ := h
  refine ⟨c, ω, hc, hω, fun m ↦ ?_⟩
  filter_upwards [happrox m] with i ⟨R, N, hEq, hR, hN⟩
  refine ⟨hermitianDilationFin R, hermitianDilationFin N, ?_, ?_, ?_⟩
  · rw [hEq, hermitianDilationFin_add, hermitianDilationFin_add]
  · have hrank : ((hermitianDilationFin R).rank : ℝ) ≤ 2 * (R.rank : ℝ) := by
      exact_mod_cast rank_hermitianDilationFin_le R
    calc ((hermitianDilationFin R).rank : ℝ) ≤ 2 * (R.rank : ℝ) := hrank
      _ ≤ 2 * (c m * (d i : ℝ)) := by gcongr
      _ = c m * ((2 * d i : ℕ) : ℝ) := by push_cast; ring
  · exact (norm_toEuclideanCLM_hermitianDilationFin_le N).trans hN

private lemma tendsto_symbolIntegralFunctional_of_tendstoInMeasure
    {k : ℕ} {D : Set (Fin k → ℝ)}
    (hD_pos : 0 < volume D) (hD_top : volume D ≠ ⊤)
    {f : (Fin k → ℝ) → ℂ} {f_m : ℕ → (Fin k → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (hf_m : ∀ m, AEStronglyMeasurable (f_m m) (volume.restrict D))
    (hf_tendsto : TendstoInMeasure (volume.restrict D) f_m atTop f)
    (H : ℂ → ℂ) (hHc : Continuous H) (hHs : HasCompactSupport H) :
    Tendsto (fun m ↦ symbolIntegralFunctional D (f_m m) H) atTop
      (𝓝 (symbolIntegralFunctional D f H)) := by
  let μ : Measure (Fin k → ℝ) := volume.restrict D
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hD_top.lt_top⟩
  have hD_real_pos : 0 < volume.real D := ENNReal.toReal_pos hD_pos.ne' hD_top
  have hμ_univ : μ.real Set.univ = volume.real D := by
    simp [μ, Measure.real]
  obtain ⟨M0, hM0⟩ := hHs.exists_bound_of_continuous hHc
  let M : ℝ := max M0 0
  have hH_bound (z : ℂ) : ‖H z‖ ≤ M := (hM0 z).trans (le_max_left M0 0)
  let f' : (Fin k → ℝ) → ℂ := hf.mk f
  let fm' : ℕ → (Fin k → ℝ) → ℂ := fun m ↦ (hf_m m).mk (f_m m)
  have hfm_ae (m : ℕ) : f_m m =ᵐ[μ] fm' m := (hf_m m).ae_eq_mk
  have hf_ae : f =ᵐ[μ] f' := hf.ae_eq_mk
  have hf'_meas : Measurable f' := hf.stronglyMeasurable_mk.measurable
  have hfm'_meas (m : ℕ) : Measurable (fm' m) := (hf_m m).stronglyMeasurable_mk.measurable
  have h_in_meas : TendstoInMeasure μ fm' atTop f' :=
    hf_tendsto.congr (fun m ↦ hfm_ae m) hf_ae
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuous H := hHs.uniformContinuous_of_continuous hHc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by linarith)
  have h_meas_tendsto : Tendsto (fun m ↦ μ.real {x | δ ≤ ‖fm' m x - f' x‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_norm.mp h_in_meas) δ hδ_pos
  have h_scale_tendsto :
      Tendsto (fun m ↦ (volume.real D)⁻¹ * (2 * M) * μ.real {x | δ ≤ ‖fm' m x - f' x‖})
        atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul h_meas_tendsto)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp h_scale_tendsto (ε / 2) (by linarith)
  refine ⟨N0, fun m hm ↦ ?_⟩
  let E : Set (Fin k → ℝ) := {x | δ ≤ ‖fm' m x - f' x‖}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const ((hfm'_meas m).sub hf'_meas).norm
  have hint_m : Integrable (fun x ↦ H (fm' m x)) μ :=
    Integrable.of_bound (hHc.comp_aestronglyMeasurable (hfm'_meas m).aestronglyMeasurable)
      M (Eventually.of_forall fun x ↦ hH_bound _)
  have hint_f : Integrable (fun x ↦ H (f' x)) μ :=
    Integrable.of_bound (hHc.comp_aestronglyMeasurable hf'_meas.aestronglyMeasurable)
      M (Eventually.of_forall fun x ↦ hH_bound _)
  have h_int_eq_m : ∫ x in D, H (f_m m x) = ∫ x, H (fm' m x) ∂μ :=
    integral_congr_ae ((hfm_ae m).mono fun x hx ↦ congrArg H hx)
  have h_int_eq_f : ∫ x in D, H (f x) = ∫ x, H (f' x) ∂μ :=
    integral_congr_ae (hf_ae.mono fun x hx ↦ congrArg H hx)
  have hpt (x : Fin k → ℝ) :
      ‖H (fm' m x) - H (f' x)‖ ≤ ε / 2 + (2 * M) * E.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, mul_one]
      have htri : ‖H (fm' m x) - H (f' x)‖ ≤ ‖H (fm' m x)‖ + ‖H (f' x)‖ := norm_sub_le _ _
      linarith [hH_bound (fm' m x), hH_bound (f' x)]
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      have hlt : dist (fm' m x) (f' x) < δ := by simpa [E, dist_eq_norm] using hx
      rw [← dist_eq_norm]
      exact (hδ hlt).le
  have h_ind_int : Integrable (fun x ↦ (2 * M) * E.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    ((integrable_indicator_iff hE_meas).mpr
      (integrable_const (1 : ℝ)).integrableOn).const_mul (2 * M)
  have h_int_diff :
      ‖∫ x, H (fm' m x) ∂μ - ∫ x, H (f' x) ∂μ‖ ≤
        (ε / 2) * volume.real D + (2 * M) * μ.real E := by
    rw [← integral_sub hint_m hint_f]
    calc ‖∫ x, (H (fm' m x) - H (f' x)) ∂μ‖
        ≤ ∫ x, ‖H (fm' m x) - H (f' x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (ε / 2 + (2 * M) * E.indicator (fun _ ↦ (1 : ℝ)) x) ∂μ :=
          integral_mono (hint_m.sub hint_f).norm ((integrable_const _).add h_ind_int) hpt
      _ = (ε / 2) * volume.real D + (2 * M) * μ.real E := by
          rw [integral_add (integrable_const _) h_ind_int, integral_const, smul_eq_mul, hμ_univ,
            mul_comm (volume.real D), integral_const_mul, integral_indicator hE_meas,
            setIntegral_const, smul_eq_mul, mul_one]
  have hdist : dist (symbolIntegralFunctional D (f_m m) H) (symbolIntegralFunctional D f H) =
      (volume.real D)⁻¹ * ‖∫ x, H (fm' m x) ∂μ - ∫ x, H (f' x) ∂μ‖ := by
    rw [dist_eq_norm, symbolIntegralFunctional_apply, symbolIntegralFunctional_apply,
      h_int_eq_m, h_int_eq_f, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg]
  rw [hdist]
  have hN0_m := hN0 m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN0_m
  calc (volume.real D)⁻¹ * ‖∫ x, H (fm' m x) ∂μ - ∫ x, H (f' x) ∂μ‖
      ≤ (volume.real D)⁻¹ * ((ε / 2) * volume.real D + (2 * M) * μ.real E) := by gcongr
    _ = ε / 2 + (volume.real D)⁻¹ * (2 * M) * μ.real E := by
        rw [mul_add, mul_left_comm (volume.real D)⁻¹ (ε / 2),
          inv_mul_cancel₀ hD_real_pos.ne', mul_one]; ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma exists_step_approx_of_hasCompactSupport (G : ℝ → ℂ)
    (hGc : Continuous G) (hGs : HasCompactSupport G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ M : ℝ) (K : ℕ) (a : ℕ → ℝ),
      0 < δ ∧ 0 ≤ M ∧ (∀ x, ‖G x‖ ≤ M) ∧ Monotone a ∧
      (∀ x, ‖G x - ∑ p : Fin K,
        (Set.Ioc (a p) (a (p.val + 1))).indicator (fun _ ↦ G (a p)) x‖ ≤ ε) ∧
      (∀ x y : ℝ, |x - y| ≤ δ → ‖G x - G y‖ ≤ ε) := by
  obtain ⟨M0, hM0⟩ := hGs.exists_bound_of_continuous hGc
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right M0 0
  have hG_bound (x : ℝ) : ‖G x‖ ≤ M := (hM0 x).trans (le_max_left M0 0)
  have huc : UniformContinuous G := hGs.uniformContinuous_of_continuous hGc
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  let δ : ℝ := δ1 / 2
  have hδ_pos : 0 < δ := by positivity
  have huc_le (x y : ℝ) (hxy : |x - y| ≤ δ) : ‖G x - G y‖ ≤ ε := by
    rw [← dist_eq_norm]
    have hlt : dist x y < δ1 := by
      rw [Real.dist_eq]
      have hhalf : δ < δ1 := half_lt_self hδ1_pos
      linarith
    exact (hδ1 hlt).le
  obtain ⟨R0, hR0_pos, hR0⟩ := exists_radius_hasCompactSupport hGs
  obtain ⟨K, hK_gt⟩ := exists_nat_gt ((2 * R0) / δ)
  have hK_pos_real : (0 : ℝ) < K := (div_pos (by linarith) hδ_pos).trans hK_gt
  have hK_pos : 0 < K := by exact_mod_cast hK_pos_real
  let step : ℝ := (2 * R0) / (K : ℝ)
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ hK_pos_real]
    exact (div_lt_iff₀ hδ_pos).mp hK_gt |>.trans_eq (mul_comm _ _)
  let a : ℕ → ℝ := fun p ↦ -R0 + (p : ℝ) * step
  have ha0 : a 0 = -R0 := by simp [a]
  have haK : a K = R0 := by
    simp only [a, step]
    field_simp [hK_pos_real.ne']
    ring
  have ha_step : ∀ p, a p ≤ a (p + 1) := fun p ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]
    have hnn : 0 ≤ step := by positivity
    linarith
  have ha_mono : Monotone a := monotone_nat_of_le_succ ha_step
  have ha_diff : ∀ p, a (p + 1) - a p = step := fun p ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  refine ⟨δ, M, K, a, hδ_pos, hM, hG_bound, ha_mono, fun x ↦ ?_, huc_le⟩
  by_cases hx_mem : x ∈ Set.Ioc (-R0) R0
  · let S : Finset (Fin K) := Finset.univ.filter fun p : Fin K ↦ x ≤ a (p.val + 1)
    have hS_ne : S.Nonempty := by
      refine ⟨⟨K - 1, Nat.sub_lt hK_pos one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [show (⟨K - 1, Nat.sub_lt hK_pos one_pos⟩ : Fin K).val + 1 = K from
        Nat.sub_add_cancel hK_pos, haK]
      exact hx_mem.2
    let p0 : Fin K := S.min' hS_ne
    have hp0_le : x ≤ a (p0.val + 1) := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
    have hp0_gt : a p0 < x := by
      rcases Nat.eq_zero_or_pos p0.val with h0 | hpos
      · simpa [h0, ha0] using hx_mem.1
      · have hq_lt : (⟨p0.val - 1, by omega⟩ : Fin K) < p0 := by simp [Fin.lt_def]; omega
        have hq_not : (⟨p0.val - 1, by omega⟩ : Fin K) ∉ S :=
          fun hm ↦ (S.min'_le _ hm).not_gt hq_lt
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq_not
        simpa [Nat.sub_add_cancel hpos] using hq_not
    have hstep_val :
        (∑ p : Fin K, (Set.Ioc (a p) (a (p.val + 1))).indicator (fun _ ↦ G (a p)) x) =
            G (a p0) := by
      calc (∑ p : Fin K, (Set.Ioc (a p) (a (p.val + 1))).indicator (fun _ ↦ G (a p)) x)
          = (Set.Ioc (a p0) (a (p0.val + 1))).indicator (fun _ ↦ G (a p0)) x := by
            refine Finset.sum_eq_single p0 ?_ (fun h ↦ absurd (Finset.mem_univ p0) h)
            intro p _ hpne
            suffices hnot : x ∉ Set.Ioc (a p) (a (p.val + 1)) by simp [hnot]
            rcases hpne.lt_or_gt with hlt | hgt
            · have hp_not : p ∉ S := fun hm ↦ (S.min'_le p hm).not_gt hlt
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp_not
              exact fun hx ↦ hp_not.not_ge hx.2
            · exact fun hx ↦ hx.1.not_ge (hp0_le.trans (ha_mono (Nat.succ_le_of_lt hgt)))
        _ = G (a p0) := Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hp0_gt, hp0_le⟩) _
    rw [hstep_val]
    refine huc_le x (a p0) ?_
    rw [abs_of_pos (sub_pos.mpr hp0_gt)]
    have : x - a p0 ≤ a (p0.val + 1) - a p0 := sub_le_sub_right hp0_le _
    rw [ha_diff] at this
    exact this.trans hstep_lt.le
  · have hGx : G x = 0 :=
      hR0 x (not_lt.mp fun hlt ↦
        hx_mem (Set.mem_Ioc.mpr ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩))
    have hGsx :
        (∑ p : Fin K, (Set.Ioc (a p) (a (p.val + 1))).indicator (fun _ ↦ G (a p)) x) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      suffices hnot : x ∉ Set.Ioc (a p) (a (p.val + 1)) by simp [hnot]
      intro hx
      exact absurd (Set.mem_Ioc.mpr
        ⟨(ha0 ▸ ha_mono (Nat.zero_le p.val)).trans_lt hx.1,
          hx.2.trans (haK ▸ ha_mono (Nat.succ_le_of_lt p.isLt))⟩) hx_mem
    simp [hGx, hGsx, hε.le]

private lemma hermitian_symmetrize_split {d : ℕ} {A B R N : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hEq : A = B + R + N) :
    ∃ RH NH : Matrix (Fin d) (Fin d) ℂ,
      RH.IsHermitian ∧ NH.IsHermitian ∧ A = B + RH + NH ∧ RH.rank ≤ 2 * R.rank ∧
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) NH‖ ≤
          ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) N‖ := by
  let RH : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℂ) • (R + Rᴴ)
  let NH : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℂ) • (N + Nᴴ)
  have h_herm (X : Matrix (Fin d) (Fin d) ℂ) : ((1 / 2 : ℂ) • (X + Xᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      show star (1 / 2 : ℂ) = 1 / 2 by norm_num, add_comm Xᴴ X]
  refine ⟨RH, NH, h_herm R, h_herm N, ?_, ?_, ?_⟩
  · have hAB_sub : A - B = R + N := by rw [hEq]; abel
    have hAB_conj : A - B = Rᴴ + Nᴴ := by
      have hH : (A - B)ᴴ = A - B := by rw [conjTranspose_sub, hA.eq, hB.eq]
      rw [← hH, hAB_sub, conjTranspose_add]
    have hsum : (2 : ℂ) • (A - B) = (R + Rᴴ) + (N + Nᴴ) := by
      rw [two_smul]
      conv_lhs => lhs; rw [hAB_sub]
      conv_lhs => rhs; rw [hAB_conj]
      abel
    have hhalf : A - B = RH + NH := by
      calc A - B = (1 / 2 : ℂ) • ((2 : ℂ) • (A - B)) := by rw [smul_smul]; norm_num
        _ = (1 / 2 : ℂ) • ((R + Rᴴ) + (N + Nᴴ)) := by rw [hsum]
        _ = RH + NH := by simp only [RH, NH, smul_add]
    rw [add_assoc, ← hhalf, add_sub_cancel]
  · have hunit : IsUnit (1 / 2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    have hdiag : RH = Matrix.diagonal (fun _ : Fin d ↦ (1 / 2 : ℂ)) * (R + Rᴴ) := by
      ext i j; simp [RH, mul_add]
    rw [hdiag, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by simp [Matrix.det_diagonal])]
    calc (R + Rᴴ).rank ≤ R.rank + Rᴴ.rank := Matrix.rank_add_le R Rᴴ
      _ = 2 * R.rank := by rw [Matrix.rank_conjTranspose_of_field R, two_mul]
  · open scoped Matrix.Norms.L2Operator in
    rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM]
    dsimp only [NH]
    have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    calc ‖(1 / 2 : ℂ) • (N + Nᴴ)‖ = (1 / 2 : ℝ) * ‖N + Nᴴ‖ := by rw [norm_smul, h12]
      _ ≤ (1 / 2 : ℝ) * (‖N‖ + ‖Nᴴ‖) := by gcongr; exact norm_add_le N Nᴴ
      _ = ‖N‖ := by rw [l2_opNorm_conjTranspose]; ring

private lemma norm_integral_step_sub_le {d : ℕ} [NeZero d] {A Cmat : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hC : Cmat.IsHermitian) {K : ℕ} {a : ℕ → ℝ} (ha : Monotone a)
    {G : ℝ → ℂ} {M : ℝ} (hG : ∀ x, ‖G x‖ ≤ M) :
    ‖∫ x, (∑ p : Fin K, (Set.Ioc (a p) (a (p.val + 1))).indicator (fun _ ↦ G (a p)) x)
        ∂(A.spectralMeasure hA : Measure ℝ) -
      ∫ x, (∑ p : Fin K, (Set.Ioc (a p) (a (p.val + 1))).indicator (fun _ ↦ G (a p)) x)
        ∂(Cmat.spectralMeasure hC : Measure ℝ)‖ ≤
      (2 * K * M) * (((A - Cmat).rank : ℝ) / (d : ℝ)) := by
  let μA : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
  let μC : Measure ℝ := (Cmat.spectralMeasure hC : Measure ℝ)
  have h_step_int (μ : Measure ℝ) [IsFiniteMeasure μ] :
      ∫ x, (∑ p : Fin K, (Set.Ioc (a p) (a (p.val + 1))).indicator (fun _ ↦ G (a p)) x) ∂μ =
        ∑ p : Fin K, μ.real (Set.Ioc (a p) (a (p.val + 1))) • G (a p) := by
    rw [integral_finsetSum (Finset.univ : Finset (Fin K)) fun p _ ↦
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const (G (a p))).integrableOn]
    exact Finset.sum_congr rfl fun p _ ↦ integral_indicator_const _ measurableSet_Ioc
  rw [h_step_int μA, h_step_int μC, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p : Fin K,
          ‖μA.real (Set.Ioc (a p) (a (p.val + 1))) • G (a p) -
            μC.real (Set.Ioc (a p) (a (p.val + 1))) • G (a p)‖
      ≤ ∑ _p : Fin K, (2 * ((A - Cmat).rank : ℝ) / (d : ℝ)) * M := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        have hIoc_eq : Set.Ioc (a p) (a (p.val + 1)) = Set.Iic (a (p.val + 1)) \ Set.Iic (a p) := by
          ext t; simp [Set.mem_Ioc]
        have hIic_sub : Set.Iic (a p) ⊆ Set.Iic (a (p.val + 1)) :=
          Set.Iic_subset_Iic.mpr (ha (Nat.le_succ p.val))
        have hIic (t : ℝ) :
            |μA.real (Set.Iic t) - μC.real (Set.Iic t)| ≤ ((A - Cmat).rank : ℝ) / (d : ℝ) := by
          have h := hA.abs_spectralMeasure_Iic_sub_le_rank_div_card hC t
          rw [Fintype.card_fin] at h
          exact h
        have hdiff_abs :
            |μA.real (Set.Ioc (a p) (a (p.val + 1))) - μC.real (Set.Ioc (a p) (a (p.val + 1)))| ≤
              2 * ((A - Cmat).rank : ℝ) / (d : ℝ) := by
          rw [hIoc_eq, measureReal_sdiff hIic_sub measurableSet_Iic,
            measureReal_sdiff hIic_sub measurableSet_Iic]
          have hrew : (μA.real (Set.Iic (a (p.val + 1))) - μA.real (Set.Iic (a p))) -
              (μC.real (Set.Iic (a (p.val + 1))) - μC.real (Set.Iic (a p))) =
              (μA.real (Set.Iic (a (p.val + 1))) - μC.real (Set.Iic (a (p.val + 1)))) -
              (μA.real (Set.Iic (a p)) - μC.real (Set.Iic (a p))) := by ring
          rw [hrew]
          calc |((μA.real (Set.Iic (a (p.val + 1))) - μC.real (Set.Iic (a (p.val + 1)))) -
                (μA.real (Set.Iic (a p)) - μC.real (Set.Iic (a p))))|
              ≤ |μA.real (Set.Iic (a (p.val + 1))) - μC.real (Set.Iic (a (p.val + 1)))| +
                |μA.real (Set.Iic (a p)) - μC.real (Set.Iic (a p))| := abs_sub _ _
            _ ≤ ((A - Cmat).rank : ℝ) / (d : ℝ) + ((A - Cmat).rank : ℝ) / (d : ℝ) :=
                add_le_add (hIic _) (hIic _)
            _ = 2 * ((A - Cmat).rank : ℝ) / (d : ℝ) := by ring
        exact mul_le_mul hdiff_abs (hG (a p)) (norm_nonneg _) (by positivity)
    _ = (2 * K * M) * (((A - Cmat).rank : ℝ) / (d : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma exists_hermitian_perturbation_bound (G : ℝ → ℂ)
    (hGc : Continuous G) (hGs : HasCompactSupport G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ {d : ℕ}, 0 < d → ∀ {A B R N : Matrix (Fin d) (Fin d) ℂ},
        A.IsHermitian → B.IsHermitian →
        A = B + R + N → ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) N‖ ≤ δ →
        ‖(d : ℂ)⁻¹ * (A.charpoly.roots.map fun z : ℂ ↦ G z.re).sum -
          (d : ℂ)⁻¹ * (B.charpoly.roots.map fun z : ℂ ↦ G z.re).sum‖ ≤
          ε + C * ((R.rank : ℝ) / (d : ℝ)) := by
  obtain ⟨δ, M, K, a, hδ_pos, hM, hG_bound, ha_mono, hG_approx, huc_le⟩ :=
    exists_step_approx_of_hasCompactSupport G hGc hGs (ε := ε / 3) (by linarith)
  let Gstep : ℝ → ℂ := fun x ↦
    ∑ p : Fin K, (Set.Ioc (a p) (a (p.val + 1))).indicator (fun _ ↦ G (a p)) x
  refine ⟨δ, 4 * K * M, hδ_pos, by positivity, fun {d} hd A B R N hA hB hEq hN ↦ ?_⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨RH, NH, -, hNH_herm, hEqH, hRH_rank, hNH_norm⟩ :=
    hermitian_symmetrize_split hA hB hEq
  let Cmat : Matrix (Fin d) (Fin d) ℂ := B + NH
  have hCmat : Cmat.IsHermitian := hB.add hNH_herm
  have havg_C_B :
      ‖(d : ℂ)⁻¹ * (Cmat.charpoly.roots.map fun z : ℂ ↦ G z.re).sum -
        (d : ℂ)⁻¹ * (B.charpoly.roots.map fun z : ℂ ↦ G z.re).sum‖ ≤ ε / 3 := by
    rw [avg_charpoly_roots_eq_sum_eigenvalues₀ hCmat, avg_charpoly_roots_eq_sum_eigenvalues₀ hB]
    simp only [Complex.ofReal_re]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    calc (d : ℝ)⁻¹ *
          ‖∑ j : Fin (Fintype.card (Fin d)),
            (G (hCmat.eigenvalues₀ j) - G (hB.eigenvalues₀ j))‖
        ≤ (d : ℝ)⁻¹ *
            ∑ j : Fin (Fintype.card (Fin d)),
              ‖G (hCmat.eigenvalues₀ j) - G (hB.eigenvalues₀ j)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (d : ℝ)⁻¹ * ∑ _j : Fin (Fintype.card (Fin d)), (ε / 3) := by
          gcongr with j
          refine huc_le _ _ ?_
          have hweyl := hCmat.abs_eigenvalues₀_sub_le_norm hB j
          have hCB : Cmat - B = NH := by simp [Cmat]
          rw [hCB] at hweyl
          open scoped Matrix.Norms.L2Operator in
          rw [← l2_opNorm_toEuclideanCLM] at hweyl
          exact hweyl.trans (hNH_norm.trans hN)
      _ = ε / 3 := by simp [hd_pos_real.ne']
  have havg_A_C :
      ‖(d : ℂ)⁻¹ * (A.charpoly.roots.map fun z : ℂ ↦ G z.re).sum -
        (d : ℂ)⁻¹ * (Cmat.charpoly.roots.map fun z : ℂ ↦ G z.re).sum‖ ≤
        2 * (ε / 3) + (4 * K * M) * ((R.rank : ℝ) / (d : ℝ)) := by
    rw [avg_charpoly_roots_eq_integral_spectralMeasure hA,
      avg_charpoly_roots_eq_integral_spectralMeasure hCmat]
    simp only [Complex.ofReal_re]
    let μA : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
    let μC : Measure ℝ := (Cmat.spectralMeasure hCmat : Measure ℝ)
    have hint_G (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable G μ :=
      Integrable.of_bound hGc.aestronglyMeasurable M (Eventually.of_forall hG_bound)
    have hint_Gs (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable Gstep μ :=
      integrable_finsetSum _ fun p _ ↦
        (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const (G (a p))).integrableOn
    have hsplit : ∫ x, G x ∂μA - ∫ x, G x ∂μC =
        (∫ x, (G x - Gstep x) ∂μA) + (∫ x, Gstep x ∂μA - ∫ x, Gstep x ∂μC) +
          (∫ x, (Gstep x - G x) ∂μC) := by
      rw [integral_sub (hint_G μA) (hint_Gs μA), integral_sub (hint_Gs μC) (hint_G μC)]; ring
    have h1 : ‖∫ x, (G x - Gstep x) ∂μA‖ ≤ ε / 3 := by
      simpa [μA] using norm_integral_le_of_norm_le_const (μ := μA) (Eventually.of_forall hG_approx)
    have h3 : ‖∫ x, (Gstep x - G x) ∂μC‖ ≤ ε / 3 := by
      simpa [μC] using norm_integral_le_of_norm_le_const (μ := μC)
        (Eventually.of_forall fun x ↦ by simpa [norm_sub_rev] using hG_approx x)
    have h2 : ‖∫ x, Gstep x ∂μA - ∫ x, Gstep x ∂μC‖ ≤
        (4 * K * M) * ((R.rank : ℝ) / (d : ℝ)) := by
      refine (norm_integral_step_sub_le hA hCmat ha_mono hG_bound).trans ?_
      have hAC : A - Cmat = RH := by rw [hEqH]; simp [Cmat, add_sub_assoc]
      have hr : ((A - Cmat).rank : ℝ) ≤ 2 * (R.rank : ℝ) := by
        rw [hAC]; exact_mod_cast hRH_rank
      calc (2 * (K : ℝ) * M) * (((A - Cmat).rank : ℝ) / (d : ℝ))
          ≤ (2 * (K : ℝ) * M) * ((2 * (R.rank : ℝ)) / (d : ℝ)) := by gcongr
        _ = (4 * K * M) * ((R.rank : ℝ) / (d : ℝ)) := by ring
    rw [hsplit]
    calc ‖(∫ x, (G x - Gstep x) ∂μA) + (∫ x, Gstep x ∂μA - ∫ x, Gstep x ∂μC) +
            (∫ x, (Gstep x - G x) ∂μC)‖
        ≤ ‖∫ x, (G x - Gstep x) ∂μA‖ + ‖∫ x, Gstep x ∂μA - ∫ x, Gstep x ∂μC‖ +
            ‖∫ x, (Gstep x - G x) ∂μC‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 2 * (ε / 3) + (4 * K * M) * ((R.rank : ℝ) / (d : ℝ)) := by linarith
  calc ‖(d : ℂ)⁻¹ * (A.charpoly.roots.map fun z : ℂ ↦ G z.re).sum -
          (d : ℂ)⁻¹ * (B.charpoly.roots.map fun z : ℂ ↦ G z.re).sum‖
      ≤ ‖(d : ℂ)⁻¹ * (A.charpoly.roots.map fun z : ℂ ↦ G z.re).sum -
            (d : ℂ)⁻¹ * (Cmat.charpoly.roots.map fun z : ℂ ↦ G z.re).sum‖ +
          ‖(d : ℂ)⁻¹ * (Cmat.charpoly.roots.map fun z : ℂ ↦ G z.re).sum -
            (d : ℂ)⁻¹ * (B.charpoly.roots.map fun z : ℂ ↦ G z.re).sum‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 * (ε / 3) + (4 * K * M) * ((R.rank : ℝ) / (d : ℝ))) + ε / 3 :=
        add_le_add havg_A_C havg_C_B
    _ = ε + (4 * K * M) * ((R.rank : ℝ) / (d : ℝ)) := by ring

private lemma tendsto_avg_hermitian_of_isApproxClassOfSeq
    {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {B : ℕ → ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    (h_acs : IsApproxClassOfSeq l d B A)
    (hA_herm : ∀ i, (A i).IsHermitian) (hB_herm : ∀ m i, (B m i).IsHermitian)
    (G : ℝ → ℂ) (hGc : Continuous G) (hGs : HasCompactSupport G)
    {L_m : ℕ → ℂ} {L : ℂ} (h_sym : Tendsto L_m atTop (𝓝 L))
    (hB_dist : ∀ m, Tendsto (fun i ↦ (d i : ℂ)⁻¹ *
      ((B m i).charpoly.roots.map fun z : ℂ ↦ G z.re).sum) l (𝓝 (L_m m))) :
    Tendsto (fun i ↦ (d i : ℂ)⁻¹ * ((A i).charpoly.roots.map fun z : ℂ ↦ G z.re).sum) l
      (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, C, hδ_pos, hC_nonneg, hpert⟩ :=
    exists_hermitian_perturbation_bound G hGc hGs (ε := ε / 4) (by linarith)
  obtain ⟨c, ω, hc, hω, happrox⟩ := h_acs
  have hC_tendsto : Tendsto (fun m ↦ C * c m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hc
  have h1 : ∀ᶠ m in atTop, dist (L_m m) L < ε / 4 :=
    Metric.tendsto_atTop.mp h_sym (ε / 4) (by linarith) |>
      (eventually_atTop.mpr ·)
  have h2 : ∀ᶠ m in atTop, C * c m < ε / 4 :=
    hC_tendsto.eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ m in atTop, ω m ≤ δ :=
    hω.eventually (ge_mem_nhds hδ_pos)
  obtain ⟨m, hm_sym, hm_c, hm_ω⟩ := (h1.and (h2.and h3)).exists
  have hB_m := (Metric.tendsto_nhds.mp (hB_dist m)) (ε / 4) (by linarith)
  filter_upwards [hd_pos, happrox m, hB_m] with i hi_pos ⟨R, N, hEq, hR, hN⟩ hB_close
  have hAB_bound :
      dist ((d i : ℂ)⁻¹ * ((A i).charpoly.roots.map fun z : ℂ ↦ G z.re).sum)
        ((d i : ℂ)⁻¹ * ((B m i).charpoly.roots.map fun z : ℂ ↦ G z.re).sum) ≤ ε / 4 + C * c m := by
    rw [dist_eq_norm]
    refine (hpert hi_pos (hA_herm i) (hB_herm m i) hEq (hN.trans hm_ω)).trans ?_
    gcongr
    exact (div_le_iff₀ (Nat.cast_pos.mpr hi_pos)).mpr hR
  calc dist ((d i : ℂ)⁻¹ * ((A i).charpoly.roots.map fun z : ℂ ↦ G z.re).sum) L
      ≤ dist ((d i : ℂ)⁻¹ * ((A i).charpoly.roots.map fun z : ℂ ↦ G z.re).sum)
            ((d i : ℂ)⁻¹ * ((B m i).charpoly.roots.map fun z : ℂ ↦ G z.re).sum) +
          dist ((d i : ℂ)⁻¹ * ((B m i).charpoly.roots.map fun z : ℂ ↦ G z.re).sum) (L_m m) +
          dist (L_m m) L := (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
    _ < (ε / 4 + ε / 4) + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

/-- **Fundamental a.c.s. Convergence Theorem (Hermitian eigenvalues)**: if `{B m}` is an a.c.s.
for a Hermitian matrix-sequence `A`, each `B m` is Hermitian with asymptotic eigenvalue distribution
`f_m m` on `D`, and `f_m → f` in measure on `D`, then `A` has asymptotic eigenvalue distribution
`f` on `D`. -/
theorem hasSymbolEigenvalueDist_of_isApproxClassOfSeq_hermitian
    {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {B : ℕ → ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {k : ℕ} {D : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → ℂ} {f_m : ℕ → (Fin k → ℝ) → ℂ}
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    (hD_pos : 0 < volume D) (hD_top : volume D ≠ ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (hf_m : ∀ m, AEStronglyMeasurable (f_m m) (volume.restrict D))
    (hf_tendsto : TendstoInMeasure (volume.restrict D) f_m atTop f)
    (h_acs : IsApproxClassOfSeq l d B A)
    (hA_herm : ∀ i, (A i).IsHermitian)
    (hB_herm : ∀ m i, (B m i).IsHermitian)
    (hB_dist : ∀ m, HasSymbolEigenvalueDist l d (B m) D (f_m m)) :
    HasSymbolEigenvalueDist l d A D f := by
  intro F hFc hFs
  let G : ℝ → ℂ := fun t ↦ F (t : ℂ)
  have hreal_roots {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
      (X.charpoly.roots.map F).sum = (X.charpoly.roots.map fun z : ℂ ↦ G z.re).sum := by
    rw [hX.roots_charpoly_eq_eigenvalues₀]
    simp [G, Function.comp_def]
  have hlim := tendsto_avg_hermitian_of_isApproxClassOfSeq hd_pos h_acs hA_herm hB_herm G
    (hFc.comp Complex.continuous_ofReal) (hasCompactSupport_comp_ofReal hFs)
    (tendsto_symbolIntegralFunctional_of_tendstoInMeasure hD_pos hD_top hf hf_m hf_tendsto
      F hFc hFs)
    fun m ↦ (hB_dist m F hFc hFs).congr fun i ↦ by rw [hreal_roots (B m i) (hB_herm m i)]
  exact hlim.congr fun i ↦ by rw [← hreal_roots (A i) (hA_herm i)]

/-- **Fundamental a.c.s. Convergence Theorem (singular values)**: if `{B m}` is an a.c.s. for
`A`, each `B m` has asymptotic singular-value distribution `f_m m` on `D`, and `f_m → f` in
measure on `D`, then `A` has asymptotic singular-value distribution `f` on `D`. -/
theorem hasSymbolSingularValueDist_of_isApproxClassOfSeq
    {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {B : ℕ → ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {k : ℕ} {D : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → ℂ} {f_m : ℕ → (Fin k → ℝ) → ℂ}
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    (hD_pos : 0 < volume D) (hD_top : volume D ≠ ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (hf_m : ∀ m, AEStronglyMeasurable (f_m m) (volume.restrict D))
    (hf_tendsto : TendstoInMeasure (volume.restrict D) f_m atTop f)
    (h_acs : IsApproxClassOfSeq l d B A)
    (hB_dist : ∀ m, HasSymbolSingularValueDist l d (B m) D (f_m m)) :
    HasSymbolSingularValueDist l d A D f := by
  intro F hFc hFs
  let G : ℝ → ℂ := fun t ↦ F |t|
  have hGs : HasCompactSupport G := by
    obtain ⟨R, -, hR⟩ := exists_radius_hasCompactSupport hFs
    exact hasCompactSupport_of_vanish_outside fun t ht ↦ hR |t| (by simpa using ht.le)
  have hdil_avg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
      ((2 * n : ℕ) : ℂ)⁻¹ * ((hermitianDilationFin X).charpoly.roots.map fun z : ℂ ↦ G z.re).sum =
        (n : ℂ)⁻¹ * ∑ j : Fin n, F (X.toEuclideanLin.singularValues j) := by
    rw [sum_roots_hermitianDilationFin]
    have hterm (j : Fin n) :
        G (X.toEuclideanLin.singularValues j : ℂ).re +
          G (-(X.toEuclideanLin.singularValues j : ℂ)).re =
          2 * F (X.toEuclideanLin.singularValues j) := by
      simp [G, abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg j), two_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    push_cast
    ring
  have h_sym_tendsto :
      Tendsto (fun m ↦ symbolIntegralFunctional D (fun x ↦ ‖f_m m x‖) F) atTop
        (𝓝 (symbolIntegralFunctional D (fun x ↦ ‖f x‖) F)) := by
    simpa only [symbolIntegralFunctional_apply] using
      tendsto_symbolIntegralFunctional_of_tendstoInMeasure hD_pos hD_top hf hf_m hf_tendsto
        (fun z : ℂ ↦ F ‖z‖) (hFc.comp continuous_norm) (hasCompactSupport_comp_norm_real hFs)
  have hlim := tendsto_avg_hermitian_of_isApproxClassOfSeq (hd_pos.mono fun _ hi ↦ by omega)
    (isApproxClassOfSeq_hermitianDilationFin h_acs)
    (fun i ↦ isHermitian_hermitianDilationFin (A i))
    (fun m i ↦ isHermitian_hermitianDilationFin (B m i))
    G (hFc.comp continuous_abs) hGs h_sym_tendsto
    fun m ↦ (hB_dist m F hFc hFs).congr fun i ↦ (hdil_avg (B m i)).symm
  exact hlim.congr fun i ↦ hdil_avg (A i)

end ApproxClassOfSeq

end Matrix

