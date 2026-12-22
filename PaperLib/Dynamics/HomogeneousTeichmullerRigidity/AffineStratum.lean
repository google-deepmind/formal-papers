module

public import PaperLib.Dynamics.Teichmuller.ConeMeasure
public import PaperLib.Dynamics.Teichmuller.ParabolicAveraging
public import PaperLib.Dynamics.Teichmuller.SaddleConnection.Constants
public import PaperLib.Dynamics.Teichmuller.SaddleConnection.Measure
public import PaperLib.Dynamics.Teichmuller.SaddleConnection.Stratum
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Divisor
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnipotentFlow
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Affine Invariant Submanifolds, Integral Period Manifolds, and Torus Rigidity Base Cases

Foundations (under standard Lean axioms) for Eskin–Mirzakhani–Mohammadi $\mathrm{SL}_2(\mathbb{R})$
orbit-closure and
measure rigidity on strata of Abelian differentials:

1. **Admissible Abelian strata, integral period manifolds, immersed affine invariant submanifolds,
   affine invariant measures, and canonical translation structures**: built on
   `PaperLib.Dynamics.Teichmuller.ConeMeasure`,
   `PaperLib.Dynamics.Teichmuller.PeriodCoordinate`, and TauCeti's Riemann surface holomorphic
   $1$-forms, Weil divisors, and diffeomorphisms.
2. **Mautner $\mathrm{SL}_2(\mathbb{R})$-to-$P$ ergodicity bridge**: any strongly continuous
   $\mathrm{SL}_2(\mathbb{R})$-ergodic Borel probability measure is ergodic under
   `Dynamics.upperParabolicSubgroup`.
3. **Genus-$1$ torus stratum base cases on $\mathcal{H}_1(0)$**: every $P$-orbit on
   `Dynamics.UnitAreaTorusStratum` is dense, and `Dynamics.torusMasurVeechProb` is
   $\mathrm{SL}_2(\mathbb{R})$- and $P$-invariant.
4. **Non-vacuity witnesses and sharpness counterexamples**: positive and negative witnesses on
   `Dynamics.TorusPeriodCone`, Dirac mass at $1 \cdot P$ on $\mathrm{SL}_2(\mathbb{R}) / P$, and
   normalized Lebesgue measure on the golden-ratio closed periodic geodesic in $\mathcal{H}_1(0)$.

## Main declarations

- `Dynamics.IsAdmissibleAbelianStratum`, `Dynamics.isAdmissibleAbelianStratum_def`,
  `Dynamics.isAdmissibleAbelianStratum_iff`, `Dynamics.isAdmissibleAbelianStratum_torus`,
  `Dynamics.isAdmissibleAbelianStratum_genusTwo`, `Dynamics.not_isAdmissibleAbelianStratum_zero`,
  `Dynamics.not_isAdmissibleAbelianStratum_wrong_sum`, `Dynamics.abelianPeriodDim`,
  `Dynamics.abelianPeriodDim_def`, `Dynamics.abelianPeriodDim_one_one`, `Dynamics.PeriodSpace`,
  `Dynamics.periodSpaceToComplex`.
- `Dynamics.IsIntegralPeriodManifold`, `Dynamics.isIntegralPeriodManifold_iff`,
  `Dynamics.IsAffineInvariantSubmanifold`, `Dynamics.isAffineInvariantSubmanifold_def`,
  `Dynamics.isAffineInvariantSubmanifold_iff`, `Dynamics.isAffineInvariantSubmanifold_univ`,
  `Dynamics.IsAffineInvariantMeasure`, `Dynamics.isAffineInvariantMeasure_def`,
  `Dynamics.isAffineInvariantMeasure_iff`, `Dynamics.IsAffineInvariantMeasure.isProbabilityMeasure`,
  `Dynamics.IsAffineInvariantMeasure.smulInvariantMeasure_sl2`,
  `Dynamics.IsAffineInvariantMeasure.isAffineInvariantSubmanifold_support`.
- `Dynamics.TranslationStructure`, `Dynamics.TranslationStructure.complexCovector`,
  `Dynamics.TranslationStructure.realCovector`, `Dynamics.TranslationStructure.pathPeriod`,
  `Dynamics.TranslationStructure.IsLinearlyDeformedBy`,
  `Dynamics.TranslationStructure.IsMarkedDiffeoEquiv`,
  `Dynamics.TranslationStructure.IsContinuousFamily`, `Dynamics.IsAbelianStratum`,
  `Dynamics.isAbelianStratum_iff`.
- `Dynamics.TorusPeriodCone`, `Dynamics.torusConeArea`, `Dynamics.torusUnitBasePoint`,
  `Dynamics.isIntegralPeriodManifold_torusPeriodCone`,
  `Dynamics.not_isIntegralPeriodManifold_torusPeriodCone_const`,
  `Dynamics.isAffineInvariantSubmanifold_torusPeriodCone_univ`,
  `Dynamics.not_isAffineInvariantSubmanifold_singleton_torusPeriodCone`,
  `Dynamics.not_isAffineInvariantMeasure_dirac_torusPeriodCone`.
- `Dynamics.ergodicSMul_upperParabolicSubgroup_of_ergodicSMul_sl2`,
  `Dynamics.dense_orbit_upperParabolicSubgroup_unitAreaTorusStratum`,
  `Dynamics.isProbabilityMeasure_and_sl2Invariant_torusMasurVeechProb`,
  `Dynamics.exists_ergodic_upperParabolic_not_sl2Invariant_quotientParabolic`,
  `Dynamics.exists_ergodic_sl2Geodesic_not_sl2Invariant_unitAreaTorusStratum`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Dynamics ENNReal Manifold MatrixGroups Pointwise

namespace Dynamics

/-! ### 1. Admissible Abelian strata, period manifolds, affine submanifolds, and affine measures -/

section StratumCombinatorics

/-- Predicate that `(g, κ)` is an admissible stratum profile of holomorphic $1$-forms on a compact
connected Riemann surface of genus `g ≥ 1` with `m ≥ 1` marked zeros summing to `2 * g - 2`. -/
def IsAdmissibleAbelianStratum (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) : Prop :=
  1 ≤ g ∧ 1 ≤ m ∧ ∑ i, κ i = 2 * g - 2

/-- Definitional unfolding of `Dynamics.IsAdmissibleAbelianStratum`. -/
lemma isAdmissibleAbelianStratum_def (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) :
    IsAdmissibleAbelianStratum g κ = (1 ≤ g ∧ 1 ≤ m ∧ ∑ i, κ i = 2 * g - 2) := rfl

/-- Logical characterization of `Dynamics.IsAdmissibleAbelianStratum`. -/
@[simp, grind =] lemma isAdmissibleAbelianStratum_iff {g m : ℕ} {κ : Fin m → ℕ} :
    IsAdmissibleAbelianStratum g κ ↔ 1 ≤ g ∧ 1 ≤ m ∧ ∑ i, κ i = 2 * g - 2 := Iff.rfl

/-- The genus-$1$ torus stratum profile `(g = 1, κ = ![0])` is admissible. -/
theorem isAdmissibleAbelianStratum_torus : IsAdmissibleAbelianStratum 1 (![0] : Fin 1 → ℕ) := by
  simp

/-- The genus-$2$ minimal stratum profile `(g = 2, κ = ![2])` is admissible. -/
theorem isAdmissibleAbelianStratum_genusTwo : IsAdmissibleAbelianStratum 2 (![2] : Fin 1 → ℕ) := by
  simp

/-- Genus `0` is not an admissible Abelian stratum profile. -/
theorem not_isAdmissibleAbelianStratum_zero :
    ¬ IsAdmissibleAbelianStratum 0 (![0] : Fin 1 → ℕ) := by simp

/-- At genus `2`, `κ = ![1]` fails the canonical divisor sum condition `∑ i, κ i = 2 * g - 2`. -/
theorem not_isAdmissibleAbelianStratum_wrong_sum :
    ¬ IsAdmissibleAbelianStratum 2 (![1] : Fin 1 → ℕ) := by simp

/-- Complex period-coordinate dimension `d = 2g + m - 1` of a stratum of Abelian differentials of
genus `g` with `m` marked zeros. -/
def abelianPeriodDim (g m : ℕ) : ℕ := 2 * g + m - 1

/-- Definitional formula for `Dynamics.abelianPeriodDim`. -/
lemma abelianPeriodDim_def (g m : ℕ) : abelianPeriodDim g m = 2 * g + m - 1 := rfl

/-- Complex period dimension of the genus-$1$ torus stratum `(g = 1, m = 1)` is `2`. -/
@[simp, grind =] lemma abelianPeriodDim_one_one : abelianPeriodDim 1 1 = 2 := rfl

/-- Real model space `(Fin d → ℝ) × (Fin d → ℝ) ≃ ℝ^{2d}` for `d`-dimensional complex periods. -/
abbrev PeriodSpace (d : ℕ) : Type := (Fin d → ℝ) × (Fin d → ℝ)

/-- Convert a real period pair `p : PeriodSpace d` into complex period coordinates `Fin d → ℂ`. -/
def periodSpaceToComplex (d : ℕ) (p : PeriodSpace d) : Fin d → ℂ :=
  fun j ↦ (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I

/-- Definitional formula for `Dynamics.periodSpaceToComplex`. -/
lemma periodSpaceToComplex_def (d : ℕ) (p : PeriodSpace d) :
    periodSpaceToComplex d p = fun j ↦ (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I := rfl

/-- Coordinate evaluation formula for `Dynamics.periodSpaceToComplex`. -/
@[simp, grind =] lemma periodSpaceToComplex_apply (d : ℕ) (p : PeriodSpace d) (j : Fin d) :
    periodSpaceToComplex d p j = (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I := rfl

/-- Real part of `Dynamics.periodSpaceToComplex d p j`. -/
lemma periodSpaceToComplex_re (d : ℕ) (p : PeriodSpace d) (j : Fin d) :
    (periodSpaceToComplex d p j).re = p.1 j := by simp [periodSpaceToComplex]

/-- Imaginary part of `Dynamics.periodSpaceToComplex d p j`. -/
lemma periodSpaceToComplex_im (d : ℕ) (p : PeriodSpace d) (j : Fin d) :
    (periodSpaceToComplex d p j).im = p.2 j := by simp [periodSpaceToComplex]

end StratumCombinatorics

/-- Mixin predicate equipping a charted space `X` modeled on `PeriodSpace d` with an integral
period atlas compatible with a quadratic cone scaling `A : X → ℝ` and an area-preserving
$\mathrm{SL}_2(\mathbb{R})$-action commuting with radial scaling. -/
class IsIntegralPeriodManifold (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) : Prop where
  /-- Quadratic radial cone scaling property of the area functional `A`. -/
  isQuadraticConeScaling : IsQuadraticConeScaling A
  /-- Joint continuity of the $\mathrm{SL}_2(\mathbb{R})$-action on `X`. -/
  continuousSMul_sl2 : ContinuousSMul SL(2, ℝ) X
  /-- Invariance of the area functional `A` under $\mathrm{SL}_2(\mathbb{R})$. -/
  area_sl2_invariant : ∀ (g : SL(2, ℝ)) (x : X), A (g • x) = A x
  /-- Commutativity of $\mathrm{SL}_2(\mathbb{R})$ with positive-real radial scaling. -/
  smul_comm_posReal : ∀ (g : SL(2, ℝ)) (r : {r : ℝ // 0 < r}) (x : X), g • (r • x) = r • (g • x)
  /-- Chart transitions are locally integral maps $\gamma \in \mathrm{GL}_d(\mathbb{Z})$. -/
  integral_transitions : ∀ (e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)),
    e₁ ∈ atlas (PeriodSpace d) X → e₂ ∈ atlas (PeriodSpace d) X →
    ∀ x ∈ e₁.source ∩ e₂.source, ∃ (U : Set X) (γ : Matrix.GeneralLinearGroup (Fin d) ℤ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ e₁.source ∩ e₂.source ∧
      ∀ y ∈ U, e₂ y = ((γ.map (Int.castRingHom ℝ)).val.mulVec (e₁ y).1,
        (γ.map (Int.castRingHom ℝ)).val.mulVec (e₁ y).2)
  /-- Local linearity of the $\mathrm{SL}_2(\mathbb{R})$-action in period charts near `1`. -/
  local_sl2_linear : ∀ e ∈ atlas (PeriodSpace d) X, ∀ x ∈ e.source,
    ∀ᶠ g : SL(2, ℝ) in 𝓝 1,
      g • x ∈ e.source ∧ e (g • x) = prodMatTwoRealAct (Fin d → ℝ) g.val (e x)
  /-- Local linearity of the positive-real radial action in period charts near `1`. -/
  local_posReal_linear : ∀ e ∈ atlas (PeriodSpace d) X, ∀ x ∈ e.source,
    ∀ᶠ r : {r : ℝ // 0 < r} in 𝓝 1,
      r • x ∈ e.source ∧ e (r • x) = ((r : ℝ) • (e x).1, (r : ℝ) • (e x).2)

section PeriodManifoldDefs

variable (d : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]

/-- Unpack `Dynamics.IsIntegralPeriodManifold` into its defining properties. -/
theorem isIntegralPeriodManifold_iff {A : X → ℝ} :
    IsIntegralPeriodManifold d X A ↔
      IsQuadraticConeScaling A ∧ ContinuousSMul SL(2, ℝ) X ∧
      (∀ (g : SL(2, ℝ)) (x : X), A (g • x) = A x) ∧
      (∀ (g : SL(2, ℝ)) (r : {r : ℝ // 0 < r}) (x : X), g • (r • x) = r • (g • x)) ∧
      (∀ (e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)),
        e₁ ∈ atlas (PeriodSpace d) X → e₂ ∈ atlas (PeriodSpace d) X →
        ∀ x ∈ e₁.source ∩ e₂.source, ∃ (U : Set X) (γ : Matrix.GeneralLinearGroup (Fin d) ℤ),
          IsOpen U ∧ x ∈ U ∧ U ⊆ e₁.source ∩ e₂.source ∧
          ∀ y ∈ U, e₂ y = ((γ.map (Int.castRingHom ℝ)).val.mulVec (e₁ y).1,
            (γ.map (Int.castRingHom ℝ)).val.mulVec (e₁ y).2)) ∧
      (∀ e ∈ atlas (PeriodSpace d) X, ∀ x ∈ e.source, ∀ᶠ g : SL(2, ℝ) in 𝓝 1,
        g • x ∈ e.source ∧ e (g • x) = prodMatTwoRealAct (Fin d → ℝ) g.val (e x)) ∧
      (∀ e ∈ atlas (PeriodSpace d) X, ∀ x ∈ e.source, ∀ᶠ r : {r : ℝ // 0 < r} in 𝓝 1,
        r • x ∈ e.source ∧ e (r • x) = ((r : ℝ) • (e x).1, (r : ℝ) • (e x).2)) :=
  ⟨fun h ↦ ⟨h.isQuadraticConeScaling, h.continuousSMul_sl2, h.area_sl2_invariant,
      h.smul_comm_posReal, h.integral_transitions, h.local_sl2_linear, h.local_posReal_linear⟩,
          fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Predicate that `M ⊆ unitAreaLocus A` is an immersed **affine invariant submanifold**:
nonempty, closed, $\mathrm{SL}_2(\mathbb{R})$-invariant, with radial cone locally modeled in
period charts by a nonempty finite union of complexified real subspaces `V j × V j` of constant
real dimension `m` (`1 ≤ m ≤ d`). -/
def IsAffineInvariantSubmanifold (A : X → ℝ) (M : Set (unitAreaLocus A)) : Prop :=
  M.Nonempty ∧ IsClosed M ∧
  (∀ (g : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ M → ∀ hx : g • (x : X) ∈ unitAreaLocus A,
    (⟨g • (x : X), hx⟩ : unitAreaLocus A) ∈ M) ∧
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ M),
    ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
      ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
        0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
        e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) =
          e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d))

/-- Definitional unfolding of `Dynamics.IsAffineInvariantSubmanifold`. -/
lemma isAffineInvariantSubmanifold_def (A : X → ℝ) (M : Set (unitAreaLocus A)) :
    IsAffineInvariantSubmanifold d A M = (M.Nonempty ∧ IsClosed M ∧
      (∀ (g : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ M → ∀ hx : g • (x : X) ∈ unitAreaLocus A,
        (⟨g • (x : X), hx⟩ : unitAreaLocus A) ∈ M) ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ M),
        ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
          ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
            0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
            e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) =
              e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d))) := rfl

/-- Logical characterization of `Dynamics.IsAffineInvariantSubmanifold`. -/
@[simp, grind =] lemma isAffineInvariantSubmanifold_iff {A : X → ℝ} {M : Set (unitAreaLocus A)} :
    IsAffineInvariantSubmanifold d A M ↔ M.Nonempty ∧ IsClosed M ∧
      (∀ (g : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ M → ∀ hx : g • (x : X) ∈ unitAreaLocus A,
        (⟨g • (x : X), hx⟩ : unitAreaLocus A) ∈ M) ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ M),
        ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
          ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
            0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
            e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) =
              e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) := Iff.rfl

/-- On any nonempty integral period manifold with `1 ≤ d`, the full unit-area locus `Set.univ` is
an affine invariant submanifold of dimension `d` (modeled locally on a single branch `V 0 = ⊤`). -/
theorem isAffineInvariantSubmanifold_univ (hd : 1 ≤ d) [Nonempty X] (A : X → ℝ)
    [IsIntegralPeriodManifold d X A] :
    IsAffineInvariantSubmanifold d A (Set.univ : Set (unitAreaLocus A)) := by
  have _ : IsQuadraticConeScaling A :=
    IsIntegralPeriodManifold.isQuadraticConeScaling (d := d) (A := A)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcone_univ : radialConeMap A '' (Set.univ ×ˢ (Set.univ : Set (unitAreaLocus A))) =
      Set.univ := by
    rw [univ_prod_univ, image_univ, ← radialConeHomeomorph_def]
    exact (radialConeHomeomorph A).surjective.range_eq
  refine ⟨⟨⟨_, inv_sqrt_smul_mem_unitAreaLocus A x₀⟩, trivial⟩, isClosed_univ,
    fun _ _ _ _ ↦ trivial, d, hd, le_rfl, fun x _ ↦ ?_⟩
  refine ⟨chartAt (PeriodSpace d) x, chart_mem_atlas _ x, mem_chart_source _ x,
    1, fun _ ↦ ⊤, (chartAt (PeriodSpace d) x).source, Nat.zero_lt_one,
    fun _ ↦ by rw [finrank_top, Module.finrank_fin_fun],
    (chartAt (PeriodSpace d) x).open_source, mem_chart_source _ x, Subset.rfl, ?_⟩
  rw [hcone_univ, show (⋃ _ : Fin 1, (complexifiedSubspace (⊤ : Submodule ℝ (Fin d → ℝ)) :
      Set (PeriodSpace d))) = Set.univ by ext z; simp, inter_univ, inter_univ]

section AffineMeasureDefs

variable [MeasurableSpace X]

/-- Predicate that a Borel probability measure `ν` on `unitAreaLocus A` is an **affine invariant
measure**: $\mathrm{SL}_2(\mathbb{R})$-invariant, supported on an immersed affine invariant
submanifold, and with `homogeneousConeMeasure A m ν` locally equal in period charts to a nonempty
finite positive linear combination of additive Haar measures on complexified real subspaces
`complexifiedSubspace (V j)` of constant real dimension `2m`. -/
def IsAffineInvariantMeasure (A : X → ℝ) [IsIntegralPeriodManifold d X A]
    (ν : Measure (unitAreaLocus A)) : Prop :=
  BorelSpace (unitAreaLocus A) ∧ IsProbabilityMeasure ν ∧
  (let _ := unitAreaSpecialLinearAct A
      (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A));
    SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν) ∧
  IsAffineInvariantSubmanifold d A ν.support ∧
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν.support),
    ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
      ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
        (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
        0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
        (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
        e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν.support)) =
          e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
        Measure.map e ((homogeneousConeMeasure A m ν).restrict U) =
          ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)

/-- Definitional unfolding of `Dynamics.IsAffineInvariantMeasure`. -/
lemma isAffineInvariantMeasure_def (A : X → ℝ) [IsIntegralPeriodManifold d X A]
    (ν : Measure (unitAreaLocus A)) :
    IsAffineInvariantMeasure d A ν = (BorelSpace (unitAreaLocus A) ∧ IsProbabilityMeasure ν ∧
      (let _ := unitAreaSpecialLinearAct A
          (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A));
        SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν) ∧
      IsAffineInvariantSubmanifold d A ν.support ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν.support),
        ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
          ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
            (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
            0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
            (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
            e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν.support)) =
              e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
            Measure.map e ((homogeneousConeMeasure A m ν).restrict U) =
              ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) := rfl

/-- Logical characterization of `Dynamics.IsAffineInvariantMeasure`. -/
@[simp, grind =] lemma isAffineInvariantMeasure_iff {A : X → ℝ} [IsIntegralPeriodManifold d X A]
    {ν : Measure (unitAreaLocus A)} :
    IsAffineInvariantMeasure d A ν ↔ BorelSpace (unitAreaLocus A) ∧ IsProbabilityMeasure ν ∧
      (let _ := unitAreaSpecialLinearAct A
          (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A));
        SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν) ∧
      IsAffineInvariantSubmanifold d A ν.support ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν.support),
        ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
          ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
            (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
            0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
            (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
            e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν.support)) =
              e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
            Measure.map e ((homogeneousConeMeasure A m ν).restrict U) =
              ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U) := Iff.rfl

variable {d}
/-- Every affine invariant measure is a probability measure. -/
theorem IsAffineInvariantMeasure.isProbabilityMeasure {A : X → ℝ} [IsIntegralPeriodManifold d X A]
    {ν : Measure (unitAreaLocus A)} (hν : IsAffineInvariantMeasure d A ν) :
    IsProbabilityMeasure ν := hν.2.1

/-- Every affine invariant measure is $\mathrm{SL}_2(\mathbb{R})$-invariant on `unitAreaLocus A`. -/
theorem IsAffineInvariantMeasure.smulInvariantMeasure_sl2 {A : X → ℝ}
    [IsIntegralPeriodManifold d X A] {ν : Measure (unitAreaLocus A)}
    (hν : IsAffineInvariantMeasure d A ν) :
    let _ := unitAreaSpecialLinearAct A
      (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
    SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν := hν.2.2.1

/-- The topological support of an affine invariant measure is an affine invariant submanifold. -/
theorem IsAffineInvariantMeasure.isAffineInvariantSubmanifold_support {A : X → ℝ}
    [IsIntegralPeriodManifold d X A] {ν : Measure (unitAreaLocus A)}
    (hν : IsAffineInvariantMeasure d A ν) :
    IsAffineInvariantSubmanifold d A ν.support := hν.2.2.2.1

end AffineMeasureDefs
end PeriodManifoldDefs

section TranslationStructures

/-- A **marked translation structure** on a fixed compact connected Hausdorff smooth real
$2$-manifold `S₀` with marked points `p₀ : Fin m → S₀` and zero orders `κ : Fin m → ℕ`: a
$C^1$-compatible Riemann-surface complex structure `complexCharts` on `S₀` together with a nonzero
holomorphic $1$-form `ω` whose Weil divisor equals `∑ i, κ i · [p₀ i]`. -/
structure TranslationStructure (S₀ : Type) [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [baseCharts : ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ} (p₀ : Fin m → S₀) (κ : Fin m → ℕ) where
  /-- Complex Riemann-surface atlas on the underlying topological surface `S₀`. -/
  complexCharts : ChartedSpace ℂ S₀
  /-- Holomorphic $1$-manifold structure for `complexCharts`. -/
  isRiemannSurface : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ complexCharts
  /-- The identity map is $C^1$ from the base smooth structure to `complexCharts`. -/
  contMDiff_id_toComplex :
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ baseCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ complexCharts 1 id
  /-- The identity map is $C^1$ from `complexCharts` to the base smooth structure. -/
  contMDiff_id_fromComplex :
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ baseCharts 1 id
  /-- Underlying complex $1$-form on `(S₀, complexCharts)`. -/
  ω : @TauCeti.RiemannSurface.OneForm S₀ _ complexCharts
  /-- Everywhere holomorphicity of `ω` on `(S₀, complexCharts)`. -/
  holomorphic : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt S₀ _ complexCharts ω x
  /-- Nonvanishing of `ω` at some point of `S₀`. -/
  ne_zero : ∃ x, ω x ≠ 0
  /-- Exact divisor matching `∑ i, κ i · [p₀ i]`. -/
  divisor_eq :
    @TauCeti.RiemannSurface.OneForm.divisor S₀ _ complexCharts isRiemannSurface _ ω =
      ∑ i : Fin m, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i)

namespace TranslationStructure

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Pullback of the holomorphic $1$-form `α.ω` to the base smooth tangent space
`TangentSpace 𝓘(ℝ, ℂ) x` via the real differential of `id : (S₀, base) → (S₀, α.complexCharts)`. -/
def complexCovector (α : TranslationStructure S₀ p₀ κ) (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x) : ℂ :=
  α.ω x <| (@tangentSpaceCastModel ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts x).symm <|
    (@tangentSpaceCastModel ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts x) <|
      @mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts id x v

/-- Definitional unfolding of `TranslationStructure.complexCovector`. -/
lemma complexCovector_def (α : TranslationStructure S₀ p₀ κ) (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    α.complexCovector x v = α.ω x
      ((@tangentSpaceCastModel ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts x).symm
        ((@tangentSpaceCastModel ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts x)
          (@mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
            α.complexCharts id x v))) := rfl

/-- Real $\mathbb{R}^2$-valued covector `(Re(ω_x(v)), Im(ω_x(v)))` on the base tangent space. -/
def realCovector (α : TranslationStructure S₀ p₀ κ) (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    Fin 2 → ℝ := ![(α.complexCovector x v).re, (α.complexCovector x v).im]

/-- Definitional formula for `TranslationStructure.realCovector`. -/
lemma realCovector_def (α : TranslationStructure S₀ p₀ κ) (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    α.realCovector x v = ![(α.complexCovector x v).re, (α.complexCovector x v).im] := rfl

/-- The `0`-th coordinate of `realCovector` is the real part of `complexCovector`. -/
@[simp, grind =] lemma realCovector_zero (α : TranslationStructure S₀ p₀ κ) (x : S₀)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) : α.realCovector x v 0 = (α.complexCovector x v).re := rfl

/-- The `1`-st coordinate of `realCovector` is the imaginary part of `complexCovector`. -/
@[simp, grind =] lemma realCovector_one (α : TranslationStructure S₀ p₀ κ) (x : S₀)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) : α.realCovector x v 1 = (α.complexCovector x v).im := rfl

/-- Complex path period `∫_0^1 ω(γ'(t)) dt` of a path `γ : ℝ → S₀`. -/
def pathPeriod (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    α.complexCovector (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))

/-- Definitional integral formula for `TranslationStructure.pathPeriod`. -/
lemma pathPeriod_def (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) :
    α.pathPeriod γ = ∫ t in (0 : ℝ)..1, α.complexCovector (γ t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1)) := rfl

/-- Post-composition linear deformation predicate: `α₂` is obtained from `α₁` by post-composing
its real $\mathbb{R}^2$-valued $1$-form with `B : Matrix (Fin 2) (Fin 2) ℝ`. -/
def IsLinearlyDeformedBy (α₁ : TranslationStructure S₀ p₀ κ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (α₂ : TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x), α₂.realCovector x v = B.mulVec (α₁.realCovector x v)

/-- Definitional unfolding of `TranslationStructure.IsLinearlyDeformedBy`. -/
lemma isLinearlyDeformedBy_def (α₁ : TranslationStructure S₀ p₀ κ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (α₂ : TranslationStructure S₀ p₀ κ) :
    α₁.IsLinearlyDeformedBy B α₂ = (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector x v = B.mulVec (α₁.realCovector x v)) := rfl

/-- Logical characterization of `TranslationStructure.IsLinearlyDeformedBy`. -/
@[simp, grind =] lemma isLinearlyDeformedBy_iff {α₁ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {α₂ : TranslationStructure S₀ p₀ κ} :
    α₁.IsLinearlyDeformedBy B α₂ ↔ ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector x v = B.mulVec (α₁.realCovector x v) := Iff.rfl

/-- Marked $C^1$-diffeomorphism equivalence of translation structures on `(S₀, p₀, κ)`: there exists
a $C^1$-diffeomorphism `f : S₀ ≃ₘ^1 S₀` fixing every marked point `p₀ i` and pulling back `α₂` to
`α₁`. -/
def IsMarkedDiffeoEquiv (α₁ α₂ : TranslationStructure S₀ p₀ κ) : Prop :=
  ∃ f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀, (∀ i, f (p₀ i) = p₀ i) ∧
    ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v

/-- Definitional unfolding of `TranslationStructure.IsMarkedDiffeoEquiv`. -/
lemma isMarkedDiffeoEquiv_def (α₁ α₂ : TranslationStructure S₀ p₀ κ) :
    α₁.IsMarkedDiffeoEquiv α₂ = (∃ f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀,
      (∀ i, f (p₀ i) = p₀ i) ∧ ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v) := rfl

/-- Logical characterization of `TranslationStructure.IsMarkedDiffeoEquiv`. -/
@[simp, grind =] lemma isMarkedDiffeoEquiv_iff {α₁ α₂ : TranslationStructure S₀ p₀ κ} :
    α₁.IsMarkedDiffeoEquiv α₂ ↔ ∃ f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀,
      (∀ i, f (p₀ i) = p₀ i) ∧ ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v := Iff.rfl

/-- Reflexivity of marked $C^1$-diffeomorphism equivalence. -/
theorem IsMarkedDiffeoEquiv.refl (α : TranslationStructure S₀ p₀ κ) : α.IsMarkedDiffeoEquiv α :=
  ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1, fun _ ↦ rfl, fun x v ↦ by
    change α.realCovector x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x v) = α.realCovector x v
    rw [mfderiv_id]; rfl⟩

/-- Symmetry of marked $C^1$-diffeomorphism equivalence. -/
theorem IsMarkedDiffeoEquiv.symm {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) : α₂.IsMarkedDiffeoEquiv α₁ := by
  obtain ⟨f, hfp, hfω⟩ := h
  refine ⟨f.symm, fun i ↦ f.symm_apply_eq.mpr (hfp i).symm, fun y w ↦ ?_⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  have heq := hfω x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f x) w)
  rw [f.mfderiv_apply_mfderiv_symm_apply (by simp : (1 : WithTop ℕ∞) ≠ 0) x w] at heq
  have hx : f.symm (f x) = x := f.symm_apply_apply x
  exact (show α₁.realCovector (f.symm (f x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f x) w) =
    α₁.realCovector x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f x) w) by rw [hx]).trans heq.symm

/-- Transitivity of marked $C^1$-diffeomorphism equivalence. -/
theorem IsMarkedDiffeoEquiv.trans {α₁ α₂ α₃ : TranslationStructure S₀ p₀ κ}
    (h₁₂ : α₁.IsMarkedDiffeoEquiv α₂) (h₂₃ : α₂.IsMarkedDiffeoEquiv α₃) :
    α₁.IsMarkedDiffeoEquiv α₃ := by
  obtain ⟨f₁, hf₁p, hf₁ω⟩ := h₁₂; obtain ⟨f₂, hf₂p, hf₂ω⟩ := h₂₃
  refine ⟨f₁.trans f₂, fun i ↦ by change f₂ (f₁ (p₀ i)) = p₀ i; rw [hf₁p i, hf₂p i], fun x v ↦ ?_⟩
  have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f₁.trans f₂) x v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f₂ (f₁ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f₁ x v) := by
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((f₂ : S₀ → S₀) ∘ f₁) x v = _
    rw [f₂.mfderiv_diffeomorph_comp (by simp : (1 : WithTop ℕ∞) ≠ 0),
      ContinuousLinearMap.comp_apply]
  change α₃.realCovector (f₂ (f₁ x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f₁.trans f₂) x v) = _
  rw [hcomp, hf₂ω (f₁ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f₁ x v), hf₁ω x v]

/-- Continuity of a parameter-indexed family `β : T → TranslationStructure S₀ p₀ κ` in every chart
of the base smooth atlas of `S₀`. -/
def IsContinuousFamily {T : Type*} [TopologicalSpace T] (β : T → TranslationStructure S₀ p₀ κ) :
    Prop :=
  ∀ c ∈ atlas ℂ S₀, ∀ v : ℂ, ContinuousOn (fun tz : T × ℂ ↦ (β tz.1).realCovector (c.symm tz.2)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm tz.2 ((NormedSpace.fromTangentSpace tz.2).symm v)))
    (Set.univ ×ˢ c.target)

/-- Definitional unfolding of `TranslationStructure.IsContinuousFamily`. -/
lemma isContinuousFamily_def {T : Type*} [TopologicalSpace T]
    (β : T → TranslationStructure S₀ p₀ κ) :
    IsContinuousFamily β = (∀ c ∈ atlas ℂ S₀, ∀ v : ℂ, ContinuousOn (fun tz : T × ℂ ↦
      (β tz.1).realCovector (c.symm tz.2) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm tz.2
        ((NormedSpace.fromTangentSpace tz.2).symm v))) (Set.univ ×ˢ c.target)) := rfl

/-- Logical characterization of `TranslationStructure.IsContinuousFamily`. -/
@[simp, grind =] lemma isContinuousFamily_iff {T : Type*} [TopologicalSpace T]
    {β : T → TranslationStructure S₀ p₀ κ} :
    IsContinuousFamily β ↔ ∀ c ∈ atlas ℂ S₀, ∀ v : ℂ, ContinuousOn (fun tz : T × ℂ ↦
      (β tz.1).realCovector (c.symm tz.2) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm tz.2
        ((NormedSpace.fromTangentSpace tz.2).symm v))) (Set.univ ×ˢ c.target) := Iff.rfl

end TranslationStructure
end TranslationStructures

/-- Canonical mixin predicate identifying `X` as a connected torsion-free finite-sheeted marked
stratum cover of a connected component of $\mathcal{H}(\kappa)$ of genus `g` and zero orders
`κ : Fin m → ℕ`, realized explicitly by a finite-fiber, $\mathrm{SL}_2(\mathbb{R})$- and
$\mathbb{R}_{>0}$-equivariant moduli map to `TranslationStructure S₀ p₀ κ` whose local path
periods and Riemann bilinear symplectic areas recover the period atlas and area functional `A`,
together with connected-component path lifting and a full-support Masur–Veech measure. -/
class IsAbelianStratum (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) : Prop where
  /-- Admissibility of the stratum profile `(g, κ)`. -/
  admissible : IsAdmissibleAbelianStratum g κ
  /-- Integral period manifold structure on `X` of complex period dimension `2g + m - 1`. -/
  periodManifold : IsIntegralPeriodManifold (abelianPeriodDim g m) X A
  /-- Connectedness of the unit-area hypersurface `unitAreaLocus A`. -/
  connected_unitArea : ConnectedSpace (unitAreaLocus A)
  /-- Existence of a full-support Masur–Veech affine invariant probability measure. -/
  exists_masurVeechMeasure : let _ := periodManifold
    ∃ νMV : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A νMV ∧ νMV.support = Set.univ
  /-- Finite-fiber, $\mathrm{SL}_2(\mathbb{R})$- and $\mathbb{R}_{>0}$-equivariant marked
  translation-surface moduli model realizing the local period charts, symplectic Riemann bilinear
  area, and connected-component path lifting. -/
  surfaceModel :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : T2Space S₀) (_ : CompactSpace S₀)
      (_ : ConnectedSpace S₀) (_ : ChartedSpace ℂ S₀)
      (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀) (p₀ : Fin m → S₀)
      (α : X → TranslationStructure S₀ p₀ κ), Function.Injective p₀ ∧
      (∀ q : TranslationStructure S₀ p₀ κ, {x : X | (α x).IsMarkedDiffeoEquiv q}.Finite) ∧
      (∀ (B : SL(2, ℝ)) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
        (α x).IsLinearlyDeformedBy B.val β ∧ (α (B • x)).IsMarkedDiffeoEquiv β) ∧
      (∀ (r : {r : ℝ // 0 < r}) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
        (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
        (α (r • x)).IsMarkedDiffeoEquiv β) ∧
      (∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ∀ x₀ ∈ e.source,
        ∃ (U : Set X) (β : U → TranslationStructure S₀ p₀ κ)
          (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
          (P : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim g m)) ℤ),
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
          (∀ y : U, (β y).IsMarkedDiffeoEquiv (α y)) ∧
          (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
          ∀ y : U, (∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j =
              (β y).pathPeriod (γ j)) ∧
            let q := periodSpaceToComplex (abelianPeriodDim g m)
              ((P.map (Int.castRingHom ℝ)).val.mulVec (e y).1,
                (P.map (Int.castRingHom ℝ)).val.mulVec (e y).2)
            A y = riemannBilinearArea
              (fun k : Fin g ↦
                q ⟨k.val, by have := admissible.2.1; dsimp [abelianPeriodDim]; omega⟩)
              (fun k : Fin g ↦
                q ⟨g + k.val, by have := admissible.2.1; dsimp [abelianPeriodDim]; omega⟩)) ∧
      (∀ (x₀ : X) (β : unitInterval → TranslationStructure S₀ p₀ κ),
        TranslationStructure.IsContinuousFamily β → (β 0).IsMarkedDiffeoEquiv (α x₀) →
        ∃ c : unitInterval → X, Continuous c ∧ c 0 = x₀ ∧
          ∀ t : unitInterval, (α (c t)).IsMarkedDiffeoEquiv (β t))

/-- Unpack `Dynamics.IsAbelianStratum` into its defining fields. -/
theorem isAbelianStratum_iff (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} :
    IsAbelianStratum g κ A ↔ ∃ hadm : IsAdmissibleAbelianStratum g κ,
      ∃ hpm : IsIntegralPeriodManifold (abelianPeriodDim g m) X A,
        ConnectedSpace (unitAreaLocus A) ∧
        (let _ := hpm; ∃ νMV : Measure (unitAreaLocus A),
          IsAffineInvariantMeasure (abelianPeriodDim g m) A νMV ∧ νMV.support = Set.univ) ∧
        ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : T2Space S₀) (_ : CompactSpace S₀)
          (_ : ConnectedSpace S₀) (_ : ChartedSpace ℂ S₀)
          (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀) (p₀ : Fin m → S₀)
          (α : X → TranslationStructure S₀ p₀ κ), Function.Injective p₀ ∧
          (∀ q : TranslationStructure S₀ p₀ κ, {x : X | (α x).IsMarkedDiffeoEquiv q}.Finite) ∧
          (∀ (B : SL(2, ℝ)) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
            (α x).IsLinearlyDeformedBy B.val β ∧ (α (B • x)).IsMarkedDiffeoEquiv β) ∧
          (∀ (r : {r : ℝ // 0 < r}) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
            (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
            (α (r • x)).IsMarkedDiffeoEquiv β) ∧
          (∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ∀ x₀ ∈ e.source,
            ∃ (U : Set X) (β : U → TranslationStructure S₀ p₀ κ)
              (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
              (P : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim g m)) ℤ),
              IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
              (∀ y : U, (β y).IsMarkedDiffeoEquiv (α y)) ∧
              (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧
                γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
              ∀ y : U, (∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j =
                  (β y).pathPeriod (γ j)) ∧
                let q := periodSpaceToComplex (abelianPeriodDim g m)
                  ((P.map (Int.castRingHom ℝ)).val.mulVec (e y).1,
                    (P.map (Int.castRingHom ℝ)).val.mulVec (e y).2)
                A y = riemannBilinearArea
                  (fun k : Fin g ↦ q ⟨k.val, by have := hadm.2.1; dsimp [abelianPeriodDim]; omega⟩)
                  (fun k : Fin g ↦
                    q ⟨g + k.val, by have := hadm.2.1; dsimp [abelianPeriodDim]; omega⟩)) ∧
          (∀ (x₀ : X) (β : unitInterval → TranslationStructure S₀ p₀ κ),
            TranslationStructure.IsContinuousFamily β → (β 0).IsMarkedDiffeoEquiv (α x₀) →
            ∃ c : unitInterval → X, Continuous c ∧ c 0 = x₀ ∧
              ∀ t : unitInterval, (α (c t)).IsMarkedDiffeoEquiv (β t)) :=
  ⟨fun h ↦ ⟨h.admissible, h.periodManifold, h.connected_unitArea, h.exists_masurVeechMeasure,
      h.surfaceModel⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-! ### 1b. Concrete `[Nontrivial]` non-vacuity and separation witnesses -/

section NonVacuityWitnesses

/-- The open positive-area cone `{p : PeriodSpace 2 | 0 < p.1 0 * p.2 1 - p.1 1 * p.2 0}` as an
open subset of `PeriodSpace 2`. -/
def torusPeriodConeOpen : TopologicalSpace.Opens (PeriodSpace 2) :=
  ⟨{p : PeriodSpace 2 | 0 < p.1 0 * p.2 1 - p.1 1 * p.2 0},
    isOpen_lt continuous_const (by fun_prop)⟩

/-- Concrete open period-cone carrier `TorusPeriodCone ⊆ PeriodSpace 2` with positive symplectic
area, inheriting `ChartedSpace (PeriodSpace 2) TorusPeriodCone` from `Opens.instChartedSpace`. -/
abbrev TorusPeriodCone : Type := torusPeriodConeOpen

/-- The quadratic symplectic area functional `p.1 0 * p.2 1 - p.1 1 * p.2 0` on
`TorusPeriodCone`. -/
def torusConeArea (p : TorusPeriodCone) : ℝ := p.val.1 0 * p.val.2 1 - p.val.1 1 * p.val.2 0

/-- Definitional formula for `Dynamics.torusConeArea`. -/
lemma torusConeArea_def (p : TorusPeriodCone) :
    torusConeArea p = p.val.1 0 * p.val.2 1 - p.val.1 1 * p.val.2 0 := rfl

private lemma torusArea_sl2_eq (g : SL(2, ℝ)) (p : PeriodSpace 2) :
    (prodMatTwoRealAct (Fin 2 → ℝ) g.val p).1 0 * (prodMatTwoRealAct (Fin 2 → ℝ) g.val p).2 1 -
      (prodMatTwoRealAct (Fin 2 → ℝ) g.val p).1 1 * (prodMatTwoRealAct (Fin 2 → ℝ) g.val p).2 0 =
      p.1 0 * p.2 1 - p.1 1 * p.2 0 := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have h := g.property; rwa [Matrix.det_fin_two] at h
  simp only [prodMatTwoRealAct_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (p.1 0 * p.2 1 - p.1 1 * p.2 0) * hdet

/-- `Dynamics.TorusPeriodCone` is nontrivial, witnessed by the standard and horizontally doubled
period frames. -/
instance instNontrivialTorusPeriodCone : Nontrivial TorusPeriodCone :=
  ⟨⟨⟨(![1, 0], ![0, 1]), by simp [torusPeriodConeOpen]⟩,
    ⟨(![2, 0], ![0, 1]), by simp [torusPeriodConeOpen]⟩,
    fun h ↦ by have h0 := congrArg (fun p : TorusPeriodCone ↦ p.val.1 0) h; norm_num at h0⟩⟩

/-- Linear left $\mathrm{SL}_2(\mathbb{R})$-action on `Dynamics.TorusPeriodCone`. -/
instance instMulActionSL2TorusPeriodCone : MulAction SL(2, ℝ) TorusPeriodCone where
  smul g p := ⟨prodMatTwoRealAct (Fin 2 → ℝ) g.val p.val, by
    change 0 < _; rw [torusArea_sl2_eq]; exact p.property⟩
  one_smul p := Subtype.ext <| by change prodMatTwoRealAct (Fin 2 → ℝ) 1 p.val = p.val; simp
  mul_smul g₁ g₂ p := Subtype.ext <| by
    change prodMatTwoRealAct (Fin 2 → ℝ) (g₁.val * g₂.val) p.val =
      prodMatTwoRealAct (Fin 2 → ℝ) g₁.val (prodMatTwoRealAct (Fin 2 → ℝ) g₂.val p.val); simp

/-- Positive-scalar dilation action of $\mathbb{R}_{>0}$ on `Dynamics.TorusPeriodCone`. -/
instance instMulActionPosRealTorusPeriodCone : MulAction {r : ℝ // 0 < r} TorusPeriodCone where
  smul r p := ⟨((r : ℝ) • p.val.1, (r : ℝ) • p.val.2), by
    change 0 < ((r : ℝ) * p.val.1 0) * ((r : ℝ) * p.val.2 1) -
      ((r : ℝ) * p.val.1 1) * ((r : ℝ) * p.val.2 0)
    have hp : 0 < p.val.1 0 * p.val.2 1 - p.val.1 1 * p.val.2 0 :=
        p.property; nlinarith [sq_pos_of_pos r.property]⟩
  one_smul p := Subtype.ext <| Prod.ext (one_smul ℝ p.val.1) (one_smul ℝ p.val.2)
  mul_smul r₁ r₂ p := Subtype.ext <| Prod.ext (mul_smul (r₁ : ℝ) (r₂ : ℝ) p.val.1)
    (mul_smul (r₁ : ℝ) (r₂ : ℝ) p.val.2)

private lemma torusPeriodCone_chart_apply
    {e : OpenPartialHomeomorph TorusPeriodCone (PeriodSpace 2)}
    (he : e ∈ atlas (PeriodSpace 2) TorusPeriodCone) (y : TorusPeriodCone) : e y = y.val := by
  obtain ⟨_, rfl⟩ := TopologicalSpace.Opens.chart_eq (s := torusPeriodConeOpen) inferInstance he
  rfl

private lemma torusPeriodCone_chart_source
    {e : OpenPartialHomeomorph TorusPeriodCone (PeriodSpace 2)}
    (he : e ∈ atlas (PeriodSpace 2) TorusPeriodCone) : e.source = Set.univ := by
  obtain ⟨_, rfl⟩ := TopologicalSpace.Opens.chart_eq (s := torusPeriodConeOpen) inferInstance he
  ext y; simp [OpenPartialHomeomorph.subtypeRestr]

/-- Positive `[Nontrivial]` witness for `Dynamics.IsIntegralPeriodManifold`: `TorusPeriodCone`
with `torusConeArea` is a $2$-dimensional integral period manifold. -/
instance isIntegralPeriodManifold_torusPeriodCone :
    IsIntegralPeriodManifold 2 TorusPeriodCone torusConeArea where
  isQuadraticConeScaling :=
    { continuous_area := by unfold torusConeArea; fun_prop
      continuousSMul := ⟨Continuous.subtype_mk (by fun_prop) _⟩
      area_pos := fun p ↦ p.property
      area_smul := fun r p ↦ by
        change ((r : ℝ) * p.val.1 0) * ((r : ℝ) * p.val.2 1) -
          ((r : ℝ) * p.val.1 1) * ((r : ℝ) * p.val.2 0) =
          (r : ℝ) ^ 2 * (p.val.1 0 * p.val.2 1 - p.val.1 1 * p.val.2 0); ring }
  continuousSMul_sl2 := ⟨by
    have hfst : Continuous (fun gp : SL(2, ℝ) × TorusPeriodCone ↦ gp.2.val.1) := by fun_prop
    have hsnd : Continuous (fun gp : SL(2, ℝ) × TorusPeriodCone ↦ gp.2.val.2) := by fun_prop
    have he (i j : Fin 2) : Continuous (fun gp : SL(2, ℝ) × TorusPeriodCone ↦ gp.1.val i j) :=
      (continuous_apply_apply i j).comp (continuous_induced_dom.comp continuous_fst)
    exact Continuous.subtype_mk ((((he 0 0).smul hfst).add ((he 0 1).smul hsnd)).prodMk
      (((he 1 0).smul hfst).add ((he 1 1).smul hsnd))) _⟩
  area_sl2_invariant := fun g p ↦ torusArea_sl2_eq g p.val
  smul_comm_posReal := fun g r p ↦ Subtype.ext <|
    map_smul (prodMatTwoRealAct (Fin 2 → ℝ) g.val) (r : ℝ) p.val
  integral_transitions := fun e₁ e₂ he₁ he₂ _ _ ↦ ⟨Set.univ, 1, isOpen_univ, trivial, by
      rw [torusPeriodCone_chart_source he₁, torusPeriodCone_chart_source he₂, inter_univ],
    fun y _ ↦ by rw [torusPeriodCone_chart_apply he₁, torusPeriodCone_chart_apply he₂]; simp⟩
  local_sl2_linear := fun e he _ _ ↦ Filter.Eventually.of_forall fun _ ↦
    ⟨by rw [torusPeriodCone_chart_source he]; trivial,
     by rw [torusPeriodCone_chart_apply he, torusPeriodCone_chart_apply he]; rfl⟩
  local_posReal_linear := fun e he _ _ ↦ Filter.Eventually.of_forall fun _ ↦
    ⟨by rw [torusPeriodCone_chart_source he]; trivial,
     by rw [torusPeriodCone_chart_apply he, torusPeriodCone_chart_apply he]; rfl⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsIntegralPeriodManifold`: the constant
functional `1` on `TorusPeriodCone` fails quadratic radial scaling. -/
theorem not_isIntegralPeriodManifold_torusPeriodCone_const :
    ¬ IsIntegralPeriodManifold 2 TorusPeriodCone (fun _ ↦ (1 : ℝ)) := fun h ↦ by
  have h2 := h.isQuadraticConeScaling.area_smul ⟨2, by norm_num⟩
    (⟨(![1, 0], ![0, 1]), by simp [torusPeriodConeOpen]⟩ : TorusPeriodCone)
  norm_num at h2

/-- Positive `[Nontrivial]` witness for `Dynamics.IsAffineInvariantSubmanifold`: the full
unit-area locus `Set.univ` of `TorusPeriodCone` is an affine invariant submanifold. -/
theorem isAffineInvariantSubmanifold_torusPeriodCone_univ :
    IsAffineInvariantSubmanifold 2 torusConeArea (Set.univ : Set (unitAreaLocus torusConeArea)) :=
  isAffineInvariantSubmanifold_univ 2 (by decide) torusConeArea

/-- Standard square-torus unit-area base point `((1, 0), (0, 1))` in `unitAreaLocus torusConeArea`.
-/
def torusUnitBasePoint : unitAreaLocus torusConeArea :=
  ⟨⟨(![1, 0], ![0, 1]), by simp [torusPeriodConeOpen]⟩, by simp [torusConeArea]⟩

/-- Definitional formula for `Dynamics.torusUnitBasePoint`. -/
lemma torusUnitBasePoint_def :
    torusUnitBasePoint =
      ⟨⟨(![1, 0], ![0, 1]), by simp [torusPeriodConeOpen]⟩, by simp [torusConeArea]⟩ := rfl

private lemma sl2UpperHorocycle_one_smul_torusUnitBasePoint_ne :
    sl2UpperHorocycle 1 • (torusUnitBasePoint : TorusPeriodCone) ≠
      (torusUnitBasePoint : TorusPeriodCone) := fun h ↦ by
  have h1 := congrArg (fun p : TorusPeriodCone ↦ p.val.1 1) h
  change (sl2UpperHorocycle 1).val 0 0 * 0 + (sl2UpperHorocycle 1).val 0 1 * 1 = 0 at h1
  norm_num [sl2UpperHorocycle_apply] at h1

/-- Negative `[Nontrivial]` witness for `Dynamics.IsAffineInvariantSubmanifold`: a singleton in
`unitAreaLocus torusConeArea` is not $\mathrm{SL}_2(\mathbb{R})$-invariant. -/
theorem not_isAffineInvariantSubmanifold_singleton_torusPeriodCone :
    ¬ IsAffineInvariantSubmanifold 2 torusConeArea ({torusUnitBasePoint} : Set _) := fun h ↦ by
  have hmem : sl2UpperHorocycle 1 • (torusUnitBasePoint : TorusPeriodCone) ∈
      unitAreaLocus torusConeArea := by
    rw [mem_unitAreaLocus_iff,
      IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusConeArea)]
    exact torusUnitBasePoint.property
  exact sl2UpperHorocycle_one_smul_torusUnitBasePoint_ne
    (congrArg Subtype.val (h.2.2.1 (sl2UpperHorocycle 1) torusUnitBasePoint rfl hmem))

/-- Negative `[Nontrivial]` witness for `Dynamics.IsAffineInvariantMeasure`: a Dirac mass on
`unitAreaLocus torusConeArea` is not an affine invariant measure. -/
theorem not_isAffineInvariantMeasure_dirac_torusPeriodCone :
    ¬ IsAffineInvariantMeasure 2 torusConeArea (Measure.dirac torusUnitBasePoint) := fun h ↦
  not_isAffineInvariantSubmanifold_singleton_torusPeriodCone <| by
    simpa [Measure.support_dirac] using h.isAffineInvariantSubmanifold_support

end NonVacuityWitnesses

/-! ### 2. standard Lean axioms Mautner $\mathrm{SL}_2(\mathbb{R})$-to-$P$ ergodicity bridge -/

section MautnerBridge

/-- **Mautner $\mathrm{SL}_2(\mathbb{R})$-to-$P$ ergodicity bridge**: on any $R_1$ Borel space `Y`
with a continuous $\mathrm{SL}_2(\mathbb{R})$-action and a compact-inner-regular probability
measure `ν`, $\mathrm{SL}_2(\mathbb{R})$-ergodicity implies ergodicity under the upper-triangular
parabolic subgroup `Dynamics.upperParabolicSubgroup`. -/
theorem ergodicSMul_upperParabolicSubgroup_of_ergodicSMul_sl2
    {Y : Type*} [TopologicalSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop]
    [ErgodicSMul SL(2, ℝ) Y ν] :
    ErgodicSMul upperParabolicSubgroup Y ν := by
  have hu0 := isUnitary_koopmanMeanZeroRep ℂ ν SL(2, ℝ)
  have hsc0 : (koopmanMeanZeroRep ℂ ν SL(2, ℝ)).IsJointlyContinuous :=
    hu0.isJointlyContinuous_iff_forall_continuous_apply.mpr fun u ↦
      Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
        ((isJointlyContinuous_koopmanRep SL(2, ℝ) ν ℂ ℂ).continuous_apply u.val).congr fun g ↦
          (coe_koopmanMeanZeroRep_apply ℂ ν g u).symm
  have hbot_top : ((koopmanMeanZeroRep ℂ ν SL(2, ℝ)).restrict
      (⊤ : Subgroup SL(2, ℝ)).subtype).invariants = ⊥ :=
    (ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν ⊤).mp ⟨fun {_} hA hinv ↦
      ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦ hinv ⟨g, Subgroup.mem_top g⟩⟩
  rw [ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν upperParabolicSubgroup, eq_bot_iff]
  intro u hu
  have hsl2 := sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq hu0 hsc0 fun s ↦
    (ContRepresentation.mem_invariants u).mp hu
      ⟨sl2UpperHorocycle s, sl2UpperHorocycle_mem_upperParabolicSubgroup s⟩
  have hu_top : u ∈ ((koopmanMeanZeroRep ℂ ν SL(2, ℝ)).restrict
      (⊤ : Subgroup SL(2, ℝ)).subtype).invariants :=
    (ContRepresentation.mem_invariants u).mpr fun g ↦ hsl2 g.val
  rwa [hbot_top] at hu_top

end MautnerBridge

/-! ### 3. Base cases (under standard Lean axioms) on the genus-$1$ unit-area torus stratum
$\mathcal{H}_1(0)$ -/

section TorusBaseCases

private def sl2IntWeyl : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then 1 else 0,
   by rw [Matrix.det_fin_two]; decide⟩

private lemma mul_inv_mem_upperParabolicSubgroup_of_bottom_row {H M : SL(2, ℝ)} {c : ℝ}
    (hc : 0 < c) (h0 : H.val 1 0 = c * M.val 1 0) (h1 : H.val 1 1 = c * M.val 1 1) :
    H * M⁻¹ ∈ upperParabolicSubgroup := by
  have hdetM : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
    have h := M.property; rwa [Matrix.det_fin_two] at h
  have h10 : (H * M⁻¹).val 1 0 = 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]; ring
  have h11 : (H * M⁻¹).val 1 1 = c := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]; linear_combination c * hdetM
  have hdetHM : (H * M⁻¹).val 0 0 * c = 1 := by
    have h := (H * M⁻¹).property; rwa [Matrix.det_fin_two, h10, h11, mul_zero, sub_zero] at h
  exact mem_upperParabolicSubgroup_iff.mpr
    ⟨h10, pos_of_mul_pos_left (hdetHM.symm ▸ zero_lt_one) hc.le⟩

private lemma exists_coprime_rat_approx (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d c : ℤ), 0 < c ∧ IsCoprime d c ∧ |(d : ℝ) / (c : ℝ) - t| < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hN; linarith [one_div_pos.mpr hδ]
  let p₀ : ℤ := ⌊(N : ℝ) * t⌋; let g : ℕ := Int.gcd p₀ (N : ℤ)
  have hq₀ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN_pos
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right p₀ hq₀.ne'
  let d : ℤ := p₀ / (g : ℤ); let c : ℤ := (N : ℤ) / (g : ℤ)
  have hd_mul : (g : ℤ) * d = p₀ := Int.mul_ediv_cancel' (Int.gcd_dvd_left p₀ (N : ℤ))
  have hc_mul : (g : ℤ) * c = (N : ℤ) := Int.mul_ediv_cancel' (Int.gcd_dvd_right p₀ (N : ℤ))
  have hcop : IsCoprime d c := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg_eq : Int.gcd ((g : ℤ) * d) ((g : ℤ) * c) = g := by rw [hd_mul, hc_mul]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hg_eq
    exact mul_left_cancel₀ hg_pos.ne' (hg_eq.trans (mul_one g).symm)
  have hratio : (d : ℝ) / (c : ℝ) = (p₀ : ℝ) / (N : ℝ) := by
    rw [← (by exact_mod_cast hd_mul : (g : ℝ) * (d : ℝ) = (p₀ : ℝ)),
      ← (by exact_mod_cast hc_mul : (g : ℝ) * (c : ℝ) = (N : ℝ)),
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]
  have hdiff : |(p₀ : ℝ) / (N : ℝ) - t| < 1 / (N : ℝ) := by
    rw [abs_lt, div_sub' hN_r.ne', lt_div_iff₀ hN_r, div_lt_iff₀ hN_r]
    exact ⟨by rw [one_div, neg_mul, inv_mul_cancel₀ hN_r.ne']
              linarith [Int.lt_floor_add_one ((N : ℝ) * t)],
      by rw [one_div, inv_mul_cancel₀ hN_r.ne']; linarith [Int.floor_le ((N : ℝ) * t)]⟩
  exact ⟨d, c, pos_of_mul_pos_right (hc_mul.symm ▸ hq₀) (Int.natCast_nonneg g), hcop,
    hratio ▸ hdiff.trans (by rw [div_lt_iff₀ hN_r]; linarith [(div_lt_iff₀ hδ).mp hN])⟩

private lemma exists_sl2Int_pos_ray_approx_of_fst_ne_zero {u₀ u₁ : ℝ} (hu₀ : u₀ ≠ 0)
    (w₀ w₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : SL(2, ℤ)) (r : ℝ), 0 < r ∧
      |r * (u₀ * (γ.val 0 0 : ℝ) + u₁ * (γ.val 1 0 : ℝ)) - w₀| < ε ∧
      |r * (u₀ * (γ.val 0 1 : ℝ) + u₁ * (γ.val 1 1 : ℝ)) - w₁| < ε := by
  let z₀ : ℝ := if w₀ = 0 then ε / 2 else w₀
  have hz₀_ne : z₀ ≠ 0 := by dsimp [z₀]; split_ifs with h <;> [positivity; exact h]
  have hz₀_dist : |z₀ - w₀| < ε := by
    dsimp [z₀]; split_ifs with h
    · subst h; rw [sub_zero, abs_of_pos (by positivity)]; linarith
    · rw [sub_self, abs_zero]; exact hε
  let δ : ℝ := ε / (2 * |z₀|)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos (abs_pos.mpr hz₀_ne))
  obtain ⟨d, c, hc_pos, ⟨a₀, b₀', hab₀⟩, hrat⟩ := exists_coprime_rat_approx (w₁ / z₀) (half_pos hδ)
  let α : ℝ := u₁ / u₀
  obtain ⟨k, hk⟩ := exists_int_gt (max (0 : ℝ) (2 / δ - ((a₀ : ℝ) + (c : ℝ) * α)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_gt : 2 / δ - ((a₀ : ℝ) + (c : ℝ) * α) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  let a : ℤ := a₀ + k * c; let b : ℤ := -b₀' + k * d
  have hdet : a * d - b * c = 1 := by dsimp [a, b]; linear_combination hab₀
  have hc_ge_one : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hc_r_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hdenom_gt : 2 / δ < (a : ℝ) + (c : ℝ) * α := by
    rw [show (a : ℝ) = (a₀ : ℝ) + (k : ℝ) * (c : ℝ) by dsimp [a]; push_cast; ring]; nlinarith
  have hdenom_pos : 0 < (a : ℝ) + (c : ℝ) * α := lt_trans (div_pos two_pos hδ) hdenom_gt
  let γ₀ : SL(2, ℤ) := ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d),
    by rw [Matrix.det_fin_two]; exact hdet⟩
  let x : ℝ := u₀ * (a : ℝ) + u₁ * (c : ℝ); let y : ℝ := u₀ * (b : ℝ) + u₁ * (d : ℝ)
  have hx_eq : x = u₀ * ((a : ℝ) + (c : ℝ) * α) := by dsimp [x, α]; field_simp [hu₀]
  have hy_eq : y = u₀ * ((b : ℝ) + (d : ℝ) * α) := by dsimp [y, α]; field_simp [hu₀]
  have hx_ne : x ≠ 0 := by rw [hx_eq]; exact mul_ne_zero hu₀ hdenom_pos.ne'
  have hratio_err : |y / x - (d : ℝ) / (c : ℝ)| < δ / 2 := by
    have hsub : y / x - (d : ℝ) / (c : ℝ) = -1 / ((c : ℝ) * ((a : ℝ) + (c : ℝ) * α)) := by
      rw [hx_eq, hy_eq, mul_div_mul_left _ _ hu₀, div_sub_div _ _ hdenom_pos.ne' hc_r_pos.ne',
        mul_comm ((a : ℝ) + (c : ℝ) * α) (c : ℝ)]
      congr 1; linear_combination
        -(by exact_mod_cast hdet : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1)
    rw [hsub, abs_div, abs_neg, abs_one, abs_of_pos (mul_pos hc_r_pos hdenom_pos),
      div_lt_iff₀ (mul_pos hc_r_pos hdenom_pos)]
    have h1 := mul_lt_mul_of_pos_left (show 2 / δ < (c : ℝ) * ((a : ℝ) + (c : ℝ) * α) by nlinarith)
      (half_pos hδ)
    linarith [show δ / 2 * (2 / δ) = 1 by field_simp [hδ.ne']]
  have hsecond : |z₀ * (y / x) - w₁| < ε := by
    have htot : |y / x - w₁ / z₀| < δ := by
      have := abs_add_le (y / x - (d : ℝ) / (c : ℝ)) ((d : ℝ) / (c : ℝ) - w₁ / z₀)
      rw [sub_add_sub_cancel] at this; linarith
    rw [show z₀ * (y / x) - w₁ = z₀ * (y / x - w₁ / z₀) by field_simp [hz₀_ne], abs_mul]
    calc |z₀| * |y / x - w₁ / z₀| < |z₀| * δ := mul_lt_mul_of_pos_left htot (abs_pos.mpr hz₀_ne)
      _ = ε / 2 := by dsimp [δ]; field_simp [abs_ne_zero.mpr hz₀_ne]
      _ < ε := half_lt_self hε
  rcases lt_or_gt_of_ne (div_ne_zero hz₀_ne hx_ne) with hneg | hpos
  · have hneg_e (i j : Fin 2) : ((-γ₀).val i j : ℝ) = -(γ₀.val i j : ℝ) := by
      have h : (-γ₀).val = -γ₀.val := rfl; rw [h]; simp
    refine ⟨-γ₀, -(z₀ / x), neg_pos.mpr hneg, ?_, ?_⟩
    · rwa [hneg_e, hneg_e, show -(z₀ / x) * (u₀ * -(γ₀.val 0 0 : ℝ) + u₁ * -(γ₀.val 1 0 : ℝ)) =
        z₀ by
        change -(z₀ / x) * (u₀ * -(a : ℝ) + u₁ * -(c : ℝ)) = z₀
        rw [show u₀ * -(a : ℝ) + u₁ * -(c : ℝ) = -x by dsimp [x]; ring]; field_simp [hx_ne]]
    · rwa [hneg_e, hneg_e,
        show -(z₀ / x) * (u₀ * -(γ₀.val 0 1 : ℝ) + u₁ * -(γ₀.val 1 1 : ℝ)) = z₀ * (y / x) by
        change -(z₀ / x) * (u₀ * -(b : ℝ) + u₁ * -(d : ℝ)) = z₀ * (y / x)
        rw [show u₀ * -(b : ℝ) + u₁ * -(d : ℝ) = -y by dsimp [y]; ring]; field_simp [hx_ne]]
  · exact ⟨γ₀, z₀ / x, hpos, by rwa [show (z₀ / x) * (u₀ * (γ₀.val 0 0 : ℝ) +
      u₁ * (γ₀.val 1 0 : ℝ)) =
      z₀ from div_mul_cancel₀ z₀ hx_ne],
      by rwa [show (z₀ / x) * (u₀ * (γ₀.val 0 1 : ℝ) + u₁ * (γ₀.val 1 1 : ℝ)) = z₀ * (y / x) by
        change (z₀ / x) * y = z₀ * (y / x); ring]⟩

private lemma sl2IntWeyl_mul_entry (γ : SL(2, ℤ)) (j : Fin 2) :
    ((sl2IntWeyl * γ).val 0 j : ℝ) = -(γ.val 1 j : ℝ) ∧
      ((sl2IntWeyl * γ).val 1 j : ℝ) = (γ.val 0 j : ℝ) := by
  have hmul : (sl2IntWeyl * γ).val = sl2IntWeyl.val * γ.val := rfl
  constructor <;> (rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]; simp [sl2IntWeyl])

private lemma exists_sl2Int_pos_ray_approx {v₀ v₁ : ℝ} (hv : v₀ ≠ 0 ∨ v₁ ≠ 0)
    (w₀ w₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : SL(2, ℤ)) (r : ℝ), 0 < r ∧
      |r * (v₀ * (γ.val 0 0 : ℝ) + v₁ * (γ.val 1 0 : ℝ)) - w₀| < ε ∧
      |r * (v₀ * (γ.val 0 1 : ℝ) + v₁ * (γ.val 1 1 : ℝ)) - w₁| < ε := by
  rcases hv with hv₀ | hv₁
  · exact exists_sl2Int_pos_ray_approx_of_fst_ne_zero hv₀ w₀ w₁ hε
  · obtain ⟨γ, r, hr, h0, h1⟩ :=
      exists_sl2Int_pos_ray_approx_of_fst_ne_zero (u₀ := v₁) (u₁ := -v₀) hv₁ w₀ w₁ hε
    refine ⟨sl2IntWeyl * γ, r, hr, ?_, ?_⟩
    · rw [(sl2IntWeyl_mul_entry γ 0).1, (sl2IntWeyl_mul_entry γ 0).2]; convert h0 using 2; ring
    · rw [(sl2IntWeyl_mul_entry γ 1).1, (sl2IntWeyl_mul_entry γ 1).2]; convert h1 using 2; ring

/-- **Unconditional EMM orbit-closure base case on $\mathcal{H}_1(0)$**: for every point
`x : UnitAreaTorusStratum`, both the parabolic orbit `upperParabolicSubgroup • x` and the full
$\mathrm{SL}_2(\mathbb{R})$-orbit `SL(2, ℝ) • x` are dense in `UnitAreaTorusStratum`, so their
closures coincide with `Set.univ`. -/
theorem dense_orbit_upperParabolicSubgroup_unitAreaTorusStratum (x : UnitAreaTorusStratum) :
    closure (MulAction.orbit upperParabolicSubgroup x) = Set.univ ∧
      closure (MulAction.orbit SL(2, ℝ) x) = Set.univ ∧
      closure (MulAction.orbit upperParabolicSubgroup x) =
        closure (MulAction.orbit SL(2, ℝ) x) := by
  have hP : closure (MulAction.orbit upperParabolicSubgroup x) = Set.univ := by
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [eq_univ_iff_forall]; intro y; induction y using QuotientGroup.induction_on with
      | H h =>
        rw [mem_closure_iff]; intro U hU hyU
        have hInd : Topology.IsInducing (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) := ⟨rfl⟩
        obtain ⟨O, hO_open, hO_eq⟩ := hInd.isOpen_iff.mp (hU.preimage QuotientGroup.continuous_mk)
        let D : ℝ × ℝ → ℝ := fun w ↦ h.val 0 0 * w.2 - h.val 0 1 * w.1
        let M : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun w ↦ Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then h.val 0 0 / D w else h.val 0 1 / D w)
          else (if j = 0 then w.1 else w.2)
        let wStar : ℝ × ℝ := (h.val 1 0, h.val 1 1)
        have hD_star : D wStar = 1 := by have hdet := h.property; rwa [Matrix.det_fin_two] at hdet
        have hD_ne : D wStar ≠ 0 := by rw [hD_star]; exact one_ne_zero
        have hM_star : M wStar = h.val := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [M, wStar, hD_star]
        have hD_cont : Continuous D :=
          (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)
        have hM_contAt : ContinuousAt M wStar := continuousAt_pi.mpr fun i ↦
          continuousAt_pi.mpr fun j ↦ by
            fin_cases i <;> fin_cases j
            exacts [continuousAt_const.div hD_cont.continuousAt hD_ne,
              continuousAt_const.div hD_cont.continuousAt hD_ne,
              continuous_fst.continuousAt, continuous_snd.continuousAt]
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
          ((isOpen_ne.preimage hD_cont).mem_nhds hD_ne)
          (hM_contAt.preimage_mem_nhds (hO_open.mem_nhds (hM_star.symm ▸
            (show h ∈ Subtype.val ⁻¹' O by rwa [hO_eq]))))
        have hgv : g.val 1 0 ≠ 0 ∨ g.val 1 1 ≠ 0 := by
          by_contra h0; push Not at h0
          have hdet := g.property; rw [Matrix.det_fin_two, h0.1, h0.2] at hdet; norm_num at hdet
        obtain ⟨γ, r, hr, hw0, hw1⟩ := exists_sl2Int_pos_ray_approx hgv (h.val 1 0) (h.val 1 1) hε
        let Mγ : SL(2, ℝ) := g * (γ : SL(2, ℝ))
        let w : ℝ × ℝ := (r * Mγ.val 1 0, r * Mγ.val 1 1)
        have hw_eq (j : Fin 2) :
            Mγ.val 1 j = g.val 1 0 * (γ.val 0 j : ℝ) + g.val 1 1 * (γ.val 1 j : ℝ) := by
          simp [Mγ, Matrix.mul_apply, Fin.sum_univ_two]
        obtain ⟨hDw_ne, hMw_O⟩ := hball (show w ∈ Metric.ball wStar ε by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [w, wStar, hw_eq 0, Real.dist_eq] using hw0,
            by simpa [w, wStar, hw_eq 1, Real.dist_eq] using hw1⟩)
        let H : SL(2, ℝ) := ⟨M w, by
          rw [Matrix.det_fin_two]; change h.val 0 0 / D w * w.2 - h.val 0 1 / D w * w.1 = 1
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
            show h.val 0 0 * w.2 - h.val 0 1 * w.1 = D w from rfl, div_self hDw_ne]⟩
        refine ⟨QuotientGroup.mk H, (hO_eq ▸ hMw_O : H ∈ QuotientGroup.mk ⁻¹' U),
          ⟨⟨H * Mγ⁻¹, mul_inv_mem_upperParabolicSubgroup_of_bottom_row hr rfl rfl⟩, ?_⟩⟩
        change QuotientGroup.mk (H * Mγ⁻¹ * g) = QuotientGroup.mk H
        rw [QuotientGroup.eq, show (H * Mγ⁻¹ * g)⁻¹ * H = (γ : SL(2, ℝ)) by dsimp [Mγ]; group]
        exact (TauCeti.Lie.mem_integralSL2Subgroup _).mpr ⟨γ, rfl⟩
  have hSL : closure (MulAction.orbit SL(2, ℝ) x) = Set.univ :=
    eq_univ_of_univ_subset (hP ▸ closure_mono fun _ ⟨p, hp⟩ ↦ ⟨p.val, hp⟩)
  exact ⟨hP, hSL, hP.trans hSL.symm⟩

/-- **Masur–Veech base case on $\mathcal{H}_1(0)$**: `Dynamics.torusMasurVeechProb` is a Borel
probability measure on `Dynamics.UnitAreaTorusStratum` invariant under both
$\mathrm{SL}_2(\mathbb{R})$ and `Dynamics.upperParabolicSubgroup`. -/
theorem isProbabilityMeasure_and_sl2Invariant_torusMasurVeechProb :
    IsProbabilityMeasure torusMasurVeechProb ∧
      SMulInvariantMeasure SL(2, ℝ) UnitAreaTorusStratum torusMasurVeechProb ∧
      SMulInvariantMeasure upperParabolicSubgroup UnitAreaTorusStratum torusMasurVeechProb :=
  ⟨inferInstance,
    ⟨fun g _ hs ↦
      (measurePreserving_smul_torusMasurVeechProb g).measure_preimage hs.nullMeasurableSet⟩,
    ⟨fun p _ hs ↦
      (measurePreserving_smul_torusMasurVeechProb (p : SL(2, ℝ))).measure_preimage
        hs.nullMeasurableSet⟩⟩

end TorusBaseCases

/-! ### 4. Sharpness counterexamples (under standard Lean axioms) for Eskin–Mirzakhani–Mohammadi -/

section SharpnessCounterexamples

/-- **Sharpness counterexample 1 (dropping finite-volume stratum structure)**: on the homogeneous
circle quotient $\mathrm{SL}_2(\mathbb{R}) / P$, the Dirac mass at the base coset $1 \cdot P$ is
a $P$-invariant and $P$-ergodic Borel probability measure that is **not**
$\mathrm{SL}_2(\mathbb{R})$-invariant. -/
theorem exists_ergodic_upperParabolic_not_sl2Invariant_quotientParabolic :
    let _ : MeasurableSpace (SL(2, ℝ) ⧸ upperParabolicSubgroup) :=
      borel (SL(2, ℝ) ⧸ upperParabolicSubgroup)
    ∃ ν : Measure (SL(2, ℝ) ⧸ upperParabolicSubgroup),
      IsProbabilityMeasure ν ∧
      SMulInvariantMeasure upperParabolicSubgroup (SL(2, ℝ) ⧸ upperParabolicSubgroup) ν ∧
      ErgodicSMul upperParabolicSubgroup (SL(2, ℝ) ⧸ upperParabolicSubgroup) ν ∧
      ¬ SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ upperParabolicSubgroup) ν := by
  let _ : MeasurableSpace (SL(2, ℝ) ⧸ upperParabolicSubgroup) :=
    borel (SL(2, ℝ) ⧸ upperParabolicSubgroup)
  have _ : BorelSpace (SL(2, ℝ) ⧸ upperParabolicSubgroup) := ⟨rfl⟩
  have _ : T1Space (SL(2, ℝ) ⧸ upperParabolicSubgroup) :=
    QuotientGroup.t1Space_iff.mpr isClosed_upperParabolicSubgroup
  let x₀ : SL(2, ℝ) ⧸ upperParabolicSubgroup := QuotientGroup.mk 1
  have hfix : ∀ p : upperParabolicSubgroup, p • x₀ = x₀ := fun p ↦ by
    change QuotientGroup.mk ((p : SL(2, ℝ)) * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq, mul_one]; exact upperParabolicSubgroup.inv_mem p.property
  have hP_inv : SMulInvariantMeasure upperParabolicSubgroup
      (SL(2, ℝ) ⧸ upperParabolicSubgroup) (Measure.dirac x₀) := ⟨fun p A hA ↦ by
    have hp : Measurable (fun x : SL(2, ℝ) ⧸ upperParabolicSubgroup ↦ p • x) :=
      (continuous_const_smul (p : SL(2, ℝ))).measurable
    rw [Measure.dirac_apply' x₀ (hA.preimage hp), Measure.dirac_apply' x₀ hA]
    by_cases hx : x₀ ∈ A <;> simp [hx, hfix p]⟩
  refine ⟨Measure.dirac x₀, inferInstance, hP_inv, ⟨fun {A} hA _ ↦ ?_⟩, fun hSL ↦ ?_⟩
  · by_cases hx : x₀ ∈ A
    · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inr (ae_eq_univ.mpr <| by
        rw [Measure.dirac_apply' x₀ hA.compl]; simp [hx]))
    · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr <| by
        rw [Measure.dirac_apply' x₀ hA]; simp [hx]))
  · let w : SL(2, ℝ) := (sl2IntWeyl : SL(2, ℝ))
    have hw_ne : w • x₀ ≠ x₀ := fun h ↦ by
      have hq : QuotientGroup.mk (w * 1) = QuotientGroup.mk (1 : SL(2, ℝ)) := h
      rw [mul_one, QuotientGroup.eq, mul_one] at hq
      have hmem : w ∈ upperParabolicSubgroup := by simpa using upperParabolicSubgroup.inv_mem hq
      have h10 : (sl2IntWeyl.val 1 0 : ℝ) = 0 := (mem_upperParabolicSubgroup_iff.mp hmem).1
      norm_num [sl2IntWeyl] at h10
    have hmeas_w : MeasurableSet ({w • x₀} : Set (SL(2, ℝ) ⧸ upperParabolicSubgroup)) :=
      measurableSet_singleton _
    have hinv := hSL.measure_preimage_smul w hmeas_w
    rw [Measure.dirac_apply' x₀ (hmeas_w.preimage (continuous_const_smul w).measurable),
      Measure.dirac_apply' x₀ hmeas_w] at hinv
    simp [hw_ne.symm] at hinv

private def goldenPeriod : ℝ := 2 * Real.log Real.goldenRatio

private def goldenScale : ℝ := (Real.sqrt (Real.goldenRatio ^ 2 + 1))⁻¹

private lemma goldenPeriod_pos : 0 < goldenPeriod :=
  mul_pos two_pos (Real.log_pos Real.one_lt_goldenRatio)

private lemma goldenScale_pos : 0 < goldenScale := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private lemma exp_goldenPeriod : Real.exp goldenPeriod = Real.goldenRatio ^ 2 := by
  dsimp [goldenPeriod]; rw [two_mul, Real.exp_add, Real.exp_log Real.goldenRatio_pos, sq]

private def goldenHypMat : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : ℤ) else 1,
   by rw [Matrix.det_fin_two]; decide⟩

private def goldenDiagMat : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then goldenScale * Real.goldenRatio else goldenScale)
    else (if j = 0 then -goldenScale else goldenScale * Real.goldenRatio),
   by
     have hsq : goldenScale ^ 2 * (Real.goldenRatio ^ 2 + 1) = 1 := by
       dsimp [goldenScale]
       rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
     rw [Matrix.det_fin_two]
     change goldenScale * Real.goldenRatio * (goldenScale * Real.goldenRatio) -
       goldenScale * -goldenScale = 1
     linear_combination hsq⟩

private lemma sl2Geodesic_goldenPeriod_mul_goldenDiagMat :
    sl2Geodesic goldenPeriod * goldenDiagMat = goldenDiagMat * (goldenHypMat : SL(2, ℝ)) := by
  have hsq := Real.goldenRatio_sq
  have hinv_sq : (Real.goldenRatio ^ 2)⁻¹ = 2 - Real.goldenRatio :=
    (eq_inv_of_mul_eq_one_right (by linear_combination -(Real.goldenRatio - 1) * hsq)).symm
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
    (eq_inv_of_mul_eq_one_right (by linear_combination hsq)).symm
  have hexp_neg : Real.exp (-goldenPeriod) = (Real.goldenRatio ^ 2)⁻¹ := by
    rw [Real.exp_neg, exp_goldenPeriod]
  have hhyp (i j : Fin 2) : ((goldenHypMat : SL(2, ℝ)).val i j) = (goldenHypMat.val i j : ℝ) := rfl
  apply Subtype.ext; ext i j
  change ((sl2Geodesic goldenPeriod).val * goldenDiagMat.val) i j =
    (goldenDiagMat.val * ((goldenHypMat : SL(2, ℝ)).val)) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hhyp, hhyp]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    sl2Geodesic_apply, goldenDiagMat, goldenHypMat, Matrix.of_apply, and_self, and_true, and_false,
    one_ne_zero, zero_ne_one, ↓reduceIte, Int.cast_ofNat, Int.cast_one]
  · rw [exp_goldenPeriod]; linear_combination goldenScale * (Real.goldenRatio + 1) * hsq
  · rw [exp_goldenPeriod]; linear_combination goldenScale * hsq
  · rw [hexp_neg]; linear_combination -goldenScale * hinv_sq
  · rw [hexp_neg]
    have h1 : (Real.goldenRatio ^ 2)⁻¹ * Real.goldenRatio = Real.goldenRatio⁻¹ := by
      field_simp [Real.goldenRatio_pos.ne']
    linear_combination goldenScale * (h1.trans hinv)

private lemma goldenGeodesic_periodic (n : ℤ) :
    sl2Geodesic (goldenPeriod * (n : ℝ)) •
        (QuotientGroup.mk goldenDiagMat : UnitAreaTorusStratum) =
      QuotientGroup.mk goldenDiagMat := by
  have h1 : sl2Geodesic goldenPeriod • (QuotientGroup.mk goldenDiagMat : UnitAreaTorusStratum) =
      QuotientGroup.mk goldenDiagMat := by
    change QuotientGroup.mk (sl2Geodesic goldenPeriod * goldenDiagMat) =
      (QuotientGroup.mk goldenDiagMat : UnitAreaTorusStratum)
    rw [sl2Geodesic_goldenPeriod_mul_goldenDiagMat, QuotientGroup.eq,
      show (goldenDiagMat * (goldenHypMat : SL(2, ℝ)))⁻¹ * goldenDiagMat =
        ((goldenHypMat⁻¹ : SL(2, ℤ)) : SL(2, ℝ)) by rw [map_inv]; group]
    exact (TauCeti.Lie.mem_integralSL2Subgroup _).mpr ⟨goldenHypMat⁻¹, rfl⟩
  have hpow : ∀ k : ℕ, sl2Geodesic (goldenPeriod * (k : ℝ)) •
      (QuotientGroup.mk goldenDiagMat : UnitAreaTorusStratum) = QuotientGroup.mk goldenDiagMat := by
    intro k; induction k with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, sl2Geodesic_add, mul_smul, h1, ih]
  cases n with
  | ofNat k => exact hpow k
  | negSucc k =>
    rw [show goldenPeriod * (Int.negSucc k : ℝ) = -(goldenPeriod * ((k + 1 : ℕ) : ℝ)) by
        rw [Int.negSucc_eq]; push_cast; ring]
    have hinv := congrArg ((sl2Geodesic (goldenPeriod * ((k + 1 : ℕ) : ℝ)))⁻¹ • ·) (hpow (k + 1))
    rw [inv_smul_smul, sl2Geodesic_inv] at hinv; exact hinv.symm

private def goldenGeodesicMap :
    (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) → UnitAreaTorusStratum := fun z ↦
  Quotient.liftOn' z (fun r ↦ sl2Geodesic (goldenPeriod * Multiplicative.toAdd r) •
      (QuotientGroup.mk goldenDiagMat : UnitAreaTorusStratum)) fun r₁ r₂ hr ↦ by
    obtain ⟨n, hn⟩ := QuotientGroup.mem_intMulSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp hr)
    have h := congrArg Multiplicative.toAdd hn; simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h
    rw [show Multiplicative.toAdd r₂ = Multiplicative.toAdd r₁ + (n : ℝ) by linarith,
      mul_add, sl2Geodesic_add, mul_smul, goldenGeodesic_periodic n]

private lemma goldenGeodesicMap_mk (r : Multiplicative ℝ) :
    goldenGeodesicMap (QuotientGroup.mk r) =
      sl2Geodesic (goldenPeriod * Multiplicative.toAdd r) •
        (QuotientGroup.mk goldenDiagMat : UnitAreaTorusStratum) := rfl

private lemma continuous_goldenGeodesicMap : Continuous goldenGeodesicMap :=
  continuous_quot_lift _ <| (continuous_sl2Geodesic.comp (continuous_const.mul continuous_id)).smul
    (continuous_const : Continuous fun _ : Multiplicative ℝ ↦
      (QuotientGroup.mk goldenDiagMat : UnitAreaTorusStratum))

private lemma measurable_goldenGeodesicMap : Measurable goldenGeodesicMap :=
  QuotientGroup.measurable_from_quotient.mpr <|
    (continuous_goldenGeodesicMap.comp QuotientGroup.continuous_mk).measurable

private lemma goldenGeodesicMap_smul (t : ℝ)
    (z : Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) :
    sl2Geodesic t • goldenGeodesicMap z =
      goldenGeodesicMap (Multiplicative.ofAdd (t / goldenPeriod) • z) := by
  induction z using QuotientGroup.induction_on with
  | H r =>
    change sl2Geodesic t • (sl2Geodesic (goldenPeriod * Multiplicative.toAdd r) •
        (QuotientGroup.mk goldenDiagMat : UnitAreaTorusStratum)) = _
    rw [← mul_smul, ← sl2Geodesic_add]
    exact congrArg (sl2Geodesic · • _) <| by
      dsimp only; rw [smul_eq_mul, toAdd_mul, toAdd_ofAdd, mul_add,
        mul_div_cancel₀ t goldenPeriod_pos.ne']

private lemma mk_one_notMem_range_goldenGeodesicMap :
    (QuotientGroup.mk 1 : UnitAreaTorusStratum) ∉ Set.range goldenGeodesicMap := by
  rintro ⟨z, hz⟩; induction z using QuotientGroup.induction_on with
  | H r =>
    let t : ℝ := goldenPeriod * Multiplicative.toAdd r
    have hcoset : QuotientGroup.mk (sl2Geodesic t * goldenDiagMat) =
        (QuotientGroup.mk 1 : UnitAreaTorusStratum) := by simpa [goldenGeodesicMap_mk, t] using hz
    obtain ⟨γ, hγ⟩ := (TauCeti.Lie.mem_integralSL2Subgroup _).mp
      (by simpa using QuotientGroup.eq.mp hcoset :
        (sl2Geodesic t * goldenDiagMat)⁻¹ ∈ TauCeti.Lie.integralSL2Subgroup)
    have hinv_eq : (sl2Geodesic t * goldenDiagMat)⁻¹ = goldenDiagMat⁻¹ * sl2Geodesic (-t) := by
      rw [mul_inv_rev, sl2Geodesic_inv]
    have hadj (i : Fin 2) : goldenDiagMat.val.adjugate i 0 =
        if i = 0 then goldenScale * Real.goldenRatio else goldenScale := by
      fin_cases i <;> simp [Matrix.adjugate_fin_two, goldenDiagMat]
    have h00 : (γ.val 0 0 : ℝ) = goldenScale * Real.goldenRatio * Real.exp (-t) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hadj 0] using
        congrArg (fun M : SL(2, ℝ) ↦ M.val 0 0) (hγ.trans hinv_eq)
    have h10 : (γ.val 1 0 : ℝ) = goldenScale * Real.exp (-t) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hadj 1] using
        congrArg (fun M : SL(2, ℝ) ↦ M.val 1 0) (hγ.trans hinv_eq)
    have h10_ne : (γ.val 1 0 : ℝ) ≠ 0 := by
      rw [h10]; exact (mul_pos goldenScale_pos (Real.exp_pos (-t))).ne'
    have hrat_sqrt5 : Real.sqrt 5 = ((2 * γ.val 0 0 - γ.val 1 0 : ℤ) / (γ.val 1 0 : ℤ) : ℚ) := by
      push_cast
      have hphi : Real.goldenRatio * (γ.val 1 0 : ℝ) = (γ.val 0 0 : ℝ) := by rw [h00, h10]; ring
      dsimp [Real.goldenRatio] at hphi; field_simp [h10_ne]; linarith
    exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)) ⟨_, hrat_sqrt5.symm⟩

private lemma isClosed_range_goldenGeodesicMap : IsClosed (Set.range goldenGeodesicMap) := by
  have _ : IsClosed (TauCeti.Lie.integralSL2Subgroup : Set SL(2, ℝ)) := isClosed_integralSL2Subgroup
  have _ : T2Space UnitAreaTorusStratum := QuotientGroup.instT2Space
  have hK_eq : Set.range goldenGeodesicMap = (fun s : ℝ ↦
      goldenGeodesicMap (QuotientGroup.mk (Multiplicative.ofAdd s))) '' Set.Icc (0 : ℝ) 1 := by
    ext x; constructor
    · rintro ⟨z, rfl⟩; induction z using QuotientGroup.induction_on with
      | H r =>
        let s : ℝ := Multiplicative.toAdd r
        refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
        dsimp only; rw [goldenGeodesicMap_mk, goldenGeodesicMap_mk, toAdd_ofAdd]
        conv_rhs => rw [show Multiplicative.toAdd r = Int.fract s + (⌊s⌋ : ℝ) by
            dsimp [s]; rw [Int.fract]; ring, mul_add, sl2Geodesic_add, mul_smul,
          goldenGeodesic_periodic ⌊s⌋]
    · rintro ⟨s, _, rfl⟩; exact ⟨_, rfl⟩
  rw [hK_eq]
  exact (isCompact_Icc.image ((continuous_goldenGeodesicMap.comp QuotientGroup.continuous_mk).comp
    (continuous_id : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ)))).isClosed

/-- **Sharpness counterexample 2 (dropping $P$-invariance to the diagonal geodesic subgroup $A$ on
$\mathcal{H}_1(0)$)**: pushing forward normalized Lebesgue measure along the golden-ratio periodic
geodesic stabilized by $\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 1 \end{smallmatrix}\bigr) \in
\mathrm{SL}_2(\mathbb{Z})$ yields a Borel probability measure on `Dynamics.UnitAreaTorusStratum`
that is invariant and ergodic under `Dynamics.sl2GeodesicHom.range`, yet **not**
$\mathrm{SL}_2(\mathbb{R})$-invariant. -/
theorem exists_ergodic_sl2Geodesic_not_sl2Invariant_unitAreaTorusStratum :
    ∃ (ν : Measure UnitAreaTorusStratum) (x : UnitAreaTorusStratum) (T : ℝ),
      0 < T ∧
      sl2Geodesic T • x = x ∧
      IsClosed (MulAction.orbit sl2GeodesicHom.range x) ∧
      ν (MulAction.orbit sl2GeodesicHom.range x)ᶜ = 0 ∧
      IsProbabilityMeasure ν ∧
      SMulInvariantMeasure sl2GeodesicHom.range UnitAreaTorusStratum ν ∧
      ErgodicSMul sl2GeodesicHom.range UnitAreaTorusStratum ν ∧
      ¬ SMulInvariantMeasure SL(2, ℝ) UnitAreaTorusStratum ν := by
  let μ₀ := QuotientGroup.mulRealUnitQuotientProb
  let ν : Measure UnitAreaTorusStratum := Measure.map goldenGeodesicMap μ₀
  let x₀ : UnitAreaTorusStratum := QuotientGroup.mk goldenDiagMat
  have horbit : MulAction.orbit sl2GeodesicHom.range x₀ = Set.range goldenGeodesicMap := by
    ext y; constructor
    · rintro ⟨⟨a, t, rfl⟩, rfl⟩
      refine ⟨QuotientGroup.mk (Multiplicative.ofAdd (Multiplicative.toAdd t / goldenPeriod)), ?_⟩
      rw [goldenGeodesicMap_mk, toAdd_ofAdd, mul_div_cancel₀ _ goldenPeriod_pos.ne']
      simp [x₀, sl2GeodesicHom_def]
    · rintro ⟨z, rfl⟩; induction z using QuotientGroup.induction_on with
      | H r =>
        let t : ℝ := goldenPeriod * Multiplicative.toAdd r
        exact ⟨⟨sl2Geodesic t, ⟨Multiplicative.ofAdd t, by simp⟩⟩, rfl⟩
  have hK_closed : IsClosed (Set.range goldenGeodesicMap) := isClosed_range_goldenGeodesicMap
  have hν_Kc : ν (Set.range goldenGeodesicMap)ᶜ = 0 := by
    rw [Measure.map_apply measurable_goldenGeodesicMap hK_closed.measurableSet.compl,
      show goldenGeodesicMap ⁻¹' (Set.range goldenGeodesicMap)ᶜ = ∅ by ext z; simp, measure_empty]
  have hinvA : SMulInvariantMeasure sl2GeodesicHom.range UnitAreaTorusStratum ν := ⟨fun a A hA ↦ by
    obtain ⟨t, ht⟩ := a.property
    have ha_eq : (a : SL(2, ℝ)) = sl2Geodesic (Multiplicative.toAdd t) := by
      rw [← ht, sl2GeodesicHom_def]
    have ha_meas : Measurable (fun x : UnitAreaTorusStratum ↦ a • x) :=
      (continuous_const_smul (a : SL(2, ℝ))).measurable
    have hcomp : goldenGeodesicMap ⁻¹' ((fun x : UnitAreaTorusStratum ↦ a • x) ⁻¹' A) =
        (Multiplicative.ofAdd (Multiplicative.toAdd t / goldenPeriod) • ·) ⁻¹'
          (goldenGeodesicMap ⁻¹' A) := by
      ext z; change (a : SL(2, ℝ)) • goldenGeodesicMap z ∈ A ↔ _
      rw [ha_eq, goldenGeodesicMap_smul]; rfl
    rw [Measure.map_apply measurable_goldenGeodesicMap (hA.preimage ha_meas),
      Measure.map_apply measurable_goldenGeodesicMap hA, hcomp]
    exact SMulInvariantMeasure.measure_preimage_smul
      (Multiplicative.ofAdd (Multiplicative.toAdd t / goldenPeriod))
      (hA.preimage measurable_goldenGeodesicMap)⟩
  refine ⟨ν, x₀, goldenPeriod, goldenPeriod_pos, by simpa [x₀] using goldenGeodesic_periodic 1,
    horbit ▸ hK_closed, horbit ▸ hν_Kc,
    ⟨by rw [Measure.map_apply measurable_goldenGeodesicMap MeasurableSet.univ,
      preimage_univ, measure_univ]⟩, hinvA, ⟨fun {A} hA hinv ↦ ?_⟩, fun hSL ↦ ?_⟩
  · let B : Set (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) := goldenGeodesicMap ⁻¹' A
    have hB_inv : ∀ r : (⊤ : Subgroup (Multiplicative ℝ)), (r • ·) ⁻¹' B =ᵐ[μ₀] B := fun r ↦ by
      let t : ℝ := goldenPeriod * Multiplicative.toAdd r.val
      let a : sl2GeodesicHom.range := ⟨sl2Geodesic t, ⟨Multiplicative.ofAdd t, by simp⟩⟩
      have ha_pre : (r • ·) ⁻¹' B = goldenGeodesicMap ⁻¹' ((a • ·) ⁻¹' A) := by
        ext z; change goldenGeodesicMap (r.val • z) ∈ A ↔ sl2Geodesic t • goldenGeodesicMap z ∈ A
        rw [goldenGeodesicMap_smul, show t / goldenPeriod = Multiplicative.toAdd r.val from
          mul_div_cancel_left₀ _ goldenPeriod_pos.ne', ofAdd_toAdd]
      have haA : MeasurableSet ((a • · : UnitAreaTorusStratum → _) ⁻¹' A) :=
        hA.preimage (continuous_const_smul (a : SL(2, ℝ))).measurable
      rcases ae_eq_set.mp (hinv a) with ⟨h1, h2⟩
      rw [Measure.map_apply measurable_goldenGeodesicMap (haA.diff hA)] at h1
      rw [Measure.map_apply measurable_goldenGeodesicMap (hA.diff haA)] at h2
      exact ae_eq_set.mpr ⟨by simpa [ha_pre, B, preimage_sdiff] using h1,
        by simpa [ha_pre, B, preimage_sdiff] using h2⟩
    rcases eventuallyEmptyOrUniv_iff'.mp
      (QuotientGroup.ergodicSMul_top_mulRealUnitQuotientProb.aeconst_of_forall_preimage_smul_ae_eq
        (hA.preimage measurable_goldenGeodesicMap) hB_inv) with h0 | h1
    · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr <| by
        rw [Measure.map_apply measurable_goldenGeodesicMap hA]; exact ae_eq_empty.mp h0))
    · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inr (ae_eq_univ.mpr <| by
        rw [Measure.map_apply measurable_goldenGeodesicMap hA.compl]; exact ae_eq_univ.mp h1))
  · let K : Set UnitAreaTorusStratum := Set.range goldenGeodesicMap
    let V : Set UnitAreaTorusStratum := (goldenDiagMat⁻¹ • ·) ⁻¹' Kᶜ
    have hV_open : IsOpen V :=
      hK_closed.isOpen_compl.preimage (continuous_const_smul goldenDiagMat⁻¹)
    have h0_mem_V : goldenGeodesicMap (QuotientGroup.mk 1) ∈ V := by
      rw [goldenGeodesicMap_mk, toAdd_one, mul_zero, sl2Geodesic_zero, one_smul]
      change QuotientGroup.mk (goldenDiagMat⁻¹ * goldenDiagMat) ∉ K
      rw [inv_mul_cancel]; exact mk_one_notMem_range_goldenGeodesicMap
    have hV_pre := (hV_open.preimage continuous_goldenGeodesicMap).preimage
      QuotientGroup.continuous_mk
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (hV_pre.preimage (continuous_id : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ)))
      0 h0_mem_V
    have hν_V_pos : 0 < ν V := by
      rw [Measure.map_apply measurable_goldenGeodesicMap hV_open.measurableSet,
        QuotientGroup.mulRealUnitQuotientProb_apply
          (hV_open.measurableSet.preimage measurable_goldenGeodesicMap)]
      refine (show (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Ioo (0 : ℝ) (min (ε / 2) 1)) by
        rw [Real.volume_Ioo, sub_zero]
        exact ENNReal.ofReal_pos.mpr (lt_min (half_pos hε) zero_lt_one)).trans_le (measure_mono ?_)
      intro s hs
      refine ⟨hball ?_, hs.1, by linarith [hs.2, min_le_right (ε / 2) 1]⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_le ((min_le_left _ _).trans (by linarith))
    exact lt_irrefl 0 (hν_Kc ▸
      hSL.measure_preimage_smul goldenDiagMat⁻¹ hK_closed.measurableSet.compl ▸ hν_V_pos)

end SharpnessCounterexamples

end Dynamics
end
