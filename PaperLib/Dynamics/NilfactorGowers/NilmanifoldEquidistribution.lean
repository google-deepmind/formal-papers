module

public import PaperLib.Dynamics.NilfactorGowers.MalcevEquidistribution

import PaperLib.Dynamics.NilfactorGowers.IntervalGowersNorm
import PaperLib.Dynamics.NilfactorGowers.MalcevTransfer
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# Green–Tao Nilmanifold Equidistribution, Leibman's Criterion, and Weyl Torus Corollaries

Quantitative single-scale orbit dichotomy and qualitative Leibman equidistribution predicates on
filtered Malcev nilmanifolds, the unconditional proof under standard Lean axioms of the Green–Tao
nilmanifold
equidistribution theorem `QuotientGroup.green_tao_nilmanifold_equidistribution`, one-dimensional
base cases and `[Nontrivial]` witnesses, hypothesis-sharpness counterexamples, and unconditional
consequences including multidimensional and one-dimensional Weyl polynomial equidistribution on
tori.

## Main declarations

* `QuotientGroup.HasSingleScaleOrbitDichotomy`, `QuotientGroup.HasQualitativeLeibmanCriterion`,
  `QuotientGroup.HasUniformEquidistributionExponent` (with `_def`, `_iff`, and projection lemmas),
  and `QuotientGroup.euclideanHorizChar_eq_zero_iff`.
* `QuotientGroup.green_tao_nilmanifold_equidistribution` (Green–Tao quantitative orbit dichotomy
  and Leibman qualitative equidistribution criterion).
* One-dimensional base cases and witnesses: `QuotientGroup.one_dim_orbit_dichotomy`,
  `QuotientGroup.one_dim_qualitative_leibman_iff`,
  `QuotientGroup.hasUniformEquidistributionExponent_one_one`,
  `QuotientGroup.hasSingleScaleOrbitDichotomy_euclideanTorus_one`,
  `QuotientGroup.hasQualitativeLeibmanCriterion_euclideanTorus_one`,
  `QuotientGroup.exists_nontrivial_malcev_witnesses`.
* Hypothesis-sharpness counterexamples:
  `QuotientGroup.not_hasSingleScaleOrbitDichotomy_neg_exponent`,
  `QuotientGroup.not_hasUniformEquidistributionExponent_one_one_neg`,
  `QuotientGroup.not_hasQualitativeLeibmanCriterion_step_zero`.
* Consequences:
  `QuotientGroup.green_tao_single_scale_dichotomy`,
  `QuotientGroup.leibman_qualitative_criterion`,
  `QuotientGroup.weyl_torus_dichotomy`,
  `QuotientGroup.weyl_torus_equidistributed_iff`,
  `QuotientGroup.weyl_circle_equidistributed_iff`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Topology

namespace QuotientGroup

/-! ### Section 1: Equidistribution Dichotomy and Leibman Criterion Predicates -/

section Predicates

/-- Quantitative single-scale polynomial orbit dichotomy at Malcev complexity $Q$ and exponent
$A$: for every $\delta \in (0, 1/2)$, $N \ge 1$, and $g \in \mathrm{poly}(\mathbb{Z}, F)$, either
$(g(n)\Gamma)_{n=1}^N$ is $\delta$-equidistributed in $(G/\Gamma, \mu)$ or there exists a
horizontal character $\eta : G \to \mathbb{R}/\mathbb{Z}$ with
$0 < \|\eta\|_{\mathcal{X}} \le (Q/\delta)^A$ and
$\|\eta \circ g\|_{C^\infty[N]} \le (Q/\delta)^A$. -/
def HasSingleScaleOrbitDichotomy {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ))
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (Q A : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → G,
    Group.IsPolySeq F g →
    IsQuantitativelyEquidistributed Γ μ δ N g ∨
      ∃ η : G → AddCircle (1 : ℝ),
        IsHorizontalCharacter Γ η ∧
          0 < malcevCharModulus X η ∧
          (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A ∧
          AddCircle.smoothnessNorm s N (η ∘ g) ≤ (Q / δ) ^ A

lemma hasSingleScaleOrbitDichotomy_def {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ))
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (Q A : ℝ) :
    HasSingleScaleOrbitDichotomy s F Γ μ X Q A =
      (∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → G,
        Group.IsPolySeq F g →
        IsQuantitativelyEquidistributed Γ μ δ N g ∨
          ∃ η : G → AddCircle (1 : ℝ),
            IsHorizontalCharacter Γ η ∧
              0 < malcevCharModulus X η ∧
              (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A ∧
              AddCircle.smoothnessNorm s N (η ∘ g) ≤ (Q / δ) ^ A) :=
  rfl

@[simp, grind =]
theorem hasSingleScaleOrbitDichotomy_iff {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ))
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (Q A : ℝ) :
    HasSingleScaleOrbitDichotomy s F Γ μ X Q A ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → G,
        Group.IsPolySeq F g →
        IsQuantitativelyEquidistributed Γ μ δ N g ∨
          ∃ η : G → AddCircle (1 : ℝ),
            IsHorizontalCharacter Γ η ∧
              0 < malcevCharModulus X η ∧
              (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A ∧
              AddCircle.smoothnessNorm s N (η ∘ g) ≤ (Q / δ) ^ A :=
  Iff.rfl

/-- Qualitative Leibman equidistribution criterion on $(G/\Gamma, F, \mu)$: an infinite
polynomial orbit $(g(n)\Gamma)_{n \ge 1}$ with $g \in \mathrm{poly}(\mathbb{Z}, F)$ is
equidistributed in $(G/\Gamma, \mu)$ iff for every nontrivial horizontal character
$\eta : G \to \mathbb{R}/\mathbb{Z}$, $(\eta \circ g)(n) = \sum_{j=0}^s \binom{n}{j} \alpha_j$
admits a degree-$s$ binomial expansion with at least one irrational coefficient $\alpha_j$
($1 \le j \le s$). -/
def HasQualitativeLeibmanCriterion {G : Type*} [Group G] [TopologicalSpace G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ)) : Prop :=
  ∀ g : ℤ → G, Group.IsPolySeq F g →
    (IsQualitativelyEquidistributed Γ μ g ↔
      ∀ η : G → AddCircle (1 : ℝ), IsHorizontalCharacter Γ η → η ≠ 0 →
        ∃ α : ℕ → AddCircle (1 : ℝ), η ∘ g = AddCircle.binomPoly s α ∧
          ∃ j ∈ Finset.Icc 1 s, AddCircle.IsIrrational (α j))

lemma hasQualitativeLeibmanCriterion_def {G : Type*} [Group G] [TopologicalSpace G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ)) :
    HasQualitativeLeibmanCriterion s F Γ μ =
      (∀ g : ℤ → G, Group.IsPolySeq F g →
        (IsQualitativelyEquidistributed Γ μ g ↔
          ∀ η : G → AddCircle (1 : ℝ), IsHorizontalCharacter Γ η → η ≠ 0 →
            ∃ α : ℕ → AddCircle (1 : ℝ), η ∘ g = AddCircle.binomPoly s α ∧
              ∃ j ∈ Finset.Icc 1 s, AddCircle.IsIrrational (α j))) :=
  rfl

@[simp, grind =]
theorem hasQualitativeLeibmanCriterion_iff {G : Type*} [Group G] [TopologicalSpace G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ)) :
    HasQualitativeLeibmanCriterion s F Γ μ ↔
      ∀ g : ℤ → G, Group.IsPolySeq F g →
        (IsQualitativelyEquidistributed Γ μ g ↔
          ∀ η : G → AddCircle (1 : ℝ), IsHorizontalCharacter Γ η → η ≠ 0 →
            ∃ α : ℕ → AddCircle (1 : ℝ), η ∘ g = AddCircle.binomPoly s α ∧
              ∃ j ∈ Finset.Icc 1 s, AddCircle.IsIrrational (α j)) :=
  Iff.rfl

/-- Uniform quantitative single-scale dichotomy and qualitative Leibman criterion at exponent $A$
across all $d$-dimensional, $s$-step filtered Malcev nilmanifolds of bounded complexity. -/
def HasUniformEquidistributionExponent (s d : ℕ) (A : ℝ) : Prop :=
  ∀ (Q : ℝ) (G : Type) [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (F : ℕ → Subgroup G) (Γ : Subgroup G)
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)),
    HasMalcevComplexityAtMost s F Γ X Q →
    HasSingleScaleOrbitDichotomy s F Γ μ X Q A ∧
      HasQualitativeLeibmanCriterion s F Γ μ

lemma hasUniformEquidistributionExponent_def (s d : ℕ) (A : ℝ) :
    HasUniformEquidistributionExponent s d A =
      (∀ (Q : ℝ) (G : Type) [Group G] [MetricSpace G]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
        (F : ℕ → Subgroup G) (Γ : Subgroup G)
        [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
        (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)),
        HasMalcevComplexityAtMost s F Γ X Q →
        HasSingleScaleOrbitDichotomy s F Γ μ X Q A ∧
          HasQualitativeLeibmanCriterion s F Γ μ) :=
  rfl

@[grind =]
theorem hasUniformEquidistributionExponent_iff (s d : ℕ) (A : ℝ) :
    HasUniformEquidistributionExponent s d A ↔
      ∀ (Q : ℝ) (G : Type) [Group G] [MetricSpace G]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
        (F : ℕ → Subgroup G) (Γ : Subgroup G)
        [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
        (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)),
        HasMalcevComplexityAtMost s F Γ X Q →
        HasSingleScaleOrbitDichotomy s F Γ μ X Q A ∧
          HasQualitativeLeibmanCriterion s F Γ μ :=
  Iff.rfl

/-- Quantitative single-scale dichotomy projection from `HasUniformEquidistributionExponent`. -/
theorem HasUniformEquidistributionExponent.hasSingleScaleOrbitDichotomy {s d : ℕ} {A Q : ℝ}
    {G : Type} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {μ : Measure (G ⧸ Γ)} [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hA : HasUniformEquidistributionExponent s d A)
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q) :
    HasSingleScaleOrbitDichotomy s F Γ μ X Q A :=
  (hA Q G F Γ μ X hcomp).1

/-- Qualitative Leibman criterion projection from `HasUniformEquidistributionExponent`. -/
theorem HasUniformEquidistributionExponent.hasQualitativeLeibmanCriterion {s d : ℕ} {A Q : ℝ}
    {G : Type} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {μ : Measure (G ⧸ Γ)} [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hA : HasUniformEquidistributionExponent s d A)
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q) :
    HasQualitativeLeibmanCriterion s F Γ μ :=
  (hA Q G F Γ μ X hcomp).2

/-- A Euclidean horizontal character `euclideanHorizChar d k` vanishes iff its integer frequency
vector $k \in \mathbb{Z}^d$ is zero. -/
@[simp]
theorem euclideanHorizChar_eq_zero_iff {d : ℕ} {k : Fin d → ℤ} :
    euclideanHorizChar d k = 0 ↔ k = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · exact eq_of_isMalcevCharFreq (X := euclideanMalcevBasis d) (η := euclideanHorizChar d k)
      (fun _ ↦ by simp) (fun _ ↦ by rw [h0]; simp)
  · rintro rfl; ext g; simp

end Predicates

/-! ### Section 2: Green–Tao Nilmanifold Equidistribution and Leibman's Criterion -/

section MainTheorem

/-- **Green–Tao Quantitative Nilmanifold Equidistribution and Leibman Criterion**: for every
step $s \ge 1$ and dimension $d \ge 1$, there exists a uniform exponent $A \ge 1$ depending only
on $(s, d)$ such that every $d$-dimensional, $s$-step filtered Malcev nilmanifold
$(G/\Gamma, F, \mathcal{X})$ of complexity at most $Q \ge 2$ satisfies both the quantitative
single-scale orbit dichotomy `HasSingleScaleOrbitDichotomy` at exponent $A$ and Leibman's
qualitative equidistribution criterion `HasQualitativeLeibmanCriterion`
(Green and Tao, *Ann. of Math.* **175**(2) (2012), 465–540, Thm. 1.16 & Thm. 2.9;
Leibman, *Ergodic Theory Dynam. Systems* **25** (2005), 201–213). -/
theorem green_tao_nilmanifold_equidistribution {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ A : ℝ, 1 ≤ A ∧ HasUniformEquidistributionExponent s d A := by
  obtain ⟨A, hA1, hA⟩ := exists_singleScale_dichotomy_exponent hs hd
  exact ⟨A, hA1, fun Q G _ _ _ _ F Γ _ _ μ _ _ X hcomp ↦
    ⟨hA Q G F Γ μ X hcomp, fun g hg ↦
      qualitative_leibman_of_singleScale_dichotomy hcomp (hA Q G F Γ μ X hcomp) hg⟩⟩

end MainTheorem

/-! ### Section 3: Unconditional standard Lean axioms One-Dimensional Base Cases and Witnesses
-/

section OneDimMalcev
variable {G : Type*} [Group G] [MetricSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) G] [LieGroup (𝓡 1) ∞ G]

section Helpers
variable {s : ℕ} {F : ℕ → Subgroup G} {Γ : Subgroup G}
  {X : Module.Basis (Fin 1) ℝ (LeftInvariantDerivation (𝓡 1) G)}

private noncomputable def oneDimExp
    (X : Module.Basis (Fin 1) ℝ (LeftInvariantDerivation (𝓡 1) G)) (t : ℝ) : G :=
  lieExp (I := 𝓡 1) (t • X 0)

private lemma oneDimExp_eq_malcevCoordInv (t : ℝ) :
    oneDimExp X t = malcevCoordInv X (fun _ ↦ t) := by simp [oneDimExp, malcevCoordInv_def]

private noncomputable def oneDimPsi (hX : IsAdaptedMalcevBasis s F Γ X) (g : G) : ℝ :=
  (Equiv.ofBijective (malcevCoordInv X) hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm g 0

private lemma oneDimPsi_malcevCoordInv (hX : IsAdaptedMalcevBasis s F Γ X) (t : Fin 1 → ℝ) :
    oneDimPsi hX (malcevCoordInv X t) = t 0 :=
  congrFun ((Equiv.ofBijective _ hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm_apply_apply t) 0

private lemma oneDimPsi_oneDimExp (hX : IsAdaptedMalcevBasis s F Γ X) (t : ℝ) :
    oneDimPsi hX (oneDimExp X t) = t := by
  rw [oneDimExp_eq_malcevCoordInv, oneDimPsi_malcevCoordInv hX]

private lemma oneDimExp_oneDimPsi (hX : IsAdaptedMalcevBasis s F Γ X) (g : G) :
    oneDimExp X (oneDimPsi hX g) = g := by
  rw [oneDimExp_eq_malcevCoordInv, show (fun _ : Fin 1 ↦ oneDimPsi hX g) =
    (Equiv.ofBijective _ hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm g from
      funext fun i ↦ by fin_cases i; rfl]
  exact (Equiv.ofBijective _ hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1).apply_symm_apply g

private lemma oneDimPsi_mul (hX : IsAdaptedMalcevBasis s F Γ X) (x y : G) :
    oneDimPsi hX (x * y) = oneDimPsi hX x + oneDimPsi hX y := by
  conv_lhs => rw [← oneDimExp_oneDimPsi hX x, ← oneDimExp_oneDimPsi hX y,
    oneDimExp, oneDimExp, ← lieExp_add_smul (I := 𝓡 1) (X 0), ← oneDimExp]
  exact oneDimPsi_oneDimExp hX _

private lemma oneDimPsi_inv (hX : IsAdaptedMalcevBasis s F Γ X) (x : G) :
    oneDimPsi hX x⁻¹ = -oneDimPsi hX x := by
  have h0 : oneDimPsi hX (x * x⁻¹) = 0 := by
    rw [mul_inv_cancel, show (1 : G) = oneDimExp X 0 by simp [oneDimExp], oneDimPsi_oneDimExp hX]
  linarith [oneDimPsi_mul hX x x⁻¹]

private lemma continuous_oneDimPsi (hX : IsAdaptedMalcevBasis s F Γ X) :
    Continuous (oneDimPsi hX) := by
  have _ : IsMulCommutative G := ⟨⟨fun x y ↦ by
    rw [← oneDimExp_oneDimPsi hX (x * y), ← oneDimExp_oneDimPsi hX (y * x),
      oneDimPsi_mul hX, oneDimPsi_mul hX, add_comm]⟩⟩
  have hbij := hX.2.2.2.2.2.2.2.2.2.2.2.2.1
  let eExp := Equiv.ofBijective (lieExp (I := 𝓡 1) (G := G)) hbij
  have hcont_symm : Continuous eExp.symm := continuous_def.mpr fun U hU ↦ by
    rw [show eExp.symm ⁻¹' U = lieExp (I := 𝓡 1) '' U from Set.ext fun g ↦
      ⟨fun h ↦ ⟨eExp.symm g, h, eExp.apply_symm_apply g⟩, fun ⟨x, hx, hxg⟩ ↦ by
        simp only [Set.mem_preimage]
        rwa [show eExp.symm g = x from by rw [← hxg]; exact eExp.symm_apply_apply x]⟩]
    exact TauCeti.isOpenMap_lieExp U hU
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 1) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  refine ((X.coord 0).continuous_of_finiteDimensional.comp hcont_symm).congr fun g ↦ ?_
  have hg : eExp.symm g = oneDimPsi hX g • X 0 := hbij.1 <| by
    rw [show lieExp (I := 𝓡 1) (eExp.symm g) = g from eExp.apply_symm_apply g]
    exact (oneDimExp_oneDimPsi hX g).symm
  simp [hg]

private lemma mk_oneDimExp_add_int (hX : IsAdaptedMalcevBasis s F Γ X) (t : ℝ) (z : ℤ) :
    (QuotientGroup.mk (s := Γ) (oneDimExp X (t + (z : ℝ)))) =
      QuotientGroup.mk (oneDimExp X t) := by
  rw [oneDimExp, oneDimExp, lieExp_add_smul, QuotientGroup.eq]
  have hmem : lieExp (I := 𝓡 1) ((z : ℝ) • X 0) ∈ (Γ : Set G) := by
    rw [show lieExp (I := 𝓡 1) ((z : ℝ) • X 0) = malcevCoordInv X (fun _ ↦ (z : ℝ)) from
      oneDimExp_eq_malcevCoordInv _, hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ⟨_, ⟨fun _ ↦ z, rfl⟩, rfl⟩
  simpa [mul_assoc] using Γ.inv_mem hmem

private noncomputable def oneDimHorizChar (hX : IsAdaptedMalcevBasis s F Γ X) (k : ℤ) (g : G) :
    AddCircle (1 : ℝ) := QuotientAddGroup.mk ((k : ℝ) * oneDimPsi hX g)

private lemma isMalcevCharFreq_oneDimHorizChar (hX : IsAdaptedMalcevBasis s F Γ X) (k : ℤ) :
    IsMalcevCharFreq X (oneDimHorizChar hX k) (fun _ ↦ k) := fun _ ↦ by
  simp [oneDimHorizChar, oneDimPsi_malcevCoordInv hX]

private lemma isHorizontalCharacter_oneDimHorizChar (hX : IsAdaptedMalcevBasis s F Γ X) (k : ℤ) :
    IsHorizontalCharacter Γ (oneDimHorizChar hX k) := by
  refine ⟨continuous_quotient_mk'.comp (continuous_const.mul (continuous_oneDimPsi hX)),
    fun _ _ ↦ by simp [oneDimHorizChar, oneDimPsi_mul hX, mul_add, QuotientAddGroup.mk_add],
    fun γ hγ ↦ ?_⟩
  rw [← SetLike.mem_coe, hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hγ
  obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := hγ
  rw [oneDimHorizChar, oneDimPsi_malcevCoordInv hX, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff]
  exact ⟨k * m 0, by simp [zsmul_eq_mul]⟩

private lemma exists_linear_oneDimExp_of_poly (hX : IsAdaptedMalcevBasis 1 F Γ X)
    {g : ℤ → G} (hg : Group.IsPolySeq F g) :
    ∃ α₀ α₁ : ℝ, ∀ n : ℤ, g n = oneDimExp X (α₀ + (n : ℝ) * α₁) := by
  have hstep (n : ℤ) :
      oneDimPsi hX (g (n + 2)) - 2 * oneDimPsi hX (g (n + 1)) + oneDimPsi hX (g n) = 0 := by
    have hmem := (Group.isPolySeq_iff F g).mp hg [1, 1] n
    rw [List.length_cons, List.length_singleton,
      (Group.hasFiltrationDegree_iff F 1).mp hX.2.2.2.2.2.1, Subgroup.mem_bot] at hmem
    have h0 : oneDimPsi hX (Group.iterDiscreteMulDeriv [1, 1] g n) = 0 := by
      rw [hmem, show (1 : G) = oneDimExp X 0 by simp [oneDimExp], oneDimPsi_oneDimExp hX]
    simp only [Group.iterDiscreteMulDeriv_cons, Group.iterDiscreteMulDeriv_nil,
      Group.discreteMulDeriv_apply, oneDimPsi_mul hX, oneDimPsi_inv hX] at h0
    rw [show n + 1 + 1 = n + 2 by ring] at h0; linarith
  set α₀ := oneDimPsi hX (g 0); set α₁ := oneDimPsi hX (g 1) - oneDimPsi hX (g 0)
  have hlin (n : ℤ) : oneDimPsi hX (g n) = α₀ + (n : ℝ) * α₁ ∧
      oneDimPsi hX (g (n + 1)) = α₀ + ((n : ℝ) + 1) * α₁ := by
    refine Int.induction_on n (by simp [α₀, α₁]) (fun k ih ↦ ?_) (fun k ih ↦ ?_)
    · have hs := hstep (k : ℤ); rw [show (k : ℤ) + 2 = (k : ℤ) + 1 + 1 by ring] at hs
      push_cast at ih ⊢; exact ⟨ih.2, by linarith⟩
    · have hs := hstep (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 by ring,
        show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hs
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring]
      push_cast at ih ⊢; exact ⟨by linarith, by linarith⟩
  exact ⟨α₀, α₁, fun n ↦ by rw [← (hlin n).1, oneDimExp_oneDimPsi hX]⟩

private lemma oneDimHorizChar_comp_linear (hX : IsAdaptedMalcevBasis s F Γ X)
    (k : ℤ) (α₀ α₁ : ℝ) :
    oneDimHorizChar hX k ∘ (fun n : ℤ ↦ oneDimExp X (α₀ + (n : ℝ) * α₁)) =
      AddCircle.binomPoly 1 (fun j ↦
        if j = 0 then (((k : ℝ) * α₀ : ℝ) : AddCircle (1 : ℝ))
        else (((k : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ))) := by
  funext n
  simp only [Function.comp_apply, oneDimHorizChar, oneDimPsi_oneDimExp hX, AddCircle.binomPoly_def,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, ↓reduceIte, Nat.one_ne_zero,
    Ring.choose_zero_right, one_smul, Ring.choose_one_right, ← QuotientAddGroup.mk_zsmul,
    zsmul_eq_mul, ← QuotientAddGroup.mk_add]
  congr 1; ring

private lemma sum_range_mul (k P : ℕ) (g : ℕ → ℂ) :
    ∑ i ∈ Finset.range (k * P), g i =
      ∑ b ∈ Finset.range k, ∑ j ∈ Finset.range P, g (b * P + j) :=
  Nat.rec (by simp) (fun _ ih ↦ by
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]) k

private lemma norm_pos_step_block_avg_sub_integral_le
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {μ : Measure (G ⧸ Γ)}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    (hX : IsAdaptedMalcevBasis s F Γ X) {r B : ℝ} (hr0 : 0 < r) (hr_half : r ≤ 1 / 2)
    {Φ : G ⧸ Γ → ℂ} (hΦ_cont : Continuous Φ)
    (hosc : ∀ a b : ℝ, ∀ z : ℤ, |a - b - (z : ℝ)| ≤ r →
      ‖Φ (QuotientGroup.mk (oneDimExp X a)) - Φ (QuotientGroup.mk (oneDimExp X b))‖ ≤ B)
    (y₀ : ℝ) :
    ‖(⌊1 / r⌋₊ : ℂ)⁻¹ * (∑ m : Fin ⌊1 / r⌋₊,
        Φ (QuotientGroup.mk (oneDimExp X (y₀ + (m.val : ℝ) * r)))) -
      ∫ u, Φ u ∂μ‖ ≤ B := by
  set L := ⌊1 / r⌋₊
  have hL2 : 2 ≤ L := Nat.le_floor ((le_div_iff₀ hr0).mpr (by norm_num; linarith))
  have _ : NeZero L := ⟨by omega⟩
  have hLr_le : (L : ℝ) * r ≤ 1 := (le_div_iff₀ hr0).mp (Nat.floor_le (by positivity))
  have hLr_gt : 1 - r < (L : ℝ) * r := by
    linarith [(div_lt_iff₀ hr0).mp (Nat.lt_floor_add_one (1 / r))]
  let pt (m : Fin L) : G := oneDimExp X (y₀ + (m.val : ℝ) * r)
  have hpt (u : G ⧸ Γ) :
      ‖(L : ℂ)⁻¹ * ∑ m : Fin L, Φ (pt m • u) -
        (L : ℂ)⁻¹ * ∑ m : Fin L, Φ (QuotientGroup.mk (pt m))‖ ≤ B := by
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective u
    set y := oneDimPsi hX g₀; set t := Int.fract y
    have hy_eq : y = t + (⌊y⌋ : ℝ) := by dsimp only [t, Int.fract]; ring
    have ht0 := Int.fract_nonneg y; have ht1 := Int.fract_lt_one y
    simp_rw [show ∀ m : Fin L, pt m • (QuotientGroup.mk (s := Γ) g₀) =
        QuotientGroup.mk (oneDimExp X (y₀ + (m.val : ℝ) * r + y)) from fun m ↦ by
      change QuotientGroup.mk (pt m * g₀) = _; dsimp only [pt]
      rw [← oneDimExp_oneDimPsi hX g₀, oneDimExp, oneDimExp, oneDimExp, ← lieExp_add_smul]]
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin L ≃ Fin L, ∀ m : Fin L,
        ‖Φ (QuotientGroup.mk (oneDimExp X (y₀ + (m.val : ℝ) * r + y))) -
          Φ (QuotientGroup.mk (pt (σ m)))‖ ≤ B := by
      by_cases htl : t < (L : ℝ) * r
      · set k := ⌊t / r⌋₊
        have hk_le : (k : ℝ) * r ≤ t := (le_div_iff₀ hr0).mp (Nat.floor_le (by positivity))
        have hk_gt : t < ((k : ℝ) + 1) * r :=
          (div_lt_iff₀ hr0).mp (Nat.lt_floor_add_one (t / r))
        have hkL : k < L := by exact_mod_cast (by nlinarith : (k : ℝ) < L)
        refine ⟨Equiv.addRight ⟨k, hkL⟩, fun m ↦ ?_⟩
        dsimp only [pt]; simp only [Equiv.coe_addRight, Fin.val_add]
        by_cases hmk : m.val + k < L
        · rw [Nat.mod_eq_of_lt hmk, Nat.cast_add]
          exact hosc _ _ ⌊y⌋ (abs_le.mpr ⟨by linarith, by linarith⟩)
        · push Not at hmk
          rw [show (m.val + k) % L = m.val + k - L by
            conv_lhs => rw [show m.val + k = L + (m.val + k - L) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)], Nat.cast_sub hmk, Nat.cast_add]
          exact hosc _ _ (⌊y⌋ + 1)
            (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      · push Not at htl; exact ⟨Equiv.refl _, fun _ ↦ hosc _ _ (⌊y⌋ + 1) (by
          simp only [Equiv.refl_apply]; push_cast
          exact abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    rw [← Equiv.sum_comp σ fun m : Fin L ↦ Φ (QuotientGroup.mk (pt m)),
      ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    exact ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hσ m) (by positivity))).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul];
          field_simp [(by positivity : (L : ℝ) ≠ 0)])
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 1) ∞
  have _ : Γ.IsNilmanifoldLattice s := hX.2.2.2.2.2.2.2.1
  have _ : CompactSpace (G ⧸ Γ) :=
    (_root_.Subgroup.IsUniformLattice.t2Space_and_compactSpace_quotient Γ).2
  have hint_shift (τ : G) : Integrable (fun u ↦ Φ (τ • u)) μ :=
    (hΦ_cont.comp (Homeomorph.smul τ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_step (τ : G) : ∫ u, Φ (τ • u) ∂μ = ∫ u, Φ u ∂μ :=
    (measurePreserving_smul τ μ).integral_comp (Homeomorph.smul τ).measurableEmbedding Φ
  set avg₀ : ℂ := (L : ℂ)⁻¹ * ∑ m : Fin L, Φ (QuotientGroup.mk (pt m))
  have hint_avg :
      ∫ u, ((L : ℂ)⁻¹ * ∑ m : Fin L, Φ (pt m • u)) ∂μ = ∫ u, Φ u ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ hint_shift _]
    simp only [hint_step, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  rw [show avg₀ - ∫ u, Φ u ∂μ =
      ∫ u, (avg₀ - (L : ℂ)⁻¹ * ∑ m : Fin L, Φ (pt m • u)) ∂μ by
    rw [integral_sub (integrable_const _)
      ((integrable_finsetSum _ fun _ _ ↦ hint_shift _).const_mul _),
      integral_const, hint_avg]; simp [Measure.real]]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B)
      (ae_of_all _ fun u ↦ by dsimp only; rw [norm_sub_rev]; exact hpt u)).trans_eq
      (by rw [integral_const]; simp [Measure.real])

private lemma norm_arith_prog_avg_sub_integral_le
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {μ : Measure (G ⧸ Γ)}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    (hX : IsAdaptedMalcevBasis s F Γ X) {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {r B M_Φ α₀ α₁ : ℝ} {m₀ : ℤ} {ε : ℝ} (hr0 : 0 < r) (hr_half : r ≤ 1 / 2)
    (hstep : (q : ℝ) * α₁ - (m₀ : ℝ) = ε * r) (hε : ε = 1 ∨ ε = -1)
    {Φ : G ⧸ Γ → ℂ} (hΦ_cont : Continuous Φ) (hB : 0 ≤ B)
    (hbound : ∀ u, ‖Φ u‖ ≤ M_Φ)
    (hosc : ∀ a b : ℝ, ∀ z : ℤ, |a - b - (z : ℝ)| ≤ r →
      ‖Φ (QuotientGroup.mk (oneDimExp X a)) - Φ (QuotientGroup.mk (oneDimExp X b))‖ ≤ B) :
    ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        Φ (QuotientGroup.mk (oneDimExp X (α₀ + ((n : ℤ) : ℝ) * α₁)))) -
      ∫ u, Φ u ∂μ‖ ≤ B + (2 * (q : ℝ) * (⌊1 / r⌋₊ : ℝ) / (N : ℝ)) * M_Φ := by
  set L := ⌊1 / r⌋₊
  have hL2 : 2 ≤ L := Nat.le_floor ((le_div_iff₀ hr0).mpr (by norm_num; linarith))
  have hL_pos : (0 : ℝ) < L := by positivity
  have hN_pos : (0 : ℝ) < N := by positivity
  have hMF_nn : 0 ≤ M_Φ := (norm_nonneg _).trans (hbound (QuotientGroup.mk 1))
  let pt (x : ℝ) : G ⧸ Γ := QuotientGroup.mk (oneDimExp X x)
  set c_int : ℂ := ∫ u, Φ u ∂μ
  have hc_le : ‖c_int‖ ≤ M_Φ := (norm_integral_le_integral_norm Φ).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const M_Φ)
      (ae_of_all _ hbound)).trans (by rw [integral_const]; simp [Measure.real]))
  let f (i : ℕ) : ℂ := Φ (pt (α₀ + ((i + 1 : ℕ) : ℝ) * α₁)) - c_int
  have hf_le (i : ℕ) : ‖f i‖ ≤ 2 * M_Φ :=
    (norm_sub_le _ _).trans
      (by linarith [hbound (pt (α₀ + ((i + 1 : ℕ) : ℝ) * α₁)), hc_le])
  have hIcc :
      ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Φ (pt (α₀ + ((n : ℤ) : ℝ) * α₁))) -
        c_int = (N : ℂ)⁻¹ * ∑ i ∈ Finset.range N, f i := by
    rw [show ∑ n ∈ Finset.Icc 1 N, Φ (pt (α₀ + ((n : ℤ) : ℝ) * α₁)) =
        ∑ i ∈ Finset.range N, Φ (pt (α₀ + ((i + 1 : ℕ) : ℝ) * α₁)) by
      rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm 1 i, Int.cast_natCast]]
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  set P := L * q; set K := N / P; have hKP_le : K * P ≤ N := Nat.div_mul_le_self N P
  have hblock (b : ℕ) : ‖∑ j ∈ Finset.range P, f (b * P + j)‖ ≤ (P : ℝ) * B := by
    rw [sum_range_mul L q (fun j ↦ f (b * P + j)), Finset.sum_comm]
    have hrem (rem : ℕ) :
        ‖∑ m ∈ Finset.range L, f (b * P + (m * q + rem))‖ ≤ (L : ℝ) * B := by
      let x₀ : ℝ := α₀ + ((b * P + rem + 1 : ℕ) : ℝ) * α₁
      rw [show ∑ m ∈ Finset.range L, f (b * P + (m * q + rem)) =
          ∑ m : Fin L, (Φ (pt (x₀ + (m.val : ℝ) * (ε * r))) - c_int) by
        rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [f, pt]; congr 1
        rw [show α₀ + ((b * P + (m.val * q + rem) + 1 : ℕ) : ℝ) * α₁ =
            (x₀ + (m.val : ℝ) * (ε * r)) + (((m.val : ℤ) * m₀ : ℤ) : ℝ) by
            dsimp only [x₀]; push_cast; linear_combination (m.val : ℝ) * hstep,
          mk_oneDimExp_add_int hX]]
      have havg :
          ‖(L : ℂ)⁻¹ * (∑ m : Fin L, Φ (pt (x₀ + (m.val : ℝ) * (ε * r)))) -
            c_int‖ ≤ B := by
        rcases hε with rfl | rfl
        · simpa [one_mul, L, c_int, pt] using
            norm_pos_step_block_avg_sub_integral_le hX hr0 hr_half hΦ_cont hosc x₀
        · rw [show (∑ m : Fin L, Φ (pt (x₀ + (m.val : ℝ) * (-1 * r)))) =
              ∑ m : Fin L, Φ (pt ((x₀ - ((L - 1 : ℕ) : ℝ) * r) + (m.val : ℝ) * r)) from
            Fintype.sum_equiv Fin.revPerm _ _ fun m ↦ by
              dsimp only [pt]; congr 3; simp only [Fin.revPerm_apply, Fin.val_rev]
              rw [Nat.cast_sub m.isLt, Nat.succ_eq_add_one, Nat.cast_add,
                Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]; ring]
          exact norm_pos_step_block_avg_sub_integral_le hX hr0 hr_half hΦ_cont hosc _
      rw [show (L : ℂ)⁻¹ * (∑ m : Fin L, Φ (pt (x₀ + (m.val : ℝ) * (ε * r)))) - c_int =
          (L : ℂ)⁻¹ * ∑ m : Fin L, (Φ (pt (x₀ + (m.val : ℝ) * (ε * r))) - c_int) by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul],
        norm_mul, norm_inv, Complex.norm_natCast] at havg
      exact (inv_mul_le_iff₀ hL_pos).mp havg
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun rem _ ↦ hrem rem).trans_eq
      (by simp [P]; ring))
  have hmain : ‖∑ i ∈ Finset.range (K * P), f i‖ ≤ (N : ℝ) * B := by
    rw [sum_range_mul K P f]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun b _ ↦ hblock b).trans <|
      (by simp; ring : ∑ _ ∈ Finset.range K, (P : ℝ) * B = ((K * P : ℕ) : ℝ) * B).trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hKP_le) hB)
  have htail : ‖∑ i ∈ Finset.Ico (K * P) N, f i‖ ≤ 2 * (P : ℝ) * M_Φ := by
    have hcard : (Finset.Ico (K * P) N).card ≤ P := by
      rw [Nat.card_Ico]; have := Nat.mod_add_div N P; rw [mul_comm P K] at this
      have := Nat.mod_lt N (by positivity : 0 < P); omega
    have hc : ((Finset.Ico (K * P) N).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hcard
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hf_le i).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul]; nlinarith))
  rw [show ((N : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, Φ (pt (α₀ + ((n : ℤ) : ℝ) * α₁))) - c_int =
      (N : ℂ)⁻¹ * ((∑ i ∈ Finset.range (K * P), f i) +
        ∑ i ∈ Finset.Ico (K * P) N, f i) by
    rw [hIcc, Finset.sum_range_add_sum_Ico f hKP_le], norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hmain htail))
    (by positivity)).trans_eq (by dsimp only [P]; push_cast; field_simp [hN_pos.ne'])

end Helpers

/-- **Quantitative Single-Scale Orbit Dichotomy on $1$-Dimensional Malcev Nilmanifolds**:
every $g \in \mathrm{poly}(\mathbb{Z}, F)$ on a $1$-dimensional, $1$-step Malcev nilmanifold of
complexity $\le Q$ is either $\delta$-equidistributed on $[N]$ or obstructed by a horizontal
character of modulus and $C^\infty[N]$-smoothness at most $(Q/\delta)^3$. -/
theorem one_dim_orbit_dichotomy {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin 1) ℝ (LeftInvariantDerivation (𝓡 1) G)} {Q : ℝ}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {μ : Measure (G ⧸ Γ)}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    (hcomp : HasMalcevComplexityAtMost 1 F Γ X Q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) {N : ℕ} (hN : 1 ≤ N)
    {g : ℤ → G} (hg : Group.IsPolySeq F g) :
    IsQuantitativelyEquidistributed Γ μ δ N g ∨
      ∃ η : G → AddCircle (1 : ℝ),
        IsHorizontalCharacter Γ η ∧ 0 < malcevCharModulus X η ∧
          (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ (3 : ℝ) ∧
          AddCircle.smoothnessNorm 1 N (η ∘ g) ≤ (Q / δ) ^ (3 : ℝ) := by
  have hX := hcomp.1; have hQ2 : 2 ≤ Q := hcomp.2.1
  have hinv := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlip1 := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 1) ∞
  have _ : Γ.IsNilmanifoldLattice 1 := hX.2.2.2.2.2.2.2.1
  have
    hΓ_closed
    : IsClosed
      (Γ : Set G) := _root_.Subgroup.IsUniformLattice.isClosed Γ
  obtain ⟨α₀, α₁, hg_eq⟩ := exists_linear_oneDimExp_of_poly hX hg
  set P : ℕ := ⌊2 / δ⌋₊ + 1
  have hP_gt : 2 / δ < (P : ℝ) := by dsimp only [P]; push_cast; exact Nat.lt_floor_add_one _
  have hP_lt_3 : (P : ℝ) < 3 / δ := by
    have h1 : 1 < 1 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
    have hP_le : (P : ℝ) ≤ 2 / δ + 1 := by
      dsimp only [P]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2 / δ)]
    linarith [show 2 / δ + 1 / δ = 3 / δ by ring]
  have hQδ_gt4 : 4 < Q / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hpow3 : (Q / δ) ^ (3 : ℝ) = (Q / δ) ^ (3 : ℕ) := Real.rpow_natCast (Q / δ) 3
  obtain ⟨q, hq1, hqP, hr_le_P⟩ := AddCircle.dirichlet_approx α₁ (by omega : 1 ≤ P)
  set r : ℝ := ‖(QuotientAddGroup.mk ((q : ℝ) * α₁) : AddCircle (1 : ℝ))‖
  have hr_lt_half_δ : r < δ / 2 := hr_le_P.trans_lt <|
    (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr
      (by linarith [(div_lt_iff₀ hδ0).mp hP_gt])
  by_cases hsmall : (N : ℝ) * r ≤ (Q / δ) ^ (3 : ℝ)
  · refine Or.inr ⟨oneDimHorizChar hX (q : ℤ),
      isHorizontalCharacter_oneDimHorizChar hX (q : ℤ), ?_, ?_, ?_⟩
    · rw [malcevCharModulus_of_isMalcevCharFreq (isMalcevCharFreq_oneDimHorizChar hX q)]
      simp; omega
    · rw [malcevCharModulus_of_isMalcevCharFreq (isMalcevCharFreq_oneDimHorizChar hX q), hpow3]
      simp only [Finset.sup_const Finset.univ_nonempty, Int.natAbs_natCast]
      have hq_lt : (q : ℝ) < 3 / δ := (Nat.cast_le.mpr hqP).trans_lt hP_lt_3
      have hcube : 3 / δ ≤ (Q / δ) ^ (3 : ℕ) := (div_le_iff₀ hδ0).mpr <|
        ((by linarith : (3 : ℝ) ≤ Q * 4 * 4).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hQδ_gt4.le (by linarith)) hQδ_gt4.le
          (by positivity) (by nlinarith))).trans_eq (by field_simp [hδ0.ne'])
      linarith
    · rw [show g = fun n : ℤ ↦ oneDimExp X (α₀ + (n : ℝ) * α₁) from funext hg_eq,
        oneDimHorizChar_comp_linear hX (q : ℤ) α₀ α₁, AddCircle.smoothnessNorm_binomPoly]
      simp only [Finset.Icc_self, Finset.fold_singleton, Nat.one_ne_zero, ↓reduceIte, pow_one,
        Int.cast_natCast]
      exact max_le hsmall (Real.rpow_nonneg (div_nonneg (by linarith) hδ0.le) _)
  · push Not at hsmall; refine Or.inl fun Φ hΦ ↦ ?_
    have hr0 : 0 < r := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), mul_zero] at hsmall
      linarith [Real.rpow_pos_of_pos (by linarith : 0 < Q / δ) 3]
    obtain ⟨m₀, ε, hε, hstep⟩ := AddCircle.exists_int_sign_mul_norm ((q : ℝ) * α₁)
    have hosc (a b : ℝ) (z : ℤ) (hz : |a - b - (z : ℝ)| ≤ r) :
        ‖Φ (QuotientGroup.mk (oneDimExp X a)) - Φ (QuotientGroup.mk (oneDimExp X b))‖ ≤
          r * cosetLipNorm Γ Φ := by
      have hqd : cosetDist Γ (QuotientGroup.mk (oneDimExp X a))
          (QuotientGroup.mk (oneDimExp X b)) ≤ r := by
        rw [show (QuotientGroup.mk (s := Γ) (oneDimExp X a)) =
            QuotientGroup.mk (oneDimExp X (a - (z : ℝ))) by
          conv_lhs => rw [show a = (a - (z : ℝ)) + (z : ℝ) by ring]
          exact mk_oneDimExp_add_int hX _ z]
        exact (cosetDist_le_dist Γ _ _).trans ((hlip1 0 _ _).trans
          (by simpa only [show a - (z : ℝ) - b = a - b - (z : ℝ) by ring] using hz))
      rw [← dist_eq_norm]
      exact (dist_le_cosetLipNorm_mul_cosetDist hinv hΓ_closed hΦ _ _).trans
        (by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hqd (cosetLipNorm_nonneg _ _))
    simp_rw [show (fun n : ℕ ↦ Φ (QuotientGroup.mk (g (n : ℤ)))) =
        fun n : ℕ ↦ Φ (QuotientGroup.mk (oneDimExp X (α₀ + ((n : ℤ) : ℝ) * α₁))) from
      funext fun n ↦ by rw [hg_eq]]
    refine (norm_arith_prog_avg_sub_integral_le (μ := μ) hX hq1 hN hr0 (by linarith) hstep hε
      (hΦ.continuous hinv) (mul_nonneg hr0.le (cosetLipNorm_nonneg _ _))
      (norm_apply_le_cosetLipNorm Γ hΦ) hosc).trans ?_
    have htail_le : 2 * (q : ℝ) * (⌊1 / r⌋₊ : ℝ) / (N : ℝ) ≤ δ / 2 := by
      have h1r_nn : 0 ≤ 1 / r := by positivity
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
      have hq_le : (q : ℝ) ≤ 3 / δ := ((Nat.cast_le.mpr hqP).trans_lt hP_lt_3).le
      have hNr : (Q / δ) ^ (3 : ℕ) < (N : ℝ) * r := hpow3 ▸ hsmall
      have hprod : 6 / δ ≤ (δ / 2) * (Q / δ) ^ (3 : ℕ) := (div_le_iff₀ hδ0).mpr <|
        ((by nlinarith : (6 : ℝ) ≤ (Q / 2) * Q * 4).trans
          (mul_le_mul_of_nonneg_left hQδ_gt4.le (by nlinarith))).trans_eq
          (by field_simp [hδ0.ne'])
      calc 2 * (q : ℝ) * (⌊1 / r⌋₊ : ℝ)
        _ ≤ (6 / δ) * (1 / r) :=
            (mul_le_mul (mul_le_mul_of_nonneg_left hq_le zero_le_two) (Nat.floor_le h1r_nn)
              (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
        _ ≤ ((δ / 2) * (Q / δ) ^ (3 : ℕ)) * (1 / r) := mul_le_mul_of_nonneg_right hprod h1r_nn
        _ ≤ ((δ / 2) * ((N : ℝ) * r)) * (1 / r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNr.le (by positivity)) h1r_nn
        _ = δ / 2 * (N : ℝ) := by field_simp [hr0.ne']
    nlinarith [cosetLipNorm_nonneg Γ Φ]

/-- **Qualitative Leibman Equidistribution Criterion on $1$-Dimensional Malcev Nilmanifolds**:
$(g(n)\Gamma)_{n \ge 1}$ is qualitatively equidistributed in $(G/\Gamma, \mu)$ iff for every
nontrivial horizontal character $\eta$, $\eta \circ g$ is a degree-$1$ binomial phase polynomial
with irrational linear coefficient. -/
theorem one_dim_qualitative_leibman_iff {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin 1) ℝ (LeftInvariantDerivation (𝓡 1) G)}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {μ : Measure (G ⧸ Γ)}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    (hX : IsAdaptedMalcevBasis 1 F Γ X) {g : ℤ → G} (hg : Group.IsPolySeq F g) :
    IsQualitativelyEquidistributed Γ μ g ↔
      ∀ η : G → AddCircle (1 : ℝ), IsHorizontalCharacter Γ η → η ≠ 0 →
        ∃ α : ℕ → AddCircle (1 : ℝ), η ∘ g = AddCircle.binomPoly 1 α ∧
          ∃ j ∈ Finset.Icc 1 1, AddCircle.IsIrrational (α j) := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 1) ∞
  obtain ⟨α₀, α₁, hg_eq⟩ := exists_linear_oneDimExp_of_poly hX hg
  refine ⟨fun heq η hη hη_ne ↦ ?_, fun hirr ↦ ?_⟩
  · obtain ⟨κ, hκ⟩ := exists_isMalcevCharFreq_of_isHorizontalCharacter hX hη
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, η = oneDimHorizChar hX k := ⟨κ 0, funext fun x ↦ by
      conv_lhs => rw [← oneDimExp_oneDimPsi hX x, oneDimExp_eq_malcevCoordInv]
      simpa [oneDimHorizChar] using hκ (fun _ ↦ oneDimPsi hX x)⟩
    have hk0 : k ≠ 0 := by rintro rfl; exact hη_ne (funext fun x ↦ by simp [oneDimHorizChar])
    refine ⟨fun j ↦ if j = 0 then (((k : ℝ) * α₀ : ℝ) : AddCircle (1 : ℝ))
        else (((k : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ)),
      (funext hg_eq) ▸ oneDimHorizChar_comp_linear hX k α₀ α₁, 1, by simp, ?_⟩
    simp only [Nat.one_ne_zero, ↓reduceIte, AddCircle.isIrrational_mk_iff]
    by_contra hnot_irr; rw [Irrational, not_not] at hnot_irr; obtain ⟨q, hq⟩ := hnot_irr
    set m : ℤ := (q.den : ℤ) * k
    have hm0 : m ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr q.pos.ne') hk0
    let c : ℂ := 2 * Real.pi * Complex.I
    let e (t : ℝ) : ℂ := Complex.exp (c * ((m : ℂ) * (t : ℂ)))
    have he_add (t : ℝ) (z : ℤ) :
        Complex.exp (c * ((m : ℂ) * (t : ℂ) + (z : ℂ))) = e t := by
      dsimp only [e, c]
      rw [mul_add, mul_comm (2 * ↑Real.pi * Complex.I) (z : ℂ), Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hφ_rel (a b : G) (hab : QuotientGroup.leftRel Γ a b) :
        e (oneDimPsi hX a) = e (oneDimPsi hX b) := by
      have hmem : a⁻¹ * b ∈ (Γ : Set G) := (QuotientGroup.leftRel_apply).mp hab
      rw [hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hmem; obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hmem
      have h1 := oneDimPsi_mul hX a⁻¹ b
      rw [← hz, oneDimPsi_malcevCoordInv hX, oneDimPsi_inv hX] at h1
      rw [show oneDimPsi hX b = oneDimPsi hX a + (z 0 : ℝ) by linarith]
      simpa [e, mul_add, Int.cast_mul] using (he_add (oneDimPsi hX a) (m * z 0)).symm
    let Φ : G ⧸ Γ → ℂ := fun u ↦ Quotient.liftOn' u (fun x ↦ e (oneDimPsi hX x)) hφ_rel
    have hΦ_cont : Continuous Φ := Continuous.quotient_liftOn' (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_oneDimPsi hX))))) hφ_rel
    have hc₀_norm : ‖e α₀‖ = 1 := by
      rw [show e α₀ = Complex.exp (↑(2 * Real.pi * ((m : ℝ) * α₀)) * Complex.I) by
        dsimp only [e, c]; push_cast; ring_nf, Complex.norm_exp_ofReal_mul_I]
    have heval (n : ℕ) : Φ (QuotientGroup.mk (g (n : ℤ))) = e α₀ := by
      change e (oneDimPsi hX (g (n : ℤ))) = e α₀; rw [hg_eq, oneDimPsi_oneDimExp hX]
      have hmk : (m : ℝ) * α₁ = (q.num : ℝ) := by
        rw [show (m : ℝ) * α₁ = (q.den : ℝ) * ((k : ℝ) * α₁) by
            dsimp only [m]; push_cast; ring, ← hq, mul_comm]
        exact_mod_cast Rat.mul_den_eq_num q
      have hcast : (m : ℂ) * ↑(α₀ + ((n : ℤ) : ℝ) * α₁) =
          (m : ℂ) * (α₀ : ℂ) + (((n : ℤ) * q.num : ℤ) : ℂ) := by
        exact_mod_cast (by linear_combination (n : ℝ) * hmk :
          (m : ℝ) * (α₀ + ((n : ℤ) : ℝ) * α₁) =
            (m : ℝ) * α₀ + ((n : ℤ) : ℝ) * (q.num : ℝ))
      dsimp only [e]; rw [hcast]; exact he_add α₀ ((n : ℤ) * q.num)
    let τ : G := oneDimExp X (1 / (2 * (m : ℝ)))
    have hshift_neg (u : G ⧸ Γ) : Φ (τ • u) = -Φ u := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
      change e (oneDimPsi hX (τ * x)) = -e (oneDimPsi hX x)
      rw [oneDimPsi_mul hX, oneDimPsi_oneDimExp hX]; dsimp only [e, c]
      have hm_c : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      rw [show 2 * ↑Real.pi * Complex.I *
            ((m : ℂ) * ↑(1 / (2 * (m : ℝ)) + oneDimPsi hX x)) =
          ↑Real.pi * Complex.I + 2 * ↑Real.pi * Complex.I * ((m : ℂ) * ↑(oneDimPsi hX x)) by
          push_cast; field_simp [hm_c], Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
    have hint0 : ∫ u, Φ u ∂μ = 0 := by
      have hpres := (measurePreserving_smul τ μ).integral_comp
        (Homeomorph.smul τ).measurableEmbedding Φ
      simp_rw [hshift_neg] at hpres; rw [integral_neg] at hpres
      exact CharZero.eq_neg_self_iff.mp hpres.symm
    have htend := heq Φ hΦ_cont; rw [hint0] at htend
    have htend_c₀ : Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, Φ (QuotientGroup.mk (g (n : ℤ)))) atTop (𝓝 (e α₀)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
        dsimp only; simp_rw [heval]
        simp [Nat.card_Icc, (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0)]⟩)
    rw [tendsto_nhds_unique htend_c₀ htend, norm_zero] at hc₀_norm; exact zero_ne_one hc₀_norm
  · have hη1_ne : oneDimHorizChar hX 1 ≠ 0 := fun h0 ↦ by
      have hval := congrFun h0 (oneDimExp X (1 / 2))
      simp only [oneDimHorizChar, oneDimPsi_oneDimExp hX, Int.cast_one, one_mul, Pi.zero_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one] at hval
      obtain ⟨m, hm⟩ := hval
      rcases le_or_gt m 0 with hm0 | hm1
      · linarith [show (m : ℝ) ≤ 0 by exact_mod_cast hm0]
      · linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1]
    obtain ⟨β, hβ, j, hj, hj_irr⟩ :=
      hirr (oneDimHorizChar hX 1) (isHorizontalCharacter_oneDimHorizChar hX 1) hη1_ne
    obtain rfl : j = 1 := Finset.mem_singleton.mp (by simpa using hj)
    have hα₁_irr : Irrational α₁ := (AddCircle.isIrrational_mk_iff α₁).mp <| by
      have h1 := AddCircle.iterFwdDiff_binomPoly_zero (s := 1) (le_rfl : 1 ≤ 1) β
      have h2 := AddCircle.iterFwdDiff_binomPoly_zero (s := 1) (le_rfl : 1 ≤ 1)
        (fun j ↦ if j = 0 then (((1 : ℝ) * α₀ : ℝ) : AddCircle (1 : ℝ))
          else (((1 : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ)))
      have hcomp := oneDimHorizChar_comp_linear hX 1 α₀ α₁
      rw [Int.cast_one] at hcomp; rw [← hβ, funext hg_eq, hcomp] at h1
      rwa [show β 1 = (α₁ : AddCircle (1 : ℝ)) by simpa using h1.symm.trans h2] at hj_irr
    intro Φ hΦ_cont
    let f (t : ℝ) : ℂ := Φ (QuotientGroup.mk (oneDimExp X t))
    have hf_cont : Continuous f := hΦ_cont.comp (continuous_quotient_mk'.comp
      ((LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        simpa [oneDimExp, Real.dist_eq] using
          hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 a b).continuous))
    have hf_per (t : ℝ) (z : ℤ) : f (t + (z : ℝ)) = f t :=
      congrArg Φ (mk_oneDimExp_add_int hX t z)
    obtain ⟨M₀, hM₀⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf_cont.continuousOn
    set M_Φ : ℝ := max M₀ 0
    have hbound (u : G ⧸ Γ) : ‖Φ u‖ ≤ M_Φ := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
      rw [← oneDimExp_oneDimPsi hX x]; set y := oneDimPsi hX x
      have hf_eq : Φ (QuotientGroup.mk (oneDimExp X y)) = f (Int.fract y) := by
        conv_lhs => rw [show y = Int.fract y + (⌊y⌋ : ℝ) by dsimp only [Int.fract]; ring]
        exact hf_per _ ⌊y⌋
      exact hf_eq ▸
        (hM₀ _ ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩).trans (le_max_left _ _)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ₀, hδ₀_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-1 : ℝ) 2) hf_cont.continuousOn)
      (ε / 2) (by positivity)
    set δ₁ : ℝ := min (δ₀ / 2) (1 / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    set P : ℕ := ⌊1 / δ₁⌋₊ + 1
    obtain ⟨q, hq1, _, hr_le_P⟩ := AddCircle.dirichlet_approx α₁ (by omega : 1 ≤ P)
    set r : ℝ := ‖(QuotientAddGroup.mk ((q : ℝ) * α₁) : AddCircle (1 : ℝ))‖
    have hr_lt_δ₁ : r < δ₁ := hr_le_P.trans_lt ((one_div_lt (by positivity) hδ₁_pos).mpr
      (by dsimp only [P]; push_cast; exact Nat.lt_floor_add_one _))
    have hr0 : 0 < r := norm_pos_iff.mpr fun h0 ↦ by
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
      obtain ⟨m, hm⟩ := h0
      simp only [zsmul_eq_mul, mul_one] at hm
      exact (hα₁_irr.natCast_mul (by omega : q ≠ 0)).ne_int m (by linarith)
    obtain ⟨m₀, sgn, hsgn, hstep⟩ := AddCircle.exists_int_sign_mul_norm ((q : ℝ) * α₁)
    have hosc (a b : ℝ) (z : ℤ) (hz : |a - b - (z : ℝ)| ≤ r) :
        ‖Φ (QuotientGroup.mk (oneDimExp X a)) - Φ (QuotientGroup.mk (oneDimExp X b))‖ ≤
          ε / 2 := by
      let a' : ℝ := Int.fract a; let b' : ℝ := a' - (a - b - (z : ℝ))
      have ha'0 := Int.fract_nonneg a; have ha'1 := Int.fract_lt_one a
      rw [show Φ (QuotientGroup.mk (oneDimExp X a)) = f a' by
          conv_lhs => rw [show a = a' + (⌊a⌋ : ℝ) by dsimp only [a', Int.fract]; ring]
          exact hf_per _ _,
        show Φ (QuotientGroup.mk (oneDimExp X b)) = f b' by
          conv_lhs => rw [show b = b' + ((⌊a⌋ - z : ℤ) : ℝ) by
            dsimp only [b', a', Int.fract]; push_cast; linarith]
          exact hf_per _ _, ← dist_eq_norm]
      have hhz := abs_le.mp hz
      have hr_half : r ≤ 1 / 2 := hr_lt_δ₁.le.trans (min_le_right _ _)
      refine (huc a' ⟨by linarith, by linarith⟩ b' ⟨by dsimp only [b']; linarith,
        by dsimp only [b']; linarith⟩ ?_).le
      rw [Real.dist_eq, show a' - b' = a - b - (z : ℝ) by dsimp only [b']; ring]
      exact hz.trans_lt (hr_lt_δ₁.trans_le ((min_le_left _ _).trans (by linarith)))
    obtain ⟨N₀, hN₀⟩ :=
      exists_nat_gt (4 * (q : ℝ) * (⌊1 / r⌋₊ : ℝ) * (M_Φ + 1) / ε)
    refine ⟨N₀ + 1, fun N hN ↦ ?_⟩; rw [dist_eq_norm]
    simp_rw [show (fun n : ℕ ↦ Φ (QuotientGroup.mk (g (n : ℤ)))) =
        fun n : ℕ ↦ Φ (QuotientGroup.mk (oneDimExp X (α₀ + ((n : ℤ) : ℝ) * α₁))) from
      funext fun n ↦ by rw [hg_eq]]
    have hle := norm_arith_prog_avg_sub_integral_le (μ := μ) (α₀ := α₀) hX hq1
      (by omega : 1 ≤ N) hr0 (hr_lt_δ₁.le.trans (min_le_right _ _)) hstep hsgn hΦ_cont
      (by positivity) hbound hosc
    have htail_lt : (2 * (q : ℝ) * (⌊1 / r⌋₊ : ℝ) / (N : ℝ)) * M_Φ < ε / 2 := by
      have hmul := (div_lt_iff₀ hε).mp (hN₀.trans_le (Nat.cast_le.mpr (by omega : N₀ ≤ N)))
      rw [div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < N)]
      have hql_nn : 0 ≤ 2 * (q : ℝ) * (⌊1 / r⌋₊ : ℝ) := by positivity
      nlinarith
    linarith

end OneDimMalcev

/-- **Unconditional $1$-Dimensional Uniform Equidistribution Exponent**: every $1$-dimensional,
$1$-step filtered Malcev nilmanifold satisfies both `HasSingleScaleOrbitDichotomy` at exponent
$3$ and `HasQualitativeLeibmanCriterion`, proving the exact $(s, d) = (1, 1)$ case of
`green_tao_nilmanifold_equidistribution` under standard Lean axioms. -/
theorem hasUniformEquidistributionExponent_one_one :
    HasUniformEquidistributionExponent 1 1 3 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcomp ↦
    ⟨fun _ hδ0 hδh _ hN _ hg ↦ one_dim_orbit_dichotomy hcomp hδ0 hδh hN hg,
      fun _ hg ↦ one_dim_qualitative_leibman_iff hcomp.1 hg⟩

/-- **Unconditional Single-Scale Orbit Dichotomy on $\mathbb{R}/\mathbb{Z}$**: the $1$-dimensional
Euclidean torus of Malcev complexity $2$ satisfies `HasSingleScaleOrbitDichotomy` at step $1$
with exponent $3$. -/
theorem hasSingleScaleOrbitDichotomy_euclideanTorus_one :
    HasSingleScaleOrbitDichotomy 1
      (fun n : ℕ ↦
        if n ≤ 1 then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 1)))) else ⊥)
      (euclideanIntLattice 1) (euclideanTorusHaar 1) (euclideanMalcevBasis 1) 2 3 :=
  hasUniformEquidistributionExponent_one_one.hasSingleScaleOrbitDichotomy <| by
    simpa using hasMalcevComplexityAtMost_euclideanTorus (s := 1) (d := 1) le_rfl le_rfl

/-- **Unconditional Qualitative Leibman Criterion on $\mathbb{R}/\mathbb{Z}$**: the $1$-dimensional
Euclidean torus satisfies `HasQualitativeLeibmanCriterion` at step $1$. -/
theorem hasQualitativeLeibmanCriterion_euclideanTorus_one :
    HasQualitativeLeibmanCriterion 1
      (fun n : ℕ ↦
        if n ≤ 1 then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 1)))) else ⊥)
      (euclideanIntLattice 1) (euclideanTorusHaar 1) :=
  fun _ hg ↦
    one_dim_qualitative_leibman_iff (isAdaptedMalcevBasis_euclideanTorus le_rfl le_rfl) hg

/-- Positive and negative `[Nontrivial]` witnesses for `HasMalcevComplexityAtMost`,
`IsHorizontalCharacter`, `AddCircle.IsIrrational`, `Group.IsSmoothPolySeq`, and
`Group.IsPeriodicPolySeq` on `Multiplicative (EuclideanSpace ℝ (Fin 2))` and `AddCircle 1`. -/
theorem exists_nontrivial_malcev_witnesses :
    let F : ℕ → Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 2))) :=
      fun n ↦ if n ≤ 1 then ⊤ else ⊥
    Nontrivial (Multiplicative (EuclideanSpace ℝ (Fin 2))) ∧
      HasMalcevComplexityAtMost 1 F (euclideanIntLattice 2) (euclideanMalcevBasis 2) 2 ∧
      ¬ HasMalcevComplexityAtMost 1 F (euclideanIntLattice 2) (euclideanMalcevBasis 2) 1 ∧
      IsHorizontalCharacter (euclideanIntLattice 2) (euclideanHorizChar 2 fun _ ↦ 1) ∧
      ¬ IsHorizontalCharacter (euclideanIntLattice 2)
        (fun g ↦ QuotientAddGroup.mk ((1 / 2 : ℝ) * (Multiplicative.toAdd g).ofLp 0)) ∧
      AddCircle.IsIrrational (Real.sqrt 2 : AddCircle (1 : ℝ)) ∧
      ¬ AddCircle.IsIrrational ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
      Group.IsSmoothPolySeq F 1 1 (fun _ ↦ 1) ∧
      ¬ Group.IsSmoothPolySeq F 1 1 (fun n ↦
        Multiplicative.ofAdd ((2 * (n : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) ∧
      Group.IsPeriodicPolySeq F (euclideanIntLattice 2) 1 (fun _ ↦ 1) ∧
      ¬ Group.IsPeriodicPolySeq F (euclideanIntLattice 2) 1 (fun n ↦
        Multiplicative.ofAdd
          (((n : ℝ) * Real.sqrt 2) • EuclideanSpace.single (0 : Fin 2) 1)) := by
  refine ⟨inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 2))),
    by simpa using hasMalcevComplexityAtMost_euclideanTorus (s := 1) (d := 2) le_rfl (by decide),
    fun h ↦ by linarith [h.2.1],
    (isHorizontalCharacter_euclideanIntLattice_iff _).mpr ⟨fun _ ↦ 1, rfl⟩, fun h ↦ ?_,
    (AddCircle.isIrrational_mk_iff _).mpr irrational_sqrt_two,
    fun h ↦ (AddCircle.isIrrational_mk_iff _).mp h ⟨1 / 2, by norm_num⟩,
    ⟨Group.IsPolySeq.one _, zero_le_one, le_rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
    fun h ↦ ?_, ⟨Group.IsPolySeq.one _, ⟨1, le_rfl, by norm_num, fun _ ↦ by simp⟩,
      fun _ ↦ ⟨1, le_rfl, by norm_num, by simp⟩⟩, fun h ↦ ?_⟩
  · have hmem : Multiplicative.ofAdd (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
        euclideanIntLattice 2 :=
      fun i ↦ by fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
    have h0 := h.2.2 _ hmem
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    obtain ⟨m, hm⟩ := h0
    simp only [toAdd_ofAdd, PiLp.single_apply, ↓reduceIte, mul_one, zsmul_eq_mul] at hm
    have : 2 * m = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = 1)
    omega
  · have h1 := h.2.2.2.1 1 le_rfl le_rfl; simp only [Nat.cast_one, Int.cast_one] at h1
    change dist ((2 * (1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 ≤ 1 at h1
    rw [dist_zero_right, norm_smul, PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ)] at h1
    norm_num at h1
  · obtain ⟨m, hm1, -, hmem⟩ := h.2.2 1; obtain ⟨k, hk⟩ := hmem 0
    simp only [Int.cast_one, one_mul, toAdd_pow, toAdd_ofAdd, WithLp.ofLp_smul, Pi.smul_apply,
      nsmul_eq_mul, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one] at hk
    exact irrational_sqrt_two ⟨(k : ℚ) / (m : ℚ), by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hm0]; linarith⟩

/-! ### Section 4: Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

private noncomputable def torusOneUnitCharObs
    (u : Multiplicative (EuclideanSpace ℝ (Fin 1)) ⧸ euclideanIntLattice 1) : ℂ :=
  Quotient.liftOn' u
    (fun x ↦ (1 + 2 * Real.pi : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd x).ofLp 0 : ℂ)))
    (fun a b hab ↦ by
      obtain ⟨k, hk⟩ := ((QuotientGroup.leftRel_apply).mp hab) 0
      simp only [toAdd_mul, toAdd_inv, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply,
        Pi.neg_apply] at hk
      have hsub : (Multiplicative.toAdd b).ofLp 0 =
          (Multiplicative.toAdd a).ofLp 0 + (k : ℝ) := by linarith
      congr 1; rw [hsub]; push_cast
      rw [show 2 * (Real.pi : ℂ) * Complex.I *
            (((Multiplicative.toAdd a).ofLp 0 : ℂ) + (k : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd a).ofLp 0 : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

private lemma norm_torusOneUnitCharObs
    (u : Multiplicative (EuclideanSpace ℝ (Fin 1)) ⧸ euclideanIntLattice 1) :
    ‖torusOneUnitCharObs u‖ = (1 + 2 * Real.pi)⁻¹ := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
  change ‖(1 + 2 * Real.pi : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd a).ofLp 0 : ℂ))‖ = _
  rw [norm_mul, norm_inv,
    show (1 + 2 * Real.pi : ℂ) = ((1 + 2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * Real.pi),
    show 2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd a).ofLp 0 : ℂ) =
      (((2 * Real.pi * (Multiplicative.toAdd a).ofLp 0 : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma dist_torusOneUnitCharObs_le
    (u v : Multiplicative (EuclideanSpace ℝ (Fin 1)) ⧸ euclideanIntLattice 1) :
    dist (torusOneUnitCharObs u) (torusOneUnitCharObs v) ≤
      (2 * Real.pi / (1 + 2 * Real.pi)) * cosetDist (euclideanIntLattice 1) u v := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective v
  have hinv : ∀ x y z : Multiplicative (EuclideanSpace ℝ (Fin 1)),
      dist (x * z) (y * z) = dist x y := fun x y z ↦ by
    change dist (Multiplicative.toAdd x + Multiplicative.toAdd z)
        (Multiplicative.toAdd y + Multiplicative.toAdd z) =
      dist (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    exact dist_add_right _ _ _
  rw [cosetDist_mk_of_rightInv hinv]
  have hpos : 0 < 2 * Real.pi / (1 + 2 * Real.pi) := by positivity
  rw [← div_le_iff₀' hpos]
  refine le_csInf ⟨dist (a * 1) b, 1, (euclideanIntLattice 1).one_mem, rfl⟩
    fun r ⟨γ, hγ, hr⟩ ↦ ?_
  subst hr; rw [div_le_iff₀' hpos]
  rw [show (QuotientGroup.mk (s := euclideanIntLattice 1) a) =
      QuotientGroup.mk (s := euclideanIntLattice 1) (a * γ) from
    QuotientGroup.eq.mpr (by simpa using hγ)]
  set x : ℝ := (Multiplicative.toAdd (a * γ)).ofLp 0
  set y : ℝ := (Multiplicative.toAdd b).ofLp 0
  change dist ((1 + 2 * Real.pi : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))
      ((1 + 2 * Real.pi : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))) ≤ _
  rw [dist_eq_norm, ← mul_sub, norm_mul, norm_inv,
    show (1 + 2 * Real.pi : ℂ) = ((1 + 2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * Real.pi),
    show Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) *
        (Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) =
      (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlip := Complex.norm_exp_I_mul_sub_one_le (2 * Real.pi * (x - y))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlip
  have hxy : |x - y| ≤ dist (a * γ) b := by
    change |x - y| ≤ dist (Multiplicative.toAdd (a * γ)) (Multiplicative.toAdd b)
    rw [dist_eq_norm]
    have h := PiLp.norm_apply_le
      (Multiplicative.toAdd (a * γ) - Multiplicative.toAdd b) (0 : Fin 1)
    simpa [x, y, Real.norm_eq_abs] using h
  calc (1 + 2 * Real.pi)⁻¹ *
      ‖Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) - 1‖
    _ ≤ (1 + 2 * Real.pi)⁻¹ * (2 * Real.pi * |x - y|) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ ≤ (1 + 2 * Real.pi)⁻¹ * (2 * Real.pi * dist (a * γ) b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (by positivity)) (by positivity)
    _ = 2 * Real.pi / (1 + 2 * Real.pi) * dist (a * γ) b := by ring

/-- Hypothesis-sharpness counterexample for `HasSingleScaleOrbitDichotomy`: negative exponent
$A = -1/2$ fails on the $1$-dimensional Euclidean torus via the constant orbit $g \equiv 1$ at
$\delta = 1/9$ and $N = 1$, since $(2 / (1/9))^{-1/2} < 1$ forbids any positive integer modulus. -/
theorem not_hasSingleScaleOrbitDichotomy_neg_exponent :
    ¬ HasSingleScaleOrbitDichotomy 1
      (fun n : ℕ ↦
        if n ≤ 1 then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 1)))) else ⊥)
      (euclideanIntLattice 1) (euclideanTorusHaar 1) (euclideanMalcevBasis 1) 2 (-(1 / 2)) := by
  intro hdich
  rcases hdich (1 / 9) (by positivity) (by norm_num) 1 le_rfl (euclideanBinomPoly 1 1 0)
    (isPolySeq_euclideanBinomPoly 1 1 0) with heq | ⟨η, _, hmod_pos, hmod_le, _⟩
  · have hlip : IsCosetLipschitz (euclideanIntLattice 1) torusOneUnitCharObs :=
      ⟨⟨(1 + 2 * Real.pi)⁻¹, by positivity, fun u ↦ (norm_torusOneUnitCharObs u).le⟩,
        ⟨2 * Real.pi / (1 + 2 * Real.pi), by positivity, dist_torusOneUnitCharObs_le⟩⟩
    have hnorm_le_one : cosetLipNorm (euclideanIntLattice 1) torusOneUnitCharObs ≤ 1 := by
      rw [cosetLipNorm_def]
      have h1 : sSup (Set.range fun u ↦ ‖torusOneUnitCharObs u‖) ≤ (1 + 2 * Real.pi)⁻¹ :=
        csSup_le ⟨_, ⟨QuotientGroup.mk 1, rfl⟩⟩ <| by
          rintro _ ⟨u, rfl⟩; exact (norm_torusOneUnitCharObs u).le
      have h2 : sSup (insert (0 : ℝ)
          {r : ℝ | ∃ u v, u ≠ v ∧ r = dist (torusOneUnitCharObs u) (torusOneUnitCharObs v) /
            cosetDist (euclideanIntLattice 1) u v}) ≤ 2 * Real.pi / (1 + 2 * Real.pi) :=
        csSup_le (Set.insert_nonempty 0 _) <| by
          rintro r (rfl | ⟨u, v, -, rfl⟩)
          · positivity
          · by_cases hd : cosetDist (euclideanIntLattice 1) u v = 0
            · rw [hd, div_zero]; positivity
            · exact (div_le_iff₀ ((cosetDist_nonneg _ u v).lt_of_ne' hd)).mpr
                (dist_torusOneUnitCharObs_le u v)
      have hsum : (1 + 2 * Real.pi)⁻¹ + 2 * Real.pi / (1 + 2 * Real.pi) = 1 := by
        field_simp [(by positivity : (1 + 2 * Real.pi : ℝ) ≠ 0)]
      linarith
    let τ : Multiplicative (EuclideanSpace ℝ (Fin 1)) :=
      Multiplicative.ofAdd (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))
    have hneg (u : Multiplicative (EuclideanSpace ℝ (Fin 1)) ⧸ euclideanIntLattice 1) :
        torusOneUnitCharObs (τ • u) = -torusOneUnitCharObs u := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
      change (1 + 2 * Real.pi : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd (τ * x)).ofLp 0 : ℂ)) =
        -((1 + 2 * Real.pi : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd x).ofLp 0 : ℂ)))
      have hexp : 2 * (Real.pi : ℂ) * Complex.I *
            (((1 / 2 : ℝ) + (Multiplicative.toAdd x).ofLp 0 : ℝ) : ℂ) =
          ↑Real.pi * Complex.I +
            2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd x).ofLp 0 : ℂ) := by
        push_cast; ring
      rw [toAdd_mul, toAdd_ofAdd, PiLp.add_apply, WithLp.ofLp_toLp, hexp, Complex.exp_add,
        Complex.exp_pi_mul_I]; ring
    have hpres := (measurePreserving_smul τ (euclideanTorusHaar 1)).integral_comp
      (Homeomorph.smul τ).measurableEmbedding torusOneUnitCharObs
    simp_rw [hneg] at hpres; rw [integral_neg] at hpres
    have hint0 : ∫ u, torusOneUnitCharObs u ∂euclideanTorusHaar 1 = 0 :=
      CharZero.eq_neg_self_iff.mp hpres.symm
    have hbd := heq torusOneUnitCharObs hlip
    rw [hint0, sub_zero, Nat.cast_one, inv_one, one_mul, Finset.Icc_self, Finset.sum_singleton,
      Nat.cast_one, euclideanBinomPoly_zero, norm_torusOneUnitCharObs] at hbd
    have hle9 : (1 + 2 * Real.pi)⁻¹ ≤ 1 / 9 := hbd.trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hle9 (by positivity : (0 : ℝ) ≤ 1 + 2 * Real.pi)
    rw [mul_inv_cancel₀ (by positivity)] at hmul
    linarith [Real.pi_lt_four]
  · have h1 : (1 : ℝ) ≤ (malcevCharModulus (euclideanMalcevBasis 1) η : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ malcevCharModulus (euclideanMalcevBasis 1) η)
    have hlt1 : ((2 : ℝ) / (1 / 9)) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith

/-- Hypothesis-sharpness counterexample for `HasUniformEquidistributionExponent`: negative
exponent $A = -1/2$ fails for $(s, d) = (1, 1)$. -/
theorem not_hasUniformEquidistributionExponent_one_one_neg :
    ¬ HasUniformEquidistributionExponent 1 1 (-(1 / 2)) := by
  intro hunif
  have hcomp : HasMalcevComplexityAtMost 1
      (fun n : ℕ ↦
        if n ≤ 1 then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 1)))) else ⊥)
      (euclideanIntLattice 1) (euclideanMalcevBasis 1) 2 := by
    simpa using hasMalcevComplexityAtMost_euclideanTorus (s := 1) (d := 1) le_rfl le_rfl
  exact not_hasSingleScaleOrbitDichotomy_neg_exponent
    (hunif.hasSingleScaleOrbitDichotomy hcomp)

/-- Hypothesis-sharpness counterexample for `HasQualitativeLeibmanCriterion`: step $s = 0$ fails
on the degree-$1$ Euclidean circle via the irrational rotation $n \mapsto n\sqrt{2}$, since
`Finset.Icc 1 0 = ∅`. -/
theorem not_hasQualitativeLeibmanCriterion_step_zero :
    ¬ HasQualitativeLeibmanCriterion 0
      (fun n : ℕ ↦
        if n ≤ 1 then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 1)))) else ⊥)
      (euclideanIntLattice 1) (euclideanTorusHaar 1) := by
  intro h0
  let α : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦
    if j = 1 then WithLp.toLp 2 (fun _ ↦ Real.sqrt 2) else 0
  have hg := isPolySeq_euclideanBinomPoly 1 1 α
  have heq : IsQualitativelyEquidistributed (euclideanIntLattice 1) (euclideanTorusHaar 1)
      (euclideanBinomPoly 1 1 α) := by
    rw [hasQualitativeLeibmanCriterion_euclideanTorus_one _ hg]; intro η hη hη_ne
    obtain ⟨k, rfl⟩ := (isHorizontalCharacter_euclideanIntLattice_iff η).mp hη
    have hk0 : k 0 ≠ 0 := fun hk ↦ hη_ne (euclideanHorizChar_eq_zero_iff.mpr
      (funext fun i ↦ by fin_cases i; exact hk))
    refine ⟨_, euclideanHorizChar_comp_euclideanBinomPoly 1 1 k α, 1, by simp, ?_⟩
    simp only [Fin.sum_univ_one, α, ↓reduceIte, WithLp.ofLp_toLp, AddCircle.isIrrational_mk_iff]
    exact irrational_sqrt_two.intCast_mul hk0
  have hη1_ne : euclideanHorizChar 1 (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 :=
    fun h ↦ by simpa using congrFun (euclideanHorizChar_eq_zero_iff.mp h) 0
  have hη1 : IsHorizontalCharacter (euclideanIntLattice 1)
      (euclideanHorizChar 1 (fun _ : Fin 1 ↦ (1 : ℤ))) :=
    (isHorizontalCharacter_euclideanIntLattice_iff _).mpr ⟨_, rfl⟩
  obtain ⟨_, _, j, hj, _⟩ := ((h0 _ hg).mp heq) _ hη1 hη1_ne
  simp at hj

end SharpnessCounterexamples

/-! ### Section 5: Consequences and Weyl Torus Equidistribution Theorems -/

section Corollaries

/-- Standalone extraction of the quantitative single-scale orbit dichotomy from
`green_tao_nilmanifold_equidistribution`. -/
theorem green_tao_single_scale_dichotomy {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (Q : ℝ) (G : Type) [Group G] [MetricSpace G]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
        (F : ℕ → Subgroup G) (Γ : Subgroup G)
        [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
        (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)),
        HasMalcevComplexityAtMost s F Γ X Q →
        HasSingleScaleOrbitDichotomy s F Γ μ X Q A := by
  obtain ⟨A, hA1, hA⟩ := green_tao_nilmanifold_equidistribution hs hd
  exact ⟨A, hA1, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcomp ↦
    hA.hasSingleScaleOrbitDichotomy hcomp⟩

/-- Standalone extraction of Leibman's qualitative equidistribution criterion from
`green_tao_nilmanifold_equidistribution`. -/
theorem leibman_qualitative_criterion {s d : ℕ} {Q : ℝ}
    {G : Type} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {μ : Measure (G ⧸ Γ)} [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q) :
    HasQualitativeLeibmanCriterion s F Γ μ := by
  obtain ⟨_, _, hA⟩ := green_tao_nilmanifold_equidistribution hcomp.1.1 hcomp.1.2.1
  exact hA.hasQualitativeLeibmanCriterion hcomp

/-- **Quantitative Multidimensional Weyl Polynomial Dichotomy on Tori**: for every $s, d \ge 1$,
there exists $B \ge 1$ such that for every $\delta \in (0, 1/2)$, $N \ge 1$, and vector binomial
polynomial $P(n) = \sum_{j=0}^s \binom{n}{j}\alpha_j$ on $\mathbb{R}^d$, either
$(P(n) \bmod \mathbb{Z}^d)_{n=1}^N$ is $\delta$-equidistributed in $\mathbb{R}^d/\mathbb{Z}^d$
or there exists $k \in \mathbb{Z}^d \setminus \{0\}$ with
$|k_i| \le (\max(d, 2)/\delta)^B$ for all $i$ and
$N^j \|k \cdot \alpha_j\|_{\mathbb{R}/\mathbb{Z}} \le (\max(d, 2)/\delta)^B$ for all
$1 \le j \le s$. -/
theorem weyl_torus_dichotomy {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N →
        ∀ α : ℕ → EuclideanSpace ℝ (Fin d),
          IsQuantitativelyEquidistributed (euclideanIntLattice d) (euclideanTorusHaar d)
            δ N (euclideanBinomPoly s d α) ∨
            ∃ k : Fin d → ℤ, k ≠ 0 ∧
              (∀ i : Fin d, ((k i).natAbs : ℝ) ≤ (max (d : ℝ) 2 / δ) ^ B) ∧
              ∀ j ∈ Finset.Icc 1 s,
                (N : ℝ) ^ j *
                  ‖((∑ i : Fin d, (k i : ℝ) * (α j).ofLp i : ℝ) :
                    AddCircle (1 : ℝ))‖ ≤
                  (max (d : ℝ) 2 / δ) ^ B := by
  obtain ⟨A, hA1, hA⟩ := green_tao_nilmanifold_equidistribution hs hd
  refine ⟨A, hA1, fun δ hδ0 hδhalf N hN α ↦ ?_⟩
  have hdich := hA.hasSingleScaleOrbitDichotomy (μ := euclideanTorusHaar d)
    (hasMalcevComplexityAtMost_euclideanTorus hs hd)
  rcases hdich δ hδ0 hδhalf N hN (euclideanBinomPoly s d α)
      (isPolySeq_euclideanBinomPoly s d α)
    with heq | ⟨η, hη, hmod_pos, hmod_le, hsm_le⟩
  · exact Or.inl heq
  · obtain ⟨k, rfl⟩ := (isHorizontalCharacter_euclideanIntLattice_iff η).mp hη
    refine Or.inr ⟨k, ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
    · rintro rfl; rw [malcevCharModulus_euclideanHorizChar] at hmod_pos; simp at hmod_pos
    · rw [malcevCharModulus_euclideanHorizChar] at hmod_le
      exact (Nat.cast_le.mpr (Finset.le_sup (f := fun r : Fin d ↦ (k r).natAbs)
        (Finset.mem_univ i))).trans hmod_le
    · rw [euclideanHorizChar_comp_euclideanBinomPoly, AddCircle.smoothnessNorm_binomPoly] at hsm_le
      exact ((Finset.fold_max_le _).mp hsm_le).2 j hj

/-- **Qualitative Multidimensional Weyl Polynomial Equidistribution Criterion on Tori**: for
every $s, d \ge 1$ and vector binomial polynomial $P(n) = \sum_{j=0}^s \binom{n}{j}\alpha_j$ on
$\mathbb{R}^d$, $(P(n) \bmod \mathbb{Z}^d)_{n \ge 1}$ is equidistributed in
$\mathbb{R}^d/\mathbb{Z}^d$ iff for every $k \in \mathbb{Z}^d \setminus \{0\}$, at least one
coefficient $k \cdot \alpha_j$ ($1 \le j \le s$) is irrational. -/
theorem weyl_torus_equidistributed_iff {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (α : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsQualitativelyEquidistributed (euclideanIntLattice d) (euclideanTorusHaar d)
      (euclideanBinomPoly s d α) ↔
      ∀ k : Fin d → ℤ, k ≠ 0 →
        ∃ j ∈ Finset.Icc 1 s, Irrational (∑ i : Fin d, (k i : ℝ) * (α j).ofLp i) := by
  have hleib := leibman_qualitative_criterion (μ := euclideanTorusHaar d)
    (hasMalcevComplexityAtMost_euclideanTorus hs hd)
  rw [hleib (euclideanBinomPoly s d α) (isPolySeq_euclideanBinomPoly s d α)]
  refine ⟨fun h k hk ↦ ?_, fun h η hη hη_ne ↦ ?_⟩
  · have hη_k : IsHorizontalCharacter (euclideanIntLattice d) (euclideanHorizChar d k) :=
      (isHorizontalCharacter_euclideanIntLattice_iff _).mpr ⟨k, rfl⟩
    obtain ⟨β, hβ, j, hj, hj_irr⟩ := h (euclideanHorizChar d k) hη_k
      (mt euclideanHorizChar_eq_zero_iff.mp hk)
    have hj_le : j ≤ s := (Finset.mem_Icc.mp hj).2
    have hcoeff :
        β j = ((∑ i : Fin d, (k i : ℝ) * (α j).ofLp i : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 := AddCircle.iterFwdDiff_binomPoly_zero hj_le β
      have h2 := AddCircle.iterFwdDiff_binomPoly_zero hj_le
        (fun m ↦ ((∑ i : Fin d, (k i : ℝ) * (α m).ofLp i : ℝ) : AddCircle (1 : ℝ)))
      rw [← hβ, euclideanHorizChar_comp_euclideanBinomPoly] at h1
      exact h1.symm.trans h2
    rw [hcoeff, AddCircle.isIrrational_mk_iff] at hj_irr
    exact ⟨j, hj, hj_irr⟩
  · obtain ⟨k, rfl⟩ := (isHorizontalCharacter_euclideanIntLattice_iff η).mp hη
    have hk : k ≠ 0 := mt euclideanHorizChar_eq_zero_iff.mpr hη_ne
    obtain ⟨j, hj, hj_irr⟩ := h k hk
    refine ⟨fun m ↦ ((∑ i : Fin d, (k i : ℝ) * (α m).ofLp i : ℝ) : AddCircle (1 : ℝ)),
      euclideanHorizChar_comp_euclideanBinomPoly s d k α, j, hj, ?_⟩
    rwa [AddCircle.isIrrational_mk_iff]

/-- **Classical $1$-Dimensional Weyl Polynomial Equidistribution Criterion on
$\mathbb{R}/\mathbb{Z}$**: for every $s \ge 1$ and $\alpha : \mathbb{N} \to \mathbb{R}$, the
polynomial sequence $\sum_{j=0}^s \binom{n}{j}\alpha_j \bmod 1$ is equidistributed in
$\mathbb{R}/\mathbb{Z}$ iff at least one non-constant coefficient $\alpha_j$ ($1 \le j \le s$)
is irrational. -/
theorem weyl_circle_equidistributed_iff {s : ℕ} (hs : 1 ≤ s) (α : ℕ → ℝ) :
    IsQualitativelyEquidistributed (euclideanIntLattice 1) (euclideanTorusHaar 1)
      (euclideanBinomPoly s 1 fun j ↦ WithLp.toLp 2 fun _ ↦ α j) ↔
      ∃ j ∈ Finset.Icc 1 s, Irrational (α j) := by
  rw [weyl_torus_equidistributed_iff hs le_rfl]
  refine ⟨fun h ↦ ?_, fun ⟨j, hj, hj_irr⟩ k hk ↦ ?_⟩
  · obtain ⟨j, hj, hj_irr⟩ := h (fun _ ↦ 1) (fun h0 ↦ by simpa using congrFun h0 0)
    exact ⟨j, hj, by simpa using hj_irr⟩
  · have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by fin_cases i; exact h0)
    exact ⟨j, hj, by simpa using hj_irr.intCast_mul hk0⟩

end Corollaries

end QuotientGroup
