module

public import PaperLib.Topology.ConstrainedRoughPaths.ChenGroup
public import PaperLib.Topology.ConstrainedRoughPaths.TwoParamHolder
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Topology.ConstrainedRoughPaths.Control

/-!
# Complete Metric Spaces of Constrained Rough Paths, Homogeneous Gauge, and Lift Rigidity

This module assembles the inhomogeneous, weakly geometric, and state-constrained anchored
$\alpha$-Hölder step-two rough path spaces as closed (hence complete) metric subspaces of
two-parameter Hölder Banach products (`RoughPath.TwoParamHolderSpace`), establishes topological
equivalence with the homogeneous $\alpha$-Hölder root gauge
$\|X\|_\alpha + \sqrt{\|\mathbb{X}\|_{2\alpha}}$, proves nonlinearity of the Chen rough path
locus on $[0, 1]$, and contrasts Young-regime ($\alpha > 1/2$) lift uniqueness with critical
($\alpha = 1/2$)
Lévy-area non-uniqueness on $\mathbb{R}^2$.

## Main declarations

- `RoughPath.HolderRoughPath`, `RoughPath.GeometricHolderRoughPath`,
  `RoughPath.ConstrainedHolderRoughPath`, `RoughPath.ConstrainedGeometricRoughPath`: inhomogeneous,
  weakly geometric, and $K$-constrained anchored $\alpha$-Hölder step-two rough path spaces, along
  with closedness of their defining sets (`RoughPath.isClosed_holderRoughPathSet`,
  `RoughPath.isClosed_geometricHolderRoughPathSet`,
  `RoughPath.IsClosed.isClosed_constrainedHolderRoughPathSet`,
  `RoughPath.IsClosed.isClosed_constrainedGeometricRoughPathSet`), completeness, and nonlinearity
  (`RoughPath.exists_holderRoughPath_add_not_mem`,
  `RoughPath.exists_add_not_isChenMultiplicative_on_Icc`).
- `RoughPath.homogeneousGauge`, `RoughPath.tendsto_iff_tendsto_homogeneousGauge_sub`: the
  homogeneous root gauge $\|X\|_\alpha + \sqrt{\|\mathbb{X}\|_{2\alpha}}$ and equivalence between
  convergence in the inhomogeneous product norm and convergence to zero of the homogeneous gauge of
  differences.
- `RoughPath.HolderRoughPath.ext_of_one_lt_two_mul`, `RoughPath.outerProdCLM`,
  `RoughPath.transposeCLM`, `RoughPath.levyAreaGeometricRoughPath`,
  `RoughPath.levyAreaGeometricRoughPath_injective`: Young-regime lift uniqueness for
  $2\alpha > 1$ on $[a, b]$ versus the injective one-parameter family of pure Lévy-area geometric
  rough paths with zero first-level increment at the critical exponent $\alpha = 1/2$ on $[0, 1]$.
- `RoughPath.exists_mem_geometricHolderRoughPathSet_ne_zero`,
  `RoughPath.exists_mem_holderRoughPathSet_ne_zero`,
  `RoughPath.exists_not_mem_holderRoughPathSet`,
  `RoughPath.exists_not_mem_geometricHolderRoughPathSet`: domain-authentic positive and negative
  nontriviality witnesses on $[0, 1]$ with values in $\mathbb{R}^2 \times M_2(\mathbb{R})$.

## Source correspondence

-
  `RoughPath.HolderRoughPath`, `RoughPath.GeometricHolderRoughPath`,
  `RoughPath.ConstrainedHolderRoughPath`, `RoughPath.ConstrainedGeometricRoughPath`,
  `RoughPath.homogeneousGauge`, `RoughPath.HolderRoughPath.ext_of_one_lt_two_mul`,
  `RoughPath.levyAreaGeometricRoughPath`.
-
  `RoughPath.holderRoughPathSet`, `RoughPath.holderRoughPathSet_def`,
  `RoughPath.mem_holderRoughPathSet_iff`, `RoughPath.HolderRoughPath`,
  `RoughPath.geometricHolderRoughPathSet`, `RoughPath.geometricHolderRoughPathSet_def`,
  `RoughPath.mem_geometricHolderRoughPathSet_iff`,
  `RoughPath.geometricHolderRoughPathSet_subset_holderRoughPathSet`,
  `RoughPath.GeometricHolderRoughPath`, `RoughPath.constrainedHolderRoughPathSet`,
  `RoughPath.constrainedHolderRoughPathSet_def`, `RoughPath.mem_constrainedHolderRoughPathSet_iff`,
  `RoughPath.ConstrainedHolderRoughPath`, `RoughPath.constrainedGeometricRoughPathSet`,
  `RoughPath.constrainedGeometricRoughPathSet_def`,
  `RoughPath.mem_constrainedGeometricRoughPathSet_iff`, `RoughPath.ConstrainedGeometricRoughPath`,
  `RoughPath.homogeneousGauge`, `RoughPath.homogeneousGauge_def`.
-
  `RoughPath.isClosed_holderRoughPathSet`, `RoughPath.isClosed_geometricHolderRoughPathSet`,
  `RoughPath.IsClosed.isClosed_constrainedHolderRoughPathSet`,
  `RoughPath.IsClosed.isClosed_constrainedGeometricRoughPathSet`,
  `RoughPath.instCompleteSpaceHolderRoughPath`,
  `RoughPath.instCompleteSpaceGeometricHolderRoughPath`,
  `RoughPath.IsClosed.completeSpace_constrainedHolderRoughPath`,
  `RoughPath.IsClosed.completeSpace_constrainedGeometricRoughPath`,
  `RoughPath.exists_holderRoughPath_add_not_mem`,
  `RoughPath.exists_add_not_isChenMultiplicative_on_Icc`, `RoughPath.homogeneousGauge_nonneg`,
  `RoughPath.homogeneousGauge_zero`, `RoughPath.homogeneousGauge_eq_zero_iff`,
  `RoughPath.homogeneousGauge_neg`, `RoughPath.tendsto_iff_tendsto_homogeneousGauge_sub`.
-
  `RoughPath.HolderRoughPath.ext_of_one_lt_two_mul`,
  `RoughPath.HolderRoughPath.ext_of_one_half_lt`, `RoughPath.pureAreaGeometricRoughPath`,
  `RoughPath.fst_pureAreaGeometricRoughPath`, `RoughPath.snd_pureAreaGeometricRoughPath_apply`,
  `RoughPath.pureAreaGeometricRoughPath_injective`, `RoughPath.outerProdCLM`,
  `RoughPath.transposeCLM`, `RoughPath.levyAreaGeometricRoughPath`,
  `RoughPath.fst_levyAreaGeometricRoughPath`, `RoughPath.snd_levyAreaGeometricRoughPath_apply`,
  `RoughPath.levyAreaGeometricRoughPath_injective`.
-/

@[expose] public section

open scoped NNReal

namespace RoughPath

universe u v w

/-! ### Constrained rough path spaces, closedness, completeness, and nonlinearity -/

section RoughPathDefs

variable {V : Type v} {W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Defining subset of inhomogeneous $\alpha$-Hölder rough paths in
$\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W)$. -/
def holderRoughPathSet (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type u) [PseudoMetricSpace T] :
    Set (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) :=
  {X | IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (X.1 st, X.2 st))}

/-- Definitional expansion of `RoughPath.holderRoughPathSet`. -/
theorem holderRoughPathSet_def (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type u)
    [PseudoMetricSpace T] :
    holderRoughPathSet B α T =
      {X | IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (X.1 st, X.2 st))} := rfl

/-- The inhomogeneous $\alpha$-Hölder rough path space $\mathscr{C}^\alpha(T, B)$, equipped with
the subspace metric inherited from
$\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W)$. -/
def HolderRoughPath (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type u) [PseudoMetricSpace T] :
    Type (max u v w) :=
  {X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W //
    IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (X.1 st, X.2 st))}

/-- Defining subset of weakly geometric $\alpha$-Hölder rough paths in
$\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W)$. -/
def geometricHolderRoughPathSet (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0) (T : Type u)
    [PseudoMetricSpace T] :
    Set (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) :=
  {X | IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (X.1 st, X.2 st)) ∧
    ∀ s t : T, IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap (X.1 (s, t), X.2 (s, t))}

/-- Definitional expansion of `RoughPath.geometricHolderRoughPathSet`. -/
theorem geometricHolderRoughPathSet_def (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0)
    (T : Type u) [PseudoMetricSpace T] :
    geometricHolderRoughPathSet B σ α T =
      {X | IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (X.1 st, X.2 st)) ∧
        ∀ s t : T, IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap (X.1 (s, t), X.2 (s, t))} :=
  rfl

/-- The weakly geometric $\alpha$-Hölder rough path space $\mathscr{C}_g^\alpha(T, B, \sigma)$. -/
def GeometricHolderRoughPath (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0) (T : Type u)
    [PseudoMetricSpace T] : Type (max u v w) :=
  {X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W //
    IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (X.1 st, X.2 st)) ∧
      ∀ s t : T, IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap (X.1 (s, t), X.2 (s, t))}

/-- Defining subset of $K$-constrained anchored $\alpha$-Hölder rough paths in
$V \times (\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W))$. -/
def constrainedHolderRoughPathSet (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type u)
    [PseudoMetricSpace T] (t₀ : T) (K : Set V) :
    Set (V × (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W)) :=
  {p | IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (p.2.1 st, p.2.2 st)) ∧
    ∀ t : T, p.1 + p.2.1 (t₀, t) ∈ K}

/-- Definitional expansion of `RoughPath.constrainedHolderRoughPathSet`. -/
theorem constrainedHolderRoughPathSet_def (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type u)
    [PseudoMetricSpace T] (t₀ : T) (K : Set V) :
    constrainedHolderRoughPathSet B α T t₀ K =
      {p | IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (p.2.1 st, p.2.2 st)) ∧
        ∀ t : T, p.1 + p.2.1 (t₀, t) ∈ K} := rfl

/-- The $K$-constrained anchored $\alpha$-Hölder rough path space
$\mathscr{C}_K^\alpha(T, t_0, B)$. -/
def ConstrainedHolderRoughPath (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type u)
    [PseudoMetricSpace T] (t₀ : T) (K : Set V) : Type (max u v w) :=
  {p : V × (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) //
    IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (p.2.1 st, p.2.2 st)) ∧
      ∀ t : T, p.1 + p.2.1 (t₀, t) ∈ K}

/-- Defining subset of $K$-constrained anchored weakly geometric $\alpha$-Hölder rough paths in
$V \times (\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W))$. -/
def constrainedGeometricRoughPathSet (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0)
    (T : Type u) [PseudoMetricSpace T] (t₀ : T) (K : Set V) :
    Set (V × (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W)) :=
  {p | IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (p.2.1 st, p.2.2 st)) ∧
    (∀ s t : T, IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap (p.2.1 (s, t), p.2.2 (s, t))) ∧
    ∀ t : T, p.1 + p.2.1 (t₀, t) ∈ K}

/-- Definitional expansion of `RoughPath.constrainedGeometricRoughPathSet`. -/
theorem constrainedGeometricRoughPathSet_def (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0)
    (T : Type u) [PseudoMetricSpace T] (t₀ : T) (K : Set V) :
    constrainedGeometricRoughPathSet B σ α T t₀ K =
      {p | IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (p.2.1 st, p.2.2 st)) ∧
        (∀ s t : T,
          IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap (p.2.1 (s, t), p.2.2 (s, t))) ∧
        ∀ t : T, p.1 + p.2.1 (t₀, t) ∈ K} := rfl

/-- The $K$-constrained anchored weakly geometric $\alpha$-Hölder rough path space
$\mathscr{C}_{g, K}^\alpha(T, t_0, B, \sigma)$. -/
def ConstrainedGeometricRoughPath (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0)
    (T : Type u) [PseudoMetricSpace T] (t₀ : T) (K : Set V) : Type (max u v w) :=
  {p : V × (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) //
    IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (p.2.1 st, p.2.2 st)) ∧
      (∀ s t : T,
        IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap (p.2.1 (s, t), p.2.2 (s, t))) ∧
      ∀ t : T, p.1 + p.2.1 (t₀, t) ∈ K}

/-- Subspace metric space structure on `HolderRoughPath B α T`. -/
noncomputable instance instMetricSpaceHolderRoughPath (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0)
    (T : Type u) [PseudoMetricSpace T] : MetricSpace (HolderRoughPath B α T) :=
  Subtype.metricSpace

/-- Subspace metric space structure on `GeometricHolderRoughPath B σ α T`. -/
noncomputable instance instMetricSpaceGeometricHolderRoughPath (B : V →L[ℝ] V →L[ℝ] W)
    (σ : W →L[ℝ] W) (α : ℝ≥0) (T : Type u) [PseudoMetricSpace T] :
    MetricSpace (GeometricHolderRoughPath B σ α T) :=
  Subtype.metricSpace

/-- Subspace metric space structure on `ConstrainedHolderRoughPath B α T t₀ K`. -/
noncomputable instance instMetricSpaceConstrainedHolderRoughPath (B : V →L[ℝ] V →L[ℝ] W)
    (α : ℝ≥0) (T : Type u) [PseudoMetricSpace T] (t₀ : T) (K : Set V) :
    MetricSpace (ConstrainedHolderRoughPath B α T t₀ K) :=
  Subtype.metricSpace

/-- Subspace metric space structure on `ConstrainedGeometricRoughPath B σ α T t₀ K`. -/
noncomputable instance instMetricSpaceConstrainedGeometricRoughPath (B : V →L[ℝ] V →L[ℝ] W)
    (σ : W →L[ℝ] W) (α : ℝ≥0) (T : Type u) [PseudoMetricSpace T] (t₀ : T) (K : Set V) :
    MetricSpace (ConstrainedGeometricRoughPath B σ α T t₀ K) :=
  Subtype.metricSpace

end RoughPathDefs

section RoughPathMemAndConstrained

variable {T : Type u} {V : Type v} {W : Type w} [PseudoMetricSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

@[simp, grind =]
theorem mem_holderRoughPathSet_iff {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}
    {X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W} :
    X ∈ holderRoughPathSet B α T ↔
      IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (X.1 st, X.2 st)) := Iff.rfl

@[simp, grind =]
theorem mem_geometricHolderRoughPathSet_iff {B : V →L[ℝ] V →L[ℝ] W} {σ : W →L[ℝ] W} {α : ℝ≥0}
    {X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W} :
    X ∈ geometricHolderRoughPathSet B σ α T ↔
      IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (X.1 st, X.2 st)) ∧
        ∀ s t : T, IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap (X.1 (s, t), X.2 (s, t)) :=
  Iff.rfl

/-- Every weakly geometric $\alpha$-Hölder rough path is an inhomogeneous $\alpha$-Hölder rough
path. -/
theorem geometricHolderRoughPathSet_subset_holderRoughPathSet (B : V →L[ℝ] V →L[ℝ] W)
    (σ : W →L[ℝ] W) (α : ℝ≥0) :
    geometricHolderRoughPathSet B σ α T ⊆ holderRoughPathSet B α T :=
  fun _ hX ↦ hX.1

@[simp, grind =]
theorem mem_constrainedHolderRoughPathSet_iff {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0} {t₀ : T}
    {K : Set V} {p : V × (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W)} :
    p ∈ constrainedHolderRoughPathSet B α T t₀ K ↔
      IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (p.2.1 st, p.2.2 st)) ∧
        ∀ t : T, p.1 + p.2.1 (t₀, t) ∈ K := Iff.rfl

@[simp, grind =]
theorem mem_constrainedGeometricRoughPathSet_iff {B : V →L[ℝ] V →L[ℝ] W} {σ : W →L[ℝ] W}
    {α : ℝ≥0} {t₀ : T} {K : Set V}
    {p : V × (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W)} :
    p ∈ constrainedGeometricRoughPathSet B σ α T t₀ K ↔
      IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (p.2.1 st, p.2.2 st)) ∧
        (∀ s t : T,
          IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap (p.2.1 (s, t), p.2.2 (s, t))) ∧
        ∀ t : T, p.1 + p.2.1 (t₀, t) ∈ K := Iff.rfl

private lemma continuous_pairEval (α : ℝ≥0) (s t : T) :
    Continuous (fun X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W ↦
      (X.1 (s, t), X.2 (s, t))) :=
  ((TwoParamHolderSpace.evalCLM s t).continuous.comp continuous_fst).prodMk
    ((TwoParamHolderSpace.evalCLM s t).continuous.comp continuous_snd)

end RoughPathMemAndConstrained

section RoughPathClosedAndComplete

variable {V : Type v} {W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Chen rough path locus `holderRoughPathSet B α T` is closed in
$\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W)$. -/
theorem isClosed_holderRoughPathSet (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type u)
    [PseudoMetricSpace T] :
    IsClosed (holderRoughPathSet B α T) := by
  have heq : holderRoughPathSet B α T =
      ⋂ (s : T) (u : T) (t : T),
        {X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W |
          (X.1 (s, t), X.2 (s, t)) =
            chenMul B.toLinearMap₁₂ (X.1 (s, u), X.2 (s, u)) (X.1 (u, t), X.2 (u, t))} := by
    ext X
    simp [mem_holderRoughPathSet_iff, isChenMultiplicative_iff]
  rw [heq]
  refine isClosed_iInter fun s ↦ isClosed_iInter fun u ↦ isClosed_iInter fun t ↦ ?_
  exact isClosed_eq (continuous_pairEval α s t)
    ((continuous_chenMul_clm B).comp
      ((continuous_pairEval α s u).prodMk (continuous_pairEval α u t)))

/-- The weakly geometric rough path locus `geometricHolderRoughPathSet B σ α T` is closed in
$\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W)$. -/
theorem isClosed_geometricHolderRoughPathSet (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0)
    (T : Type u) [PseudoMetricSpace T] :
    IsClosed (geometricHolderRoughPathSet B σ α T) := by
  have heq : geometricHolderRoughPathSet B σ α T =
      holderRoughPathSet B α T ∩
        ⋂ (s : T) (t : T),
          (fun X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W ↦
            (X.1 (s, t), X.2 (s, t))) ⁻¹'
              {p : V × W | IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap p} := by
    ext X
    simp [mem_geometricHolderRoughPathSet_iff, mem_holderRoughPathSet_iff]
  rw [heq]
  have hdiag : Continuous fun v : V ↦ B.toLinearMap₁₂ v v :=
    B.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
  have hgeom : IsClosed {p : V × W | IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap p} :=
    isClosed_setOf_isGeometricStepTwo hdiag σ.continuous
  exact (isClosed_holderRoughPathSet B α T).inter
    (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ hgeom.preimage (continuous_pairEval α s t))

/-- When $V$ and $W$ are Banach spaces, `HolderRoughPath B α T` is a complete metric space. -/
instance instCompleteSpaceHolderRoughPath [CompleteSpace V] [CompleteSpace W]
    (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type u) [PseudoMetricSpace T] :
    CompleteSpace (HolderRoughPath B α T) :=
  (isClosed_holderRoughPathSet B α T).completeSpace_coe

/-- When $V$ and $W$ are Banach spaces, `GeometricHolderRoughPath B σ α T` is a complete metric
space. -/
instance instCompleteSpaceGeometricHolderRoughPath [CompleteSpace V] [CompleteSpace W]
    (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0) (T : Type u) [PseudoMetricSpace T] :
    CompleteSpace (GeometricHolderRoughPath B σ α T) :=
  (isClosed_geometricHolderRoughPathSet B σ α T).completeSpace_coe

end RoughPathClosedAndComplete

section ConstrainedClosedAndComplete

variable {T : Type u} {V : Type v} {W : Type w} [PseudoMetricSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- When $K \subseteq V$ is closed, `constrainedHolderRoughPathSet B α T t₀ K` is closed in
$V \times (\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W))$. -/
theorem IsClosed.isClosed_constrainedHolderRoughPathSet {K : Set V} (hK : IsClosed K)
    (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (t₀ : T) :
    IsClosed (constrainedHolderRoughPathSet B α T t₀ K) := by
  have heq : constrainedHolderRoughPathSet B α T t₀ K =
      (Prod.snd ⁻¹' holderRoughPathSet B α T) ∩
        ⋂ t : T,
          (fun p : V × (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) ↦
            p.1 + p.2.1 (t₀, t)) ⁻¹' K := by
    ext p
    simp [mem_constrainedHolderRoughPathSet_iff, mem_holderRoughPathSet_iff]
  rw [heq]
  refine ((isClosed_holderRoughPathSet B α T).preimage continuous_snd).inter
    (isClosed_iInter fun t ↦ hK.preimage ?_)
  exact continuous_fst.add
    ((TwoParamHolderSpace.evalCLM t₀ t).continuous.comp (continuous_fst.comp continuous_snd))

/-- When $K \subseteq V$ is closed, `constrainedGeometricRoughPathSet B σ α T t₀ K` is closed in
$V \times (\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W))$. -/
theorem IsClosed.isClosed_constrainedGeometricRoughPathSet {K : Set V} (hK : IsClosed K)
    (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0) (t₀ : T) :
    IsClosed (constrainedGeometricRoughPathSet B σ α T t₀ K) := by
  have heq : constrainedGeometricRoughPathSet B σ α T t₀ K =
      (Prod.snd ⁻¹' geometricHolderRoughPathSet B σ α T) ∩
        ⋂ t : T,
          (fun p : V × (TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) ↦
            p.1 + p.2.1 (t₀, t)) ⁻¹' K := by
    ext p
    simp [mem_constrainedGeometricRoughPathSet_iff, mem_geometricHolderRoughPathSet_iff, and_assoc]
  rw [heq]
  refine ((isClosed_geometricHolderRoughPathSet B σ α T).preimage continuous_snd).inter
    (isClosed_iInter fun t ↦ hK.preimage ?_)
  exact continuous_fst.add
    ((TwoParamHolderSpace.evalCLM t₀ t).continuous.comp (continuous_fst.comp continuous_snd))

/-- When $V$ and $W$ are Banach spaces and $K \subseteq V$ is closed,
`ConstrainedHolderRoughPath B α T t₀ K` is a complete metric space. -/
theorem IsClosed.completeSpace_constrainedHolderRoughPath [CompleteSpace V] [CompleteSpace W]
    {K : Set V} (hK : IsClosed K) (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (t₀ : T) :
    CompleteSpace (ConstrainedHolderRoughPath B α T t₀ K) :=
  (IsClosed.isClosed_constrainedHolderRoughPathSet hK B α t₀).completeSpace_coe

/-- When $V$ and $W$ are Banach spaces and $K \subseteq V$ is closed,
`ConstrainedGeometricRoughPath B σ α T t₀ K` is a complete metric space. -/
theorem IsClosed.completeSpace_constrainedGeometricRoughPath [CompleteSpace V] [CompleteSpace W]
    {K : Set V} (hK : IsClosed K) (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W) (α : ℝ≥0) (t₀ : T) :
    CompleteSpace (ConstrainedGeometricRoughPath B σ α T t₀ K) :=
  (IsClosed.isClosed_constrainedGeometricRoughPathSet hK B σ α t₀).completeSpace_coe

end ConstrainedClosedAndComplete

section Nonlinearity

variable {V : Type v} {W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma dist_le_one_on_Icc (s t : Set.Icc (0 : ℝ) 1) : dist s t ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [s.property.1, s.property.2, t.property.1, t.property.2], by linarith
      [s.property.1, s.property.2, t.property.1, t.property.2]⟩

private lemma dist_le_rpow_on_Icc {α : ℝ≥0} (hα : α ≤ 1) (s t : Set.Icc (0 : ℝ) 1) :
    dist s t ≤ dist s t ^ (α : ℝ) := by
  by_cases hd : dist s t = 0
  · rw [hd]
    exact Real.rpow_nonneg le_rfl _
  · have hd_pos : 0 < dist s t := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    have hα_real : (α : ℝ) ≤ 1 := by exact_mod_cast hα
    calc
      dist s t = dist s t ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ dist s t ^ (α : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hd_pos (dist_le_one_on_Icc s t) hα_real

private lemma sq_rpow_eq_rpow_two_mul {d : ℝ} (hd : 0 ≤ d) (α : ℝ≥0) :
    (d ^ (α : ℝ)) ^ 2 = d ^ ((2 * α : ℝ≥0) : ℝ) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hd, NNReal.coe_mul, NNReal.coe_ofNat,
    mul_comm]

private noncomputable def rayRoughPathOnIcc (B : V →L[ℝ] V →L[ℝ] W) {α : ℝ≥0} (hα : α ≤ 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ) {L : ℝ≥0}
    (hf : ∀ s t : Set.Icc (0 : ℝ) 1, |f t - f s| ≤ (L : ℝ) * dist s t) (w : V) :
    HolderRoughPath B α (Set.Icc (0 : ℝ) 1) :=
  ⟨(TwoParamHolderSpace.ofHolderWith (L * ‖w‖₊) (fun st ↦ (f st.2 - f st.1) • w)
      (twoParamHolderWith_iff.mpr fun s t ↦ by
        rw [norm_smul, Real.norm_eq_abs, NNReal.coe_mul, coe_nnNorm, mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          ((hf s t).trans (mul_le_mul_of_nonneg_left (dist_le_rpow_on_Icc hα s t) L.coe_nonneg))
          (norm_nonneg w)),
    TwoParamHolderSpace.ofHolderWith (L ^ 2 * ‖B w w‖₊)
      (fun st ↦ ((1 / 2 : ℝ) * (f st.2 - f st.1) ^ 2) • B w w)
      (twoParamHolderWith_iff.mpr fun s t ↦ by
        have hstep : |f t - f s| ≤ (L : ℝ) * dist s t ^ (α : ℝ) :=
          (hf s t).trans (mul_le_mul_of_nonneg_left (dist_le_rpow_on_Icc hα s t) L.coe_nonneg)
        have hsq : (f t - f s) ^ 2 ≤ (L : ℝ) ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
          calc
            (f t - f s) ^ 2 = |f t - f s| ^ 2 := (sq_abs _).symm
            _ ≤ ((L : ℝ) * dist s t ^ (α : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hstep 2
            _ = (L : ℝ) ^ 2 * (dist s t ^ (α : ℝ)) ^ 2 := mul_pow _ _ 2
            _ = (L : ℝ) ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
              rw [sq_rpow_eq_rpow_two_mul dist_nonneg α]
        have hhalf : |(1 / 2 : ℝ) * (f t - f s) ^ 2| ≤
            (L : ℝ) ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          have hnonneg : 0 ≤ (L : ℝ) ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ) :=
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg dist_nonneg _)
          linarith
        rw [norm_smul, Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
          mul_right_comm]
        exact mul_le_mul_of_nonneg_right hhalf (norm_nonneg (B w w)))),
    isChenMultiplicative_iff.mpr fun s q t ↦ by
      have hB (x y : V) : B.toLinearMap₁₂ x y = B x y := rfl
      ext
      · simp only [fst_chenMul, TwoParamHolderSpace.ofHolderWith_apply, ← add_smul]
        congr 1
        ring
      · simp only [snd_chenMul, TwoParamHolderSpace.ofHolderWith_apply, map_smul,
          LinearMap.smul_apply, hB, smul_smul, ← add_smul]
        congr 1
        ring⟩

private lemma fst_rayRoughPathOnIcc_apply (B : V →L[ℝ] V →L[ℝ] W) {α : ℝ≥0} (hα : α ≤ 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ) {L : ℝ≥0}
    (hf : ∀ s t : Set.Icc (0 : ℝ) 1, |f t - f s| ≤ (L : ℝ) * dist s t) (w : V)
    (s t : Set.Icc (0 : ℝ) 1) :
    (rayRoughPathOnIcc B hα f hf w).val.1 (s, t) = (f t - f s) • w := by
  simp only [rayRoughPathOnIcc, TwoParamHolderSpace.ofHolderWith_apply]

/-- Nonlinearity of the Chen rough path locus on $[0, 1]$: whenever $\alpha \le 1$ (in particular
for $0 < \alpha \le 1$) and $B(u, v) \neq 0$, there exist rough paths
$\mathbf{X}, \mathbf{Y} \in \mathscr{C}^\alpha([0, 1], B)$ whose pointwise sum does not belong to
`holderRoughPathSet B α (Set.Icc 0 1)`. -/
theorem exists_holderRoughPath_add_not_mem {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0} (hα : α ≤ 1)
    {u v : V} (hBuv : B u v ≠ 0) :
    ∃ X Y : HolderRoughPath B α (Set.Icc (0 : ℝ) 1),
      X.val + Y.val ∉ holderRoughPathSet B α (Set.Icc (0 : ℝ) 1) := by
  let X := rayRoughPathOnIcc B hα (fun t ↦ (t : ℝ)) (L := 1)
    (fun s t ↦ by simp [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]) u
  let Y := rayRoughPathOnIcc B hα (fun t ↦ (t : ℝ) ^ 2) (L := 2)
    (fun s t ↦ by
      have hfac : (t : ℝ) ^ 2 - (s : ℝ) ^ 2 = ((t : ℝ) + (s : ℝ)) * ((t : ℝ) - (s : ℝ)) := by
        ring
      have hsum : |(t : ℝ) + (s : ℝ)| ≤ (2 : ℝ) := by
        rw [abs_of_nonneg (by linarith [s.property.1, t.property.1])]
        linarith [s.property.2, t.property.2]
      rw [hfac, abs_mul, Subtype.dist_eq, Real.dist_eq, abs_sub_comm, NNReal.coe_ofNat]
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)) v
  refine ⟨X, Y, fun hmem ↦ hBuv ?_⟩
  rw [mem_holderRoughPathSet_iff] at hmem
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hcross : ∀ r : Set.Icc (0 : ℝ) 1,
      ((r : ℝ) * (1 - (r : ℝ) ^ 2)) • B u v +
        ((r : ℝ) ^ 2 * (1 - (r : ℝ))) • B v u = 0 := by
    intro r
    let X₀ := X.val
    let Y₀ := Y.val
    have hZ : (X₀.2 (t₀, t₁) + Y₀.2 (t₀, t₁)) =
        (X₀.2 (t₀, r) + Y₀.2 (t₀, r)) + (X₀.2 (r, t₁) + Y₀.2 (r, t₁)) +
          B.toLinearMap₁₂ (X₀.1 (t₀, r) + Y₀.1 (t₀, r))
            (X₀.1 (r, t₁) + Y₀.1 (r, t₁)) := hmem.snd_eq t₀ r t₁
    have hX : X₀.2 (t₀, t₁) =
        X₀.2 (t₀, r) + X₀.2 (r, t₁) + B.toLinearMap₁₂ (X₀.1 (t₀, r)) (X₀.1 (r, t₁)) :=
      X.property.snd_eq t₀ r t₁
    have hY : Y₀.2 (t₀, t₁) =
        Y₀.2 (t₀, r) + Y₀.2 (r, t₁) + B.toLinearMap₁₂ (Y₀.1 (t₀, r)) (Y₀.1 (r, t₁)) :=
      Y.property.snd_eq t₀ r t₁
    have hB (x y : V) : B.toLinearMap₁₂ x y = B x y := rfl
    rw [hX, hY, hB, hB, hB] at hZ
    simp only [map_add, add_apply] at hZ
    have hbilin : B (X₀.1 (t₀, r)) (Y₀.1 (r, t₁)) + B (Y₀.1 (t₀, r)) (X₀.1 (r, t₁)) = 0 := by
      calc
        B (X₀.1 (t₀, r)) (Y₀.1 (r, t₁)) + B (Y₀.1 (t₀, r)) (X₀.1 (r, t₁))
          = (X₀.2 (t₀, r) + Y₀.2 (t₀, r) + (X₀.2 (r, t₁) + Y₀.2 (r, t₁)) +
              (B (X₀.1 (t₀, r)) (X₀.1 (r, t₁)) + B (Y₀.1 (t₀, r)) (X₀.1 (r, t₁)) +
                (B (X₀.1 (t₀, r)) (Y₀.1 (r, t₁)) + B (Y₀.1 (t₀, r)) (Y₀.1 (r, t₁))))) -
            (X₀.2 (t₀, r) + X₀.2 (r, t₁) + B (X₀.1 (t₀, r)) (X₀.1 (r, t₁)) +
              (Y₀.2 (t₀, r) + Y₀.2 (r, t₁) + B (Y₀.1 (t₀, r)) (Y₀.1 (r, t₁)))) := by abel
        _ = 0 := sub_eq_zero.mpr hZ.symm
    have hX0r : X₀.1 (t₀, r) = (r : ℝ) • u := by
      rw [fst_rayRoughPathOnIcc_apply]
      change ((r : ℝ) - 0) • u = (r : ℝ) • u
      rw [sub_zero]
    have hXr1 : X₀.1 (r, t₁) = (1 - (r : ℝ)) • u :=
      fst_rayRoughPathOnIcc_apply B hα (fun t ↦ (t : ℝ)) _ u r t₁
    have hY0r : Y₀.1 (t₀, r) = ((r : ℝ) ^ 2) • v := by
      rw [fst_rayRoughPathOnIcc_apply]
      change ((r : ℝ) ^ 2 - (0 : ℝ) ^ 2) • v = ((r : ℝ) ^ 2) • v
      norm_num
    have hYr1 : Y₀.1 (r, t₁) = (1 - (r : ℝ) ^ 2) • v := by
      rw [fst_rayRoughPathOnIcc_apply]
      change ((1 : ℝ) ^ 2 - (r : ℝ) ^ 2) • v = (1 - (r : ℝ) ^ 2) • v
      norm_num
    rw [hX0r, hXr1, hY0r, hYr1] at hbilin
    simp only [map_smul, smul_apply, smul_smul] at hbilin
    rwa [mul_comm (1 - (r : ℝ) ^ 2) (r : ℝ), mul_comm (1 - (r : ℝ)) ((r : ℝ) ^ 2)] at hbilin
  have h₂ := congrArg ((8 : ℝ) • ·) (hcross ⟨1 / 2, by norm_num⟩)
  have h₃ := congrArg ((27 / 2 : ℝ) • ·) (hcross ⟨1 / 3, by norm_num⟩)
  simp only [smul_add, smul_smul, smul_zero] at h₂ h₃
  norm_num at h₂ h₃
  have hsub := sub_eq_zero.mpr (h₃.trans h₂.symm)
  have hcancel : ((4 : ℝ) • B u v + B v u) - ((3 : ℝ) • B u v + B v u) =
      ((4 : ℝ) - 3) • B u v := by
    rw [sub_smul]
    abel
  rw [hcancel] at hsub
  norm_num at hsub
  exact hsub

/-- Unpacked Chen-multiplicativity form of `RoughPath.exists_holderRoughPath_add_not_mem` on
$[0, 1]$. -/
theorem exists_add_not_isChenMultiplicative_on_Icc {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}
    (hα : α ≤ 1) {u v : V} (hBuv : B u v ≠ 0) :
    ∃ X Y : HolderRoughPath B α (Set.Icc (0 : ℝ) 1),
      ¬ IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ ((X.val + Y.val).1 st, (X.val +
          Y.val).2 st)) :=
  exists_holderRoughPath_add_not_mem hα hBuv

end Nonlinearity

/-! ### Homogeneous $\alpha$-Hölder root gauge equivalence -/

section HomogeneousGauge

variable {T : Type u} {V : Type v} {W : Type w} [PseudoMetricSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The homogeneous $\alpha$-Hölder root gauge
$\lvert\!\lvert\!\lvert(X, \mathbb{X})\rvert\!\rvert\!\rvert_\alpha =
\|X\|_\alpha + \sqrt{\|\mathbb{X}\|_{2\alpha}}$ on
$\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W)$. -/
noncomputable def homogeneousGauge {α : ℝ≥0}
    (X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) : ℝ :=
  ‖X.1‖ + Real.sqrt ‖X.2‖

/-- Definitional expansion of `RoughPath.homogeneousGauge`. -/
theorem homogeneousGauge_def {α : ℝ≥0}
    (X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) :
    homogeneousGauge X = ‖X.1‖ + Real.sqrt ‖X.2‖ := rfl

/-- Nonnegativity of `RoughPath.homogeneousGauge`. -/
theorem homogeneousGauge_nonneg {α : ℝ≥0}
    (X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) :
    0 ≤ homogeneousGauge X :=
  add_nonneg (norm_nonneg X.1) (Real.sqrt_nonneg ‖X.2‖)

@[simp, grind =]
theorem homogeneousGauge_zero {α : ℝ≥0} :
    homogeneousGauge (0 : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) = 0 := by
  simp [homogeneousGauge_def]

/-- The homogeneous root gauge vanishes if and only if $(X, \mathbb{X}) = 0$. -/
theorem homogeneousGauge_eq_zero_iff {α : ℝ≥0}
    {X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W} :
    homogeneousGauge X = 0 ↔ X = 0 := by
  rw [homogeneousGauge_def,
    add_eq_zero_iff_of_nonneg (norm_nonneg X.1) (Real.sqrt_nonneg ‖X.2‖),
    Real.sqrt_eq_zero (norm_nonneg X.2), norm_eq_zero, norm_eq_zero, Prod.ext_iff]
  rfl

@[simp, grind =]
theorem homogeneousGauge_neg {α : ℝ≥0}
    (X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W) :
    homogeneousGauge (-X) = homogeneousGauge X := by
  simp [homogeneousGauge_def]

/-- Convergence in the inhomogeneous product norm on
$\mathcal{C}_2^\alpha(T, V) \times \mathcal{C}_2^{2\alpha}(T, W)$ is equivalent to convergence to
zero of `RoughPath.homogeneousGauge` applied to differences. -/
theorem tendsto_iff_tendsto_homogeneousGauge_sub {ι : Type*} {l : Filter ι} {α : ℝ≥0}
    {Xseq : ι → TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W}
    {X : TwoParamHolderSpace α T V × TwoParamHolderSpace (2 * α) T W} :
    Filter.Tendsto Xseq l (nhds X) ↔
      Filter.Tendsto (fun n ↦ homogeneousGauge (Xseq n - X)) l (nhds 0) := by
  rw [Prod.tendsto_iff,
    tendsto_iff_norm_sub_tendsto_zero (f := fun n ↦ (Xseq n).1),
    tendsto_iff_norm_sub_tendsto_zero (f := fun n ↦ (Xseq n).2)]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hsqrt : Filter.Tendsto (fun n ↦ Real.sqrt ‖(Xseq n).2 - X.2‖) l (nhds 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h₂
    simpa only [homogeneousGauge_def, Prod.fst_sub, Prod.snd_sub, add_zero] using h₁.add hsqrt
  · intro hg
    have h₁ : Filter.Tendsto (fun n ↦ ‖(Xseq n).1 - X.1‖) l (nhds 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun _ ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _)) hg
    have hsqrt : Filter.Tendsto (fun n ↦ Real.sqrt ‖(Xseq n).2 - X.2‖) l (nhds 0) :=
      squeeze_zero (fun _ ↦ Real.sqrt_nonneg _)
        (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) hg
    have h₂ : Filter.Tendsto (fun n ↦ ‖(Xseq n).2 - X.2‖) l (nhds 0) := by
      have hmul := hsqrt.mul hsqrt
      rw [mul_zero] at hmul
      exact hmul.congr fun _ ↦ Real.mul_self_sqrt (norm_nonneg _)
    exact ⟨h₁, h₂⟩

end HomogeneousGauge

/-! ### Young-regime lift rigidity vs critical $\alpha = 1/2$ Lévy-area non-uniqueness -/

section YoungUniqueness

variable {V : Type u} {W : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Young-regime lift uniqueness: on $[a, b]$, whenever $2\alpha > 1$, any two $\alpha$-Hölder
rough paths sharing the same first-level increment coincide. -/
theorem HolderRoughPath.ext_of_one_lt_two_mul {a b : ℝ} {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}
    (hα : (1 : ℝ) < 2 * (α : ℝ)) {X Y : HolderRoughPath B α (Set.Icc a b)}
    (hfst : X.val.1 = Y.val.1) : X = Y := by
  classical
  apply Subtype.ext
  apply Prod.ext hfst
  ext ⟨s, t⟩
  let Ξ : ℝ × ℝ → W := fun uv ↦
    if h : uv.1 ∈ Set.Icc a b ∧ uv.2 ∈ Set.Icc a b then
      X.val.2 (⟨uv.1, h.1⟩, ⟨uv.2, h.2⟩) - Y.val.2 (⟨uv.1, h.1⟩, ⟨uv.2, h.2⟩)
    else 0
  have hadd : ∀ ⦃p q r : ℝ⦄, p ∈ Set.Icc a b → q ∈ Set.Icc a b → r ∈ Set.Icc a b →
      p ≤ q → q ≤ r → Ξ (p, r) = Ξ (p, q) + Ξ (q, r) := by
    intro p q r hp hq hr _ _
    let p' : Set.Icc a b := ⟨p, hp⟩
    let q' : Set.Icc a b := ⟨q, hq⟩
    let r' : Set.Icc a b := ⟨r, hr⟩
    simp only [Ξ, hp, hq, hr, and_self, ↓reduceDIte]
    have hX : X.val.2 (p', r') =
        X.val.2 (p', q') + X.val.2 (q', r') +
          B.toLinearMap₁₂ (X.val.1 (p', q')) (X.val.1 (q', r')) := X.property.snd_eq p' q' r'
    have hY : Y.val.2 (p', r') =
        Y.val.2 (p', q') + Y.val.2 (q', r') +
          B.toLinearMap₁₂ (Y.val.1 (p', q')) (Y.val.1 (q', r')) := Y.property.snd_eq p' q' r'
    have hfst_pq : X.val.1 (p', q') = Y.val.1 (p', q') := congrArg (fun Z ↦ Z (p', q')) hfst
    have hfst_qr : X.val.1 (q', r') = Y.val.1 (q', r') := congrArg (fun Z ↦ Z (q', r')) hfst
    rw [hfst_pq, hfst_qr] at hX
    rw [hX, hY]
    abel
  have hbound : ∀ ⦃p r : ℝ⦄, p ∈ Set.Icc a b → r ∈ Set.Icc a b → p ≤ r →
      ‖Ξ (p, r)‖ ≤ (‖X.val.2 - Y.val.2‖₊ : ℝ) * (r - p) ^ (2 * (α : ℝ)) := by
    intro p r hp hr hpr
    let p' : Set.Icc a b := ⟨p, hp⟩
    let r' : Set.Icc a b := ⟨r, hr⟩
    simp only [Ξ, hp, hr, and_self, ↓reduceDIte, coe_nnNorm]
    have hdist : dist p' r' = r - p := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpr)]
    have hexp : ((2 * α : ℝ≥0) : ℝ) = 2 * (α : ℝ) := by rw [NNReal.coe_mul, NNReal.coe_ofNat]
    simpa only [TwoParamHolderSpace.sub_apply, hdist, hexp] using
      (X.val.2 - Y.val.2).norm_apply_le p' r'
  have hzero := eq_zero_of_additive_of_rpow_sub_le hadd hbound hα
  have hord : ∀ p' r' : Set.Icc a b, (p' : ℝ) ≤ (r' : ℝ) →
      X.val.2 (p', r') = Y.val.2 (p', r') := by
    intro p' r' hpr
    have hz := hzero p'.property r'.property hpr
    simp only [Ξ, p'.property, r'.property, and_self, ↓reduceDIte] at hz
    exact sub_eq_zero.mp hz
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact hord s t hst
  · have hts_fst : X.val.1 (t, s) = Y.val.1 (t, s) := congrArg (fun Z ↦ Z (t, s)) hfst
    have hts_snd : X.val.2 (t, s) = Y.val.2 (t, s) := hord t s hts
    have hXswap : (X.val.1 (s, t), X.val.2 (s, t)) =
        chenInv B.toLinearMap₁₂ (X.val.1 (t, s), X.val.2 (t, s)) :=
      X.property.swap_eq_chenInv t s
    have hYswap : (Y.val.1 (s, t), Y.val.2 (s, t)) =
        chenInv B.toLinearMap₁₂ (Y.val.1 (t, s), Y.val.2 (t, s)) :=
      Y.property.swap_eq_chenInv t s
    have hpair : (X.val.1 (s, t), X.val.2 (s, t)) = (Y.val.1 (s, t), Y.val.2 (s, t)) := by
      rw [hXswap, hYswap, hts_fst, hts_snd]
    exact congrArg Prod.snd hpair

/-- Young-regime lift uniqueness phrased directly as $1 / 2 < \alpha$. -/
theorem HolderRoughPath.ext_of_one_half_lt {a b : ℝ} {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < (α : ℝ)) {X Y : HolderRoughPath B α (Set.Icc a b)}
    (hfst : X.val.1 = Y.val.1) : X = Y :=
  HolderRoughPath.ext_of_one_lt_two_mul (by linarith) hfst

/-- Pure second-level geometric rough path family at the critical exponent $\alpha = 1 / 2$ on
$[0, 1]$ generated by any $\sigma$-antisymmetric element $a \in W$:
$\mathbf{X}_c(s, t) = (0, c(t - s)a)$. -/
noncomputable def pureAreaGeometricRoughPath (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W)
    {a : W} (ha : IsAntisymmetricStepTwo σ.toLinearMap a) (c : ℝ) :
    GeometricHolderRoughPath B σ (1 / 2) (Set.Icc (0 : ℝ) 1) :=
  ⟨(0, TwoParamHolderSpace.ofHolderWith (‖c‖₊ * ‖a‖₊)
      (fun st ↦ (c * ((st.2 : ℝ) - (st.1 : ℝ))) • a)
      (twoParamHolderWith_iff.mpr fun s t ↦ by
        have hexp : ((2 * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, abs_sub_comm, norm_smul,
          Real.norm_eq_abs, abs_mul, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs]
        exact le_of_eq (by ring))),
    isChenMultiplicative_iff.mpr fun s u t ↦ by
      simp only [TwoParamHolderSpace.zero_apply, chenMul_zero_fst_left,
        TwoParamHolderSpace.ofHolderWith_apply, ← add_smul]
      congr 2
      ring,
    fun s t ↦ by
      rw [isGeometricStepTwo_iff]
      have ha0 : a + σ a = 0 := isAntisymmetricStepTwo_iff.mp ha
      simp only [TwoParamHolderSpace.zero_apply, TwoParamHolderSpace.ofHolderWith_apply,
        ContinuousLinearMap.coe_coe, map_smul, ← smul_add, ha0, smul_zero, map_zero]⟩

@[simp, grind =]
theorem fst_pureAreaGeometricRoughPath (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W)
    {a : W} (ha : IsAntisymmetricStepTwo σ.toLinearMap a) (c : ℝ) :
    (pureAreaGeometricRoughPath B σ ha c).val.1 = 0 := rfl

@[simp, grind =]
theorem snd_pureAreaGeometricRoughPath_apply (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W)
    {a : W} (ha : IsAntisymmetricStepTwo σ.toLinearMap a) (c : ℝ) (s t : Set.Icc (0 : ℝ) 1) :
    (pureAreaGeometricRoughPath B σ ha c).val.2 (s, t) = (c * ((t : ℝ) - (s : ℝ))) • a := by
  simp only [pureAreaGeometricRoughPath, TwoParamHolderSpace.ofHolderWith_apply]

/-- Whenever the $\sigma$-antisymmetric area generator $a \in W$ is nonzero, the critical
$\alpha = 1 / 2$ pure-area family $c \mapsto \mathbf{X}_c$ is injective despite every member having
zero first-level increment. -/
theorem pureAreaGeometricRoughPath_injective (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W)
    {a : W} (ha : IsAntisymmetricStepTwo σ.toLinearMap a) (hne : a ≠ 0) :
    Function.Injective (pureAreaGeometricRoughPath B σ ha) := by
  intro c₁ c₂ h
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have heval := congrArg (fun Z : GeometricHolderRoughPath B σ (1 / 2) (Set.Icc (0 : ℝ) 1) ↦
    Z.val.2 (t₀, t₁)) h
  simp only [snd_pureAreaGeometricRoughPath_apply, t₀, t₁, sub_zero, mul_one] at heval
  have hsub : (c₁ - c₂) • a = 0 := by rw [sub_smul, heval, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)

end YoungUniqueness

section LevyArea

open scoped Matrix.Norms.Elementwise

/-- Elementwise matrix norm bound $\|u v^{\mathsf{T}}\| \le 1 \cdot \|u\| \, \|v\|$. -/
theorem norm_finTwoOuterProd_le (u v : Fin 2 → ℝ) :
    ‖finTwoOuterProd ℝ u v‖ ≤ (1 : ℝ) * ‖u‖ * ‖v‖ := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr fun j ↦ ?_
  rw [finTwoOuterProd_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg _)

/-- Continuous $\mathbb{R}$-bilinear outer-product map $(u, v) \mapsto u v^{\mathsf{T}}$ from
$\mathbb{R}^2 \times \mathbb{R}^2$ into $M_2(\mathbb{R})$ equipped with the elementwise norm. -/
noncomputable def outerProdCLM :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.mkContinuous₂ (finTwoOuterProd ℝ) 1 norm_finTwoOuterProd_le

/-- Definitional expansion of `RoughPath.outerProdCLM`. -/
theorem outerProdCLM_def :
    outerProdCLM = LinearMap.mkContinuous₂ (finTwoOuterProd ℝ) 1 norm_finTwoOuterProd_le := rfl

@[simp, grind =]
theorem outerProdCLM_apply (u v : Fin 2 → ℝ) (i j : Fin 2) :
    outerProdCLM u v i j = u i * v j := rfl

@[simp]
theorem toLinearMap₁₂_outerProdCLM : outerProdCLM.toLinearMap₁₂ = finTwoOuterProd ℝ := rfl

/-- Elementwise matrix norm isometry bound $\|M^{\mathsf{T}}\| \le 1 \cdot \|M\|$. -/
theorem norm_finTwoTranspose_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖finTwoTranspose ℝ M‖ ≤ (1 : ℝ) * ‖M‖ := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun j ↦ ?_
  rw [finTwoTranspose_apply]
  exact (norm_le_pi_norm (M j) i).trans (norm_le_pi_norm M j)

/-- Matrix transposition $M \mapsto M^{\mathsf{T}}$ as a continuous $\mathbb{R}$-linear
endomorphism of $M_2(\mathbb{R})$ equipped with the elementwise norm. -/
noncomputable def transposeCLM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.mkContinuous (finTwoTranspose ℝ) 1 norm_finTwoTranspose_le

/-- Definitional expansion of `RoughPath.transposeCLM`. -/
theorem transposeCLM_def :
    transposeCLM = LinearMap.mkContinuous (finTwoTranspose ℝ) 1 norm_finTwoTranspose_le := rfl

@[simp, grind =]
theorem transposeCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    transposeCLM M i j = M j i := rfl

@[simp]
theorem toLinearMap_transposeCLM : transposeCLM.toLinearMap = finTwoTranspose ℝ := rfl

/-- Transpose compatibility $\sigma(B(u, v)) = B(v, u)$ for `RoughPath.outerProdCLM` and
`RoughPath.transposeCLM`. -/
theorem transposeCLM_outerProdCLM (u v : Fin 2 → ℝ) :
    transposeCLM (outerProdCLM u v) = outerProdCLM v u :=
  finTwoTranspose_finTwoOuterProd u v

/-- Canonical critical ($\alpha = 1 / 2$) planar Lévy-area weakly geometric rough path on $[0, 1]$:
$\mathbf{X}_c(s, t) = (0, c(t - s)J)$ where $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
noncomputable def levyAreaGeometricRoughPath (c : ℝ) :
    GeometricHolderRoughPath outerProdCLM transposeCLM (1 / 2) (Set.Icc (0 : ℝ) 1) :=
  pureAreaGeometricRoughPath outerProdCLM transposeCLM isAntisymmetricStepTwo_finTwoSkewMatrix c

/-- Definitional expansion of `RoughPath.levyAreaGeometricRoughPath`. -/
theorem levyAreaGeometricRoughPath_def (c : ℝ) :
    levyAreaGeometricRoughPath c =
      pureAreaGeometricRoughPath outerProdCLM transposeCLM
        isAntisymmetricStepTwo_finTwoSkewMatrix c := rfl

@[simp, grind =]
theorem fst_levyAreaGeometricRoughPath (c : ℝ) : (levyAreaGeometricRoughPath c).val.1 = 0 :=
  fst_pureAreaGeometricRoughPath outerProdCLM transposeCLM
    isAntisymmetricStepTwo_finTwoSkewMatrix c

@[simp, grind =]
theorem snd_levyAreaGeometricRoughPath_apply (c : ℝ) (s t : Set.Icc (0 : ℝ) 1) :
    (levyAreaGeometricRoughPath c).val.2 (s, t) =
      (c * ((t : ℝ) - (s : ℝ))) • finTwoSkewMatrix ℝ :=
  snd_pureAreaGeometricRoughPath_apply outerProdCLM transposeCLM
    isAntisymmetricStepTwo_finTwoSkewMatrix c s t

/-- Critical $\alpha = 1 / 2$ Lévy-area non-uniqueness: the map
$c \mapsto \mathbf{X}_c \in \mathscr{C}_g^{1/2}([0, 1], B, \sigma)$ is injective even though every
$\mathbf{X}_c$ has zero first-level increment. -/
theorem levyAreaGeometricRoughPath_injective : Function.Injective levyAreaGeometricRoughPath :=
  pureAreaGeometricRoughPath_injective outerProdCLM transposeCLM
    isAntisymmetricStepTwo_finTwoSkewMatrix finTwoSkewMatrix_ne_zero

end LevyArea

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

open scoped Matrix.Norms.Elementwise

/-- Positive nontrivial witness for `RoughPath.geometricHolderRoughPathSet` on $[0, 1]$ with
values in $\mathbb{R}^2 \times M_2(\mathbb{R})$: the unit planar Lévy-area rough path is
nonzero and belongs to `geometricHolderRoughPathSet`. -/
theorem exists_mem_geometricHolderRoughPathSet_ne_zero :
    ∃ X : TwoParamHolderSpace (1 / 2) (Set.Icc (0 : ℝ) 1) (Fin 2 → ℝ) ×
        TwoParamHolderSpace (2 * (1 / 2 : ℝ≥0)) (Set.Icc (0 : ℝ) 1)
          (Matrix (Fin 2) (Fin 2) ℝ),
      X ≠ 0 ∧ X ∈ geometricHolderRoughPathSet outerProdCLM transposeCLM (1 / 2)
        (Set.Icc (0 : ℝ) 1) := by
  refine ⟨(levyAreaGeometricRoughPath 1).val, ?_, (levyAreaGeometricRoughPath 1).property⟩
  intro h0
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have heval := congrArg (fun Z :
      TwoParamHolderSpace (1 / 2) (Set.Icc (0 : ℝ) 1) (Fin 2 → ℝ) ×
        TwoParamHolderSpace (2 * (1 / 2 : ℝ≥0)) (Set.Icc (0 : ℝ) 1)
          (Matrix (Fin 2) (Fin 2) ℝ) ↦ Z.2 (t₀, t₁)) h0
  simp only [snd_levyAreaGeometricRoughPath_apply, t₀, t₁, sub_zero, mul_one, one_smul,
    Prod.snd_zero, TwoParamHolderSpace.zero_apply] at heval
  exact finTwoSkewMatrix_ne_zero heval

/-- Positive nontrivial witness for `RoughPath.holderRoughPathSet` on $[0, 1]$ with values in
$\mathbb{R}^2 \times M_2(\mathbb{R})$. -/
theorem exists_mem_holderRoughPathSet_ne_zero :
    ∃ X : TwoParamHolderSpace (1 / 2) (Set.Icc (0 : ℝ) 1) (Fin 2 → ℝ) ×
        TwoParamHolderSpace (2 * (1 / 2 : ℝ≥0)) (Set.Icc (0 : ℝ) 1)
          (Matrix (Fin 2) (Fin 2) ℝ),
      X ≠ 0 ∧ X ∈ holderRoughPathSet outerProdCLM (1 / 2) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨X, hne, hX⟩ := exists_mem_geometricHolderRoughPathSet_ne_zero
  exact ⟨X, hne,
    geometricHolderRoughPathSet_subset_holderRoughPathSet outerProdCLM transposeCLM (1 / 2) hX⟩

/-- Negative nontrivial witness for `RoughPath.holderRoughPathSet` on $[0, 1]$ with values in
$\mathbb{R}^2 \times M_2(\mathbb{R})$: by nonlinearity of the Chen locus, there exists a pair
of two-parameter Hölder maps outside `holderRoughPathSet`. -/
theorem exists_not_mem_holderRoughPathSet :
    ∃ X : TwoParamHolderSpace (1 / 2) (Set.Icc (0 : ℝ) 1) (Fin 2 → ℝ) ×
        TwoParamHolderSpace (2 * (1 / 2 : ℝ≥0)) (Set.Icc (0 : ℝ) 1)
          (Matrix (Fin 2) (Fin 2) ℝ),
      X ∉ holderRoughPathSet outerProdCLM (1 / 2) (Set.Icc (0 : ℝ) 1) := by
  have hB : outerProdCLM (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
  obtain ⟨X, Y, hnot⟩ :=
    exists_holderRoughPath_add_not_mem (B := outerProdCLM) (α := 1 / 2) (by norm_num) hB
  exact ⟨X.val + Y.val, hnot⟩

/-- Negative nontrivial witness for `RoughPath.geometricHolderRoughPathSet` on $[0, 1]$ with
values in $\mathbb{R}^2 \times M_2(\mathbb{R})$. -/
theorem exists_not_mem_geometricHolderRoughPathSet :
    ∃ X : TwoParamHolderSpace (1 / 2) (Set.Icc (0 : ℝ) 1) (Fin 2 → ℝ) ×
        TwoParamHolderSpace (2 * (1 / 2 : ℝ≥0)) (Set.Icc (0 : ℝ) 1)
          (Matrix (Fin 2) (Fin 2) ℝ),
      X ∉ geometricHolderRoughPathSet outerProdCLM transposeCLM (1 / 2)
        (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨X, hnot⟩ := exists_not_mem_holderRoughPathSet
  exact ⟨X, fun hX ↦ hnot
    (geometricHolderRoughPathSet_subset_holderRoughPathSet
      outerProdCLM transposeCLM (1 / 2) hX)⟩

/-- Positive `[Nontrivial]` witness for `RoughPath.HolderRoughPath` and
`RoughPath.holderRoughPathSet`. -/
scoped instance instNontrivialHolderRoughPathLevyArea :
    Nontrivial (HolderRoughPath outerProdCLM (1 / 2) (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨X, hne, hX⟩ := exists_mem_holderRoughPathSet_ne_zero
  exact ⟨⟨0, isChenMultiplicative_iff.mpr fun _ _ _ ↦ by simp⟩, ⟨X, hX⟩,
    fun h ↦ hne (congrArg Subtype.val h.symm)⟩

/-- Positive `[Nontrivial]` witness for `RoughPath.GeometricHolderRoughPath` and
`RoughPath.geometricHolderRoughPathSet`. -/
scoped instance instNontrivialGeometricHolderRoughPathLevyArea :
    Nontrivial
      (GeometricHolderRoughPath outerProdCLM transposeCLM (1 / 2) (Set.Icc (0 : ℝ) 1)) :=
  ⟨levyAreaGeometricRoughPath 0, levyAreaGeometricRoughPath 1,
    fun h ↦ zero_ne_one (levyAreaGeometricRoughPath_injective h)⟩

/-- Positive `[Nontrivial]` witness for `RoughPath.holderRoughPathSet`. -/
example : Nontrivial (Set.Icc (0 : ℝ) 1) ∧ Nontrivial (Fin 2 → ℝ) ∧
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
    ∃ X, X ≠ 0 ∧ X ∈ holderRoughPathSet outerProdCLM (1 / 2) (Set.Icc (0 : ℝ) 1) :=
  ⟨inferInstance, inferInstance, inferInstance, exists_mem_holderRoughPathSet_ne_zero⟩

/-- Negative `[Nontrivial]` witness for `RoughPath.holderRoughPathSet`. -/
example : Nontrivial (Set.Icc (0 : ℝ) 1) ∧ Nontrivial (Fin 2 → ℝ) ∧
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
    ∃ X, X ∉ holderRoughPathSet outerProdCLM (1 / 2) (Set.Icc (0 : ℝ) 1) :=
  ⟨inferInstance, inferInstance, inferInstance, exists_not_mem_holderRoughPathSet⟩

/-- Positive `[Nontrivial]` witness for `RoughPath.geometricHolderRoughPathSet`. -/
example : Nontrivial (Set.Icc (0 : ℝ) 1) ∧ Nontrivial (Fin 2 → ℝ) ∧
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
    ∃ X, X ≠ 0 ∧
      X ∈ geometricHolderRoughPathSet outerProdCLM transposeCLM (1 / 2) (Set.Icc (0 : ℝ) 1) :=
  ⟨inferInstance, inferInstance, inferInstance,
    exists_mem_geometricHolderRoughPathSet_ne_zero⟩

/-- Negative `[Nontrivial]` witness for `RoughPath.geometricHolderRoughPathSet`. -/
example : Nontrivial (Set.Icc (0 : ℝ) 1) ∧ Nontrivial (Fin 2 → ℝ) ∧
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
    ∃ X, X ∉ geometricHolderRoughPathSet outerProdCLM transposeCLM (1 / 2) (Set.Icc (0 : ℝ) 1) :=
  ⟨inferInstance, inferInstance, inferInstance,
    exists_not_mem_geometricHolderRoughPathSet⟩

end Witnesses

end RoughPath
