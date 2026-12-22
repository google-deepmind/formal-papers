module

public import PaperLib.LinearAlgebra.Projectivization.CrossRatio
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Iwasawa
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MaximalCompact
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Algebra.Projectivization.Action
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.LocalAtTarget

/-!
# Topology, Circular Order, and Homogeneous Quotients of the Real Projective Line

Topological, circular-order, and homogeneous-space geometry of $\mathbb{R}\mathbb{P}^1 =
\mathbb{P}(\mathbb{R}^2) \simeq_t \mathrm{OnePoint}\,\mathbb{R}$, continuous actions of
$\mathrm{PGL}(2, \mathbb{R})$ and $\mathrm{PSL}(2, \mathbb{R})$, real cross-ratios, circular triple
orientation, pair separation, properness on distinct $3$- and $4$-tuples, and $\mathrm{SL}(2,
\mathbb{R})$ quotients $\mathrm{SL}(2, \mathbb{R})/\mathrm{SO}(2) \simeq_t \mathbb{H} \simeq_t
\mathbb{D}$ and $\mathrm{SL}(2, \mathbb{R})/B \simeq_t \mathbb{R}\mathbb{P}^1$.

## Main declarations

* `Projectivization.infty`, `Projectivization.ofReal`, `Projectivization.onePointHomeomorph`,
  `Projectivization.instContinuousSMulPGL`, `Projectivization.isOpenQuotientMap_pgl_mk`,
  `Projectivization.isOpenQuotientMap_psl_mk`, `Projectivization.realCrossRatio`,
  `Projectivization.tripleOrient`, `Projectivization.PairsSeparate`.
* `Projectivization.normalizingPGL`, `Projectivization.existsUnique_pgl_smul_three`,
  `Projectivization.existsUnique_psl_smul_three_iff_tripleOrient_eq`,
  `Projectivization.not_three_transitive_psl`,
  `Projectivization.exists_pgl_smul_four_iff_realCrossRatio_eq`,
  `Projectivization.exists_psl_smul_four_iff_realCrossRatio_and_orient_eq`,
  `Projectivization.instProperSMulPGLDistinctTriple`,
  `Projectivization.instProperSMulPSLDistinctTriple`,
  `Projectivization.instProperSMulPGLDistinctQuadruple`,
  `Projectivization.instProperSMulPSLDistinctQuadruple`.
* `Matrix.SpecialLinearGroup.isPathConnected_sl2_real`, `Matrix.SpecialLinearGroup.so2Subgroup`,
  `Matrix.SpecialLinearGroup.sl2QuotSO2HomeomorphUpperHalfPlane`,
  `Matrix.SpecialLinearGroup.sl2QuotSO2HomeomorphUnitDisc`,
  `Matrix.SpecialLinearGroup.sl2PosBorel`, `Matrix.SpecialLinearGroup.sl2QuotBorelHomeomorph`,
  `Matrix.SpecialLinearGroup.pslStabilizerInftyEquivPosBorel`,
  `Matrix.SpecialLinearGroup.pslFixingZeroInftyEquivPosUnits`,
  `Matrix.SpecialLinearGroup.inverseTransposeAut`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization MatrixGroups OnePoint UpperHalfPlane Complex.UnitDisc
open Topology Set

namespace Projectivization

/-! ### 1. Topology and Homeomorphism `OnePoint ℝ ≃ₜ ℙ ℝ (Fin 2 → ℝ)` -/

/-- The point at infinity `[1 : 0]` on the real projective line `ℙ ℝ (Fin 2 → ℝ)`. -/
noncomputable def infty : ℙ ℝ (Fin 2 → ℝ) := mk ℝ ![1, 0] (by simp)

theorem infty_def : infty = mk ℝ ![1, 0] (by simp) := rfl

/-- The affine embedding `x ↦ [x : 1]` of `ℝ` into the real projective line `ℙ ℝ (Fin 2 → ℝ)`. -/
noncomputable def ofReal (x : ℝ) : ℙ ℝ (Fin 2 → ℝ) := mk ℝ ![x, 1] (by simp)

theorem ofReal_def (x : ℝ) : ofReal x = mk ℝ ![x, 1] (by simp) := rfl

@[grind =] theorem equivProjectivization_coe (x : ℝ) :
    OnePoint.equivProjectivization ℝ (x : OnePoint ℝ) = ofReal x := rfl

@[grind =] theorem equivProjectivization_infty :
    OnePoint.equivProjectivization ℝ ∞ = infty := rfl

/-- The affine embedding `Projectivization.ofReal` is injective. -/
theorem ofReal_injective : Function.Injective ofReal := fun _ _ h ↦
  OnePoint.coe_injective ((OnePoint.equivProjectivization ℝ).injective h)

@[simp, grind =] theorem ofReal_inj {x y : ℝ} : ofReal x = ofReal y ↔ x = y :=
  ofReal_injective.eq_iff

@[simp] theorem ofReal_ne_infty (x : ℝ) : ofReal x ≠ infty := fun h ↦
  OnePoint.coe_ne_infty x ((OnePoint.equivProjectivization ℝ).injective h)

@[simp] theorem infty_ne_ofReal (x : ℝ) : infty ≠ ofReal x := (ofReal_ne_infty x).symm

/-- Every point of `ℙ ℝ (Fin 2 → ℝ)` is either `infty` or `ofReal x` for some `x : ℝ`. -/
theorem eq_infty_or_exists_ofReal (p : ℙ ℝ (Fin 2 → ℝ)) :
    p = infty ∨ ∃ x : ℝ, p = ofReal x := by
  obtain ⟨z, rfl⟩ := (OnePoint.equivProjectivization ℝ).surjective p
  induction z using OnePoint.rec with | infty => exact Or.inl rfl | coe x => exact Or.inr ⟨x, rfl⟩

/-- The canonical homeomorphism `OnePoint ℝ ≃ₜ ℙ ℝ (Fin 2 → ℝ)` extending
`OnePoint.equivProjectivization ℝ`. -/
noncomputable def onePointHomeomorph : OnePoint ℝ ≃ₜ ℙ ℝ (Fin 2 → ℝ) where
  toEquiv := OnePoint.equivProjectivization ℝ
  continuous_toFun := OnePoint.contMDiff_equivProjectivization.continuous
  continuous_invFun := OnePoint.contMDiff_equivProjectivization_symm.continuous

theorem onePointHomeomorph_toEquiv :
    onePointHomeomorph.toEquiv = OnePoint.equivProjectivization ℝ := rfl

@[simp, grind =] theorem onePointHomeomorph_apply (z : OnePoint ℝ) :
    onePointHomeomorph z = OnePoint.equivProjectivization ℝ z := rfl

@[simp, grind =] theorem onePointHomeomorph_symm_apply (p : ℙ ℝ (Fin 2 → ℝ)) :
    onePointHomeomorph.symm p = (OnePoint.equivProjectivization ℝ).symm p := rfl

/-- `ℙ ℝ (Fin 2 → ℝ)` is a Hausdorff topological space. -/
instance instT2SpaceRealLine : T2Space (ℙ ℝ (Fin 2 → ℝ)) := onePointHomeomorph.t2Space

/-- `ℙ ℝ (Fin 2 → ℝ)` is compact. -/
instance instCompactSpaceRealLine : CompactSpace (ℙ ℝ (Fin 2 → ℝ)) :=
  onePointHomeomorph.surjective.compactSpace onePointHomeomorph.continuous

/-- `Projectivization.ofReal` is continuous. -/
@[fun_prop] theorem continuous_ofReal : Continuous ofReal :=
  onePointHomeomorph.continuous.comp OnePoint.continuous_coe

/-- `Projectivization.ofReal` is an open embedding `ℝ → ℙ ℝ (Fin 2 → ℝ)`. -/
theorem isOpenEmbedding_ofReal : IsOpenEmbedding ofReal :=
  onePointHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

/-- Quotient topology on `PGL(n, R)` inherited from `GL n R ⧸ Subgroup.center (GL n R)`. -/
instance _root_.Matrix.ProjGenLinGroup.instTopologicalSpacePGL {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [TopologicalSpace R] : TopologicalSpace PGL(n, R) :=
  QuotientGroup.instTopologicalSpace (Subgroup.center (GL n R))

/-- Topological group structure on `PGL(n, R)` over a topological commutative semiring `R`. -/
instance _root_.Matrix.ProjGenLinGroup.instIsTopologicalGroupPGL {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [TopologicalSpace R] [IsTopologicalSemiring R] :
    IsTopologicalGroup PGL(n, R) :=
  QuotientGroup.instIsTopologicalGroup (Subgroup.center (GL n R))

/-- Hausdorff separation on `PGL(n, R)` over a Hausdorff topological commutative semiring `R`. -/
instance _root_.Matrix.ProjGenLinGroup.instT2SpacePGL {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalSemiring R] [T2Space R] :
    T2Space PGL(n, R) := by
  have : IsClosed (Subgroup.center (GL n R) : Set (GL n R)) := by
    have hc : (Subgroup.center (GL n R) : Set (GL n R)) =
        ⋂ g : GL n R, {x : GL n R | g * x = x * g} := by ext x; simp [Subgroup.mem_center_iff]
    rw [hc]; exact isClosed_iInter fun g ↦
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have : T3Space (GL n R ⧸ Subgroup.center (GL n R)) :=
    QuotientGroup.instT3Space (Subgroup.center (GL n R))
  exact inferInstanceAs (T2Space (GL n R ⧸ Subgroup.center (GL n R)))

/-- The quotient projection `GL n R → PGL(n, R)` is an open quotient map. -/
theorem isOpenQuotientMap_pgl_mk {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [IsTopologicalSemiring R] :
    IsOpenQuotientMap (Matrix.ProjGenLinGroup.mk : GL n R → PGL(n, R)) :=
  QuotientGroup.isOpenQuotientMap_mk

/-- The quotient projection `SL(n, R) → PSL(n, R)` is an open quotient map. -/
theorem isOpenQuotientMap_psl_mk {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    IsOpenQuotientMap (QuotientGroup.mk : Matrix.SpecialLinearGroup n R →
      Matrix.ProjectiveSpecialLinearGroup n R) :=
  QuotientGroup.isOpenQuotientMap_mk

@[simp, grind =] theorem pgl_mk_smul {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (g : GL n K) (p : ℙ K (n → K)) : Matrix.ProjGenLinGroup.mk g • p = g • p := by
  induction p using ind with | h v hv => rw [PGL.mk_smul_mk, smul_mk]

/-- Over a topological field `K`, `PGL(n, K)` acts jointly continuously on `ℙ K (n → K)`. -/
instance instContinuousSMulPGL {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] : ContinuousSMul PGL(n, K) (ℙ K (n → K)) where
  continuous_smul :=
    ((isOpenQuotientMap_pgl_mk (n := n) (R := K)).prodMap
      (IsOpenQuotientMap.id (X := ℙ K (n → K)))).isQuotientMap.continuous_iff.mpr
      (continuous_smul.congr fun p ↦ (pgl_mk_smul p.1 p.2).symm)

@[simp, grind =] theorem toPGL_smul {K : Type*} [Field K] (g : PSL(2, K)) (p : ℙ K (Fin 2 → K)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL g • p = g • p := by
  induction g using QuotientGroup.induction_on with | H A =>
  induction p using ind with | h v hv =>
  rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, PGL.mk_smul_mk,
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, smul_mk]; rfl

/-- `OnePoint.equivProjectivization K` is `PGL(2, K)`-equivariant. -/
theorem equivProjectivization_pgl_smul {K : Type*} [Field K] [DecidableEq K]
    (g : PGL(2, K)) (z : OnePoint K) :
    OnePoint.equivProjectivization K (g • z) = g • OnePoint.equivProjectivization K z := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [OnePoint.pglMk_smul, OnePoint.equivProjectivization_smul, pgl_mk_smul]

/-! ### 2. Real Cross-Ratio, Circular Orientation, Pair Separation, and Properness -/

/-- The real-valued cross-ratio of four points in `ℙ ℝ (Fin 2 → ℝ)`. -/
noncomputable def realCrossRatio (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) : ℝ :=
  (detFinTwo p₃.rep p₁.rep * detFinTwo p₂.rep p₀.rep) /
    (detFinTwo p₃.rep p₀.rep * detFinTwo p₂.rep p₁.rep)

theorem realCrossRatio_def (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    realCrossRatio p₀ p₁ p₂ p₃ = (detFinTwo p₃.rep p₁.rep * detFinTwo p₂.rep p₀.rep) /
      (detFinTwo p₃.rep p₀.rep * detFinTwo p₂.rep p₁.rep) := rfl

/-- Scale-independent evaluation of `realCrossRatio` on arbitrary nonzero representatives. -/
theorem realCrossRatio_mk {v₀ v₁ v₂ v₃ : Fin 2 → ℝ}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) :
    realCrossRatio (mk ℝ v₀ hv₀) (mk ℝ v₁ hv₁) (mk ℝ v₂ hv₂) (mk ℝ v₃ hv₃) =
      (detFinTwo v₃ v₁ * detFinTwo v₂ v₀) / (detFinTwo v₃ v₀ * detFinTwo v₂ v₁) := by
  obtain ⟨a₀, ha₀⟩ := exists_smul_eq_mk_rep ℝ v₀ hv₀
  obtain ⟨a₁, ha₁⟩ := exists_smul_eq_mk_rep ℝ v₁ hv₁
  obtain ⟨a₂, ha₂⟩ := exists_smul_eq_mk_rep ℝ v₂ hv₂
  obtain ⟨a₃, ha₃⟩ := exists_smul_eq_mk_rep ℝ v₃ hv₃
  have hc := mul_ne_zero (mul_ne_zero (mul_ne_zero a₀.ne_zero a₁.ne_zero) a₂.ne_zero) a₃.ne_zero
  rw [realCrossRatio_def, ← ha₀, ← ha₁, ← ha₂, ← ha₃]
  simp only [Units.smul_def, detFinTwo_smul_left, detFinTwo_smul_right]
  have h1 : (a₁ : ℝ) * ((a₃ : ℝ) * detFinTwo v₃ v₁) * ((a₀ : ℝ) * ((a₂ : ℝ) * detFinTwo v₂ v₀)) =
      ((a₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ) * (a₃ : ℝ)) * (detFinTwo v₃ v₁ * detFinTwo v₂ v₀) := by ring
  have h2 : (a₀ : ℝ) * ((a₃ : ℝ) * detFinTwo v₃ v₀) * ((a₁ : ℝ) * ((a₂ : ℝ) * detFinTwo v₂ v₁)) =
      ((a₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ) * (a₃ : ℝ)) * (detFinTwo v₃ v₀ * detFinTwo v₂ v₁) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hc]

/-- Affine rational formula for `Projectivization.realCrossRatio` on `ofReal` points. -/
theorem realCrossRatio_ofReal (a b c d : ℝ) :
    realCrossRatio (ofReal a) (ofReal b) (ofReal c) (ofReal d) =
      ((d - b) * (c - a)) / ((d - a) * (c - b)) := by
  rw [ofReal_def, ofReal_def, ofReal_def, ofReal_def, realCrossRatio_mk]; simp [detFinTwo_def]

@[simp, grind =] theorem realCrossRatio_standard (x : ℝ) :
    realCrossRatio (ofReal 0) infty (ofReal x) (ofReal 1) = x := by
  rw [ofReal_def, infty_def, ofReal_def, ofReal_def, realCrossRatio_mk]; simp [detFinTwo_def]

@[simp, grind =] theorem realCrossRatio_infty_zero_one (x : ℝ) :
    realCrossRatio infty (ofReal 0) (ofReal 1) (ofReal x) = x := by
  rw [infty_def, ofReal_def, ofReal_def, ofReal_def, realCrossRatio_mk]; simp [detFinTwo_def]

/-- When `p₀ ≠ p₃` and `p₁ ≠ p₂`, `crossRatio` agrees with `(realCrossRatio : OnePoint ℝ)`. -/
theorem crossRatio_eq_coe_realCrossRatio {p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h₀₃ : p₀ ≠ p₃) (h₁₂ : p₁ ≠ p₂) :
    crossRatio p₀ p₁ p₂ p₃ = (realCrossRatio p₀ p₁ p₂ p₃ : OnePoint ℝ) := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => induction p₃ using ind with | h v₃ hv₃ =>
  have hden := mul_ne_zero ((mk_ne_mk_iff_detFinTwo_ne_zero hv₀ hv₃).mp h₀₃)
    ((mk_ne_mk_iff_detFinTwo_ne_zero hv₁ hv₂).mp h₁₂)
  rw [crossRatio_mk_eq_coe_of_ne_zero hv₀ hv₁ hv₂ hv₃ hden, realCrossRatio_mk, OnePoint.coe_eq_coe,
    detFinTwo_swap v₁ v₃, detFinTwo_swap v₀ v₂, detFinTwo_swap v₀ v₃, detFinTwo_swap v₁ v₂]; ring

@[simp, grind =] theorem realCrossRatio_gl_smul (A : GL (Fin 2) ℝ) (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    realCrossRatio (A • p₀) (A • p₁) (A • p₂) (A • p₃) = realCrossRatio p₀ p₁ p₂ p₃ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => induction p₃ using ind with | h v₃ hv₃ =>
  simp only [smul_mk, realCrossRatio_mk]
  have hs (u w : Fin 2 → ℝ) : detFinTwo (A • u) (A • w) = A.det.val * detFinTwo u w :=
    detFinTwo_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) u w
  rw [hs, hs, hs, hs]
  have hd2 := mul_ne_zero A.det.ne_zero A.det.ne_zero
  have h1 : A.det.val * detFinTwo v₃ v₁ * (A.det.val * detFinTwo v₂ v₀) =
      (A.det.val * A.det.val) * (detFinTwo v₃ v₁ * detFinTwo v₂ v₀) := by ring
  have h2 : A.det.val * detFinTwo v₃ v₀ * (A.det.val * detFinTwo v₂ v₁) =
      (A.det.val * A.det.val) * (detFinTwo v₃ v₀ * detFinTwo v₂ v₁) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hd2]

@[simp, grind =] theorem realCrossRatio_pgl_smul (g : PGL(2, ℝ)) (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    realCrossRatio (g • p₀) (g • p₁) (g • p₂) (g • p₃) = realCrossRatio p₀ p₁ p₂ p₃ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A => simp [realCrossRatio_gl_smul]

@[simp, grind =] theorem realCrossRatio_psl_smul (g : PSL(2, ℝ)) (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    realCrossRatio (g • p₀) (g • p₁) (g • p₂) (g • p₃) = realCrossRatio p₀ p₁ p₂ p₃ := by
  rw [← toPGL_smul g p₀, ← toPGL_smul g p₁, ← toPGL_smul g p₂, ← toPGL_smul g p₃,
    realCrossRatio_pgl_smul]

/-- Klein four-group symmetry `(0 1)(2 3)` for `realCrossRatio`. -/
theorem realCrossRatio_swap_01_23 (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    realCrossRatio p₁ p₀ p₃ p₂ = realCrossRatio p₀ p₁ p₂ p₃ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => induction p₃ using ind with | h v₃ hv₃ =>
  simp only [realCrossRatio_mk]; ring

/-- Klein four-group symmetry `(0 2)(1 3)` for `realCrossRatio`. -/
theorem realCrossRatio_swap_02_13 (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    realCrossRatio p₂ p₃ p₀ p₁ = realCrossRatio p₀ p₁ p₂ p₃ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => induction p₃ using ind with | h v₃ hv₃ =>
  simp only [realCrossRatio_mk, detFinTwo_swap v₃ v₁, detFinTwo_swap v₂ v₀,
    detFinTwo_swap v₂ v₁, detFinTwo_swap v₃ v₀]; ring

/-- Klein four-group symmetry `(0 3)(1 2)` for `realCrossRatio`. -/
theorem realCrossRatio_swap_03_12 (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    realCrossRatio p₃ p₂ p₁ p₀ = realCrossRatio p₀ p₁ p₂ p₃ := by
  rw [← realCrossRatio_swap_01_23 p₃ p₂ p₁ p₀, realCrossRatio_swap_02_13]

/-- Anharmonic inversion symmetry `(2 3)` for `realCrossRatio`. -/
theorem realCrossRatio_swap_23 (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    realCrossRatio p₀ p₁ p₃ p₂ = (realCrossRatio p₀ p₁ p₂ p₃)⁻¹ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => induction p₃ using ind with | h v₃ hv₃ =>
  simp only [realCrossRatio_mk, inv_div]; ring

private lemma plucker_fin_two (v₀ v₁ v₂ v₃ : Fin 2 → ℝ) :
    detFinTwo v₃ v₀ * detFinTwo v₂ v₁ + detFinTwo v₃ v₂ * detFinTwo v₁ v₀ =
      detFinTwo v₃ v₁ * detFinTwo v₂ v₀ := by simp only [detFinTwo_def]; ring

/-- Anharmonic complement symmetry `(1 2)` for `realCrossRatio`. -/
theorem realCrossRatio_swap_12 {p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h₀₃ : p₀ ≠ p₃) (h₁₂ : p₁ ≠ p₂) :
    realCrossRatio p₀ p₂ p₁ p₃ = 1 - realCrossRatio p₀ p₁ p₂ p₃ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => induction p₃ using ind with | h v₃ hv₃ =>
  have h30 := (mk_ne_mk_iff_detFinTwo_ne_zero hv₃ hv₀).mp h₀₃.symm
  have h21 := (mk_ne_mk_iff_detFinTwo_ne_zero hv₂ hv₁).mp h₁₂.symm
  simp only [realCrossRatio_mk, detFinTwo_swap v₂ v₁]
  field_simp [h30, h21]; linear_combination -plucker_fin_two v₀ v₁ v₂ v₃

/-- For pairwise distinct `p₀, p₁, p₂, p₃`, `realCrossRatio p₀ p₁ p₂ p₃` avoids `0` and `1`. -/
theorem realCrossRatio_mem_compl_zero_one {p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    realCrossRatio p₀ p₁ p₂ p₃ ∈ ({0, 1} : Set ℝ)ᶜ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => induction p₃ using ind with | h v₃ hv₃ =>
  have h31 := (mk_ne_mk_iff_detFinTwo_ne_zero hv₃ hv₁).mp h₁₃.symm
  have h20 := (mk_ne_mk_iff_detFinTwo_ne_zero hv₂ hv₀).mp h₀₂.symm
  have h30 := (mk_ne_mk_iff_detFinTwo_ne_zero hv₃ hv₀).mp h₀₃.symm
  have h21 := (mk_ne_mk_iff_detFinTwo_ne_zero hv₂ hv₁).mp h₁₂.symm
  have h32 := (mk_ne_mk_iff_detFinTwo_ne_zero hv₃ hv₂).mp h₂₃.symm
  have h10 := (mk_ne_mk_iff_detFinTwo_ne_zero hv₁ hv₀).mp h₀₁.symm
  rw [realCrossRatio_mk, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨div_ne_zero (mul_ne_zero h31 h20) (mul_ne_zero h30 h21), fun h1 ↦ ?_⟩
  rw [div_eq_one_iff_eq (mul_ne_zero h30 h21)] at h1
  exact mul_ne_zero h32 h10 (by linear_combination plucker_fin_two v₀ v₁ v₂ v₃ + h1)

/-- Continuity of `realCrossRatio` on pairwise distinct 4-tuples in `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem continuous_realCrossRatio_injective :
    Continuous (fun p : {f : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective f} ↦
      realCrossRatio (p.val 0) (p.val 1) (p.val 2) (p.val 3)) := by
  let U : Set (Fin 4 → ℙ ℝ (Fin 2 → ℝ)) := {f | Function.Injective f}
  let q : (Fin 4 → {v : Fin 2 → ℝ // v ≠ 0}) → (Fin 4 → ℙ ℝ (Fin 2 → ℝ)) := Pi.map fun _ ↦ mk' ℝ
  rw [((IsOpenQuotientMap.piMap fun _ ↦ isOpenQuotientMap_mk').restrictPreimage
    U).isQuotientMap.continuous_iff]
  have hc (k : Fin 4) (m : Fin 2) : Continuous (fun v : q ⁻¹' U ↦ (v.val k).val m) :=
    (continuous_apply m).comp (continuous_subtypeVal.comp
      ((continuous_apply k).comp continuous_subtypeVal))
  have hdet (i j : Fin 4) : Continuous (fun v : q ⁻¹' U ↦ detFinTwo (v.val i).val
      (v.val j).val) := by
    simp only [detFinTwo_def]; exact ((hc i 0).mul (hc j 1)).sub ((hc i 1).mul (hc j 0))
  refine (Continuous.div ((hdet 3 1).mul (hdet 2 0))
    ((hdet 3 0).mul (hdet 2 1)) fun v ↦ ?_).congr fun v ↦ ?_
  · have hne (i j : Fin 4) (hij : i ≠ j) :=
      (mk_ne_mk_iff_detFinTwo_ne_zero (v.val i).property (v.val j).property).mp (v.property.ne hij)
    exact mul_ne_zero (hne 3 0 (by decide)) (hne 2 1 (by decide))
  · simp only [Function.comp_apply, Set.restrictPreimage_coe, q, Pi.map_apply, mk'_eq_mk]
    exact (realCrossRatio_mk (v.val 0).property (v.val 1).property (v.val 2).property
        (v.val 3).property).symm

/-- Circular orientation of an ordered triple `(p₀, p₁, p₂)` in `ℙ ℝ (Fin 2 → ℝ)`. -/
noncomputable def tripleOrient (p₀ p₁ p₂ : ℙ ℝ (Fin 2 → ℝ)) : SignType :=
  SignType.sign (detFinTwo p₀.rep p₁.rep * detFinTwo p₁.rep p₂.rep * detFinTwo p₂.rep p₀.rep)

theorem tripleOrient_def (p₀ p₁ p₂ : ℙ ℝ (Fin 2 → ℝ)) :
    tripleOrient p₀ p₁ p₂ = SignType.sign
      (detFinTwo p₀.rep p₁.rep * detFinTwo p₁.rep p₂.rep * detFinTwo p₂.rep p₀.rep) := rfl

/-- Scale-independent evaluation of `tripleOrient` on nonzero vector representatives. -/
theorem tripleOrient_mk {v₀ v₁ v₂ : Fin 2 → ℝ} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    tripleOrient (mk ℝ v₀ hv₀) (mk ℝ v₁ hv₁) (mk ℝ v₂ hv₂) =
      SignType.sign (detFinTwo v₀ v₁ * detFinTwo v₁ v₂ * detFinTwo v₂ v₀) := by
  obtain ⟨a₀, ha₀⟩ := exists_smul_eq_mk_rep ℝ v₀ hv₀
  obtain ⟨a₁, ha₁⟩ := exists_smul_eq_mk_rep ℝ v₁ hv₁
  obtain ⟨a₂, ha₂⟩ := exists_smul_eq_mk_rep ℝ v₂ hv₂
  have hpos := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero a₀.ne_zero a₁.ne_zero) a₂.ne_zero)
  rw [tripleOrient_def, ← ha₀, ← ha₁, ← ha₂]
  simp only [Units.smul_def, detFinTwo_smul_left, detFinTwo_smul_right]
  have hm : (a₁ : ℝ) * ((a₀ : ℝ) * detFinTwo v₀ v₁) * ((a₂ : ℝ) * ((a₁ : ℝ) * detFinTwo v₁ v₂)) *
      ((a₀ : ℝ) * ((a₂ : ℝ) * detFinTwo v₂ v₀)) = ((a₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ)) ^ 2 *
        (detFinTwo v₀ v₁ * detFinTwo v₁ v₂ * detFinTwo v₂ v₀) := by ring
  rw [hm, sign_mul, sign_pos hpos, one_mul]

/-- `tripleOrient p₀ p₁ p₂` is `1` or `-1` if and only if `p₀, p₁, p₂` are pairwise distinct. -/
theorem tripleOrient_eq_one_or_neg_one_iff {p₀ p₁ p₂ : ℙ ℝ (Fin 2 → ℝ)} :
    (tripleOrient p₀ p₁ p₂ = 1 ∨ tripleOrient p₀ p₁ p₂ = -1) ↔
      p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₂ ≠ p₀ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  rw [tripleOrient_mk, mk_ne_mk_iff_detFinTwo_ne_zero hv₀ hv₁,
    mk_ne_mk_iff_detFinTwo_ne_zero hv₁ hv₂, mk_ne_mk_iff_detFinTwo_ne_zero hv₂ hv₀]
  set x := detFinTwo v₀ v₁ * detFinTwo v₁ v₂ * detFinTwo v₂ v₀
  have hx0 : x ≠ 0 ↔ detFinTwo v₀ v₁ ≠ 0 ∧ detFinTwo v₁ v₂ ≠ 0 ∧ detFinTwo v₂ v₀ ≠ 0 := by
    simp [x, and_assoc]
  rw [← hx0]
  rcases lt_trichotomy x 0 with hneg | heq | hpos
  · simp [sign_neg hneg, hneg.ne]
  · simp [heq]
  · simp [sign_pos hpos, hpos.ne']

/-- `GL (Fin 2) ℝ`-equivariance of `tripleOrient`. -/
theorem tripleOrient_gl_smul (A : GL (Fin 2) ℝ) (p₀ p₁ p₂ : ℙ ℝ (Fin 2 → ℝ)) :
    tripleOrient (A • p₀) (A • p₁) (A • p₂) =
      SignType.sign A.det.val * tripleOrient p₀ p₁ p₂ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  simp only [smul_mk, tripleOrient_mk]
  have hs (u w : Fin 2 → ℝ) : detFinTwo (A • u) (A • w) = A.det.val * detFinTwo u w :=
    detFinTwo_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) u w
  rw [hs, hs, hs]
  have hm : A.det.val * detFinTwo v₀ v₁ * (A.det.val * detFinTwo v₁ v₂) *
      (A.det.val * detFinTwo v₂ v₀) =
      A.det.val ^ 2 * (A.det.val * (detFinTwo v₀ v₁ * detFinTwo v₁ v₂ * detFinTwo v₂ v₀)) := by ring
  rw [hm, sign_mul, sign_pos (sq_pos_of_ne_zero A.det.ne_zero), one_mul, sign_mul]

private instance instFactEvenCardFinTwo : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

/-- `PGL(2, ℝ)`-equivariance of `tripleOrient`. -/
theorem tripleOrient_pgl_smul (g : PGL(2, ℝ)) (p₀ p₁ p₂ : ℙ ℝ (Fin 2 → ℝ)) :
    tripleOrient (g • p₀) (g • p₁) (g • p₂) =
      (Matrix.ProjGenLinGroup.signDet g : SignType) * tripleOrient p₀ p₁ p₂ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A => simp [tripleOrient_gl_smul]

@[simp, grind =] theorem tripleOrient_psl_smul (g : PSL(2, ℝ)) (p₀ p₁ p₂ : ℙ ℝ (Fin 2 → ℝ)) :
    tripleOrient (g • p₀) (g • p₁) (g • p₂) = tripleOrient p₀ p₁ p₂ := by
  induction g using QuotientGroup.induction_on with | H A =>
  simp only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
  have hs (p : ℙ ℝ (Fin 2 → ℝ)) : A • p = Matrix.SpecialLinearGroup.toGL A • p := by
    induction p using ind with | h v hv => rfl
  rw [hs, hs, hs, tripleOrient_gl_smul]; simp

/-- Cyclic permutation preserves `tripleOrient`. -/
theorem tripleOrient_cyclic (p₀ p₁ p₂ : ℙ ℝ (Fin 2 → ℝ)) :
    tripleOrient p₁ p₂ p₀ = tripleOrient p₀ p₁ p₂ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => simp only [tripleOrient_mk]; congr 1; ring

/-- Swapping two points negates `tripleOrient`. -/
theorem tripleOrient_swap_12 (p₀ p₁ p₂ : ℙ ℝ (Fin 2 → ℝ)) :
    tripleOrient p₀ p₂ p₁ = -tripleOrient p₀ p₁ p₂ := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  simp only [tripleOrient_mk]
  have hneg : detFinTwo v₀ v₂ * detFinTwo v₂ v₁ * detFinTwo v₁ v₀ =
      -(detFinTwo v₀ v₁ * detFinTwo v₁ v₂ * detFinTwo v₂ v₀) := by simp only [detFinTwo_def]; ring
  rw [hneg, Left.sign_neg]

@[simp, grind =] theorem tripleOrient_zero_infty_one :
    tripleOrient (ofReal 0) infty (ofReal 1) = -1 := by
  rw [ofReal_def, infty_def, ofReal_def, tripleOrient_mk]
  have h : detFinTwo ![0, 1] ![1, 0] * detFinTwo ![1, 0] ![1, 1] * detFinTwo ![1, 1] ![0, 1] =
      (-1 : ℝ) := by simp [detFinTwo_def]
  rw [h, sign_neg (neg_lt_zero.mpr zero_lt_one)]

@[simp, grind =] theorem tripleOrient_zero_infty_neg_one :
    tripleOrient (ofReal 0) infty (ofReal (-1)) = 1 := by
  rw [ofReal_def, infty_def, ofReal_def, tripleOrient_mk]
  have h : detFinTwo ![0, 1] ![1, 0] * detFinTwo ![1, 0] ![-1, 1] * detFinTwo ![-1, 1] ![0, 1] =
      (1 : ℝ) := by simp [detFinTwo_def]
  rw [h, sign_one]

@[simp, grind =] theorem tripleOrient_zero_one_infty :
    tripleOrient (ofReal 0) (ofReal 1) infty = 1 := by
  rw [tripleOrient_swap_12 (ofReal 0) infty (ofReal 1), tripleOrient_zero_infty_one, neg_neg]

/-- Sharp `PGL(2, ℝ)` 3-transitivity on `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem existsUnique_pgl_smul_three {p₀ p₁ p₂ q₀ q₁ q₂ : ℙ ℝ (Fin 2 → ℝ)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    (hq₀₁ : q₀ ≠ q₁) (hq₀₂ : q₀ ≠ q₂) (hq₁₂ : q₁ ≠ q₂) :
    ∃! g : PGL(2, ℝ), g • p₀ = q₀ ∧ g • p₁ = q₁ ∧ g • p₂ = q₂ := by
  classical
  let e := (OnePoint.equivProjectivization ℝ).symm
  have hs (g : PGL(2, ℝ)) (x y : ℙ ℝ (Fin 2 → ℝ)) : g • x = y ↔ g • e x = e y := by
    rw [← (OnePoint.equivProjectivization ℝ).injective.eq_iff, equivProjectivization_pgl_smul]
    simp [e]
  simp_rw [hs]
  exact OnePoint.existsUnique_pgl_smul_three
    (e.injective.ne hp₀₁) (e.injective.ne hp₀₂) (e.injective.ne hp₁₂)
    (e.injective.ne hq₀₁) (e.injective.ne hq₀₂) (e.injective.ne hq₁₂)

private def normMat (v₀ v₁ v₂ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-detFinTwo v₂ v₁ * v₀ 1, detFinTwo v₂ v₁ * v₀ 0],
    ![-detFinTwo v₂ v₀ * v₁ 1, detFinTwo v₂ v₀ * v₁ 0]]

private lemma normMat_mulVec (v₀ v₁ v₂ v : Fin 2 → ℝ) :
    (normMat v₀ v₁ v₂).mulVec v =
      ![detFinTwo v₂ v₁ * detFinTwo v₀ v, detFinTwo v₂ v₀ * detFinTwo v₁ v] := by
  ext i; fin_cases i <;>
    simp only [normMat, detFinTwo_def, Matrix.mulVec_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;> ring

private lemma normMat_det_ne_zero_of_inj {t : Fin 3 → {v : Fin 2 → ℝ // v ≠ 0}}
    (ht : Function.Injective fun i ↦ mk' ℝ (t i)) :
    (normMat (t 0).val (t 1).val (t 2).val).det ≠ 0 := by
  have hd : (normMat (t 0).val (t 1).val (t 2).val).det =
      -(detFinTwo (t 0).val (t 1).val * detFinTwo (t 1).val (t 2).val * detFinTwo (t 2).val
          (t 0).val) := by
    simp only [normMat, detFinTwo_def, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hd, neg_ne_zero]
  have hne (i j : Fin 3) (hij : i ≠ j) :=
    (mk_ne_mk_iff_detFinTwo_ne_zero (t i).property (t j).property).mp (ht.ne hij)
  exact mul_ne_zero (mul_ne_zero (hne 0 1 (by decide)) (hne 1 2 (by decide))) (hne 2 0 (by decide))

/-- The unique element of `PGL(2, ℝ)` normalizing an injective triple `t : Fin 3 → ℙ ℝ (Fin 2 → ℝ)`
to `(ofReal 0, infty, ofReal 1)`. -/
noncomputable def normalizingPGL (t : {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p}) :
    PGL(2, ℝ) :=
  (existsUnique_pgl_smul_three
    (t.property.ne (by decide : (0 : Fin 3) ≠ 1)) (t.property.ne (by decide : (0 : Fin 3) ≠ 2))
    (t.property.ne (by decide : (1 : Fin 3) ≠ 2)) (ofReal_ne_infty 0)
    (ofReal_injective.ne (by norm_num : (0 : ℝ) ≠ 1)) (infty_ne_ofReal 1)).choose

/-- Specification of `Projectivization.normalizingPGL`. -/
theorem normalizingPGL_spec (t : {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p}) :
    normalizingPGL t • t.val 0 = ofReal 0 ∧
      normalizingPGL t • t.val 1 = infty ∧ normalizingPGL t • t.val 2 = ofReal 1 :=
  (existsUnique_pgl_smul_three
    (t.property.ne (by decide : (0 : Fin 3) ≠ 1)) (t.property.ne (by decide : (0 : Fin 3) ≠ 2))
    (t.property.ne (by decide : (1 : Fin 3) ≠ 2)) (ofReal_ne_infty 0)
    (ofReal_injective.ne (by norm_num : (0 : ℝ) ≠ 1)) (infty_ne_ofReal 1)).choose_spec.1

@[simp, grind =] theorem normalizingPGL_smul_zero
    (t : {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p}) :
    normalizingPGL t • t.val 0 = ofReal 0 := (normalizingPGL_spec t).1

@[simp, grind =] theorem normalizingPGL_smul_one
    (t : {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p}) :
    normalizingPGL t • t.val 1 = infty := (normalizingPGL_spec t).2.1

@[simp, grind =] theorem normalizingPGL_smul_two
    (t : {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p}) :
    normalizingPGL t • t.val 2 = ofReal 1 := (normalizingPGL_spec t).2.2

/-- Uniqueness characterization of `Projectivization.normalizingPGL`. -/
theorem eq_normalizingPGL_iff {t : {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p}}
    {g : PGL(2, ℝ)} :
    g = normalizingPGL t ↔
      g • t.val 0 = ofReal 0 ∧ g • t.val 1 = infty ∧ g • t.val 2 = ofReal 1 :=
  ⟨fun h ↦ h ▸ normalizingPGL_spec t, fun hg ↦
    (existsUnique_pgl_smul_three
      (t.property.ne (by decide : (0 : Fin 3) ≠ 1)) (t.property.ne (by decide : (0 : Fin 3) ≠ 2))
      (t.property.ne (by decide : (1 : Fin 3) ≠ 2)) (ofReal_ne_infty 0)
      (ofReal_injective.ne (by norm_num : (0 : ℝ) ≠ 1)) (infty_ne_ofReal 1)).choose_spec.2 g hg⟩

private lemma normalizingPGL_eq_mk_normMat {v : Fin 3 → {w : Fin 2 → ℝ // w ≠ 0}}
    (hinj : Function.Injective fun i ↦ mk' ℝ (v i)) :
    normalizingPGL ⟨fun i ↦ mk' ℝ (v i), hinj⟩ =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
        (normMat (v 0).val (v 1).val (v 2).val) (normMat_det_ne_zero_of_inj hinj)) := by
  symm; rw [eq_normalizingPGL_iff]; refine ⟨?_, ?_, ?_⟩
  · simp only [mk'_eq_mk, pgl_mk_smul, smul_mk, ofReal_def, mk_eq_mk_iff_detFinTwo_eq_zero]
    change detFinTwo ((normMat (v 0).val (v 1).val (v 2).val).mulVec (v 0).val) ![0, 1] = 0
    rw [normMat_mulVec]; simp [detFinTwo_def]
  · simp only [mk'_eq_mk, pgl_mk_smul, smul_mk, infty_def, mk_eq_mk_iff_detFinTwo_eq_zero]
    change detFinTwo ((normMat (v 0).val (v 1).val (v 2).val).mulVec (v 1).val) ![1, 0] = 0
    rw [normMat_mulVec]; simp [detFinTwo_def]
  · simp only [mk'_eq_mk, pgl_mk_smul, smul_mk, ofReal_def, mk_eq_mk_iff_detFinTwo_eq_zero]
    change detFinTwo ((normMat (v 0).val (v 1).val (v 2).val).mulVec (v 2).val) ![1, 1] = 0
    rw [normMat_mulVec]; simp only [detFinTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Continuity of `Projectivization.normalizingPGL` on the space of distinct triples. -/
@[fun_prop] theorem continuous_normalizingPGL : Continuous normalizingPGL := by
  let U : Set (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) := {f | Function.Injective f}
  let q : (Fin 3 → {w : Fin 2 → ℝ // w ≠ 0}) → (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) := Pi.map fun _ ↦ mk' ℝ
  rw [((IsOpenQuotientMap.piMap fun _ ↦ isOpenQuotientMap_mk').restrictPreimage
    U).isQuotientMap.continuous_iff]
  have hinj (v : q ⁻¹' U) : Function.Injective (fun i ↦ mk' ℝ (v.val i)) := v.property
  have hc (k : Fin 3) (m : Fin 2) : Continuous (fun v : q ⁻¹' U ↦ (v.val k).val m) :=
    (continuous_apply m).comp (continuous_subtypeVal.comp
      ((continuous_apply k).comp continuous_subtypeVal))
  have hd (i j : Fin 3) : Continuous (fun v : q ⁻¹' U ↦ detFinTwo (v.val i).val (v.val j).val) := by
    simp only [detFinTwo_def]; exact ((hc i 0).mul (hc j 1)).sub ((hc i 1).mul (hc j 0))
  have hM : Continuous (fun v : q ⁻¹' U ↦ normMat (v.val 0).val (v.val 1).val (v.val 2).val) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [normMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one]
    · exact (hd 2 1).neg.mul (hc 0 1)
    · exact (hd 2 1).mul (hc 0 0)
    · exact (hd 2 0).neg.mul (hc 1 1)
    · exact (hd 2 0).mul (hc 1 0)
  have hadj : Continuous (fun v : q ⁻¹' U ↦ (normMat (v.val 0).val (v.val 1).val
      (v.val 2).val).adjugate) := by
    refine continuous_matrix fun i j ↦ ?_
    have he (r s : Fin 2) := (continuous_apply s).comp ((continuous_apply r).comp hM)
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    · exact he 1 1
    · exact (he 0 1).neg
    · exact (he 1 0).neg
    · exact he 0 0
  have hGL : Continuous (fun v : q ⁻¹' U ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
      (normMat (v.val 0).val (v.val 1).val (v.val 2).val) (normMat_det_ne_zero_of_inj
          (hinj v))) := by
    rw [Units.continuous_iff]
    refine ⟨hM, ((hM.matrix_det.inv₀ fun v ↦ normMat_det_ne_zero_of_inj (hinj v)).smul hadj).congr
      fun v ↦ ?_⟩
    set M := normMat (v.val 0).val (v.val 1).val (v.val 2).val
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (normMat_det_ne_zero_of_inj (hinj v))
    change M.det⁻¹ • M.adjugate =
      (((Matrix.GeneralLinearGroup.mkOfDetNeZero M
        (normMat_det_ne_zero_of_inj (hinj v)))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Matrix.inv_def, Ring.inverse_of_isUnit hu, Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  exact (QuotientGroup.continuous_mk.comp hGL).congr fun v ↦
    (normalizingPGL_eq_mk_normMat (hinj v)).symm

private noncomputable def glPosNorm (a : {A : GL (Fin 2) ℝ // 0 < A.det.val}) : SL(2, ℝ) :=
  ⟨(Real.sqrt a.val.det.val)⁻¹ • (a.val : Matrix (Fin 2) (Fin 2) ℝ), by
    have hd : (a.val : Matrix (Fin 2) (Fin 2) ℝ).det = a.val.det.val := rfl
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt a.property.le, hd,
      inv_mul_cancel₀ a.property.ne']⟩

private lemma toPGL_glPosNorm (a : {A : GL (Fin 2) ℝ // 0 < A.det.val}) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (glPosNorm a : PSL(2, ℝ)) =
      Matrix.ProjGenLinGroup.mk a.val := by
  rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  let s : ℝ := Real.sqrt a.val.det.val
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr a.property).ne'
  refine ⟨Units.mk0 s hs, Units.ext ?_⟩
  rw [Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hmul (r : ℝ) : s⁻¹ * r * s = r := by rw [mul_right_comm, inv_mul_cancel₀ hs, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [glPosNorm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Units.val_mk0, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add] <;> exact hmul _

/-- An element of `PGL(2, ℝ)` lies in the image of `PSL(2, ℝ)` iff its `signDet` is `1`. -/
theorem mem_range_toPGL_iff_signDet_eq_one (g : PGL(2, ℝ)) :
    (∃ h : PSL(2, ℝ), Matrix.ProjectiveSpecialLinearGroup.toPGL h = g) ↔
      (Matrix.ProjGenLinGroup.signDet g : SignType) = 1 := by
  refine ⟨?_, fun hsign ↦ ?_⟩
  · rintro ⟨h, rfl⟩; induction h using QuotientGroup.induction_on with | H A => simp
  · induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    rw [Matrix.ProjGenLinGroup.val_signDet_mk, sign_eq_one_iff] at hsign
    exact ⟨(glPosNorm ⟨A, hsign⟩ : PSL(2, ℝ)), toPGL_glPosNorm ⟨A, hsign⟩⟩

/-- `PSL(2, ℝ)` acts simply transitively on each of the two circular-orientation classes of
pairwise distinct triples in `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem existsUnique_psl_smul_three_iff_tripleOrient_eq {p₀ p₁ p₂ q₀ q₁ q₂ : ℙ ℝ (Fin 2 → ℝ)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    (hq₀₁ : q₀ ≠ q₁) (hq₀₂ : q₀ ≠ q₂) (hq₁₂ : q₁ ≠ q₂) :
    (∃! g : PSL(2, ℝ), g • p₀ = q₀ ∧ g • p₁ = q₁ ∧ g • p₂ = q₂) ↔
      tripleOrient p₀ p₁ p₂ = tripleOrient q₀ q₁ q₂ := by
  refine ⟨?_, fun hor ↦ ?_⟩
  · rintro ⟨g, ⟨h0, h1, h2⟩, -⟩; rw [← h0, ← h1, ← h2, tripleOrient_psl_smul]
  · obtain ⟨γ, hγ, hγu⟩ := existsUnique_pgl_smul_three hp₀₁ hp₀₂ hp₁₂ hq₀₁ hq₀₂ hq₁₂
    have hpor := tripleOrient_eq_one_or_neg_one_iff.mpr ⟨hp₀₁, hp₁₂, hp₀₂.symm⟩
    have hsign : (Matrix.ProjGenLinGroup.signDet γ : SignType) = 1 := by
      have heq := tripleOrient_pgl_smul γ p₀ p₁ p₂
      rw [hγ.1, hγ.2.1, hγ.2.2, ← hor] at heq
      rcases hpor with hp1 | hp1 <;> rw [hp1] at heq <;> simpa using heq.symm
    obtain ⟨g, rfl⟩ := (mem_range_toPGL_iff_signDet_eq_one γ).mpr hsign
    refine ⟨g, by simpa only [toPGL_smul] using hγ, fun g' hg' ↦ ?_⟩
    exact Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
      (hγu _ (by simpa only [toPGL_smul] using hg'))

/-- `PSL(2, ℝ)` is NOT 3-transitive on `ℙ ℝ (Fin 2 → ℝ)` because it preserves circular
orientation. -/
theorem not_three_transitive_psl :
    ¬ MulAction.IsMultiplyPretransitive PSL(2, ℝ) (ℙ ℝ (Fin 2 → ℝ)) 3 := by
  intro h3
  let a : Fin 3 ↪ ℙ ℝ (Fin 2 → ℝ) :=
    ⟨![ofReal 0, infty, ofReal 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let b : Fin 3 ↪ ℙ ℝ (Fin 2 → ℝ) :=
    ⟨![ofReal 0, infty, ofReal (-1)], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  obtain ⟨g, hg⟩ := h3.exists_smul_eq a b
  have h0 : g • ofReal 0 = ofReal 0 := Function.Embedding.ext_iff.mp hg 0
  have h1 : g • infty = infty := Function.Embedding.ext_iff.mp hg 1
  have h2 : g • ofReal 1 = ofReal (-1) := Function.Embedding.ext_iff.mp hg 2
  have hor := tripleOrient_psl_smul g (ofReal 0) infty (ofReal 1)
  rw [h0, h1, h2, tripleOrient_zero_infty_neg_one, tripleOrient_zero_infty_one] at hor
  exact absurd hor (by decide)

/-- Quadruple orbit classification for `PGL(2, ℝ)` on `ℙ ℝ (Fin 2 → ℝ)` via `realCrossRatio`. -/
theorem exists_pgl_smul_four_iff_realCrossRatio_eq {p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℙ ℝ (Fin 2 → ℝ)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₀₃ : p₀ ≠ p₃) (hp₁₂ : p₁ ≠ p₂)
    (hq₀₁ : q₀ ≠ q₁) (hq₀₂ : q₀ ≠ q₂) (hq₀₃ : q₀ ≠ q₃) (hq₁₂ : q₁ ≠ q₂) :
    (∃ g : PGL(2, ℝ), g • p₀ = q₀ ∧ g • p₁ = q₁ ∧ g • p₂ = q₂ ∧ g • p₃ = q₃) ↔
      realCrossRatio p₀ p₁ p₂ p₃ = realCrossRatio q₀ q₁ q₂ q₃ := by
  classical
  let e := (OnePoint.equivProjectivization ℝ).symm
  have hcr : crossRatio p₀ p₁ p₂ p₃ = crossRatio q₀ q₁ q₂ q₃ ↔
      realCrossRatio p₀ p₁ p₂ p₃ = realCrossRatio q₀ q₁ q₂ q₃ := by
    rw [crossRatio_eq_coe_realCrossRatio hp₀₃ hp₁₂, crossRatio_eq_coe_realCrossRatio hq₀₃ hq₁₂,
      OnePoint.coe_eq_coe]
  rw [← hcr]
  have hs (g : PGL(2, ℝ)) (x y : ℙ ℝ (Fin 2 → ℝ)) : g • x = y ↔ g • e x = e y := by
    rw [← (OnePoint.equivProjectivization ℝ).injective.eq_iff, equivProjectivization_pgl_smul]
    simp [e]
  simp_rw [hs]
  rw [OnePoint.exists_pgl_smul_four_iff_crossRatio_eq
    (e.injective.ne hp₀₁) (e.injective.ne hp₀₂) (e.injective.ne hp₁₂)
    (e.injective.ne hq₀₁) (e.injective.ne hq₀₂) (e.injective.ne hq₁₂)]
  simp [OnePoint.crossRatio_def, e]

/-- Quadruple orbit classification for `PSL(2, ℝ)` on `ℙ ℝ (Fin 2 → ℝ)` via `realCrossRatio` and
`tripleOrient`. -/
theorem exists_psl_smul_four_iff_realCrossRatio_and_orient_eq
    {p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℙ ℝ (Fin 2 → ℝ)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₀₃ : p₀ ≠ p₃) (hp₁₂ : p₁ ≠ p₂)
    (hq₀₁ : q₀ ≠ q₁) (hq₀₂ : q₀ ≠ q₂) (hq₀₃ : q₀ ≠ q₃) (hq₁₂ : q₁ ≠ q₂) :
    (∃ g : PSL(2, ℝ), g • p₀ = q₀ ∧ g • p₁ = q₁ ∧ g • p₂ = q₂ ∧ g • p₃ = q₃) ↔
      realCrossRatio p₀ p₁ p₂ p₃ = realCrossRatio q₀ q₁ q₂ q₃ ∧
        tripleOrient p₀ p₁ p₂ = tripleOrient q₀ q₁ q₂ := by
  refine ⟨fun ⟨g, h0, h1, h2, h3⟩ ↦
    ⟨by rw [← h0, ← h1, ← h2, ← h3, realCrossRatio_psl_smul],
      by rw [← h0, ← h1, ← h2, tripleOrient_psl_smul]⟩, fun ⟨hcr, hor⟩ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := (exists_pgl_smul_four_iff_realCrossRatio_eq
    hp₀₁ hp₀₂ hp₀₃ hp₁₂ hq₀₁ hq₀₂ hq₀₃ hq₁₂).mpr hcr
  obtain ⟨g, hg, -⟩ := (existsUnique_psl_smul_three_iff_tripleOrient_eq
    hp₀₁ hp₀₂ hp₁₂ hq₀₁ hq₀₂ hq₁₂).mpr hor
  have hgeq : Matrix.ProjectiveSpecialLinearGroup.toPGL g = γ :=
    (existsUnique_pgl_smul_three hp₀₁ hp₀₂ hp₁₂ hq₀₁ hq₀₂ hq₁₂).unique
      (by simpa only [toPGL_smul] using hg) ⟨hγ.1, hγ.2.1, hγ.2.2.1⟩
  exact ⟨g, hg.1, hg.2.1, hg.2.2, by rw [← toPGL_smul, hgeq, hγ.2.2.2]⟩

/-- Pair separation on the real projective circle: `(p₀, p₁)` separates `(p₂, p₃)` if `p₂` and
`p₃` lie in opposite circular orientations relative to `(p₀, p₁)`. -/
def PairsSeparate (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  tripleOrient p₀ p₂ p₁ * tripleOrient p₀ p₃ p₁ = -1

theorem pairsSeparate_def (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    PairsSeparate p₀ p₁ p₂ p₃ = (tripleOrient p₀ p₂ p₁ * tripleOrient p₀ p₃ p₁ = -1) := rfl

@[grind =] theorem pairsSeparate_iff {p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)} :
    PairsSeparate p₀ p₁ p₂ p₃ ↔ tripleOrient p₀ p₂ p₁ * tripleOrient p₀ p₃ p₁ = -1 := Iff.rfl

@[simp, grind =] theorem pairsSeparate_pgl_smul (g : PGL(2, ℝ)) (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    PairsSeparate (g • p₀) (g • p₁) (g • p₂) (g • p₃) ↔ PairsSeparate p₀ p₁ p₂ p₃ := by
  simp only [pairsSeparate_iff, tripleOrient_pgl_smul]
  have hsq : (Matrix.ProjGenLinGroup.signDet g : SignType) *
      (Matrix.ProjGenLinGroup.signDet g : SignType) = 1 := by
    rcases SignType.trichotomy (Matrix.ProjGenLinGroup.signDet g : SignType) with h | h | h
    · simp [h]
    · exact absurd h (Units.ne_zero _)
    · simp [h]
  have hmul : (Matrix.ProjGenLinGroup.signDet g : SignType) * tripleOrient p₀ p₂ p₁ *
      ((Matrix.ProjGenLinGroup.signDet g : SignType) * tripleOrient p₀ p₃ p₁) =
      ((Matrix.ProjGenLinGroup.signDet g : SignType) *
        (Matrix.ProjGenLinGroup.signDet g : SignType)) *
        (tripleOrient p₀ p₂ p₁ * tripleOrient p₀ p₃ p₁) := by simp [mul_assoc, mul_left_comm]
  rw [hmul, hsq, one_mul]

@[simp, grind =] theorem pairsSeparate_psl_smul (g : PSL(2, ℝ)) (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    PairsSeparate (g • p₀) (g • p₁) (g • p₂) (g • p₃) ↔ PairsSeparate p₀ p₁ p₂ p₃ := by
  simp only [pairsSeparate_iff, tripleOrient_psl_smul]

/-- For ANY four points `p₀, p₁, p₂, p₃ ∈ ℙ ℝ (Fin 2 → ℝ)`, `(p₀, p₁)` separates `(p₂, p₃)` iff
`realCrossRatio p₀ p₁ p₂ p₃ < 0`. -/
theorem pairsSeparate_iff_realCrossRatio_neg (p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    PairsSeparate p₀ p₁ p₂ p₃ ↔ realCrossRatio p₀ p₁ p₂ p₃ < 0 := by
  induction p₀ using ind with | h v₀ hv₀ => induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ => induction p₃ using ind with | h v₃ hv₃ =>
  rw [pairsSeparate_iff, tripleOrient_mk, tripleOrient_mk, realCrossRatio_mk]
  set a := detFinTwo v₃ v₁ * detFinTwo v₂ v₀
  set b := detFinTwo v₃ v₀ * detFinTwo v₂ v₁
  set c := detFinTwo v₀ v₁
  have hprod : (detFinTwo v₀ v₂ * detFinTwo v₂ v₁ * detFinTwo v₁ v₀) *
      (detFinTwo v₀ v₃ * detFinTwo v₃ v₁ * detFinTwo v₁ v₀) = c ^ 2 * (a * b) := by
    simp only [a, b, c, detFinTwo_def]; ring
  rw [← sign_mul, hprod]
  by_cases hc : c = 0
  · have hpl : a = b := by
      have hp := plucker_fin_two v₀ v₁ v₂ v₃
      have h10 : detFinTwo v₁ v₀ = 0 := by rw [detFinTwo_swap v₀ v₁]; exact neg_eq_zero.mpr hc
      rw [h10, mul_zero, add_zero] at hp; exact hp.symm
    rw [hc, zero_pow two_ne_zero, zero_mul, sign_zero, hpl]
    by_cases hb : b = 0
    · simp [hb]
    · rw [div_self hb]; norm_num
  · rw [sign_mul, sign_pos (sq_pos_of_ne_zero hc), one_mul, sign_eq_neg_one_iff]
    exact ⟨fun h ↦ by
      rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact div_neg_of_pos_of_neg ha hb
      · exact div_neg_of_neg_of_pos ha hb, fun h ↦ by
      rcases div_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact mul_neg_of_pos_of_neg ha hb
      · exact mul_neg_of_neg_of_pos ha hb⟩

/-- When `p₀ ≠ p₃` and `p₁ ≠ p₂`, `(p₀, p₂)` separates `(p₁, p₃)` iff
`1 < realCrossRatio p₀ p₁ p₂ p₃`. -/
theorem pairsSeparate_02_13_iff {p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h₀₃ : p₀ ≠ p₃) (h₁₂ : p₁ ≠ p₂) :
    PairsSeparate p₀ p₂ p₁ p₃ ↔ 1 < realCrossRatio p₀ p₁ p₂ p₃ := by
  rw [pairsSeparate_iff_realCrossRatio_neg, realCrossRatio_swap_12 h₀₃ h₁₂, sub_neg]

/-- For pairwise distinct `p₀, p₁, p₂, p₃`, `(p₀, p₃)` separates `(p₁, p₂)` iff
`0 < realCrossRatio p₀ p₁ p₂ p₃ ∧ realCrossRatio p₀ p₁ p₂ p₃ < 1`. -/
theorem pairsSeparate_03_12_iff {p₀ p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    PairsSeparate p₀ p₃ p₁ p₂ ↔
      0 < realCrossRatio p₀ p₁ p₂ p₃ ∧ realCrossRatio p₀ p₁ p₂ p₃ < 1 := by
  rw [pairsSeparate_02_13_iff h₀₂ h₁₃, realCrossRatio_swap_23]
  have hmem := realCrossRatio_mem_compl_zero_one h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃
  rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hmem
  set X := realCrossRatio p₀ p₁ p₂ p₃
  rcases lt_trichotomy X 0 with hlt | heq | hgt
  · have hinv : X⁻¹ < 0 := inv_lt_zero.mpr hlt
    exact ⟨fun h ↦ by linarith, fun ⟨h, _⟩ ↦ absurd h (not_lt.mpr hlt.le)⟩
  · exact absurd heq hmem.1
  · exact ⟨fun h ↦ ⟨hgt, (inv_lt_inv₀ zero_lt_one hgt).mp (by simpa using h)⟩,
      fun ⟨_, h1⟩ ↦ by simpa using (inv_lt_inv₀ zero_lt_one hgt).mpr h1⟩

/-- Non-vacuity witness: `(ofReal 0, ofReal 2)` separates `(ofReal 1, ofReal 3)`. -/
theorem pairsSeparate_zero_two_one_three :
    PairsSeparate (ofReal 0) (ofReal 2) (ofReal 1) (ofReal 3) := by
  rw [pairsSeparate_iff_realCrossRatio_neg, realCrossRatio_ofReal]; norm_num

/-- Non-tautology witness: `(ofReal 0, ofReal 1)` does NOT separate `(ofReal 2, ofReal 3)`. -/
theorem not_pairsSeparate_zero_one_two_three :
    ¬ PairsSeparate (ofReal 0) (ofReal 1) (ofReal 2) (ofReal 3) := by
  rw [pairsSeparate_iff_realCrossRatio_neg, realCrossRatio_ofReal]; norm_num

section ProperDistinctTuples

/-- Componentwise action of a group `G` on `{p : ι → X // Function.Injective p}`. -/
instance instMulActionSubtypeInjective {G ι X : Type*} [Group G] [MulAction G X] :
    MulAction G {p : ι → X // Function.Injective p} where
  smul g p := ⟨g • p.val, (MulAction.injective g).comp p.property⟩
  one_smul p := Subtype.ext (one_smul G p.val)
  mul_smul g h p := Subtype.ext (mul_smul g h p.val)

@[simp, grind =] theorem coe_smul_subtypeInjective {G ι X : Type*} [Group G] [MulAction G X]
    (g : G) (p : {p : ι → X // Function.Injective p}) :
    ((g • p : {p : ι → X // Function.Injective p}) : ι → X) = g • p.val := rfl

/-- Joint continuity of the componentwise action on `{p : ι → X // Function.Injective p}`. -/
instance instContinuousSMulSubtypeInjective {G ι X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    ContinuousSMul G {p : ι → X // Function.Injective p} where
  continuous_smul := by
    let hval : Continuous (fun q : G × {p : ι → X // Function.Injective p} ↦ q.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    exact Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_fst.smul ((continuous_apply i).comp hval)) _

@[simp] theorem normalizingPGL_smul (g : PGL(2, ℝ))
    (x : {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p}) :
    normalizingPGL (g • x) = normalizingPGL x * g⁻¹ := by
  symm; rw [eq_normalizingPGL_iff]
  have hs (i : Fin 3) : (normalizingPGL x * g⁻¹) • (g • x).val i = normalizingPGL x • x.val i := by
    change (normalizingPGL x * g⁻¹) • (g • x.val i) = normalizingPGL x • x.val i
    rw [mul_smul, inv_smul_smul]
  rw [hs 0, hs 1, hs 2]; exact normalizingPGL_spec x

/-- `PGL(2, ℝ)` acts properly on pairwise distinct triples in `ℙ ℝ (Fin 2 → ℝ)`. -/
instance instProperSMulPGLDistinctTriple :
    ProperSMul PGL(2, ℝ) {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} where
  isProperMap_smul_pair :=
    (Homeomorph.mk
      ⟨fun gx ↦ (gx.1 • gx.2, gx.2),
       fun yx ↦ ((normalizingPGL yx.1)⁻¹ * normalizingPGL yx.2, yx.2),
       fun ⟨g, x⟩ ↦ Prod.ext (by
         dsimp only
         rw [normalizingPGL_smul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]) rfl,
       fun ⟨y, x⟩ ↦ Prod.ext (Subtype.ext (funext fun i ↦ by
         change (((normalizingPGL y)⁻¹ * normalizingPGL x) • x.val) i = y.val i
         simp only [Pi.smul_apply, mul_smul]
         fin_cases i
         · change (normalizingPGL y)⁻¹ • (normalizingPGL x • x.val 0) = y.val 0
           rw [normalizingPGL_smul_zero x, ← normalizingPGL_smul_zero y, inv_smul_smul]
         · change (normalizingPGL y)⁻¹ • (normalizingPGL x • x.val 1) = y.val 1
           rw [normalizingPGL_smul_one x, ← normalizingPGL_smul_one y, inv_smul_smul]
         · change (normalizingPGL y)⁻¹ • (normalizingPGL x • x.val 2) = y.val 2
           rw [normalizingPGL_smul_two x, ← normalizingPGL_smul_two y, inv_smul_smul])) rfl⟩
      (by fun_prop) (by fun_prop)).isProperMap

private lemma isClosedEmbedding_psl_toPGL :
    IsClosedEmbedding (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℝ) → PGL(2, ℝ)) := by
  let U : Set (GL (Fin 2) ℝ) := {A | 0 < A.det.val}
  let V : Set PGL(2, ℝ) := Matrix.ProjGenLinGroup.mk '' U
  have hcl_range : IsClosed
      (range (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℝ) → PGL(2, ℝ))) := by
    have hcompl : (range (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℝ) → PGL(2, ℝ)))ᶜ =
        Matrix.ProjGenLinGroup.mk '' {A : GL (Fin 2) ℝ | A.det.val < 0} := by
      ext g
      simp only [mem_compl_iff, mem_range, mem_range_toPGL_iff_signDet_eq_one, mem_image,
        mem_ofPred_eq]
      induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
      rw [Matrix.ProjGenLinGroup.val_signDet_mk, sign_eq_one_iff]
      refine ⟨fun h ↦ ⟨A, lt_of_le_of_ne (not_lt.mp h) A.det.ne_zero, rfl⟩, ?_⟩
      rintro ⟨B, hBneg, hmk⟩ hpos
      have hsign := congrArg (fun x ↦ (Matrix.ProjGenLinGroup.signDet x : SignType)) hmk
      rw [Matrix.ProjGenLinGroup.val_signDet_mk, Matrix.ProjGenLinGroup.val_signDet_mk,
        sign_neg hBneg, sign_pos hpos] at hsign
      exact absurd hsign (by decide)
    rw [← isOpen_compl_iff, hcompl]
    exact isOpenQuotientMap_pgl_mk.isOpenMap _
      (isOpen_lt (Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det)
        continuous_const)
  have hpre : Matrix.ProjGenLinGroup.mk ⁻¹' V = U := by
    ext A; refine ⟨fun ⟨B, hB, hAB⟩ ↦ ?_, fun hA ↦ ⟨A, hA, rfl⟩⟩
    have hsign := congrArg (fun x ↦ (Matrix.ProjGenLinGroup.signDet x : SignType)) hAB
    rw [Matrix.ProjGenLinGroup.val_signDet_mk, Matrix.ProjGenLinGroup.val_signDet_mk,
      sign_pos (show 0 < B.det.val from hB)] at hsign
    exact sign_eq_one_iff.mp hsign.symm
  let qU : U → V := fun a ↦ ⟨Matrix.ProjGenLinGroup.mk a.val, ⟨a.val, a.property, rfl⟩⟩
  have hqU : IsQuotientMap qU := (isOpenQuotientMap_pgl_mk.restrictPreimage V).isQuotientMap.comp
    (Homeomorph.setCongr hpre).symm.isQuotientMap
  have hsecU : Continuous (fun a : U ↦ (glPosNorm a : PSL(2, ℝ))) :=
    continuous_quot_mk.comp (Continuous.subtype_mk
      (((Real.continuous_sqrt.comp (Units.continuous_val.comp
        (Matrix.GeneralLinearGroup.continuous_det.comp continuous_subtypeVal))).inv₀
        fun a ↦ (Real.sqrt_pos.mpr a.property).ne').smul
        (Units.continuous_val.comp continuous_subtypeVal)) _)
  have hqUsurj : Function.Surjective qU := fun ⟨_, A, hA, hy⟩ ↦ ⟨⟨A, hA⟩, Subtype.ext hy⟩
  let rV : V → PSL(2, ℝ) := fun v ↦ (glPosNorm (Function.surjInv hqUsurj v) : PSL(2, ℝ))
  have hrV_comp : rV ∘ qU = fun a : U ↦ (glPosNorm a : PSL(2, ℝ)) := funext fun a ↦
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (by
      dsimp only [Function.comp_apply, rV]
      rw [toPGL_glPosNorm, toPGL_glPosNorm]
      exact congrArg Subtype.val (Function.surjInv_eq hqUsurj (qU a)))
  have hrV_cont : Continuous rV := hqU.continuous_iff.mpr (hrV_comp ▸ hsecU)
  have htoPGL_cont :
      Continuous (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℝ) → PGL(2, ℝ)) :=
    (QuotientGroup.isQuotientMap_mk (Subgroup.center SL(2, ℝ))).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp Matrix.SpecialLinearGroup.continuous_toGL)
  have htoV_mem (g : PSL(2, ℝ)) : Matrix.ProjectiveSpecialLinearGroup.toPGL g ∈ V := by
    induction g using QuotientGroup.induction_on with | H s =>
    exact ⟨Matrix.SpecialLinearGroup.toGL s, by simp [U], rfl⟩
  let fV : PSL(2, ℝ) → V := fun g ↦ ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL g, htoV_mem g⟩
  have hrV_fV : rV ∘ fV = id := funext fun g ↦ by
    induction g using QuotientGroup.induction_on with | H s =>
    have hsU : Matrix.SpecialLinearGroup.toGL s ∈ U := by simp [U]
    have h1 : fV (s : PSL(2, ℝ)) = qU ⟨Matrix.SpecialLinearGroup.toGL s, hsU⟩ := Subtype.ext rfl
    have h2 := congrFun hrV_comp ⟨Matrix.SpecialLinearGroup.toGL s, hsU⟩
    dsimp only [Function.comp_apply, id_eq] at h2 ⊢; rw [h1, h2]; congr 1; ext i j; simp [glPosNorm]
  exact ⟨⟨IsInducing.subtypeVal.comp
    (IsInducing.of_comp (htoPGL_cont.subtype_mk htoV_mem) hrV_cont (hrV_fV.symm ▸ IsInducing.id)),
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective⟩, hcl_range⟩

/-- `PSL(2, ℝ)` acts properly on pairwise distinct triples in `ℙ ℝ (Fin 2 → ℝ)`. -/
instance instProperSMulPSLDistinctTriple :
    ProperSMul PSL(2, ℝ) {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} :=
  properSMul_of_isClosedEmbedding Matrix.ProjectiveSpecialLinearGroup.toPGL
    isClosedEmbedding_psl_toPGL fun g x ↦ Subtype.ext (funext fun i ↦ toPGL_smul g (x.val i))

/-- `PGL(2, ℝ)` acts properly on pairwise distinct 4-tuples in `ℙ ℝ (Fin 2 → ℝ)`. -/
instance instProperSMulPGLDistinctQuadruple :
    ProperSMul PGL(2, ℝ) {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} where
  isProperMap_smul_pair := by
    let res : {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} →
        {p : Fin 3 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} :=
      fun p ↦ ⟨fun i ↦ p.val (Fin.castSucc i), fun i j hij ↦ Fin.castSucc_injective _
          (p.property hij)⟩
    have hval : Continuous (Subtype.val :
        {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} → (Fin 4 → ℙ ℝ (Fin 2 → ℝ))) :=
      continuous_subtypeVal
    have hres : Continuous res :=
      Continuous.subtype_mk (continuous_pi fun i ↦ (continuous_apply (Fin.castSucc i)).comp hval) _
    let f : PGL(2, ℝ) × {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} →
        {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} ×
          {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} := fun gx ↦ (gx.1 • gx.2, gx.2)
    let r : {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} ×
          {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} →
        PGL(2, ℝ) × {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} :=
      fun yx ↦ ((normalizingPGL (res yx.1))⁻¹ * normalizingPGL (res yx.2), yx.2)
    have hf_cont : Continuous f := by fun_prop
    have hr_cont : Continuous r :=
      (((continuous_normalizingPGL.comp (hres.comp continuous_fst)).inv).mul
        (continuous_normalizingPGL.comp (hres.comp continuous_snd))).prodMk continuous_snd
    have hrf : r ∘ f = id := funext fun ⟨g, x⟩ ↦ Prod.ext (by
      have hres_smul : res (g • x) = g • res x := rfl
      dsimp only [Function.comp_apply, id_eq, r, f]
      rw [hres_smul, normalizingPGL_smul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one])
      rfl
    have hf_ind : IsInducing f := IsInducing.of_comp hf_cont hr_cont (hrf.symm ▸ IsInducing.id)
    have hrange : range f = {yx | f (r yx) = yx} :=
      Set.ext fun yx ↦ ⟨fun ⟨gx, hgx⟩ ↦ hgx ▸ congrArg f (congrFun hrf gx), fun hyx ↦ ⟨r yx, hyx⟩⟩
    exact (IsClosedEmbedding.mk ⟨hf_ind, Function.LeftInverse.injective (congrFun hrf)⟩
      (hrange ▸ isClosed_eq (hf_cont.comp hr_cont) continuous_id)).isProperMap

/-- `PSL(2, ℝ)` acts properly on pairwise distinct 4-tuples in `ℙ ℝ (Fin 2 → ℝ)`. -/
instance instProperSMulPSLDistinctQuadruple :
    ProperSMul PSL(2, ℝ) {p : Fin 4 → ℙ ℝ (Fin 2 → ℝ) // Function.Injective p} :=
  properSMul_of_isClosedEmbedding Matrix.ProjectiveSpecialLinearGroup.toPGL
    isClosedEmbedding_psl_toPGL fun g x ↦ Subtype.ext (funext fun i ↦ toPGL_smul g (x.val i))

end ProperDistinctTuples

end Projectivization

/-! ### 3. `SL(2, ℝ)` Connectivity, Homogeneous Quotients, Stabilizers, and Contragredient -/

namespace Matrix.SpecialLinearGroup

/-- The maximal compact subgroup `SO(2) ≤ SL(2, ℝ)`. -/
def so2Subgroup : Subgroup SL(2, ℝ) := (unitarySubgroup (GL (Fin 2) ℝ)).comap toGL

theorem so2Subgroup_def : so2Subgroup = (unitarySubgroup (GL (Fin 2) ℝ)).comap toGL := rfl

@[simp, grind =] theorem mem_so2Subgroup_iff {g : SL(2, ℝ)} :
    g ∈ so2Subgroup ↔ toGL g ∈ unitarySubgroup (GL (Fin 2) ℝ) := Iff.rfl

/-- Every rotation matrix `rotation θ` belongs to `so2Subgroup`. -/
theorem rotation_mem_so2Subgroup (θ : ℝ) : rotation θ ∈ so2Subgroup := by
  rw [mem_so2Subgroup_iff, TauCeti.mem_unitarySubgroup_GL_iff, coe_GL_coe_matrix, coe_rotation]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- `so2Subgroup` is the exact stabilizer of `UpperHalfPlane.I` in `SL(2, ℝ)`. -/
theorem stabilizer_upperHalfPlane_I_eq_so2Subgroup :
    MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I = so2Subgroup := by
  ext k; rw [MulAction.mem_stabilizer_iff, smul_I_eq_I_iff, mem_so2Subgroup_iff]
  refine ⟨fun ⟨h11, h10⟩ ↦ ?_, fun hU ↦ ?_⟩
  · rw [TauCeti.mem_unitarySubgroup_GL_iff, coe_GL_coe_matrix]
    have hsq := sq_add_sq_eq_one_of_smul_I_eq_I ((smul_I_eq_I_iff k).mpr ⟨h11, h10⟩)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11, h10]
    · linear_combination hsq
    · ring
    · ring
    · linear_combination hsq
  · have hinv := TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hU
    rw [← map_inv, coe_GL_coe_matrix, coe_GL_coe_matrix, SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two] at hinv
    exact ⟨(congrFun (congrFun hinv 1) 1).symm, (congrFun (congrFun hinv 0) 1).symm⟩

/-- Every element of `so2Subgroup` has the form `rotation θ` for some `θ : ℝ`. -/
theorem exists_rotation_eq_of_mem_so2Subgroup {k : SL(2, ℝ)} (hk : k ∈ so2Subgroup) :
    ∃ θ : ℝ, rotation θ = k := by
  have hkI : k • UpperHalfPlane.I = UpperHalfPlane.I :=
    MulAction.mem_stabilizer_iff.mp (stabilizer_upperHalfPlane_I_eq_so2Subgroup.symm ▸ hk)
  obtain ⟨h11, h10⟩ := (smul_I_eq_I_iff k).mp hkI
  have h01 : k 0 1 = -k 1 0 := by linarith
  have hsq : k 0 0 ^ 2 + k 1 0 ^ 2 = 1 := by
    have h := sq_add_sq_eq_one_of_smul_I_eq_I hkI; rw [h01, neg_sq] at h; exact h
  let w : ℂ := k 0 0 + (-k 1 0 : ℝ) * Complex.I
  have hnorm : ‖w‖ = 1 := by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [w, hsq]
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨w.arg, ext _ _ fun i j ↦ ?_⟩
  have hcos : Real.cos w.arg = k 0 0 := by rw [Complex.cos_arg hw0, hnorm, div_one]; simp [w]
  have hsin : Real.sin w.arg = -k 1 0 := by rw [Complex.sin_arg, hnorm, div_one]; simp [w]
  fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h11, h01]

/-- `SL(2, ℝ)` is path-connected, proved via `TauCeti.iwasawaSLHomeomorph 2`. -/
theorem isPathConnected_sl2_real : IsPathConnected (Set.univ : Set SL(2, ℝ)) := by
  let K := (unitarySubgroup (GL (Fin 2) ℝ)).comap (toGL : SL(2, ℝ) →* _)
  let A := (TauCeti.posDiagonalSubgroup (Fin 2) ℝ).comap (toGL : SL(2, ℝ) →* _)
  let N := (TauCeti.upperUnitriangularGroup (Fin 2) ℝ).comap (toGL : SL(2, ℝ) →* _)
  have hK : PathConnectedSpace K :=
    (show Function.Surjective (fun θ : ℝ ↦ (⟨rotation θ, rotation_mem_so2Subgroup θ⟩ : K)) from
      fun ⟨k, hk⟩ ↦ let ⟨θ, hθ⟩ := exists_rotation_eq_of_mem_so2Subgroup hk; ⟨θ, Subtype.ext hθ⟩
    ).pathConnectedSpace (continuous_rotation.subtype_mk _)
  have hA : PathConnectedSpace A := by
    let fA : ℝ → A := fun t ↦
      ⟨⟨Matrix.diagonal ![Real.exp t, Real.exp (-t)], by
          rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [← Real.exp_add]⟩,
        Subgroup.mem_comap.mpr (TauCeti.mem_posDiagonalSubgroup_iff.mpr
          ⟨![Real.exp t, Real.exp (-t)], fun i ↦ by fin_cases i <;> exact Real.exp_pos _, rfl⟩)⟩
    have hc : Continuous fA := Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact Real.continuous_exp
        · exact continuous_const
        · exact continuous_const
        · exact Real.continuous_exp.comp continuous_neg) _) _
    refine (?_ : Function.Surjective fA).pathConnectedSpace hc
    intro ⟨a, ha⟩
    obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp (Subgroup.mem_comap.mp ha)
    have hmat : (a : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal d := had
    have hdet : d 0 * d 1 = 1 := by
      have h := a.property; rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two] at h; exact h
    refine ⟨Real.log (d 0), Subtype.ext (Subtype.ext ?_)⟩
    change Matrix.diagonal ![Real.exp (Real.log (d 0)), Real.exp (-Real.log (d 0))] =
      (a : Matrix (Fin 2) (Fin 2) ℝ)
    rw [hmat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Real.exp_neg, Real.exp_log (hd 0), eq_inv_of_mul_eq_one_right hdet]
  have hN : PathConnectedSpace N := by
    let fN : ℝ → N := fun x ↦
      ⟨⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩, Subgroup.mem_comap.mpr <| by
        rw [TauCeti.UpperUnitriangularGroup.mem_iff]
        change (!![(1 : ℝ), x; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsUpperUnitriangular
        rw [Matrix.isUpperUnitriangular_def]
        exact ⟨fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp_all,
          fun i ↦ by fin_cases i <;> simp⟩⟩
    have hc : Continuous fN := Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact continuous_const
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const) _) _
    refine (?_ : Function.Surjective fN).pathConnectedSpace hc
    intro ⟨u, hu⟩
    have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp (Subgroup.mem_comap.mp hu)
    refine ⟨u 0 1, Subtype.ext (Subtype.ext ?_)⟩
    ext i j; fin_cases i <;> fin_cases j
    · simpa [fN] using (hu'.apply_diag 0).symm
    · simp [fN]
    · simpa [fN] using (hu'.isUpperTriangular (by decide : (0 : Fin 2) < 1)).symm
    · simpa [fN] using (hu'.apply_diag 1).symm
  have : PathConnectedSpace SL(2, ℝ) :=
    (TauCeti.iwasawaSLHomeomorph 2).surjective.pathConnectedSpace
      (TauCeti.iwasawaSLHomeomorph 2).continuous
  exact isPathConnected_univ

/-- Explicit continuous section `ℍ → SL(2, ℝ)` sending `x + i y` to `!![√y, x / √y; 0, (√y)⁻¹]`. -/
noncomputable def upperHalfPlaneSection (z : ℍ) : SL(2, ℝ) :=
  ⟨!![Real.sqrt z.im, z.re / Real.sqrt z.im; 0, (Real.sqrt z.im)⁻¹], by
    have hs : Real.sqrt z.im ≠ 0 := (Real.sqrt_pos.mpr z.im_pos).ne'
    simp [Matrix.det_fin_two, mul_inv_cancel₀ hs]⟩

@[simp, grind =] theorem upperHalfPlaneSection_smul_I (z : ℍ) :
    upperHalfPlaneSection z • UpperHalfPlane.I = z := by
  have hs : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr z.im_pos
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero (by simp [upperHalfPlaneSection])]
  simp only [upperHalfPlaneSection, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    UpperHalfPlane.coe_I]
  have hsq : (Real.sqrt z.im : ℂ) ^ 2 = (z.im : ℂ) := by exact_mod_cast Real.sq_sqrt z.im_pos.le
  have hmul : (Real.sqrt z.im : ℂ) * ((z.re / Real.sqrt z.im : ℝ) : ℂ) = (z.re : ℂ) := by
    exact_mod_cast mul_div_cancel₀ z.re hs.ne'
  rw [hsq, hmul, add_comm]; exact Complex.re_add_im z

@[fun_prop] theorem continuous_upperHalfPlaneSection : Continuous upperHalfPlaneSection := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have him : Continuous (fun z : ℍ ↦ Real.sqrt z.im) :=
    Real.continuous_sqrt.comp UpperHalfPlane.continuous_im
  have hne (z : ℍ) : Real.sqrt z.im ≠ 0 := (Real.sqrt_pos.mpr z.im_pos).ne'
  fin_cases i <;> fin_cases j <;> dsimp [upperHalfPlaneSection]
  · exact him
  · exact UpperHalfPlane.continuous_re.div him hne
  · exact continuous_const
  · exact him.inv₀ hne

/-- Canonical `SL(2, ℝ)`-equivariant homeomorphism `SL(2, ℝ) ⧸ so2Subgroup ≃ₜ ℍ`. -/
noncomputable def sl2QuotSO2HomeomorphUpperHalfPlane : SL(2, ℝ) ⧸ so2Subgroup ≃ₜ ℍ where
  toFun := Quotient.lift (fun g : SL(2, ℝ) ↦ g • UpperHalfPlane.I) fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I := by
      rw [stabilizer_upperHalfPlane_I_eq_so2Subgroup]; exact QuotientGroup.leftRel_apply.mp hab
    calc a • UpperHalfPlane.I = a • ((a⁻¹ * b) • UpperHalfPlane.I) := by rw [hmem]
      _ = b • UpperHalfPlane.I := by rw [← mul_smul, mul_inv_cancel_left]
  invFun z := QuotientGroup.mk (upperHalfPlaneSection z)
  left_inv q := by
    induction q using QuotientGroup.induction_on with | H g =>
    apply QuotientGroup.eq.mpr
    change (upperHalfPlaneSection (g • UpperHalfPlane.I))⁻¹ * g ∈ so2Subgroup
    rw [← stabilizer_upperHalfPlane_I_eq_so2Subgroup, MulAction.mem_stabilizer_iff,
      mul_smul, inv_smul_eq_iff]
    exact (upperHalfPlaneSection_smul_I (g • UpperHalfPlane.I)).symm
  right_inv := upperHalfPlaneSection_smul_I
  continuous_toFun := continuous_quot_lift _
    (by fun_prop : Continuous fun g : SL(2, ℝ) ↦ g • UpperHalfPlane.I)
  continuous_invFun := continuous_quot_mk.comp continuous_upperHalfPlaneSection

@[simp, grind =] theorem sl2QuotSO2HomeomorphUpperHalfPlane_mk (g : SL(2, ℝ)) :
    sl2QuotSO2HomeomorphUpperHalfPlane (QuotientGroup.mk g) = g • UpperHalfPlane.I := rfl

@[simp, grind =] theorem sl2QuotSO2HomeomorphUpperHalfPlane_smul
    (g : SL(2, ℝ)) (q : SL(2, ℝ) ⧸ so2Subgroup) :
    sl2QuotSO2HomeomorphUpperHalfPlane (g • q) =
      g • sl2QuotSO2HomeomorphUpperHalfPlane q := by
  induction q using QuotientGroup.induction_on with | H h =>
  have hmk : g • (QuotientGroup.mk h : SL(2, ℝ) ⧸ so2Subgroup) = QuotientGroup.mk (g * h) := rfl
  rw [hmk, sl2QuotSO2HomeomorphUpperHalfPlane_mk, sl2QuotSO2HomeomorphUpperHalfPlane_mk, mul_smul]

/-- Canonical homeomorphism `SL(2, ℝ) ⧸ so2Subgroup ≃ₜ 𝔻`. -/
noncomputable def sl2QuotSO2HomeomorphUnitDisc : SL(2, ℝ) ⧸ so2Subgroup ≃ₜ 𝔻 :=
  sl2QuotSO2HomeomorphUpperHalfPlane.trans
    (UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I)

theorem sl2QuotSO2HomeomorphUnitDisc_def : sl2QuotSO2HomeomorphUnitDisc =
    sl2QuotSO2HomeomorphUpperHalfPlane.trans
      (UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I) := rfl

@[simp, grind =] theorem sl2QuotSO2HomeomorphUnitDisc_apply (q : SL(2, ℝ) ⧸ so2Subgroup) :
    sl2QuotSO2HomeomorphUnitDisc q =
      UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I
        (sl2QuotSO2HomeomorphUpperHalfPlane q) := rfl

theorem sl2QuotSO2HomeomorphUnitDisc_mk_one :
    sl2QuotSO2HomeomorphUnitDisc (QuotientGroup.mk 1) = 0 := by ext; simp

/-- The positive Borel subgroup `AN ≤ SL(2, ℝ)` of upper-triangular matrices with positive
diagonal entries. -/
def sl2PosBorel : Subgroup SL(2, ℝ) where
  carrier := {g | g 1 0 = 0 ∧ 0 < g 0 0}
  one_mem' := ⟨rfl, zero_lt_one⟩
  mul_mem' {a b} ha hb :=
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1], by
      have h00 : (a * b : SL(2, ℝ)) 0 0 = a 0 0 * b 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb.1]
      rw [h00]; exact mul_pos ha.2 hb.2⟩
  inv_mem' {a} ha := by
    have hdet : a 0 0 * a 1 1 = 1 := by
      have h := a.property; rw [Matrix.det_fin_two] at h; simpa [ha.1] using h
    have h11 : 0 < a 1 1 := pos_of_mul_pos_right (hdet.symm ▸ zero_lt_one) ha.2.le
    refine ⟨?_, ?_⟩
    · rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [ha.1]
    · rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simpa using h11

@[simp, grind =] theorem mem_sl2PosBorel_iff {g : SL(2, ℝ)} :
    g ∈ sl2PosBorel ↔ g 1 0 = 0 ∧ 0 < g 0 0 := Iff.rfl

theorem sl2PosBorel_coe : (sl2PosBorel : Set SL(2, ℝ)) = {g | g 1 0 = 0 ∧ 0 < g 0 0} := rfl

/-- `-1` does NOT belong to `sl2PosBorel`. -/
theorem neg_one_notMem_sl2PosBorel : (-1 : SL(2, ℝ)) ∉ sl2PosBorel := by
  rw [mem_sl2PosBorel_iff]; rintro ⟨_, hpos⟩; norm_num at hpos

/-- `sl2PosBorel` is contained in `TauCeti.SL2Borel ℝ`. -/
theorem sl2PosBorel_le_sl2Borel : sl2PosBorel ≤ TauCeti.SL2Borel ℝ := fun _ hg ↦
  TauCeti.SL2Borel.mem_iff.mpr hg.1

/-- The full real Borel subgroup `TauCeti.SL2Borel ℝ` is generated by `{-1}` and `sl2PosBorel`. -/
theorem sl2Borel_eq_closure_neg_one_union_sl2PosBorel :
    TauCeti.SL2Borel ℝ = Subgroup.closure ({-1} ∪ (sl2PosBorel : Set SL(2, ℝ))) := by
  apply le_antisymm
  · intro g hg
    rw [TauCeti.SL2Borel.mem_iff] at hg
    have hdet : g 0 0 * g 1 1 = 1 := by
      have h := g.property; rw [Matrix.det_fin_two] at h; simpa [hg] using h
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul_eq_one hdet) with hneg | hpos
    · have heq : g = (-1 : SL(2, ℝ)) * (-g) := by ext i j; simp
      rw [heq]
      exact mul_mem (Subgroup.subset_closure (Or.inl rfl))
        (Subgroup.subset_closure (Or.inr ⟨by simp [hg], by simpa using neg_pos.mpr hneg⟩))
    · exact Subgroup.subset_closure (Or.inr ⟨hg, hpos⟩)
  · rw [Subgroup.closure_le, union_subset_iff]
    exact ⟨singleton_subset_iff.mpr (TauCeti.SL2Borel.mem_iff.mpr (by simp)),
      sl2PosBorel_le_sl2Borel⟩

/-- The stabilizer of `Projectivization.infty` in `SL(2, ℝ)` is `TauCeti.SL2Borel ℝ`. -/
theorem stabilizer_infty_eq_sl2Borel :
    MulAction.stabilizer SL(2, ℝ) Projectivization.infty = TauCeti.SL2Borel ℝ := by
  ext g; rw [MulAction.mem_stabilizer_iff, Projectivization.infty_def]
  have hsmul : g • Projectivization.mk ℝ (![(1 : ℝ), 0] : Fin 2 → ℝ) (by simp) =
      toGL g • Projectivization.mk ℝ (![(1 : ℝ), 0] : Fin 2 → ℝ) (by simp) := rfl
  rw [hsmul, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero,
    TauCeti.SL2Borel.mem_iff]
  change Projectivization.detFinTwo ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(1 : ℝ), 0])
    ![(1 : ℝ), 0] = 0 ↔ _
  simp [Projectivization.detFinTwo_def, Matrix.mulVec_fin_two]

/-- Compactness of `SL(2, ℝ) ⧸ TauCeti.SL2Borel ℝ` via the Iwasawa decomposition. -/
instance instCompactSpaceQuotientSL2Borel : CompactSpace (SL(2, ℝ) ⧸ TauCeti.SL2Borel ℝ) := by
  have : CompactSpace so2Subgroup := isCompact_iff_compactSpace.mp isCompact_comap_unitarySubgroup
  have hsurj : Function.Surjective
      (fun k : so2Subgroup ↦ (k.val : SL(2, ℝ) ⧸ TauCeti.SL2Borel ℝ)) := fun q ↦ by
    induction q using QuotientGroup.induction_on with | H g =>
    obtain ⟨⟨⟨k, hk⟩, ⟨a, ha⟩, ⟨u, hu⟩⟩, hkau, -⟩ := existsUnique_iwasawa g
    dsimp only at hkau
    have haB : a ∈ TauCeti.SL2Borel ℝ := by
      obtain ⟨d, -, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp (Subgroup.mem_comap.mp ha)
      have hmat : (a : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal d := had
      exact TauCeti.SL2Borel.mem_iff.mpr (by simp [hmat])
    have huB : u ∈ TauCeti.SL2Borel ℝ :=
      TauCeti.SL2Borel.mem_iff.mpr
        ((TauCeti.UpperUnitriangularGroup.mem_iff.mp (Subgroup.mem_comap.mp hu)).isUpperTriangular
          (by decide : (0 : Fin 2) < 1))
    refine ⟨⟨k, hk⟩, QuotientGroup.eq.mpr ?_⟩
    rw [← hkau, mul_assoc, inv_mul_cancel_left]; exact mul_mem haB huB
  exact hsurj.compactSpace (continuous_quot_mk.comp continuous_subtypeVal)

/-- Canonical `SL(2, ℝ)`-equivariant homeomorphism `SL(2, ℝ) ⧸ SL2Borel ℝ ≃ₜ ℙ ℝ (Fin 2 → ℝ)`
sending `⟦g⟧` to `g • Projectivization.infty`. -/
noncomputable def sl2QuotBorelHomeomorph :
    SL(2, ℝ) ⧸ TauCeti.SL2Borel ℝ ≃ₜ ℙ ℝ (Fin 2 → ℝ) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (Quotient.lift (fun g : SL(2, ℝ) ↦ g • Projectivization.infty) fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ MulAction.stabilizer SL(2, ℝ) Projectivization.infty := by
          rw [stabilizer_infty_eq_sl2Borel]; exact QuotientGroup.leftRel_apply.mp hab
        calc a • Projectivization.infty = a • ((a⁻¹ * b) • Projectivization.infty) := by rw [hmem]
          _ = b • Projectivization.infty := by rw [← mul_smul, mul_inv_cancel_left])
      ⟨fun q₁ q₂ hq ↦ by
        induction q₁ using QuotientGroup.induction_on with | H a =>
        induction q₂ using QuotientGroup.induction_on with | H b =>
        exact QuotientGroup.eq.mpr (by
          rw [← stabilizer_infty_eq_sl2Borel, MulAction.mem_stabilizer_iff, mul_smul,
            inv_smul_eq_iff]; exact hq.symm),
       fun p ↦ by
        rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩
        · exact ⟨QuotientGroup.mk 1, one_smul _ _⟩
        · let g : SL(2, ℝ) := ⟨!![x, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
          refine ⟨QuotientGroup.mk g, ?_⟩
          change toGL g • Projectivization.mk ℝ (![(1 : ℝ), 0] : Fin 2 → ℝ) (by simp) =
            Projectivization.ofReal x
          rw [Projectivization.smul_mk, Projectivization.ofReal_def,
            Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]
          change Projectivization.detFinTwo ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(1 : ℝ), 0])
            ![x, 1] = 0
          simp [g, Projectivization.detFinTwo_def]⟩)
    (continuous_quot_lift _
      (by fun_prop : Continuous fun g : SL(2, ℝ) ↦ g • Projectivization.infty))

@[simp, grind =] theorem sl2QuotBorelHomeomorph_mk (g : SL(2, ℝ)) :
    sl2QuotBorelHomeomorph (QuotientGroup.mk g) = g • Projectivization.infty := rfl

theorem sl2QuotBorelHomeomorph_mk_one :
    sl2QuotBorelHomeomorph (QuotientGroup.mk 1) = Projectivization.infty := by
  rw [sl2QuotBorelHomeomorph_mk, one_smul]

@[simp, grind =] theorem sl2QuotBorelHomeomorph_smul
    (g : SL(2, ℝ)) (q : SL(2, ℝ) ⧸ TauCeti.SL2Borel ℝ) :
    sl2QuotBorelHomeomorph (g • q) = g • sl2QuotBorelHomeomorph q := by
  induction q using QuotientGroup.induction_on with | H h =>
  have hmk : g • (QuotientGroup.mk h : SL(2, ℝ) ⧸ TauCeti.SL2Borel ℝ) =
      QuotientGroup.mk (g * h) := rfl
  rw [hmk, sl2QuotBorelHomeomorph_mk, sl2QuotBorelHomeomorph_mk, mul_smul]

/-- The point stabilizer of `Projectivization.infty` in `PSL(2, ℝ)` is canonically isomorphic to
`sl2PosBorel`. -/
noncomputable def pslStabilizerInftyEquivPosBorel :
    MulAction.stabilizer PSL(2, ℝ) Projectivization.infty ≃* sl2PosBorel :=
  (MulEquiv.ofBijective
    ({ toFun := fun b : sl2PosBorel ↦ ⟨(b.val : PSL(2, ℝ)), by
         rw [MulAction.mem_stabilizer_iff, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
         exact MulAction.mem_stabilizer_iff.mp
           (stabilizer_infty_eq_sl2Borel.symm ▸ sl2PosBorel_le_sl2Borel b.property)⟩
       map_one' := rfl
       map_mul' := fun _ _ ↦ rfl } :
      sl2PosBorel →* MulAction.stabilizer PSL(2, ℝ) Projectivization.infty)
    ⟨fun x y hxy ↦ by
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp (congrArg Subtype.val hxy) with
        heq | hneg
      · exact Subtype.ext heq.symm
      · exfalso; have h00 : y.val 0 0 = -x.val 0 0 := by rw [hneg]; simp
        linarith [x.property.2, y.property.2],
     fun ⟨q, hq⟩ ↦ by
      induction q using QuotientGroup.induction_on with | H g =>
      have hgB : g ∈ TauCeti.SL2Borel ℝ := by
        rw [← stabilizer_infty_eq_sl2Borel, MulAction.mem_stabilizer_iff]
        rwa [MulAction.mem_stabilizer_iff, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] at hq
      have hg10 : g 1 0 = 0 := TauCeti.SL2Borel.mem_iff.mp hgB
      have hdet : g 0 0 * g 1 1 = 1 := by
        have h := g.property; rw [Matrix.det_fin_two] at h; simpa [hg10] using h
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul_eq_one hdet) with hneg | hpos
      · exact ⟨⟨-g, ⟨by simp [hg10], by simpa using neg_pos.mpr hneg⟩⟩,
          Subtype.ext (Matrix.ProjectiveSpecialLinearGroup.mk_neg g)⟩
      · exact ⟨⟨g, ⟨hg10, hpos⟩⟩, rfl⟩⟩).symm

@[simp, grind =] theorem pslStabilizerInftyEquivPosBorel_symm_coe (b : sl2PosBorel) :
    (pslStabilizerInftyEquivPosBorel.symm b : PSL(2, ℝ)) = (b.val : PSL(2, ℝ)) := rfl

/-- Diagonal matrix `diag(√t, (√t)⁻¹)` in `SL(2, ℝ)` for `t ∈ Units.posSubgroup ℝ`. -/
noncomputable def posUnitDiagSL (t : Units.posSubgroup ℝ) : SL(2, ℝ) :=
  ⟨Matrix.diagonal ![Real.sqrt (t.val : ℝ), (Real.sqrt (t.val : ℝ))⁻¹], by
    have ht : 0 < (t.val : ℝ) := (Units.mem_posSubgroup t.val).mp t.property
    have hs : Real.sqrt (t.val : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [mul_inv_cancel₀ hs]⟩

@[simp, grind =] theorem posUnitDiagSL_smul_ofReal (t : Units.posSubgroup ℝ) (y : ℝ) :
    (posUnitDiagSL t : PSL(2, ℝ)) • Projectivization.ofReal y =
      Projectivization.ofReal ((t.val : ℝ) * y) := by
  have ht : 0 < (t.val : ℝ) := (Units.mem_posSubgroup t.val).mp t.property
  have hs : Real.sqrt (t.val : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
  change toGL (posUnitDiagSL t) • Projectivization.mk ℝ ![y, 1] (by simp) = _
  rw [Projectivization.smul_mk, Projectivization.ofReal_def,
    Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]
  change Projectivization.detFinTwo
    ((Matrix.diagonal ![Real.sqrt (t.val : ℝ), (Real.sqrt (t.val : ℝ))⁻¹]).mulVec ![y, 1])
    ![(t.val : ℝ) * y, 1] = 0
  simp only [Projectivization.detFinTwo_def, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hsq : Real.sqrt (t.val : ℝ) * Real.sqrt (t.val : ℝ) = (t.val : ℝ) := Real.mul_self_sqrt ht.le
  field_simp [hs]; linear_combination y * hsq

@[simp, grind =] theorem posUnitDiagSL_smul_infty (t : Units.posSubgroup ℝ) :
    (posUnitDiagSL t : PSL(2, ℝ)) • Projectivization.infty = Projectivization.infty := by
  rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
  change toGL (posUnitDiagSL t) • Projectivization.mk ℝ ![(1 : ℝ), 0] (by simp) = _
  rw [Projectivization.smul_mk, Projectivization.infty_def,
    Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]
  change Projectivization.detFinTwo
    ((Matrix.diagonal ![Real.sqrt (t.val : ℝ), (Real.sqrt (t.val : ℝ))⁻¹]).mulVec ![(1 : ℝ), 0])
    ![(1 : ℝ), 0] = 0
  simp [Projectivization.detFinTwo_def]

/-- The pointwise stabilizer in `PSL(2, ℝ)` of `{ofReal 0, infty}` is canonically isomorphic to
`Units.posSubgroup ℝ` via hyperbolic dilations `ofReal y ↦ ofReal (t * y)`. -/
noncomputable def pslFixingZeroInftyEquivPosUnits :
    fixingSubgroup PSL(2, ℝ) {Projectivization.ofReal 0, Projectivization.infty} ≃*
      Units.posSubgroup ℝ :=
  (MulEquiv.ofBijective
    ({ toFun := fun t : Units.posSubgroup ℝ ↦ ⟨(posUnitDiagSL t : PSL(2, ℝ)), by
         rw [mem_fixingSubgroup_iff]; rintro p (rfl | rfl) <;> simp⟩
       map_one' := Subtype.ext <| by
         change (posUnitDiagSL 1 : PSL(2, ℝ)) = 1
         have h1 : posUnitDiagSL 1 = 1 := by
           ext i j; fin_cases i <;> fin_cases j <;> simp [posUnitDiagSL]
         rw [h1, QuotientGroup.mk_one]
       map_mul' := fun a b ↦ Subtype.ext <| by
         change (posUnitDiagSL (a * b) : PSL(2, ℝ)) =
           (posUnitDiagSL a : PSL(2, ℝ)) * (posUnitDiagSL b : PSL(2, ℝ))
         have hm : posUnitDiagSL (a * b) = posUnitDiagSL a * posUnitDiagSL b := by
           apply SpecialLinearGroup.ext; rw [SpecialLinearGroup.coe_mul]
           have ha : 0 ≤ (a.val : ℝ) := ((Units.mem_posSubgroup a.val).mp a.property).le
           have h11 : (Real.sqrt ((a * b).val : ℝ))⁻¹ =
               (Real.sqrt (a.val : ℝ))⁻¹ * (Real.sqrt (b.val : ℝ))⁻¹ := by
             change (Real.sqrt ((a.val : ℝ) * (b.val : ℝ)))⁻¹ = _; rw [Real.sqrt_mul ha, mul_inv]
           intro i j; fin_cases i <;> fin_cases j
           · simp [posUnitDiagSL, Real.sqrt_mul ha]
           · simp [posUnitDiagSL]
           · simp [posUnitDiagSL]
           · simpa [posUnitDiagSL] using h11
         rw [hm, QuotientGroup.mk_mul] } :
      Units.posSubgroup ℝ →*
        fixingSubgroup PSL(2, ℝ) {Projectivization.ofReal 0, Projectivization.infty})
    ⟨fun a b hab ↦ by
      have h1 : (posUnitDiagSL a : PSL(2, ℝ)) • Projectivization.ofReal 1 =
          (posUnitDiagSL b : PSL(2, ℝ)) • Projectivization.ofReal 1 :=
        congrArg (fun g : PSL(2, ℝ) ↦ g • Projectivization.ofReal 1) (congrArg Subtype.val hab)
      rw [posUnitDiagSL_smul_ofReal, posUnitDiagSL_smul_ofReal, Projectivization.ofReal_inj,
        mul_one, mul_one] at h1
      exact Subtype.ext (Units.ext h1),
     fun ⟨q, hq⟩ ↦ by
      have hq' := (@mem_fixingSubgroup_iff PSL(2, ℝ) _ _ _ _ q).mp hq
      have hq0 : q • Projectivization.ofReal 0 = Projectivization.ofReal 0 := hq' _ (Or.inl rfl)
      have hqinf : q • Projectivization.infty = Projectivization.infty := hq' _ (Or.inr rfl)
      let b := pslStabilizerInftyEquivPosBorel ⟨q, hqinf⟩
      have hqb : (b.val : PSL(2, ℝ)) = q :=
        (pslStabilizerInftyEquivPosBorel_symm_coe b).symm.trans
          (congrArg Subtype.val (pslStabilizerInftyEquivPosBorel.symm_apply_apply ⟨q, hqinf⟩))
      have hb10 : b.val 1 0 = 0 := b.property.1
      have hb00 : 0 < b.val 0 0 := b.property.2
      have hdet : b.val 0 0 * b.val 1 1 = 1 := by
        have h := b.val.property; rw [Matrix.det_fin_two] at h; simpa [hb10] using h
      have hb01 : b.val 0 1 = 0 := by
        rw [← hqb, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] at hq0
        change toGL b.val • Projectivization.mk ℝ ![(0 : ℝ), 1] (by simp) = _ at hq0
        rw [Projectivization.smul_mk, Projectivization.ofReal_def,
          Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero] at hq0
        change Projectivization.detFinTwo ((b.val : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(0 : ℝ), 1])
          ![(0 : ℝ), 1] = 0 at hq0
        simpa [Projectivization.detFinTwo_def, Matrix.mulVec_fin_two] using hq0
      have htpos : 0 < b.val 0 0 ^ 2 := sq_pos_of_pos hb00
      let u : ℝˣ := Units.mk0 (b.val 0 0 ^ 2) htpos.ne'
      let t : Units.posSubgroup ℝ := ⟨u, (Units.mem_posSubgroup u).mpr htpos⟩
      refine ⟨t, Subtype.ext ?_⟩
      change (posUnitDiagSL t : PSL(2, ℝ)) = q
      rw [← hqb]; congr 1; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [posUnitDiagSL, t, u, hb01, hb10, Real.sqrt_sq hb00.le,
          eq_inv_of_mul_eq_one_right hdet]⟩).symm

@[simp, grind =] theorem pslFixingZeroInftyEquivPosUnits_symm_coe (t : Units.posSubgroup ℝ) :
    (pslFixingZeroInftyEquivPosUnits.symm t : PSL(2, ℝ)) = (posUnitDiagSL t : PSL(2, ℝ)) := rfl

/-- The contragredient (inverse-transpose) automorphism `A ↦ (A⁻¹)ᵀ` of
`SpecialLinearGroup (Fin 2) R` over any commutative ring `R`. -/
def inverseTransposeAut {R : Type*} [CommRing R] :
    MulAut (SpecialLinearGroup (Fin 2) R) where
  toFun A := ⟨(Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) R))ᵀ, by
    rw [← SpecialLinearGroup.coe_inv A, Matrix.det_transpose, (A⁻¹).property]⟩
  invFun A := ⟨(Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) R))ᵀ, by
    rw [← SpecialLinearGroup.coe_inv A, Matrix.det_transpose, (A⁻¹).property]⟩
  left_inv A := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  map_mul' A B := by
    ext i j
    change (Matrix.adjugate ((A : Matrix (Fin 2) (Fin 2) R) *
      (B : Matrix (Fin 2) (Fin 2) R)))ᵀ i j =
      ((Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) R))ᵀ *
        (Matrix.adjugate (B : Matrix (Fin 2) (Fin 2) R))ᵀ) i j
    rw [Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

@[simp, grind =] theorem coe_inverseTransposeAut {R : Type*} [CommRing R]
    (A : SpecialLinearGroup (Fin 2) R) :
    (inverseTransposeAut A : Matrix (Fin 2) (Fin 2) R) =
      ((A⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ := by
  rw [SpecialLinearGroup.coe_inv]; rfl

@[simp] theorem toGL_inverseTransposeAut {R : Type*} [CommRing R]
    (A : SpecialLinearGroup (Fin 2) R) :
    toGL (inverseTransposeAut A) = GeneralLinearGroup.inverseTranspose (toGL A) := by
  apply GeneralLinearGroup.ext; intro i j
  rw [coe_GL_coe_matrix, coe_inverseTransposeAut, GeneralLinearGroup.coe_inverseTranspose,
    ← map_inv, coe_GL_coe_matrix]

/-- In rank `1` (`Fin 2`), the contragredient `inverseTransposeAut` is conjugation by the
symplectic form matrix `J = !![0, 1; -1, 0]` (`J * A * J⁻¹ = (A⁻¹)ᵀ`). -/
theorem coe_inverseTransposeAut_eq_conj_symplectic {R : Type*} [CommRing R]
    (A : SpecialLinearGroup (Fin 2) R) :
    (inverseTransposeAut A : Matrix (Fin 2) (Fin 2) R) =
      !![(0 : R), 1; -1, 0] * (A : Matrix (Fin 2) (Fin 2) R) * !![(0 : R), -1; 1, 0] := by
  rw [coe_inverseTransposeAut, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

end Matrix.SpecialLinearGroup
