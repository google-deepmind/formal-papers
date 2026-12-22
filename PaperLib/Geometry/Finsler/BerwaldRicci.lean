module

public import PaperLib.Geometry.Finsler.ManifoldBerwald
public import PaperLib.Geometry.PseudoRiemannian.ConformalFlatness
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Berwald Connections, Metrizability, and Finsler-Ricci Symmetrization

Foundational manifold theory of Berwald connections, global and local pseudo-Riemannian
metrizability, affine Ricci flatness, and the symmetrized Finsler-Ricci identity under standard
Lean axioms.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module Set TopologicalSpace
open PaperLib
open scoped ContDiff Manifold Topology

noncomputable section

namespace FinslerGeometry

open TauCeti.Manifold

/-! ### 1. Berwald Connections, Metrizability, and Affine Ricci Flatness -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Torsion-free `cov` is a **Berwald connection** for `(A, F)` if in each preferred chart `x₀`,
`modelNonlinearConn (inChartFinsler I F x₀)` matches the Christoffel map of `cov` on `A`. -/
def IsBerwaldConnection (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  cov.torsion = 0 ∧ ∀ (x₀ : M) (z y : E), z ∈ interior (extChartAt I x₀).target →
    (⟨(extChartAt I x₀).symm z, (trivializationAt E (TangentSpace I) x₀).symm
      ((extChartAt I x₀).symm z) y⟩ : TangentBundle I M) ∈ A → ∀ u : E,
    modelNonlinearConn (inChartFinsler I F x₀) z y u = christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
      ((extChartAt I x₀).symm z) y u

/-- Definitional equality for `IsBerwaldConnection`. -/
theorem isBerwaldConnection_def (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsBerwaldConnection I A F cov = (cov.torsion = 0 ∧ ∀ (x₀ : M) (z y : E),
      z ∈ interior (extChartAt I x₀).target → (⟨(extChartAt I x₀).symm z,
        (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ :
        TangentBundle I M) ∈ A → ∀ u : E, modelNonlinearConn (inChartFinsler I F x₀) z y u =
        christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
          ((extChartAt I x₀).symm z) y u) := by rfl

/-- Characterization of `IsBerwaldConnection`. -/
@[simp, grind =]
theorem isBerwaldConnection_iff {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} :
    IsBerwaldConnection I A F cov ↔ cov.torsion = 0 ∧ ∀ (x₀ : M) (z y : E),
      z ∈ interior (extChartAt I x₀).target → (⟨(extChartAt I x₀).symm z,
        (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ :
        TangentBundle I M) ∈ A → ∀ u : E, modelNonlinearConn (inChartFinsler I F x₀) z y u =
        christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
          ((extChartAt I x₀).symm z) y u := by rfl

/-- `(A, F)` is a **Berwald metric** if `TM` admits a smooth Berwald connection for `(A, F)`. -/
def IsBerwaldMetric (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) : Prop :=
  ∃ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (_ : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov

/-- Definitional equality for `IsBerwaldMetric`. -/
theorem isBerwaldMetric_def (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) :
    IsBerwaldMetric I A F = (∃ (cov : CovariantDerivative I E (TangentSpace I : M → _))
      (_ : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov) := by rfl

/-- Characterization of `IsBerwaldMetric`. -/
@[simp, grind =]
theorem isBerwaldMetric_iff {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} :
    IsBerwaldMetric I A F ↔ ∃ (cov : CovariantDerivative I E (TangentSpace I : M → _))
      (_ : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov := by rfl

variable {I}

/-- `cov` is **globally metrizable** if it is Levi-Civita for a smooth nondegenerate metric. -/
def IsMetrizableConnection (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∃ g : ContMDiffNondegenerateMetric (I := I) (M := M), g.IsLeviCivitaConnection cov

/-- Definitional equality for `IsMetrizableConnection`. -/
theorem isMetrizableConnection_def (cov : CovariantDerivative I E (TangentSpace I : M → _)) :
    IsMetrizableConnection cov =
      (∃ g : ContMDiffNondegenerateMetric (I := I) (M := M), g.IsLeviCivitaConnection cov) := by
  rfl

/-- Characterization of `IsMetrizableConnection`. -/
@[simp, grind =]
theorem isMetrizableConnection_iff {cov : CovariantDerivative I E (TangentSpace I : M → _)} :
    IsMetrizableConnection cov ↔
      ∃ g : ContMDiffNondegenerateMetric (I := I) (M := M), g.IsLeviCivitaConnection cov := by
  rfl

/-- `cov` is **locally metrizable** if around every `x : M`, `restrictCovariantDerivative cov U`
is Levi-Civita for some smooth nondegenerate metric on `U`. -/
def IsLocallyMetrizableConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ x : M, ∃ (U : Opens M), x ∈ U ∧ ∃ gU : ContMDiffNondegenerateMetric (I := I) (M := U),
    gU.IsLeviCivitaConnection (PseudoRiemannian.restrictCovariantDerivative cov U)

/-- Definitional equality for `IsLocallyMetrizableConnection`. -/
theorem isLocallyMetrizableConnection_def
    (cov : CovariantDerivative I E (TangentSpace I : M → _)) :
    IsLocallyMetrizableConnection cov = (∀ x : M, ∃ (U : Opens M), x ∈ U ∧
      ∃ gU : ContMDiffNondegenerateMetric (I := I) (M := U), gU.IsLeviCivitaConnection
        (PseudoRiemannian.restrictCovariantDerivative cov U)) := by rfl

/-- Characterization of `IsLocallyMetrizableConnection`. -/
@[simp, grind =]
theorem isLocallyMetrizableConnection_iff
    {cov : CovariantDerivative I E (TangentSpace I : M → _)} :
    IsLocallyMetrizableConnection cov ↔ ∀ x : M, ∃ (U : Opens M), x ∈ U ∧
      ∃ gU : ContMDiffNondegenerateMetric (I := I) (M := U), gU.IsLeviCivitaConnection
        (PseudoRiemannian.restrictCovariantDerivative cov U) := by rfl

variable (I)

/-- `(A, F)` is **globally metrizable Berwald** if it has a globally metrizable Berwald conn. -/
def IsMetrizableBerwald (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) : Prop :=
  ∃ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (_ : ContMDiffCovariantDerivative cov ∞),
    IsBerwaldConnection I A F cov ∧ IsMetrizableConnection cov

/-- Definitional equality for `IsMetrizableBerwald`. -/
theorem isMetrizableBerwald_def (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) :
    IsMetrizableBerwald I A F = (∃ (cov : CovariantDerivative I E (TangentSpace I : M → _))
      (_ : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov ∧
      IsMetrizableConnection cov) := by rfl

/-- Characterization of `IsMetrizableBerwald`. -/
@[simp, grind =]
theorem isMetrizableBerwald_iff {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} :
    IsMetrizableBerwald I A F ↔ ∃ (cov : CovariantDerivative I E (TangentSpace I : M → _))
      (_ : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov ∧
      IsMetrizableConnection cov := by rfl

/-- `(A, F)` is **locally metrizable Berwald** if it has a locally metrizable Berwald conn. -/
def IsLocallyMetrizableBerwald (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) : Prop :=
  ∃ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (_ : ContMDiffCovariantDerivative cov ∞),
    IsBerwaldConnection I A F cov ∧ IsLocallyMetrizableConnection cov

/-- Definitional equality for `IsLocallyMetrizableBerwald`. -/
theorem isLocallyMetrizableBerwald_def (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) :
    IsLocallyMetrizableBerwald I A F = (∃ (cov : CovariantDerivative I E (TangentSpace I : M → _))
      (_ : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov ∧
      IsLocallyMetrizableConnection cov) := by rfl

/-- Characterization of `IsLocallyMetrizableBerwald`. -/
@[simp, grind =]
theorem isLocallyMetrizableBerwald_iff {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} :
    IsLocallyMetrizableBerwald I A F ↔ ∃ (cov : CovariantDerivative I E (TangentSpace I : M → _))
      (_ : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov ∧
      IsLocallyMetrizableConnection cov := by rfl

section RicciPredicates

variable {I} [T2Space M]

/-- `cov` is **affinely Ricci-flat** if `cov.ricciTensor` vanishes everywhere on `M`. -/
def IsAffinelyRicciFlatConnection (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : ContMDiffCovariantDerivative cov ∞] : Prop := ∀ x : M, cov.ricciTensor x = 0

/-- Definitional equality for `IsAffinelyRicciFlatConnection`. -/
theorem isAffinelyRicciFlatConnection_def (cov : CovariantDerivative I E (TangentSpace I : M → _))
    [hcov : ContMDiffCovariantDerivative cov ∞] :
    IsAffinelyRicciFlatConnection cov = (∀ x : M, cov.ricciTensor x = 0) := by rfl

/-- Characterization of `IsAffinelyRicciFlatConnection`. -/
@[simp, grind =]
theorem isAffinelyRicciFlatConnection_iff {cov : CovariantDerivative I E (TangentSpace I : M → _)}
    [hcov : ContMDiffCovariantDerivative cov ∞] :
    IsAffinelyRicciFlatConnection cov ↔ ∀ x : M, cov.ricciTensor x = 0 := by rfl

variable (I)

/-- `(A, F)` is **affinely Ricci-flat Berwald** if it has an affinely Ricci-flat Berwald conn. -/
def IsAffinelyRicciFlatBerwald (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) : Prop :=
  ∃ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : ContMDiffCovariantDerivative cov ∞),
    IsBerwaldConnection I A F cov ∧ IsAffinelyRicciFlatConnection cov (hcov := hcov)

/-- Definitional equality for `IsAffinelyRicciFlatBerwald`. -/
theorem isAffinelyRicciFlatBerwald_def (A : Set (TangentBundle I M)) (F : TangentBundle I M → ℝ) :
    IsAffinelyRicciFlatBerwald I A F = (∃ (cov : CovariantDerivative I E (TangentSpace I : M → _))
      (hcov : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov ∧
      IsAffinelyRicciFlatConnection cov (hcov := hcov)) := by rfl

/-- Characterization of `IsAffinelyRicciFlatBerwald`. -/
@[simp, grind =]
theorem isAffinelyRicciFlatBerwald_iff {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} :
    IsAffinelyRicciFlatBerwald I A F ↔ ∃ (cov : CovariantDerivative I E (TangentSpace I : M → _))
      (hcov : ContMDiffCovariantDerivative cov ∞), IsBerwaldConnection I A F cov ∧
      IsAffinelyRicciFlatConnection cov (hcov := hcov) := by rfl

end RicciPredicates

variable {I}

omit [FiniteDimensional ℝ E] in
private lemma exists_local_ambient_extension_section (U : Opens M)
    {Y : Π y : U, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) x) :
    ∃ Z : Π z : M, TangentSpace I z, MDiffAt (T% Z) (x : M) ∧
      ∀ᶠ y in 𝓝 x, tangentSpaceOpenEquiv (I := I) y (Y y) = Z (y : M) := by
  classical
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  let f₀ : U → E := fun y ↦ (eU ⟨y, Y y⟩).2
  let f : M → E := fun z ↦ if hz : z ∈ U then f₀ ⟨z, hz⟩ else 0
  have hf : MDiffAt f (x : M) := mdifferentiableAt_comp_subtype_val_iff.1 <| by
    rw [show f ∘ (Subtype.val : U → M) = f₀ from funext fun y ↦ dite_eq_left y.property]
    simpa only [mdifferentiableAt_section_iff] using hY
  have hZ : MDiffAt (T% (fun z ↦ eM.symm z (f z))) (x : M) := by
    rw [mdifferentiableAt_section_iff]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [eM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (x : M))] with z hz
    exact congrArg Prod.snd (eM.apply_mk_symm hz (f z))
  refine ⟨fun z ↦ eM.symm z (f z), hZ, ?_⟩
  filter_upwards [eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x),
    continuousAt_subtypeVal.eventually (eM.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E _ (x : M))),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x] with y hyU hyM hs
  have hYeq : eU.symmL ℝ y (f₀ y) = Y y := by
    simpa only [f₀, eU.symmL_apply hyU] using eU.symm_apply_apply_mk hyU (Y y)
  dsimp only [f]; rw [← hYeq, hs (f₀ y), dite_eq_left y.property, eM.symmL_apply hyM]

private lemma isLeviCivitaConnection_restrictCovariantDerivative
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hg : g.IsLeviCivitaConnection cov) (U : Opens M) :
    (g.restrictOpenTangentSpace U).IsLeviCivitaConnection
      (PseudoRiemannian.restrictCovariantDerivative cov U) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨?_, PseudoRiemannian.restrictCovariantDerivative_torsion_eq_zero hg.torsion U⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  obtain ⟨YM, hYM, hevY⟩ := exists_local_ambient_extension_section U hY
  obtain ⟨ZM, hZM, hevZ⟩ := exists_local_ambient_extension_section U hZ
  have hev_g : (fun y : U ↦ g.restrictOpenTangentSpace U y (Y y) (Z y)) =ᶠ[𝓝 x]
      (fun z ↦ g z (YM z) (ZM z)) ∘ (Subtype.val : U → M) := by
    filter_upwards [hevY, hevZ] with y hy hz; simp [hy, hz]
  have hlhs : mvfderiv I (fun y : U ↦ g.restrictOpenTangentSpace U y (Y y) (Z y)) x v =
      mvfderiv I (fun z ↦ g z (YM z) (ZM z)) (x : M) (tangentSpaceOpenEquiv (I := I) x v) := by
    rw [DFunLike.congr_fun hev_g.mvfderiv_eq v, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ))
      (f := fun z ↦ g z (YM z) (ZM z)) v
  rw [hlhs, hg.isMetricCompatible.mvfderiv_eq hYM hZM (tangentSpaceOpenEquiv (I := I) x v),
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov U hY hYM hevY v,
    PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov U hZ hZM hevZ v,
    hevY.self_of_nhds, hevZ.self_of_nhds, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Every globally metrizable connection is locally metrizable. -/
theorem IsMetrizableConnection.isLocallyMetrizableConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : IsMetrizableConnection cov) : IsLocallyMetrizableConnection cov :=
  let ⟨_, hg⟩ := h; fun _ ↦ ⟨⊤, trivial, _, isLeviCivitaConnection_restrictCovariantDerivative hg ⊤⟩

/-- Every globally metrizable Berwald metric is locally metrizable Berwald. -/
theorem IsMetrizableBerwald.isLocallyMetrizableBerwald {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (h : IsMetrizableBerwald I A F) :
    IsLocallyMetrizableBerwald I A F :=
  let ⟨cov, hcov, hb, hm⟩ := h; ⟨cov, hcov, hb, hm.isLocallyMetrizableConnection⟩

/-- Every globally metrizable Berwald metric is a Berwald metric. -/
theorem IsMetrizableBerwald.isBerwaldMetric {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (h : IsMetrizableBerwald I A F) : IsBerwaldMetric I A F :=
  let ⟨cov, hcov, hb, _⟩ := h; ⟨cov, hcov, hb⟩

/-- Every locally metrizable Berwald metric is a Berwald metric. -/
theorem IsLocallyMetrizableBerwald.isBerwaldMetric {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (h : IsLocallyMetrizableBerwald I A F) :
    IsBerwaldMetric I A F :=
  let ⟨cov, hcov, hb, _⟩ := h; ⟨cov, hcov, hb⟩

/-- Every affinely Ricci-flat Berwald metric is a Berwald metric. -/
theorem IsAffinelyRicciFlatBerwald.isBerwaldMetric [T2Space M] {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (h : IsAffinelyRicciFlatBerwald I A F) :
    IsBerwaldMetric I A F :=
  let ⟨cov, hcov, hb, _⟩ := h; ⟨cov, hcov, hb⟩

end Predicates

/-! ### 2. Chart Regularity, Uniqueness, and Horizontal Constancy -/

section ChartRegularityAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma contMDiffOn_inChartFinslerLift (x₀ : M) :
    ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞ (fun p : E × E ↦
      (⟨(extChartAt I x₀).symm p.1, (trivializationAt E (TangentSpace I) x₀).symm
        ((extChartAt I x₀).symm p.1) p.2⟩ : TangentBundle I M))
      (interior (extChartAt I x₀).target ×ˢ Set.univ) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let Ω : Set (E × E) := interior (extChartAt I x₀).target ×ˢ Set.univ
  have hfst : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ Prod.fst Ω :=
    (ContinuousLinearMap.fst ℝ E E).contDiff.contMDiff.contMDiffOn
  have hsnd : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ Prod.snd Ω :=
    (ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff.contMDiffOn
  exact ((e.contMDiffOn_symm (n := ∞)).comp
    (((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp hfst fun _ hp ↦
      interior_subset (s := (extChartAt I x₀).target) hp.1).prodMk hsnd)
    fun _ hp ↦ by rw [e.target_eq]; exact
      ⟨TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (interior_subset hp.1),
        trivial⟩).congr fun p hp ↦
    e.mk_symm (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
      (interior_subset hp.1)) p.2

private lemma isOpen_inChartFinslerDomain {A : Set (TangentBundle I M)} (hA : IsOpen A)
    (x₀ : M) : IsOpen {p : E × E | p.1 ∈ interior (extChartAt I x₀).target ∧
      (⟨(extChartAt I x₀).symm p.1, (trivializationAt E (TangentSpace I) x₀).symm
        ((extChartAt I x₀).symm p.1) p.2⟩ : TangentBundle I M) ∈ A} := by
  simpa [Set.inter_def, Set.mem_prod] using (contMDiffOn_inChartFinslerLift
    x₀).continuousOn.isOpen_inter_preimage (isOpen_interior.prod isOpen_univ) hA

/-- For any smooth pseudo-Finsler metric `(A, F)`, `(z, y) ↦ halfSq (inChartFinsler I F x₀ z) y`
is `C^∞` on the open chart lift of `A` over `interior (extChartAt I x₀).target`. -/
theorem inChartFinsler_halfSq_contDiffOn {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    (hF : IsManifoldFinslerMetric I A F) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ halfSq (inChartFinsler I F x₀ p.1) p.2)
      {p : E × E | p.1 ∈ interior (extChartAt I x₀).target ∧
        (⟨(extChartAt I x₀).symm p.1, (trivializationAt E (TangentSpace I) x₀).symm
          ((extChartAt I x₀).symm p.1) p.2⟩ : TangentBundle I M) ∈ A} := by
  let Ω := {p : E × E | p.1 ∈ interior (extChartAt I x₀).target ∧
    (⟨(extChartAt I x₀).symm p.1, (trivializationAt E (TangentSpace I) x₀).symm
      ((extChartAt I x₀).symm p.1) p.2⟩ : TangentBundle I M) ∈ A}
  have hlift : ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞ (fun p : E × E ↦
      (⟨(extChartAt I x₀).symm p.1, (trivializationAt E (TangentSpace I) x₀).symm
        ((extChartAt I x₀).symm p.1) p.2⟩ : TangentBundle I M)) Ω :=
    (contMDiffOn_inChartFinslerLift x₀).mono fun _ hp ↦ ⟨hp.1, trivial⟩
  have hFc : ContDiffOn ℝ ∞ (fun p : E × E ↦ inChartFinsler I F x₀ p.1 p.2) Ω :=
    (contMDiffOn_iff_contDiffOn.mp (hF.contMDiffOn.comp hlift fun _ hp ↦ hp.2)).congr
      fun _ _ ↦ by rw [inChartFinsler_apply]; rfl
  exact (contDiffOn_const.mul (hFc.pow 2)).congr fun _ _ ↦ by rw [halfSq_apply]

/-- At every point `(z, y)` in the chart lift of `A`, the model-space fundamental tensor of
`inChartFinsler I F x₀` is nondegenerate. -/
theorem inChartFinsler_fundamentalTensor_nondegenerate {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (hF : IsManifoldFinslerMetric I A F) (x₀ : M) {z y : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hy : (⟨(extChartAt I x₀).symm z, (trivializationAt E (TangentSpace I) x₀).symm
      ((extChartAt I x₀).symm z) y⟩ : TangentBundle I M) ∈ A) :
    (fundamentalTensor (inChartFinsler I F x₀ z) y).toBilinForm.Nondegenerate := by
  let e := trivializationAt E (TangentSpace I) x₀; let x := (extChartAt I x₀).symm z
  have hxb : x ∈ e.baseSet := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  let L : E →L[ℝ] E := e.symmL ℝ x; let Linv : E →L[ℝ] E := e.continuousLinearMapAt ℝ x
  have hcomp : inChartFinsler I F x₀ z = (fun v : E ↦ F (TotalSpace.mk' E x v)) ∘ L := by
    ext w; rw [inChartFinsler_apply]
    change F ⟨x, e.symm x w⟩ = F (TotalSpace.mk' E x (e.symmL ℝ x w)); rw [e.symmL_apply hxb]
  have h2 : ContDiffAt ℝ 2 (halfSq (fun v : E ↦ F (TotalSpace.mk' E x v))) (L y) :=
    ((hF.contDiffOn_fiber_halfSq x).contDiffAt ((hF.isConicSubbundle.fiberOpen x).mem_nhds
      (by change (⟨x, e.symmL ℝ x y⟩ : TangentBundle I M) ∈ A; rwa [e.symmL_apply hxb]))).of_le
      (by simp)
  have hpull (u v : E) : fundamentalTensor (inChartFinsler I F x₀ z) y u v =
      fiberFundamentalTensor I F x (e.symm x y) (L u) (L v) := by
    rw [hcomp, fundamentalTensor_comp_continuousLinearMap L h2 u v]
    change fundamentalTensor (fun w : E ↦ F (TotalSpace.mk' E x w)) (e.symmL ℝ x y)
      (L u) (L v) = _
    rw [e.symmL_apply hxb]; exact (fiberFundamentalTensor_apply I F x (e.symm x y) (L u) (L v)).symm
  have hnd : (fiberFundamentalTensor I F x (e.symm x y)).toBilinForm.Nondegenerate :=
    hF.nondegenerate hy
  have hker (u : E) (hLu : (L u : TangentSpace I x) = 0) : u = 0 :=
    (e.continuousLinearMapAt_symmL hxb u).symm.trans ((congrArg Linv hLu).trans (map_zero _))
  have hinv (w : TangentSpace I x) : L (Linv w) = w := e.symmL_continuousLinearMapAt hxb w
  refine ⟨fun u hu ↦ hker u (hnd.1 (L u) fun w ↦ ?_), fun v hv ↦ hker v (hnd.2 (L v) fun w ↦ ?_)⟩
  · have h0 := hu (Linv w)
    change fundamentalTensor (inChartFinsler I F x₀ z) y u (Linv w) = 0 at h0
    rw [hpull, hinv] at h0; exact h0
  · have h0 := hv (Linv w)
    change fundamentalTensor (inChartFinsler I F x₀ z) y (Linv w) v = 0 at h0
    rw [hpull, hinv] at h0; exact h0

variable [FiniteDimensional ℝ E]

/-- **Uniqueness of Christoffel maps of Berwald connections**: any two Berwald connections of the
same smooth pseudo-Finsler metric have identical Christoffel maps in every chart. -/
theorem IsBerwaldConnection.christoffelMap_eq [I.Boundaryless] {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h₁ : IsBerwaldConnection I A F cov₁) (hF : IsManifoldFinslerMetric I A F)
    (h₂ : IsBerwaldConnection I A F cov₂) (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    christoffelMap (Module.finBasis ℝ E)
        (cov₁.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x =
      christoffelMap (Module.finBasis ℝ E) (cov₂.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x := by
  let e := trivializationAt E (TangentSpace I) x₀; let z := extChartAt I x₀ x
  have hxb : x ∈ e.baseSet := by simpa [e] using hx
  have hV : IsOpen {y : E | (⟨x, e.symm x y⟩ : TangentBundle I M) ∈ A} :=
    hF.isConicSubbundle.isOpen.preimage <| continuousOn_univ.mp <| e.continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hxb, trivial⟩
  obtain ⟨v₀, hv₀⟩ := hF.isConicSubbundle.exists_mem_fiber x
  let Γ₁ := christoffelMap (Module.finBasis ℝ E) (cov₁.isCovariantDerivativeOn (s := e.baseSet)) x
  let Γ₂ := christoffelMap (Module.finBasis ℝ E) (cov₂.isCovariantDerivativeOn (s := e.baseSet)) x
  have hmem : (e ⟨x, v₀⟩).2 ∈ {y : E | (⟨x, e.symm x y⟩ : TangentBundle I M) ∈ A} := by
    change (⟨x, e.symm x (e ⟨x, v₀⟩).2⟩ : TangentBundle I M) ∈ A
    rwa [e.symm_apply_apply_mk hxb v₀]
  have heq : Γ₁ =ᶠ[𝓝 (e ⟨x, v₀⟩).2] Γ₂ := by
    filter_upwards [hV.mem_nhds hmem] with y hy; ext u
    have hz_int : z ∈ interior (extChartAt I x₀).target := by
      rw [(isOpen_extChartAt_target (I := I) x₀).interior_eq]
      exact (extChartAt I x₀).map_source hx
    have hxz : (extChartAt I x₀).symm z = x := (extChartAt I x₀).left_inv hx
    have hy' : (⟨(extChartAt I x₀).symm z, e.symm ((extChartAt I x₀).symm z) y⟩ :
        TangentBundle I M) ∈ A := by rwa [hxz]
    simpa only [hxz] using (h₁.2 x₀ z y hz_int hy' u).symm.trans (h₂.2 x₀ z y hz_int hy' u)
  change Γ₁ = Γ₂; rw [← Γ₁.fderiv (x := (e ⟨x, v₀⟩).2), ← Γ₂.fderiv (x := (e ⟨x, v₀⟩).2)]
  exact heq.fderiv_eq

/-- **Uniqueness of Berwald connections**: any two Berwald connections of the same smooth
pseudo-Finsler metric agree on every differentiable vector field. -/
theorem IsBerwaldConnection.covariantDerivative_eq [I.Boundaryless] {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h₁ : IsBerwaldConnection I A F cov₁) (hF : IsManifoldFinslerMetric I A F)
    (h₂ : IsBerwaldConnection I A F cov₂) {σ : Π y : M, TangentSpace I y} {x : M}
    (hσ : MDiffAt (T% σ) x) : cov₁ σ x = cov₂ σ x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hdiff : cov₁.difference cov₂ x (σ x) = 0 := by
    rw [CovariantDerivative.difference_apply_eq_extend]; ext v
    simp only [sub_apply, zero_apply,
      covariantDerivative_extend_eq_christoffelMap (Module.finBasis ℝ E) v]
    exact sub_eq_zero.mpr <| by rw [h₁.christoffelMap_eq hF h₂ x (mem_extChartAt_source x)]
  rwa [CovariantDerivative.difference_apply cov₁ cov₂ hσ, sub_eq_zero] at hdiff

/-- Any two smooth Berwald connections of `(A, F)` have equal curvature tensors. -/
theorem IsBerwaldConnection.curvatureTensor_eq [T2Space M] [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (h₁ : IsBerwaldConnection I A F cov₁) (hF : IsManifoldFinslerMetric I A F)
    (h₂ : IsBerwaldConnection I A F cov₂) (x : M) :
    cov₁.curvatureTensor x = cov₂.curvatureTensor x :=
  cov₁.curvatureTensor_congr
    (fun _ hσ y ↦ h₁.covariantDerivative_eq hF h₂ (hσ.mdifferentiable (by simp) y)) x

/-- Any two smooth Berwald connections of `(A, F)` have equal affine Ricci tensors. -/
theorem IsBerwaldConnection.ricciTensor_eq [T2Space M] [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (h₁ : IsBerwaldConnection I A F cov₁) (hF : IsManifoldFinslerMetric I A F)
    (h₂ : IsBerwaldConnection I A F cov₂) (x : M) : cov₁.ricciTensor x = cov₂.ricciTensor x := by
  ext u v; simp only [CovariantDerivative.ricciTensor_apply, h₁.curvatureTensor_eq hF h₂ x]

private lemma isMetrizableConnection_congr [I.Boundaryless] {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h₁ : IsBerwaldConnection I A F cov₁) (hF : IsManifoldFinslerMetric I A F)
    (h₂ : IsBerwaldConnection I A F cov₂) (hm : IsMetrizableConnection cov₁) :
    IsMetrizableConnection cov₂ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨g, hg⟩ := hm; refine ⟨g, ?_, h₂.1⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro x Y Z hY hZ v
  rw [← h₁.covariantDerivative_eq hF h₂ hY, ← h₁.covariantDerivative_eq hF h₂ hZ]
  exact hg.isMetricCompatible.mvfderiv_eq hY hZ v

private lemma isLocallyMetrizableConnection_congr [I.Boundaryless] {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h₁ : IsBerwaldConnection I A F cov₁) (hF : IsManifoldFinslerMetric I A F)
    (h₂ : IsBerwaldConnection I A F cov₂) (hm : IsLocallyMetrizableConnection cov₁) :
    IsLocallyMetrizableConnection cov₂ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro x; obtain ⟨U, hxU, gU, hgU⟩ := hm x
  refine ⟨U, hxU, gU, ?_, PseudoRiemannian.restrictCovariantDerivative_torsion_eq_zero h₂.1 U⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro y Y Z hY hZ v
  have hc := hgU.isMetricCompatible.mvfderiv_eq hY hZ v
  obtain ⟨YM, hYM, hevY⟩ := exists_local_ambient_extension_section U hY
  obtain ⟨ZM, hZM, hevZ⟩ := exists_local_ambient_extension_section U hZ
  rwa [PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov₁ U hY hYM hevY v,
    h₁.covariantDerivative_eq hF h₂ hYM,
    ← PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov₂ U hY hYM hevY v,
    PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov₁ U hZ hZM hevZ v,
    h₁.covariantDerivative_eq hF h₂ hZM,
    ← PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov₂ U hZ hZM hevZ v] at hc

/-- Given a smooth Berwald connection `cov`, `(A, F)` is globally metrizable Berwald iff `cov`
is globally metrizable. -/
theorem isMetrizableBerwald_iff_of_isBerwaldConnection [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hF : IsManifoldFinslerMetric I A F)
    (hcov : IsBerwaldConnection I A F cov) :
    IsMetrizableBerwald I A F ↔ IsMetrizableConnection cov :=
  ⟨fun ⟨_, _, hcov', hm'⟩ ↦ isMetrizableConnection_congr hcov' hF hcov hm',
    fun hm ↦ ⟨cov, inferInstance, hcov, hm⟩⟩

/-- Given a smooth Berwald connection `cov`, `(A, F)` is locally metrizable Berwald iff `cov`
is locally metrizable. -/
theorem isLocallyMetrizableBerwald_iff_of_isBerwaldConnection [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hF : IsManifoldFinslerMetric I A F)
    (hcov : IsBerwaldConnection I A F cov) :
    IsLocallyMetrizableBerwald I A F ↔ IsLocallyMetrizableConnection cov :=
  ⟨fun ⟨_, _, hcov', hm'⟩ ↦ isLocallyMetrizableConnection_congr hcov' hF hcov hm',
    fun hm ↦ ⟨cov, inferInstance, hcov, hm⟩⟩

/-- Given a smooth Berwald connection `cov`, `(A, F)` is affinely Ricci-flat Berwald iff `cov`
is affinely Ricci-flat. -/
theorem isAffinelyRicciFlatBerwald_iff_of_isBerwaldConnection [T2Space M] [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [hinst : ContMDiffCovariantDerivative cov ∞] (hF : IsManifoldFinslerMetric I A F)
    (hcov : IsBerwaldConnection I A F cov) :
    IsAffinelyRicciFlatBerwald I A F ↔ IsAffinelyRicciFlatConnection cov :=
  ⟨fun ⟨_, _, hcov', hr'⟩ x ↦ (hcov.ricciTensor_eq hF hcov' x).symm ▸ hr' x,
    fun hr ↦ ⟨cov, hinst, hcov, hr⟩⟩

/-- A Berwald metric is globally metrizable Berwald iff every smooth Berwald connection for it is
globally metrizable. -/
theorem IsBerwaldMetric.metrizable_iff [I.Boundaryless] {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (hF : IsManifoldFinslerMetric I A F) (hB : IsBerwaldMetric I A F) :
    IsMetrizableBerwald I A F ↔ ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
      [ContMDiffCovariantDerivative cov ∞],
      IsBerwaldConnection I A F cov → IsMetrizableConnection cov :=
  let ⟨cov₀, _, hcov₀⟩ := hB
  ⟨fun hm _ _ hcov ↦ (isMetrizableBerwald_iff_of_isBerwaldConnection hF hcov).mp hm,
    fun h ↦ (isMetrizableBerwald_iff_of_isBerwaldConnection hF hcov₀).mpr (h cov₀ hcov₀)⟩

/-- A Berwald metric is locally metrizable Berwald iff every smooth Berwald connection for it is
locally metrizable. -/
theorem IsBerwaldMetric.locallyMetrizable_iff [I.Boundaryless] {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (hF : IsManifoldFinslerMetric I A F) (hB : IsBerwaldMetric I A F) :
    IsLocallyMetrizableBerwald I A F ↔
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov ∞],
        IsBerwaldConnection I A F cov → IsLocallyMetrizableConnection cov :=
  let ⟨cov₀, _, hcov₀⟩ := hB
  ⟨fun hm _ _ hcov ↦ (isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hF hcov).mp hm,
    fun h ↦ (isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hF hcov₀).mpr (h cov₀ hcov₀)⟩

/-- **Horizontal-Constancy Characterization of Berwald Connections**: a torsion-free connection
`cov` is Berwald for `(A, F)` whenever its Christoffel maps horizontally annihilate
`halfSq (inChartFinsler I F x₀)` across every chart. -/
theorem IsBerwaldConnection.of_symmetric_horiz_const {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (hF : IsManifoldFinslerMetric I A F)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.torsion = 0)
    (hconst : ∀ (x₀ : M) (z y : E), z ∈ (extChartAt I x₀).target →
      (⟨(extChartAt I x₀).symm z, (trivializationAt E (TangentSpace I) x₀).symm
        ((extChartAt I x₀).symm z) y⟩ : TangentBundle I M) ∈ A →
      ∀ u : E, fderiv ℝ (fun z' ↦ halfSq (inChartFinsler I F x₀ z') y) z u =
        fderiv ℝ (halfSq (inChartFinsler I F x₀ z)) y (christoffelMap (Module.finBasis ℝ E)
          (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
          ((extChartAt I x₀).symm z) y u)) :
    IsBerwaldConnection I A F cov := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨ht, fun x₀ z y hz hy u ↦ modelNonlinearConn_eq_of_symmetric_horiz_const
    (isOpen_inChartFinslerDomain hF.isConicSubbundle.isOpen x₀)
    (inChartFinsler_halfSq_contDiffOn hF x₀)
    (fun _ hp ↦ inChartFinsler_fundamentalTensor_nondegenerate hF x₀ (interior_subset hp.1) hp.2)
    ⟨hz, hy⟩ (christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 ht)
      (Module.finBasis ℝ E) x₀ ((extChartAt I x₀).map_target (interior_subset hz)))
    (fun _ hy' w ↦ hconst x₀ z _ (interior_subset hy'.1) hy'.2 w) u⟩

end ChartRegularityAndUniqueness

/-! ### 3. Curvature, Ricci Scalar, and Symmetrization -/

section CurvatureAndSymmetrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Nonlinear Curvature Coincidence**: for a smooth Berwald connection `cov`, the model-space
nonlinear curvature of `inChartFinsler I F x₀` agrees with the chart representation of
`cov.curvatureTensor`. -/
theorem IsBerwaldConnection.modelNonlinearCurvature_eq [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} (hA : IsConicSubbundle I A)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsBerwaldConnection I A F cov)
    {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) {y : E}
    (hy : (⟨x, (trivializationAt E (TangentSpace I) x₀).symm x y⟩ : TangentBundle I M) ∈ A)
    (u v : E) :
    modelNonlinearCurvature (inChartFinsler I F x₀) (extChartAt I x₀ x) y u v =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x
        (cov.curvatureTensor x ((trivializationAt E (TangentSpace I) x₀).symm x u)
          ((trivializationAt E (TangentSpace I) x₀).symm x v)
          ((trivializationAt E (TangentSpace I) x₀).symm x y)) := by
  have : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) x₀
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  let φ := extChartAt I x₀; let z := φ x; have hxb : x ∈ e.baseSet := by simpa [e] using hx
  let ΓM := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
  let Γ : E → E →L[ℝ] E →L[ℝ] E := ΓM ∘ φ.symm
  have hΓ_sm : ContDiffOn ℝ ∞ Γ (extChartAt I x₀).target := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_christoffelMap (n := ∞) (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet))).comp (contMDiffOn_extChartAt_symm (n := ∞) x₀)
      fun _ hz' ↦ TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz'
  have hΓ_diff : DifferentiableAt ℝ Γ z :=
    (hΓ_sm.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hx))).differentiableAt
      (by simp)
  have heq : (fun p : E × E ↦ modelNonlinearConn (inChartFinsler I F x₀) p.1 p.2) =ᶠ[𝓝 (z, y)]
      fun p ↦ Γ p.1 p.2 := by
    filter_upwards [(isOpen_inChartFinslerDomain hA.isOpen x₀).mem_nhds
      ⟨by rw [(isOpen_extChartAt_target (I := I) x₀).interior_eq]; exact φ.map_source hx,
        by rwa [φ.left_inv hx]⟩] with p hp
    ext w; exact hcov.2 x₀ p.1 p.2 hp.1 hp.2 w
  have hmvf (a : E) : mvfderiv I ΓM x (e.symm x a) = fderiv ℝ Γ z a := by
    change mfderiv I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ΓM x (e.symm x a) = fderiv ℝ Γ z a
    rw [TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hx hΓ_diff]
    refine congrArg (fderiv ℝ Γ z) ?_
    change (mfderiv% (extChartAt I x₀) x (e.symm x a) : E) = a
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa only [extChartAt_source])]
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hxb (e.symm x a)).trans
      (congrArg Prod.snd (e.apply_mk_symm hxb a))
  have hΓz : christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet)) x = Γ z :=
    (congrArg ΓM (φ.left_inv hx)).symm
  rw [modelNonlinearCurvature_eq_of_eventually_linear hΓ_diff heq u v,
    CovariantDerivative.curvatureTensor_symm_trivializationAt cov (Module.finBasis ℝ E) x₀ hx u v y,
    hmvf u, hmvf v, hΓz]
  exact ((e.continuousLinearMapAt_apply_of_mem ℝ hxb _).trans
    (congrArg Prod.snd (e.apply_mk_symm hxb _))).symm

/-- For a smooth Berwald connection `cov`, `finslerRicciScalar I F x y = cov.ricciTensor x y y`
for `(x, y) ∈ A`. -/
theorem IsBerwaldConnection.finslerRicciScalar_eq_ricciTensor [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} (hA : IsConicSubbundle I A)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsBerwaldConnection I A F cov)
    {x : M} {y : TangentSpace I x} (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A) :
    finslerRicciScalar I F x y = cov.ricciTensor x y y := by
  let e := trivializationAt E (TangentSpace I) x; let y₀ : E := e.continuousLinearMapAt ℝ x y
  have hsy : e.symm x y₀ = y := by
    rw [show y₀ = (y : E) from continuousLinearMapAt_trivializationAt_self x y]
    exact TangentBundle.trivializationAt_symm_apply_self x _
  let b := Module.finBasis ℝ E
  let bT : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  rw [finslerRicciScalar_def, modelFinslerRicciScalar_def,
    LinearMap.trace_eq_matrix_trace ℝ b, cov.ricciTensor_eq_sum x bT]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun v ↦ b.repr v i) <|
    (hcov.modelNonlinearCurvature_eq hA (mem_extChartAt_source x) (by rwa [hsy]) (b i) y₀).trans
      <| by
        rw [TangentBundle.trivializationAt_symm_apply_self x (b i), hsy]
        exact continuousLinearMapAt_trivializationAt_self x _

private def ricciCLM (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap.comp
      (cov.ricciTensor x))

/-- For a smooth Berwald connection, the fiberwise Finsler-Ricci scalar `w ↦ Ric(x, w)` is `C^∞`
on `A_x`. -/
theorem IsBerwaldConnection.contDiffOn_fiber_finslerRicciScalar [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} (hA : IsConicSubbundle I A)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsBerwaldConnection I A F cov) (x : M) :
    ContDiffOn ℝ ∞ (fun w : E ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd)
      {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A} :=
  ((ricciCLM cov x).contDiff.clm_apply contDiff_id).contDiffOn.congr fun _ hw ↦
    hcov.finslerRicciScalar_eq_ricciTensor hA (y := (TotalSpace.mk' E x _).snd) hw

/-- For a smooth Berwald connection, the fiberwise Finsler-Ricci scalar `w ↦ Ric(x, w)` is
positively `2`-homogeneous on `A_x`. -/
theorem IsBerwaldConnection.isPosHomogeneousOn_fiber_finslerRicciScalar [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} (hA : IsConicSubbundle I A)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsBerwaldConnection I A F cov) (x : M) :
    LorentzFinsler.IsPosHomogeneousOn 2 {w : E | (⟨x, w⟩ : TangentBundle I M) ∈ A}
      (fun w : E ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd) := by
  intro w hw c hc; let p : TangentBundle I M := ⟨x, w⟩
  change finslerRicciScalar I F x (c • p.snd) = (c ^ (2 : ℝ)) • finslerRicciScalar I F x p.snd
  rw [hcov.finslerRicciScalar_eq_ricciTensor hA (hA.smul_mem (p := p) hw hc),
    hcov.finslerRicciScalar_eq_ricciTensor hA (y := p.snd) hw]
  simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Real.rpow_two]; ring

/-- **Finsler-Ricci Symmetrization Identity**: for a smooth Berwald connection `cov`,
`Ric_{ij}(x, y)(u, v) = ½ (Ric^cov(u, v) + Ric^cov(v, u))` for every `(x, y) ∈ A`. -/
theorem IsBerwaldConnection.finslerRicciTensor_eq_half_ricciTensor_add [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} (hA : IsConicSubbundle I A)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsBerwaldConnection I A F cov)
    {x : M} {y : TangentSpace I x} (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A)
    (u v : TangentSpace I x) :
    finslerRicciTensor I F x y u v =
      (1 / 2 : ℝ) * (cov.ricciTensor x u v + cov.ricciTensor x v u) := by
  let B := ricciCLM cov x; let q : E → ℝ := fun w ↦ B w w
  let r : E → ℝ := fun w ↦ finslerRicciScalar I F x (TotalSpace.mk' E x w).snd; let y₀ : E := y
  have hd_loc : fderiv ℝ r =ᶠ[𝓝 y₀] fderiv ℝ q := by
    filter_upwards [(hA.fiberOpen x).mem_nhds hy] with w hw
    exact Filter.EventuallyEq.fderiv_eq <| by
      filter_upwards [(hA.fiberOpen x).mem_nhds hw] with z hz
      exact hcov.finslerRicciScalar_eq_ricciTensor hA (y := (TotalSpace.mk' E x z).snd) hz
  rw [finslerRicciTensor_apply]; change (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ r) y₀ (u : E) (v : E) = _
  rw [hd_loc.fderiv_eq, show fderiv ℝ q = (B + B.flip : E →L[ℝ] (E →L[ℝ] ℝ)) from funext fun w ↦
    ((B.hasFDerivAt.clm_apply (hasFDerivAt_id w)).congr_fderiv (by
      ext a; simp [ContinuousLinearMap.flip_apply, add_apply])).fderiv, (B + B.flip).fderiv]; rfl

/-- For a smooth Berwald connection, `finslerRicciTensor` vanishes identically on `A` iff the
symmetrized affine Ricci tensor vanishes everywhere on `M`. -/
theorem IsBerwaldConnection.finslerRicciTensor_eq_zero_iff_ricciTensor_symm_eq_zero
    [I.Boundaryless] {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    (hA : IsConicSubbundle I A) {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsBerwaldConnection I A F cov) :
    (∀ p ∈ A, ∀ u v : TangentSpace I p.proj, finslerRicciTensor I F p.proj p.snd u v = 0) ↔
      ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v + cov.ricciTensor x v u = 0 :=
  ⟨fun h x u v ↦ let ⟨_, hy⟩ := hA.exists_mem_fiber x
      by have h0 := h ⟨x, _⟩ hy u v
         rw [hcov.finslerRicciTensor_eq_half_ricciTensor_add hA hy u v] at h0; linarith,
    fun h _ hp u v ↦ by
      rw [hcov.finslerRicciTensor_eq_half_ricciTensor_add hA hp u v, h _ u v]; simp⟩

/-- **Symmetry of the Ricci Tensor for Locally Metrizable Connections**: if `cov` is locally
metrizable, then `cov.ricciTensor x` is symmetric at every `x : M`. -/
theorem IsLocallyMetrizableConnection.ricciTensor_comm
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hloc : IsLocallyMetrizableConnection cov)
    (x : M) (u v : TangentSpace I x) : cov.ricciTensor x u v = cov.ricciTensor x v u := by
  obtain ⟨U, hxU, gU, hgU⟩ := hloc x; let xU : U := ⟨x, hxU⟩
  have : ContMDiffCovariantDerivative (PseudoRiemannian.restrictCovariantDerivative cov U) ∞ :=
    PseudoRiemannian.contMDiffCovariantDerivative_restrictCovariantDerivative cov U
  let e := tangentSpaceOpenEquiv (I := I) xU
  simpa only [PseudoRiemannian.restrictCovariantDerivative_ricciTensor, e,
    ContinuousLinearEquiv.apply_symm_apply] using hgU.ricciTensor_comm xU (e.symm u) (e.symm v)

/-- **Ricci Coincidence for Locally Metrizable Berwald Metrics**: when `cov` is a locally
metrizable Berwald connection for `(A, F)`, `finslerRicciTensor I F x y = cov.ricciTensor x` on
`A`. -/
theorem IsLocallyMetrizableBerwald.finslerRicciTensor_eq_ricciTensor [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} (hA : IsConicSubbundle I A)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsBerwaldConnection I A F cov)
    (hloc : IsLocallyMetrizableConnection cov) {x : M} {y : TangentSpace I x}
    (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A) (u v : TangentSpace I x) :
    finslerRicciTensor I F x y u v = cov.ricciTensor x u v := by
  rw [hcov.finslerRicciTensor_eq_half_ricciTensor_add hA hy u v, hloc.ricciTensor_comm x v u]; ring

/-- **Equivalence of Affine Ricci Flatness and Finsler-Ricci Vanishing under Local
Metrizability**: if `cov` is a locally metrizable smooth Berwald connection for `(A, F)`, then
`cov` is affinely Ricci-flat iff `finslerRicciTensor I F` vanishes identically on `A`. -/
theorem isAffinelyRicciFlatConnection_iff_finslerRicciTensor_eq_zero_of_locallyMetrizable
    [I.Boundaryless] {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    (hA : IsConicSubbundle I A) {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : IsBerwaldConnection I A F cov)
    (hloc : IsLocallyMetrizableConnection cov) :
    IsAffinelyRicciFlatConnection cov ↔
      ∀ p ∈ A, ∀ u v : TangentSpace I p.proj, finslerRicciTensor I F p.proj p.snd u v = 0 :=
  ⟨fun h p hp u v ↦ (IsLocallyMetrizableBerwald.finslerRicciTensor_eq_ricciTensor hA hcov hloc hp
      u v).trans (by rw [h p.proj]; rfl),
    fun h x ↦ by
      obtain ⟨_, hy⟩ := hA.exists_mem_fiber x; ext u v
      rw [← IsLocallyMetrizableBerwald.finslerRicciTensor_eq_ricciTensor hA hcov hloc hy u v]
      exact h ⟨x, _⟩ hy u v⟩

end CurvatureAndSymmetrization

/-! ### 4. Non-Vacuity and Skew-Ricci Sharpness Witnesses -/

section Witnesses

/-- The flat Euclidean norm `(x, y) ↦ ‖y‖` on the slit tangent bundle of `ℝ³` is a smooth
pseudo-Finsler metric. -/
theorem euclidean3_isManifoldFinslerMetric :
    IsManifoldFinslerMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) |
        (p.snd : EuclideanSpace ℝ (Fin 3)) ≠ 0}
      (fun p ↦ ‖(p.snd : EuclideanSpace ℝ (Fin 3))‖) := by
  let E₃ := EuclideanSpace ℝ (Fin 3); let I₃ := 𝓘(ℝ, E₃)
  let htm := tangentBundleModelSpaceHomeomorph I₃
  rw [isManifoldFinslerMetric_iff, isConicSubbundle_iff]
  refine ⟨⟨(isOpen_compl_singleton.preimage continuous_snd).preimage htm.continuous,
      fun _ hp _ hc ↦ smul_ne_zero hc.ne' hp, fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ne_zero 0⟩⟩,
    fun p hp ↦ (((contDiffAt_norm ℝ (fun h ↦ hp ((NormedSpace.fromTangentSpace p.proj).injective
      (h.trans (map_zero _).symm)))).contMDiffAt.comp p
      (contMDiff_snd_tangentBundle_modelSpace E₃ I₃).contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ norm_tangentSpace_vectorSpace)).contMDiffWithinAt,
    fun _ _ ↦ norm_nonneg _, fun _ _ _ hc ↦ by simp [norm_smul, Real.norm_of_nonneg hc.le],
    fun p _ ↦ ?_⟩
  have hdiag (w : TangentSpace I₃ p.proj)
      (h0 : fiberFundamentalTensor I₃ (fun q ↦ ‖(q.snd : E₃)‖) p.proj p.snd w w = 0) : w = 0 := by
    rw [fiberFundamentalTensor_apply] at h0
    have hfn : (fun v : E₃ ↦ ‖(⟨p.proj, v⟩ : TangentBundle I₃ E₃).snd‖) =
        fun v : E₃ ↦ @norm E₃ _ v :=
      funext fun v ↦ (norm_tangentSpace_vectorSpace
        (v := (⟨p.proj, v⟩ : TangentBundle I₃ E₃).snd)).trans
        (congrArg (@norm E₃ _) (NormedSpace.fromTangentSpace_apply p.proj v))
    have h0' : fundamentalTensor (fun z : E₃ ↦ @norm E₃ _ z) (NormedSpace.fromTangentSpace p.proj
        p.snd) (NormedSpace.fromTangentSpace p.proj w) (NormedSpace.fromTangentSpace p.proj w) =
        0 := by simpa only [hfn, NormedSpace.fromTangentSpace_apply] using h0
    rw [fundamentalTensor_norm_apply (E := E₃), real_inner_self_eq_norm_sq] at h0'
    exact (NormedSpace.fromTangentSpace p.proj).injective
      ((norm_eq_zero.mp (sq_eq_zero_iff.mp h0')).trans (map_zero _).symm)
  exact ⟨fun u hu ↦ hdiag u (hu u), fun v hv ↦ hdiag v (hv v)⟩

/-- The canonical flat Levi-Civita connection on `EuclideanSpace ℝ (Fin 3)` is a Berwald
connection for the Euclidean norm metric. -/
theorem euclidean3_isBerwaldConnection_leviCivitaConnection :
    IsBerwaldConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) |
        (p.snd : EuclideanSpace ℝ (Fin 3)) ≠ 0}
      (fun p ↦ ‖(p.snd : EuclideanSpace ℝ (Fin 3))‖)
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) := by
  let E₃ := EuclideanSpace ℝ (Fin 3); let I₃ := 𝓘(ℝ, E₃)
  let cov₀ := CovariantDerivative.leviCivitaConnection I₃ E₃
  refine IsBerwaldConnection.of_symmetric_horiz_const euclidean3_isManifoldFinslerMetric
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero _) fun x₀ z y _ _ u ↦ ?_
  let e := trivializationAt E₃ (TangentSpace I₃) x₀
  have hbase (w : E₃) : w ∈ e.baseSet := by simp [e, TangentBundle.trivializationAt_baseSet]
  have hsymm (w v : E₃) : (trivializationAt E₃ (TangentSpace I₃) x₀).symm w v = v := by
    have heq := e.symm_apply_apply_mk (hbase w) v
    rwa [trivializationAt_model_space_apply ⟨w, v⟩ x₀] at heq
  have hconst_fn : (fun z' ↦ halfSq (inChartFinsler I₃
      (fun p : TangentBundle I₃ E₃ ↦ ‖(p.snd : E₃)‖) x₀ z') y) =
      fun _ ↦ halfSq (fun w : E₃ ↦ @norm E₃ _ w) y := funext fun z' ↦ by
    simp only [halfSq_apply, inChartFinsler_apply]
    rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply, hsymm]
  have hΓ0 : christoffelMap (Module.finBasis ℝ E₃)
      (cov₀.isCovariantDerivativeOn (s := e.baseSet)) ((extChartAt I₃ x₀).symm z) y u = 0 := by
    have hcs := covariantDerivative_symm_apply_symm (Module.finBasis ℝ E₃)
      (cov₀.isCovariantDerivativeOn (s := e.baseSet)) (hbase ((extChartAt I₃ x₀).symm z)) y u
    change cov₀ (fun w ↦ e.symm w y) ((extChartAt I₃ x₀).symm z)
      (e.symm ((extChartAt I₃ x₀).symm z) u) = _ at hcs
    have hsymm' (w v : E₃) : e.symm w v = v := hsymm w v
    rw [show (fun w ↦ e.symm w y) = fun _ : E₃ ↦ y from funext fun w ↦ hsymm' w y,
      hsymm', hsymm'] at hcs
    rw [← hcs, TauCeti.Manifold.leviCivitaConnection_const_model_space]; rfl
  rw [hconst_fn, (hasFDerivAt_const _ z).fderiv, hΓ0, zero_apply, map_zero]

/-- The flat Euclidean norm metric on `ℝ³` is globally metrizable Berwald. -/
theorem euclidean3_isMetrizableBerwald :
    IsMetrizableBerwald 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) |
        (p.snd : EuclideanSpace ℝ (Fin 3)) ≠ 0}
      (fun p ↦ ‖(p.snd : EuclideanSpace ℝ (Fin 3))‖) :=
  ⟨CovariantDerivative.leviCivitaConnection _ _, inferInstance,
    euclidean3_isBerwaldConnection_leviCivitaConnection,
    ContMDiffNondegenerateMetric.ofRiemannianBundle _ _,
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      _ _⟩

/-- The flat Euclidean norm metric on `ℝ³` is affinely Ricci-flat Berwald. -/
theorem euclidean3_isAffinelyRicciFlatBerwald :
    IsAffinelyRicciFlatBerwald 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) |
        (p.snd : EuclideanSpace ℝ (Fin 3)) ≠ 0}
      (fun p ↦ ‖(p.snd : EuclideanSpace ℝ (Fin 3))‖) :=
  ⟨CovariantDerivative.leviCivitaConnection _ _, inferInstance,
    euclidean3_isBerwaldConnection_leviCivitaConnection, fun x ↦
    (CovariantDerivative.leviCivitaConnection _ _).ricciTensor_eq_zero_of_curvatureTensor_eq_zero
      x (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space x)⟩

/-- **Skew-Ricci Sharpness Witness**: on Minkowski `3`-space, for any `c ≠ 0`, the twisted
connection `cov1 = cov0 + c · C_g(α₁)` from
`PseudoRiemannian.minkowskiMetric3_ricciTensor_skew_witness` is smooth and torsion-free, has
asymmetric Ricci tensor `Ric(e₀, e₁) - Ric(e₁, e₀) = -3 c ≠ 0`, and cannot satisfy
`IsLocallyMetrizableConnection cov1` or `IsMetrizableConnection cov1`. -/
theorem minkowski3_skewRicci_not_isLocallyMetrizableConnection {c : ℝ} (hc : c ≠ 0) :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let cov₀ := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₃) E₃
    let p₁ : E₃ →L[ℝ] ℝ := EuclideanSpace.proj 1
    let α₁ : (x : E₃) → TangentSpace 𝓘(ℝ, E₃) x →L[ℝ] ℝ :=
      fun x ↦ (x 0) • mvfderiv 𝓘(ℝ, E₃) p₁ x
    let cov₁ := cov₀.addOneForm (c • minkowskiMetric3.conformalTwistForm α₁)
    let e₀ : TangentSpace 𝓘(ℝ, E₃) (0 : E₃) := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let e₁ : TangentSpace 𝓘(ℝ, E₃) (0 : E₃) := EuclideanSpace.basisFun (Fin 3) ℝ 1
    ∃ (_ : ContMDiffCovariantDerivative cov₁ ∞), cov₁.torsion = 0 ∧
      (cov₁.ricciTensor 0 e₀ e₁ - cov₁.ricciTensor 0 e₁ e₀ = -3 * c) ∧
      ¬ IsLocallyMetrizableConnection cov₁ ∧ ¬ IsMetrizableConnection cov₁ := by
  intro E₃ cov₀ p₁ α₁ cov₁ e₀ e₁
  obtain ⟨inst1, _, hskew, -⟩ := PseudoRiemannian.minkowskiMetric3_ricciTensor_skew_witness c
  have ht₁ : cov₁.torsion = 0 := by
    rw [← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
    refine CovariantDerivative.isTorsionFree_addOneForm
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov₀).2
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero _)) fun _ _ _ ↦ ?_
    simp only [Pi.smul_apply, smul_apply, minkowskiMetric3.conformalTwistForm_comm]
  have hnot_loc : ¬ IsLocallyMetrizableConnection cov₁ := by
    intro hloc; let _ := inst1; have hcomm := hloc.ricciTensor_comm 0 e₀ e₁
    change cov₁.ricciTensor 0 e₀ e₁ = cov₁.ricciTensor 0 e₁ e₀ at hcomm
    dsimp only [cov₁] at hcomm; rw [hcomm, sub_self] at hskew; exact hc (by linarith)
  exact ⟨inst1, ht₁, hskew, hnot_loc, fun hm ↦ hnot_loc hm.isLocallyMetrizableConnection⟩

end Witnesses

end FinslerGeometry
