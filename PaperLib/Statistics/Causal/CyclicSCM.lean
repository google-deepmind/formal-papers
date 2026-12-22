module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cyclic Structural Causal Models, Interventions, and Twin Networks

This module formalizes general (possibly cyclic) structural causal models following Bongers, Forré,
Peters, and Mooij (2021): finite endogenous and exogenous variable families over measurable spaces,
solutions on common probability spaces, interventionally invariant parent sets, unique solvability
with respect to subsets of endogenous variables, simple structural causal models, hard
$\mathrm{do}$-interventions, twin networks, and counterfactual distributions.

## Main declarations

- `ProbabilityTheory.CyclicSCM`: cyclic structural causal model over finite endogenous index type
  `ι` and exogenous index type `J`, with value families `Val : ι → Type*` and `Ex : J → Type*`,
  jointly measurable structural mechanism `mech`, and exogenous probability measure `exMeasure`.
- `ProbabilityTheory.CyclicSCM.IsProductExogenous`, `ProbabilityTheory.CyclicSCM.ofProduct`:
  product-measure exogenous structure $\mathbb{P}_{\mathcal{E}} = \prod_{j \in \mathcal{J}}
  \mathbb{P}_{\mathcal{E}_j}$.
- `ProbabilityTheory.CyclicSCM.IsSolution`, `ProbabilityTheory.CyclicSCM.Solves`: random-variable
  solutions $(\mathbf{X}, \mathbf{E})$ satisfying $\mathbf{E} \sim \mathbb{P}_{\mathcal{E}}$ and
  $\mathbf{X} = f(\mathbf{X}, \mathbf{E})$ almost surely.
- `ProbabilityTheory.CyclicSCM.IsEndoParent`, `ProbabilityTheory.CyclicSCM.IsExoParent`,
  `ProbabilityTheory.CyclicSCM.IsParent`, `ProbabilityTheory.CyclicSCM.parents`,
  `ProbabilityTheory.CyclicSCM.endoParents`, `ProbabilityTheory.CyclicSCM.exoParents`:
  parent relation via absence of coordinate-independent measurable equivalents.
- `ProbabilityTheory.CyclicSCM.IsUniquelySolvable`, `ProbabilityTheory.CyclicSCM.IsSimple`:
  unique solvability on subsets $\mathcal{O} \subseteq \mathcal{I}$ and simplicity.
- `ProbabilityTheory.CyclicSCM.doIntervene`, `ProbabilityTheory.CyclicSCM.twinVal`,
  `ProbabilityTheory.CyclicSCM.twin`, `ProbabilityTheory.CyclicSCM.twinConst`,
  `ProbabilityTheory.CyclicSCM.counterfactualLaw`: surgical $\mathrm{do}$-interventions, twin
  models, and counterfactual distributions.
- `ProbabilityTheory.CyclicSCM.isSimple_doIntervene`, `ProbabilityTheory.CyclicSCM.isSimple_twin`,
  `ProbabilityTheory.CyclicSCM.isSimple_twinConst`,
  `ProbabilityTheory.CyclicSCM.IsSimple.of_measurableEquiv`: closure of simple structural causal
  models under hard interventions, twin-network construction, and coordinate equivalences.
- `ProbabilityTheory.CyclicSCM.exists_solutionMap_of_isUniquelySolvable_univ`,
  `ProbabilityTheory.CyclicSCM.solution_ae_eq_solutionMap`,
  `ProbabilityTheory.CyclicSCM.isSolution_solutionMap`,
  `ProbabilityTheory.CyclicSCM.exists_dummy_endo_exo_of_not_isParent`: canonical measurable
  solution map and Fubini non-parent coordinate reduction under product exogenous measures.
- `ProbabilityTheory.exists_cyclicSCM_isSimple_witness`: concrete two-variable cyclic structural
  causal model on $\mathbb{R}^2$ witnessing simplicity and solution existence.

## References

* Saptarshi Saha, Dhruv Vansraj Rathore, Utpal Garain, *Cyclic Counterfactuals under Shift-Scale
  Interventions*, arXiv:2510.25005 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-! ### 1. Cyclic Structural Causal Models and Solutions -/

/-- A general (possibly cyclic) **Structural Causal Model (SCM)** over a finite endogenous index
type `ι` with coordinate measurable spaces `Val : ι → Type*`, a finite exogenous index type `J`
with coordinate measurable spaces `Ex : J → Type*`, a jointly measurable causal mechanism
`mech : (∀ i, Val i) → (∀ j, Ex j) → (∀ i, Val i)`, and an exogenous probability measure
`exMeasure` on `∀ j, Ex j`. -/
@[ext]
structure CyclicSCM (ι : Type*) (J : Type*) (Val : ι → Type*) (Ex : J → Type*)
    [Fintype ι] [Fintype J]
    [∀ i, MeasurableSpace (Val i)] [∀ j, MeasurableSpace (Ex j)] where
  /-- The structural mechanism $f : \mathcal{X} \to \mathcal{E} \to \mathcal{X}$. -/
  mech : (∀ i, Val i) → (∀ j, Ex j) → (∀ i, Val i)
  /-- Joint measurability of `mech` on `((∀ i, Val i) × (∀ j, Ex j))`. -/
  measurable_mech : Measurable (Function.uncurry mech)
  /-- The exogenous probability measure $\mathbb{P}_{\mathcal{E}}$ on `∀ j, Ex j`. -/
  exMeasure : Measure (∀ j, Ex j)
  /-- Proof that `exMeasure` is a probability measure. -/
  isProbabilityMeasure_exMeasure : IsProbabilityMeasure exMeasure := by infer_instance

namespace CyclicSCM

section ProjectionMaps

variable {ι J : Type*} {Val : ι → Type*} {Ex : J → Type*}

/-- Drops the `k`-th endogenous coordinate from `x : ∀ i, Val i`. -/
def dropEndo (Val : ι → Type*) (k : ι) (x : ∀ i, Val i) : ∀ i : {i : ι // i ≠ k}, Val i.val :=
  fun i ↦ x i.val

/-- Evaluation of `dropEndo`. -/
@[simp, grind =]
theorem dropEndo_apply (k : ι) (x : ∀ i, Val i) (i : {i : ι // i ≠ k}) :
    dropEndo Val k x i = x i.val := by rfl

/-- Drops the `k`-th exogenous coordinate from `e : ∀ j, Ex j`. -/
def dropExo (Ex : J → Type*) (k : J) (e : ∀ j, Ex j) : ∀ j : {j : J // j ≠ k}, Ex j.val :=
  fun j ↦ e j.val

/-- Evaluation of `dropExo`. -/
@[simp, grind =]
theorem dropExo_apply (k : J) (e : ∀ j, Ex j) (j : {j : J // j ≠ k}) :
    dropExo Ex k e j = e j.val := by rfl

/-- Restricts an endogenous vector `x` to a subset `O : Set ι`. -/
def restrictEndo (Val : ι → Type*) (O : Set ι) (x : ∀ i, Val i) : ∀ i : O, Val i.val :=
  fun i ↦ x i.val

/-- Evaluation of `restrictEndo`. -/
@[simp, grind =]
theorem restrictEndo_apply (O : Set ι) (x : ∀ i, Val i) (i : O) :
    restrictEndo Val O x i = x i.val := by rfl

/-- Restricts an exogenous vector `e` to a subset `S : Set J`. -/
def restrictExo (Ex : J → Type*) (S : Set J) (e : ∀ j, Ex j) : ∀ j : S, Ex j.val :=
  fun j ↦ e j.val

/-- Evaluation of `restrictExo`. -/
@[simp, grind =]
theorem restrictExo_apply (S : Set J) (e : ∀ j, Ex j) (j : S) :
    restrictExo Ex S e j = e j.val := by rfl

section Measurable
variable [∀ i, MeasurableSpace (Val i)] [∀ j, MeasurableSpace (Ex j)]

/-- Measurability of `dropEndo`. -/
@[fun_prop]
theorem measurable_dropEndo (k : ι) : Measurable (dropEndo Val k) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val

/-- Measurability of `dropExo`. -/
@[fun_prop]
theorem measurable_dropExo (k : J) : Measurable (dropExo Ex k) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val

/-- Measurability of `restrictEndo`. -/
@[fun_prop]
theorem measurable_restrictEndo (O : Set ι) : Measurable (restrictEndo Val O) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val

/-- Measurability of `restrictExo`. -/
@[fun_prop]
theorem measurable_restrictExo (S : Set J) : Measurable (restrictExo Ex S) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val

end Measurable

end ProjectionMaps

section TwinSpace

universe u_v

/-- Coordinate value family for the twin SCM over `ι ⊕ ι`, mapping both `Sum.inl i` and
`Sum.inr i` to `Val i`. -/
@[expose] def twinVal {ι : Type*} (Val : ι → Type u_v) : ι ⊕ ι → Type u_v
  | .inl i => Val i
  | .inr i => Val i

/-- Coordinate measurable spaces on `twinVal Val`. -/
instance instMeasurableSpaceTwinVal {ι : Type*} (Val : ι → Type u_v)
    [h : ∀ i, MeasurableSpace (Val i)] : ∀ k : ι ⊕ ι, MeasurableSpace (twinVal Val k)
  | .inl i => h i
  | .inr i => h i

/-- Splits a twin-network endogenous state `u : ∀ k : ι ⊕ ι, twinVal Val k` into its pair
of worlds `(x, x') : (∀ i, Val i) × (∀ i, Val i)`. -/
def twinSplit {ι : Type*} (Val : ι → Type u_v) [∀ i, MeasurableSpace (Val i)] :
    (∀ k : ι ⊕ ι, twinVal Val k) ≃ᵐ (∀ i, Val i) × (∀ i, Val i) where
  toFun u := (fun i ↦ u (.inl i), fun i ↦ u (.inr i))
  invFun p k := match k with
    | .inl i => p.1 i
    | .inr i => p.2 i
  left_inv u := by funext k; cases k <;> rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i))
  measurable_invFun := by
    rw [measurable_pi_iff]
    rintro (i | i)
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd

/-- Application of `twinSplit`. -/
@[simp]
theorem twinSplit_apply {ι : Type*} (Val : ι → Type u_v) [∀ i, MeasurableSpace (Val i)]
    (u : ∀ k : ι ⊕ ι, twinVal Val k) :
    twinSplit Val u = (fun i ↦ u (.inl i), fun i ↦ u (.inr i)) := by rfl

/-- Unprimed evaluation of `(twinSplit Val).symm`. -/
@[simp]
theorem twinSplit_symm_inl {ι : Type*} (Val : ι → Type u_v) [∀ i, MeasurableSpace (Val i)]
    (p : (∀ i, Val i) × (∀ i, Val i)) (i : ι) :
    (twinSplit Val).symm p (.inl i) = p.1 i := by rfl

/-- Primed evaluation of `(twinSplit Val).symm`. -/
@[simp]
theorem twinSplit_symm_inr {ι : Type*} (Val : ι → Type u_v) [∀ i, MeasurableSpace (Val i)]
    (p : (∀ i, Val i) × (∀ i, Val i)) (i : ι) :
    (twinSplit Val).symm p (.inr i) = p.2 i := by rfl

/-- The **counterfactual distribution** induced by a solution `(X_twin, E)` of an intervened twin
SCM under `P`, namely the pushforward law of `(twinSplit Val ∘ X_twin)`. -/
noncomputable def counterfactualLaw {ι : Type*} {Val : ι → Type u_v}
    [∀ i, MeasurableSpace (Val i)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X_twin : Ω → ∀ k : ι ⊕ ι, twinVal Val k) :
    Measure ((∀ i, Val i) × (∀ i, Val i)) :=
  P.map (fun ω ↦ twinSplit Val (X_twin ω))

/-- Definitional equation for `CyclicSCM.counterfactualLaw`. -/
theorem counterfactualLaw_def {ι : Type*} {Val : ι → Type u_v}
    [∀ i, MeasurableSpace (Val i)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X_twin : Ω → ∀ k : ι ⊕ ι, twinVal Val k) :
    counterfactualLaw P X_twin = P.map (fun ω ↦ twinSplit Val (X_twin ω)) := by rfl

end TwinSpace

section Core

variable {ι J : Type*} {Val : ι → Type*} {Ex : J → Type*}
  [Fintype ι] [Fintype J]
  [∀ i, MeasurableSpace (Val i)] [∀ j, MeasurableSpace (Ex j)]

/-- The exogenous probability measure `M.exMeasure` is always a probability measure. -/
instance instIsProbabilityMeasureExMeasure (M : CyclicSCM ι J Val Ex) :
    IsProbabilityMeasure M.exMeasure :=
  M.isProbabilityMeasure_exMeasure

/-- The exogenous product space `∀ j, Ex j` is nonempty when `M : CyclicSCM ι J Val Ex`. -/
theorem nonempty_ex (M : CyclicSCM ι J Val Ex) : Nonempty (∀ j, Ex j) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu : (Set.univ : Set (∀ j, Ex j)) = ∅ := Set.eq_empty_of_isEmpty _
  have hp : M.exMeasure Set.univ = 1 := measure_univ
  rw [hu, measure_empty] at hp
  exact zero_ne_one hp

/-- Predicate asserting that the exogenous distribution `M.exMeasure` factors as a product
probability measure $\prod_{j \in J} P_j$ over `J`. -/
def IsProductExogenous (M : CyclicSCM ι J Val Ex) : Prop :=
  ∃ P : ∀ j, Measure (Ex j), (∀ j, IsProbabilityMeasure (P j)) ∧ M.exMeasure = Measure.pi P

/-- Unfolding equation for `CyclicSCM.IsProductExogenous`. -/
theorem isProductExogenous_def (M : CyclicSCM ι J Val Ex) :
    M.IsProductExogenous =
      (∃ P : ∀ j, Measure (Ex j),
        (∀ j, IsProbabilityMeasure (P j)) ∧ M.exMeasure = Measure.pi P) := by rfl

/-- Characterization of `CyclicSCM.IsProductExogenous`. -/
@[simp, grind =]
theorem isProductExogenous_iff (M : CyclicSCM ι J Val Ex) :
    M.IsProductExogenous ↔
      ∃ P : ∀ j, Measure (Ex j),
        (∀ j, IsProbabilityMeasure (P j)) ∧ M.exMeasure = Measure.pi P := Iff.rfl

/-- Constructs a `CyclicSCM` from per-coordinate exogenous probability measures
`P : ∀ j, Measure (Ex j)` by setting `exMeasure := Measure.pi P`. -/
noncomputable def ofProduct (mech : (∀ i, Val i) → (∀ j, Ex j) → (∀ i, Val i))
    (hmech : Measurable (Function.uncurry mech))
    (P : ∀ j, Measure (Ex j)) [∀ j, IsProbabilityMeasure (P j)] :
    CyclicSCM ι J Val Ex where
  mech := mech
  measurable_mech := hmech
  exMeasure := Measure.pi P

/-- Definitional equation for `CyclicSCM.ofProduct`. -/
theorem ofProduct_def (mech : (∀ i, Val i) → (∀ j, Ex j) → (∀ i, Val i))
    (hmech : Measurable (Function.uncurry mech))
    (P : ∀ j, Measure (Ex j)) [∀ j, IsProbabilityMeasure (P j)] :
    ofProduct mech hmech P =
      { mech := mech
        measurable_mech := hmech
        exMeasure := Measure.pi P } := by rfl

/-- Structural mechanism of `CyclicSCM.ofProduct`. -/
@[simp]
theorem ofProduct_mech (mech : (∀ i, Val i) → (∀ j, Ex j) → (∀ i, Val i))
    (hmech : Measurable (Function.uncurry mech))
    (P : ∀ j, Measure (Ex j)) [∀ j, IsProbabilityMeasure (P j)] :
    (ofProduct mech hmech P).mech = mech := by rfl

/-- Exogenous measure of `CyclicSCM.ofProduct`. -/
@[simp]
theorem ofProduct_exMeasure (mech : (∀ i, Val i) → (∀ j, Ex j) → (∀ i, Val i))
    (hmech : Measurable (Function.uncurry mech))
    (P : ∀ j, Measure (Ex j)) [∀ j, IsProbabilityMeasure (P j)] :
    (ofProduct mech hmech P).exMeasure = Measure.pi P := by rfl

/-- Every `CyclicSCM.ofProduct` satisfies `IsProductExogenous`. -/
theorem isProductExogenous_ofProduct (mech : (∀ i, Val i) → (∀ j, Ex j) → (∀ i, Val i))
    (hmech : Measurable (Function.uncurry mech))
    (P : ∀ j, Measure (Ex j)) [∀ j, IsProbabilityMeasure (P j)] :
    (ofProduct mech hmech P).IsProductExogenous :=
  ⟨P, inferInstance, by rfl⟩

/-- Pointwise measurability of `x ↦ M.mech x e` for a fixed exogenous realization `e`. -/
@[fun_prop]
theorem measurable_mech_left (M : CyclicSCM ι J Val Ex) (e : ∀ j, Ex j) :
    Measurable (fun x ↦ M.mech x e) :=
  M.measurable_mech.comp (measurable_id.prodMk measurable_const)

/-- Pointwise measurability of `e ↦ M.mech x e` for a fixed endogenous state `x`. -/
@[fun_prop]
theorem measurable_mech_right (M : CyclicSCM ι J Val Ex) (x : ∀ i, Val i) :
    Measurable (fun e ↦ M.mech x e) :=
  M.measurable_mech.comp (measurable_const.prodMk measurable_id)

/-- A pair of random variables `(X, E)` on a measurable space `(Ω, P)` is a **solution** of `M`
if `X` is measurable, `E` has law `M.exMeasure` under `P`, and `X = M.mech X E` `P`-almost surely.
-/
def IsSolution (M : CyclicSCM ι J Val Ex) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ∀ i, Val i) (E : Ω → ∀ j, Ex j) : Prop :=
  Measurable X ∧ HasLaw E M.exMeasure P ∧ X =ᵐ[P] fun ω ↦ M.mech (X ω) (E ω)

/-- Definitional equation for `CyclicSCM.IsSolution`. -/
theorem isSolution_def (M : CyclicSCM ι J Val Ex) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ∀ i, Val i) (E : Ω → ∀ j, Ex j) :
    M.IsSolution P X E =
      (Measurable X ∧ HasLaw E M.exMeasure P ∧ X =ᵐ[P] fun ω ↦ M.mech (X ω) (E ω)) := by rfl

/-- Characterization of `CyclicSCM.IsSolution`. -/
@[simp, grind =]
theorem isSolution_iff (M : CyclicSCM ι J Val Ex) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ∀ i, Val i) (E : Ω → ∀ j, Ex j) :
    M.IsSolution P X E ↔
      Measurable X ∧ HasLaw E M.exMeasure P ∧ X =ᵐ[P] fun ω ↦ M.mech (X ω) (E ω) := Iff.rfl

/-- Shorthand `M.Solves P X` ($\mathbf{X} \sim \mathcal{M}$): there exists an exogenous random
variable `E` such that `(X, E)` is a solution of `M` under `P`. -/
def Solves (M : CyclicSCM ι J Val Ex) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ∀ i, Val i) : Prop :=
  ∃ E : Ω → ∀ j, Ex j, M.IsSolution P X E

/-- Definitional equation for `CyclicSCM.Solves`. -/
theorem solves_def (M : CyclicSCM ι J Val Ex) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ∀ i, Val i) :
    M.Solves P X = ∃ E : Ω → ∀ j, Ex j, M.IsSolution P X E := by rfl

/-- Characterization of `CyclicSCM.Solves`. -/
@[simp, grind =]
theorem solves_iff (M : CyclicSCM ι J Val Ex) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ∀ i, Val i) :
    M.Solves P X ↔ ∃ E : Ω → ∀ j, Ex j, M.IsSolution P X E := Iff.rfl

/-- Under `M.IsProductExogenous`, the coordinate projections `fun ω ↦ E ω j` of any solution
`(X, E)` are mutually independent under `P`. -/
theorem IsSolution.iIndepFun_exogenous_of_isProductExogenous {M : CyclicSCM ι J Val Ex}
    (hprod : M.IsProductExogenous) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ∀ i, Val i} {E : Ω → ∀ j, Ex j} (hsol : M.IsSolution P X E) :
    ∃ (P_j : ∀ j, Measure (Ex j)), (∀ j, IsProbabilityMeasure (P_j j)) ∧
      M.exMeasure = Measure.pi P_j ∧
      iIndepFun (fun j ω ↦ E ω j) P := by
  rcases hprod with ⟨P_j, hPj_prob, hex⟩
  have : IsProbabilityMeasure P := hsol.2.1.isProbabilityMeasure
  have hE_ae : AEMeasurable E P := hsol.2.1.aemeasurable
  have hcoord : ∀ j, AEMeasurable (fun ω ↦ E ω j) P :=
    fun j ↦ (measurable_pi_apply j).aemeasurable.comp_aemeasurable hE_ae
  refine ⟨P_j, hPj_prob, hex, (iIndepFun_iff_map_fun_eq_pi_map hcoord).mpr ?_⟩
  have hmarg : ∀ j, P.map (fun ω ↦ E ω j) = P_j j := fun j ↦ by
    change P.map ((fun e : ∀ j', Ex j' ↦ e j) ∘ E) = P_j j
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable hE_ae,
      hsol.2.1.map_eq, hex, (measurePreserving_eval P_j j).map_eq]
  simp_rw [hmarg, ← hex, ← hsol.2.1.map_eq]

/-! ### 2. Parents, Unique Solvability, and Simple Cyclic SCMs -/

/-- `k : ι` is an **endogenous parent** of `i : ι` in `M` iff there does not exist a measurable
map $\tilde{f}_i$ depending only on `(dropEndo Val k x, e)` such that for `M.exMeasure`-almost
every `e` and all `x`, `x i = M.mech x e i ↔ x i = ftilde (dropEndo Val k x) e`. -/
def IsEndoParent (M : CyclicSCM ι J Val Ex) (k i : ι) : Prop :=
  ¬ ∃ ftilde : (∀ i' : {i' : ι // i' ≠ k}, Val i'.val) → (∀ j, Ex j) → Val i,
    Measurable (Function.uncurry ftilde) ∧
    ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i', Val i',
      x i = M.mech x e i ↔ x i = ftilde (dropEndo Val k x) e

/-- `k : J` is an **exogenous parent** of `i : ι` in `M` iff there does not exist a measurable
map $\tilde{f}_i$ depending only on `(x, dropExo Ex k e)` such that for `M.exMeasure`-almost
every `e` and all `x`, `x i = M.mech x e i ↔ x i = ftilde x (dropExo Ex k e)`. -/
def IsExoParent (M : CyclicSCM ι J Val Ex) (k : J) (i : ι) : Prop :=
  ¬ ∃ ftilde : (∀ i', Val i') → (∀ j' : {j' : J // j' ≠ k}, Ex j'.val) → Val i,
    Measurable (Function.uncurry ftilde) ∧
    ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i', Val i',
      x i = M.mech x e i ↔ x i = ftilde x (dropExo Ex k e)

/-- Unified parent relation on `ι ⊕ J → ι`. -/
def IsParent (M : CyclicSCM ι J Val Ex) (k : ι ⊕ J) (i : ι) : Prop :=
  Sum.elim (fun k₀ ↦ M.IsEndoParent k₀ i) (fun j₀ ↦ M.IsExoParent j₀ i) k

/-- Characterization of `IsParent` on endogenous indices. -/
@[simp, grind =]
theorem isParent_inl (M : CyclicSCM ι J Val Ex) (k i : ι) :
    M.IsParent (Sum.inl k) i ↔ M.IsEndoParent k i := Iff.rfl

/-- Characterization of `IsParent` on exogenous indices. -/
@[simp, grind =]
theorem isParent_inr (M : CyclicSCM ι J Val Ex) (k : J) (i : ι) :
    M.IsParent (Sum.inr k) i ↔ M.IsExoParent k i := Iff.rfl

/-- The set of parents $\mathrm{pa}(O) \subseteq \iota \oplus J$ of a subset $O \subseteq \iota$.
-/
def parents (M : CyclicSCM ι J Val Ex) (O : Set ι) : Set (ι ⊕ J) :=
  {k | ∃ i ∈ O, M.IsParent k i}

/-- The endogenous parents $\mathrm{pa}(O) \cap \iota$ of a subset $O \subseteq \iota$. -/
def endoParents (M : CyclicSCM ι J Val Ex) (O : Set ι) : Set ι :=
  {k | Sum.inl k ∈ M.parents O}

/-- The exogenous parents $\mathrm{pa}(O) \cap J$ of a subset $O \subseteq \iota$. -/
def exoParents (M : CyclicSCM ι J Val Ex) (O : Set ι) : Set J :=
  {k | Sum.inr k ∈ M.parents O}

/-- Definitional characterization of `CyclicSCM.endoParents`. -/
@[simp, grind =]
theorem mem_endoParents_iff (M : CyclicSCM ι J Val Ex) (O : Set ι) (k : ι) :
    k ∈ M.endoParents O ↔ ∃ i ∈ O, M.IsEndoParent k i := Iff.rfl

/-- Definitional characterization of `CyclicSCM.exoParents`. -/
@[simp, grind =]
theorem mem_exoParents_iff (M : CyclicSCM ι J Val Ex) (O : Set ι) (k : J) :
    k ∈ M.exoParents O ↔ ∃ i ∈ O, M.IsExoParent k i := Iff.rfl

/-- An SCM `M` is **uniquely solvable with respect to** `O : Set ι` iff there exists a measurable
function `g : (∀ i : ↥(M.endoParents O \ O), Val i.1) → (∀ j : ↥(M.exoParents O), Ex j.1) →
  (∀ i : O, Val i.1)` such that for `M.exMeasure`-almost every `e` and all `x : ∀ i, Val i`,
`restrictEndo Val O x = g (restrictEndo Val (M.endoParents O \ O) x)
  (restrictExo Ex (M.exoParents O) e) ↔ restrictEndo Val O x = restrictEndo Val O (M.mech x e)`.
-/
def IsUniquelySolvable (M : CyclicSCM ι J Val Ex) (O : Set ι) : Prop :=
  ∃ g : (∀ i : ↥(M.endoParents O \ O), Val i.val) →
      (∀ j : ↥(M.exoParents O), Ex j.val) → (∀ i : O, Val i.val),
    Measurable (Function.uncurry g) ∧
    ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i,
      restrictEndo Val O x =
        g (restrictEndo Val (M.endoParents O \ O) x) (restrictExo Ex (M.exoParents O) e) ↔
      restrictEndo Val O x = restrictEndo Val O (M.mech x e)

/-- Definitional equation for `CyclicSCM.IsUniquelySolvable`. -/
theorem isUniquelySolvable_def (M : CyclicSCM ι J Val Ex) (O : Set ι) :
    M.IsUniquelySolvable O =
      (∃ g : (∀ i : ↥(M.endoParents O \ O), Val i.val) →
          (∀ j : ↥(M.exoParents O), Ex j.val) → (∀ i : O, Val i.val),
        Measurable (Function.uncurry g) ∧
        ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i,
          restrictEndo Val O x =
            g (restrictEndo Val (M.endoParents O \ O) x) (restrictExo Ex (M.exoParents O) e) ↔
          restrictEndo Val O x = restrictEndo Val O (M.mech x e)) := by rfl

/-- An SCM `M` is **simple** iff it is uniquely solvable with respect to every subset
`O : Set ι`. -/
def IsSimple (M : CyclicSCM ι J Val Ex) : Prop :=
  ∀ O : Set ι, M.IsUniquelySolvable O

/-- Definitional equation for `CyclicSCM.IsSimple`. -/
theorem isSimple_def (M : CyclicSCM ι J Val Ex) :
    M.IsSimple = (∀ O : Set ι, M.IsUniquelySolvable O) := by rfl

/-- Characterization of `CyclicSCM.IsSimple`. -/
@[simp, grind =]
theorem isSimple_iff (M : CyclicSCM ι J Val Ex) :
    M.IsSimple ↔ ∀ O : Set ι, M.IsUniquelySolvable O := Iff.rfl

/-- Unique solvability wrt `Set.univ` guarantees that `∀ i, Val i` is nonempty. -/
theorem nonempty_val_of_isUniquelySolvable_univ {M : CyclicSCM ι J Val Ex}
    (h : M.IsUniquelySolvable Set.univ) : Nonempty (∀ i, Val i) := by
  obtain ⟨g, _, _⟩ := h
  obtain ⟨e₀⟩ := M.nonempty_ex
  let x_emp : ∀ i : ↥(M.endoParents Set.univ \ Set.univ), Val i.val :=
    fun i ↦ False.elim (i.property.2 (Set.mem_univ i.val))
  exact ⟨fun i ↦ g x_emp (restrictExo Ex (M.exoParents Set.univ) e₀) ⟨i, Set.mem_univ i⟩⟩

/-- Simplicity of `M` guarantees that `∀ i, Val i` is nonempty. -/
theorem IsSimple.nonempty_val {M : CyclicSCM ι J Val Ex} (h : M.IsSimple) :
    Nonempty (∀ i, Val i) :=
  nonempty_val_of_isUniquelySolvable_univ (h Set.univ)

/-! ### 3. Surgical `do`-Interventions, Twin Networks, and Counterfactual Distributions -/

/-- The **surgical $\mathrm{do}$-intervention** $\mathrm{do}(X_A := \xi_A)$ on `M`, replacing
the mechanism at coordinates `i ∈ A` by the constant value `ξ i` while keeping coordinates
`i ∉ A` and the exogenous probability measure `M.exMeasure` unchanged. -/
noncomputable def doIntervene (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i) :
    CyclicSCM ι J Val Ex where
  mech x e i := @ite _ (i ∈ A) (Classical.propDecidable (i ∈ A)) (ξ i) (M.mech x e i)
  measurable_mech := by
    classical
    rw [measurable_pi_iff]
    intro i
    dsimp only [Function.uncurry]
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      exact measurable_const
    · simp only [hi, ↓reduceIte]
      exact (measurable_pi_apply i).comp M.measurable_mech
  exMeasure := M.exMeasure

/-- Pointwise evaluation of `(M.doIntervene A ξ).mech`. -/
@[simp, grind =]
theorem doIntervene_mech_apply (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    [DecidablePred (· ∈ A)] (x : ∀ i, Val i) (e : ∀ j, Ex j) (i : ι) :
    (M.doIntervene A ξ).mech x e i = if i ∈ A then ξ i else M.mech x e i := by
  dsimp only [doIntervene]
  by_cases hi : i ∈ A <;> simp [hi]

/-- Exogenous measure of `M.doIntervene A ξ` equals `M.exMeasure`. -/
@[simp]
theorem doIntervene_exMeasure (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i) :
    (M.doIntervene A ξ).exMeasure = M.exMeasure := by rfl

/-- The **twin SCM** $\mathcal{M}^{\mathrm{twin}}$ associated with `M`, duplicating the
endogenous index set to `ι ⊕ ι` (with `Sum.inl` the first/unprimed copy and `Sum.inr` the
second/primed copy) and sharing the exogenous variables and measure `M.exMeasure`. -/
def twin (M : CyclicSCM ι J Val Ex) : CyclicSCM (ι ⊕ ι) J (twinVal Val) Ex where
  mech u e := fun k ↦ match k with
    | Sum.inl i => M.mech (fun i' ↦ u (Sum.inl i')) e i
    | Sum.inr i => M.mech (fun i' ↦ u (Sum.inr i')) e i
  measurable_mech := by
    rw [measurable_pi_iff]
    rintro (i | i)
    · have h1 : Measurable (fun p : (∀ k : ι ⊕ ι, twinVal Val k) × (∀ j, Ex j) ↦
          ((fun i' ↦ p.1 (Sum.inl i')), p.2)) :=
        (measurable_pi_iff.mpr fun i' ↦
          (measurable_pi_apply (Sum.inl i')).comp measurable_fst).prodMk measurable_snd
      exact (measurable_pi_apply i).comp (M.measurable_mech.comp h1)
    · have h2 : Measurable (fun p : (∀ k : ι ⊕ ι, twinVal Val k) × (∀ j, Ex j) ↦
          ((fun i' ↦ p.1 (Sum.inr i')), p.2)) :=
        (measurable_pi_iff.mpr fun i' ↦
          (measurable_pi_apply (Sum.inr i')).comp measurable_fst).prodMk measurable_snd
      exact (measurable_pi_apply i).comp (M.measurable_mech.comp h2)
  exMeasure := M.exMeasure

/-- Evaluation of `M.twin.mech` on the unprimed copy `Sum.inl i`. -/
@[simp, grind =]
theorem twin_mech_inl (M : CyclicSCM ι J Val Ex) (u : ∀ k : ι ⊕ ι, twinVal Val k)
    (e : ∀ j, Ex j) (i : ι) :
    M.twin.mech u e (Sum.inl i) = M.mech (fun i' ↦ u (Sum.inl i')) e i := by rfl

/-- Evaluation of `M.twin.mech` on the primed copy `Sum.inr i`. -/
@[simp, grind =]
theorem twin_mech_inr (M : CyclicSCM ι J Val Ex) (u : ∀ k : ι ⊕ ι, twinVal Val k)
    (e : ∀ j, Ex j) (i : ι) :
    M.twin.mech u e (Sum.inr i) = M.mech (fun i' ↦ u (Sum.inr i')) e i := by rfl

/-- Exogenous measure of `M.twin` equals `M.exMeasure`. -/
@[simp]
theorem twin_exMeasure (M : CyclicSCM ι J Val Ex) : M.twin.exMeasure = M.exMeasure := by rfl

/-- Constant-fiber specialization of the twin SCM for models with uniform coordinate space `α`
(`Val := fun _ ↦ α`), returning `CyclicSCM (ι ⊕ ι) J (fun _ ↦ α) Ex`. -/
def twinConst {α : Type*} [MeasurableSpace α] (M : CyclicSCM ι J (fun _ ↦ α) Ex) :
    CyclicSCM (ι ⊕ ι) J (fun _ ↦ α) Ex where
  mech u e := fun k ↦ match k with
    | Sum.inl i => M.mech (fun i' ↦ u (Sum.inl i')) e i
    | Sum.inr i => M.mech (fun i' ↦ u (Sum.inr i')) e i
  measurable_mech := by
    rw [measurable_pi_iff]
    rintro (i | i)
    · have h1 : Measurable (fun p : (ι ⊕ ι → α) × (∀ j, Ex j) ↦
          ((fun i' ↦ p.1 (Sum.inl i')), p.2)) :=
        (measurable_pi_iff.mpr fun i' ↦
          (measurable_pi_apply (Sum.inl i')).comp measurable_fst).prodMk measurable_snd
      exact (measurable_pi_apply i).comp (M.measurable_mech.comp h1)
    · have h2 : Measurable (fun p : (ι ⊕ ι → α) × (∀ j, Ex j) ↦
          ((fun i' ↦ p.1 (Sum.inr i')), p.2)) :=
        (measurable_pi_iff.mpr fun i' ↦
          (measurable_pi_apply (Sum.inr i')).comp measurable_fst).prodMk measurable_snd
      exact (measurable_pi_apply i).comp (M.measurable_mech.comp h2)
  exMeasure := M.exMeasure

/-- Evaluation of `M.twinConst.mech` on the unprimed copy `Sum.inl i`. -/
@[simp, grind =]
theorem twinConst_mech_inl {α : Type*} [MeasurableSpace α] (M : CyclicSCM ι J (fun _ ↦ α) Ex)
    (u : ι ⊕ ι → α) (e : ∀ j, Ex j) (i : ι) :
    M.twinConst.mech u e (Sum.inl i) = M.mech (fun i' ↦ u (Sum.inl i')) e i := by rfl

/-- Evaluation of `M.twinConst.mech` on the primed copy `Sum.inr i`. -/
@[simp, grind =]
theorem twinConst_mech_inr {α : Type*} [MeasurableSpace α] (M : CyclicSCM ι J (fun _ ↦ α) Ex)
    (u : ι ⊕ ι → α) (e : ∀ j, Ex j) (i : ι) :
    M.twinConst.mech u e (Sum.inr i) = M.mech (fun i' ↦ u (Sum.inr i')) e i := by rfl

/-- Exogenous measure of `M.twinConst` equals `M.exMeasure`. -/
@[simp]
theorem twinConst_exMeasure {α : Type*} [MeasurableSpace α] (M : CyclicSCM ι J (fun _ ↦ α) Ex) :
    M.twinConst.exMeasure = M.exMeasure := by rfl

/-! ### 4. Closure under `do`-Interventions and Twin Construction -/

private theorem doIntervene_isEndoParent_of_mem (M : CyclicSCM ι J Val Ex) {A : Set ι}
    (ξ : ∀ i, Val i) {k i : ι} (hi : i ∈ A) : ¬ (M.doIntervene A ξ).IsEndoParent k i := by
  classical
  exact fun h ↦ h ⟨fun _ _ ↦ ξ i, measurable_const,
    Filter.Eventually.of_forall fun _ _ ↦ by simp [hi]⟩

private theorem doIntervene_isExoParent_of_mem (M : CyclicSCM ι J Val Ex) {A : Set ι}
    (ξ : ∀ i, Val i) (k : J) {i : ι} (hi : i ∈ A) : ¬ (M.doIntervene A ξ).IsExoParent k i := by
  classical
  exact fun h ↦ h ⟨fun _ _ ↦ ξ i, measurable_const,
    Filter.Eventually.of_forall fun _ _ ↦ by simp [hi]⟩

private theorem doIntervene_isEndoParent_of_notMem (M : CyclicSCM ι J Val Ex) {A : Set ι}
    (ξ : ∀ i, Val i) {k i : ι} (hi : i ∉ A) :
    (M.doIntervene A ξ).IsEndoParent k i ↔ M.IsEndoParent k i := by
  classical
  simp [IsEndoParent, hi]

private theorem doIntervene_isExoParent_of_notMem (M : CyclicSCM ι J Val Ex) {A : Set ι}
    (ξ : ∀ i, Val i) (k : J) {i : ι} (hi : i ∉ A) :
    (M.doIntervene A ξ).IsExoParent k i ↔ M.IsExoParent k i := by
  classical
  simp [IsExoParent, hi]

private theorem doIntervene_endoParents_eq (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    (O : Set ι) :
    (M.doIntervene A ξ).endoParents O = M.endoParents (O \ A) := by
  ext k; simp only [mem_endoParents_iff, mem_sdiff]
  refine ⟨fun ⟨i, hiO, hpar⟩ ↦ ?_, fun ⟨i, ⟨hiO, hiA⟩, hpar⟩ ↦
    ⟨i, hiO, (doIntervene_isEndoParent_of_notMem M ξ hiA).mpr hpar⟩⟩
  by_cases hiA : i ∈ A
  · exact absurd hpar (doIntervene_isEndoParent_of_mem M ξ hiA)
  · exact ⟨i, ⟨hiO, hiA⟩, (doIntervene_isEndoParent_of_notMem M ξ hiA).mp hpar⟩

private theorem doIntervene_exoParents_eq (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    (O : Set ι) :
    (M.doIntervene A ξ).exoParents O = M.exoParents (O \ A) := by
  ext k; simp only [mem_exoParents_iff, mem_sdiff]
  refine ⟨fun ⟨i, hiO, hpar⟩ ↦ ?_, fun ⟨i, ⟨hiO, hiA⟩, hpar⟩ ↦
    ⟨i, hiO, (doIntervene_isExoParent_of_notMem M ξ k hiA).mpr hpar⟩⟩
  by_cases hiA : i ∈ A
  · exact absurd hpar (doIntervene_isExoParent_of_mem M ξ k hiA)
  · exact ⟨i, ⟨hiO, hiA⟩, (doIntervene_isExoParent_of_notMem M ξ k hiA).mp hpar⟩

/-- **Closure of simple cyclic SCMs under surgical `do`-interventions**
(Bongers, Forré, Peters, and Mooij 2021, Prop. 3.8 / Prop. 8.2): if `M` is simple, then
`M.doIntervene A ξ` is simple. -/
theorem isSimple_doIntervene (M : CyclicSCM ι J Val Ex) (hM : M.IsSimple)
    (A : Set ι) (ξ : ∀ i, Val i) :
    (M.doIntervene A ξ).IsSimple := by
  classical
  intro O
  set M' := M.doIntervene A ξ
  set O' := O \ A
  obtain ⟨g', hg'_meas, hg'_eq⟩ := hM O'
  let liftEndo : (∀ i : ↥(M'.endoParents O \ O), Val i.val) →
      (∀ i : ↥(M.endoParents O' \ O'), Val i.val) := fun x₁ k ↦
    if hkO : k.val ∈ O then ξ k.val
    else x₁ ⟨k.val, ⟨by rw [doIntervene_endoParents_eq]; exact k.property.1, hkO⟩⟩
  have hliftEndo_meas : Measurable liftEndo := measurable_pi_iff.mpr fun k ↦ by
    by_cases hkO : k.val ∈ O
    · simp only [liftEndo, hkO, ↓reduceDIte]; exact measurable_const
    · simp only [liftEndo, hkO, ↓reduceDIte]; exact measurable_pi_apply _
  let liftExo : (∀ j : ↥(M'.exoParents O), Ex j.val) → (∀ j : ↥(M.exoParents O'), Ex j.val) :=
    fun e₁ j ↦ e₁ ⟨j.val, by rw [doIntervene_exoParents_eq]; exact j.property⟩
  let g : (∀ i : ↥(M'.endoParents O \ O), Val i.val) → (∀ j : ↥(M'.exoParents O), Ex j.val) →
      (∀ i : O, Val i.val) := fun x₁ e₁ i ↦
    if hiA : i.val ∈ A then ξ i.val else g' (liftEndo x₁) (liftExo e₁) ⟨i.val, ⟨i.property, hiA⟩⟩
  refine ⟨g, measurable_pi_iff.mpr fun i ↦ ?_, ?_⟩
  · dsimp only [Function.uncurry, g]
    by_cases hiA : i.val ∈ A
    · simp only [hiA, ↓reduceDIte]; exact measurable_const
    · simp only [hiA, ↓reduceDIte]
      have hpair : Measurable (fun p : (∀ i' : ↥(M'.endoParents O \ O), Val i'.val) ×
          (∀ j : ↥(M'.exoParents O), Ex j.val) ↦ (liftEndo p.1, liftExo p.2)) :=
        (hliftEndo_meas.comp measurable_fst).prodMk
          ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comp measurable_snd)
      exact (measurable_pi_apply _).comp (hg'_meas.comp hpair)
  · filter_upwards [hg'_eq] with e he x
    have hsplit : (restrictEndo Val O x = restrictEndo Val O (M'.mech x e)) ↔
        (∀ i : O, i.val ∈ A → x i.val = ξ i.val) ∧
        (restrictEndo Val O' x = restrictEndo Val O' (M.mech x e)) := by
      rw [funext_iff]
      refine ⟨fun hx ↦ ⟨fun i hiA ↦ by
          simpa [M', doIntervene_mech_apply, hiA, restrictEndo] using hx i,
        funext fun i ↦ by
          simpa [M', doIntervene_mech_apply, i.property.2, restrictEndo] using hx ⟨i.val,
            i.property.1⟩⟩,
        fun ⟨hxA, hxO'⟩ i ↦ ?_⟩
      by_cases hiA : i.val ∈ A
      · simpa [M', doIntervene_mech_apply, hiA, restrictEndo] using hxA i hiA
      · simpa [M', doIntervene_mech_apply, hiA, restrictEndo] using
          congr_fun hxO' ⟨i.val, ⟨i.property, hiA⟩⟩
    have hsplit_g : (restrictEndo Val O x = g (restrictEndo Val (M'.endoParents O \ O) x)
          (restrictExo Ex (M'.exoParents O) e)) ↔
        (∀ i : O, i.val ∈ A → x i.val = ξ i.val) ∧
        (restrictEndo Val O' x = g' (liftEndo (restrictEndo Val (M'.endoParents O \ O) x))
          (liftExo (restrictExo Ex (M'.exoParents O) e))) := by
      rw [funext_iff]
      refine ⟨fun hx ↦ ⟨fun i hiA ↦ by
          simpa [g, hiA, restrictEndo] using hx i,
        funext fun i ↦ by
          simpa [g, i.property.2, restrictEndo] using hx ⟨i.val, i.property.1⟩⟩,
        fun ⟨hxA, hxO'⟩ i ↦ ?_⟩
      by_cases hiA : i.val ∈ A
      · simpa [g, hiA, restrictEndo] using hxA i hiA
      · simpa [g, hiA, restrictEndo] using congr_fun hxO' ⟨i.val, ⟨i.property, hiA⟩⟩
    have hlift_eq_fn : (∀ i : O, i.val ∈ A → x i.val = ξ i.val) →
        liftEndo (restrictEndo Val (M'.endoParents O \ O) x) =
          restrictEndo Val (M.endoParents O' \ O') x := fun hxA ↦ by
      ext k; dsimp only [liftEndo, restrictEndo]; split_ifs with hkO
      · exact (hxA ⟨k.val, hkO⟩ (by by_contra hnot; exact k.property.2 ⟨hkO, hnot⟩)).symm
      · rfl
    have hlift_exo : liftExo (restrictExo Ex (M'.exoParents O) e) =
        restrictExo Ex (M.exoParents O') e := rfl
    rw [hsplit_g, hsplit]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [hlift_eq_fn h1, hlift_exo] at h2; exact (he x).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [hlift_eq_fn h1, hlift_exo]; exact (he x).mpr h2⟩⟩

private def twinJoin {ι : Type*} {Val : ι → Type*} (x₁ x₂ : ∀ i, Val i) :
    ∀ k : ι ⊕ ι, twinVal Val k
  | .inl i => x₁ i
  | .inr i => x₂ i

private theorem measurable_twinJoin_left {ι : Type*} {Val : ι → Type*}
    [∀ i, MeasurableSpace (Val i)] (x₂ : ∀ i, Val i) :
    Measurable (fun x₁ : ∀ i, Val i ↦ twinJoin x₁ x₂) :=
  measurable_pi_iff.mpr fun | .inl i => measurable_pi_apply i | .inr _ => measurable_const

private theorem measurable_twinJoin_right {ι : Type*} {Val : ι → Type*}
    [∀ i, MeasurableSpace (Val i)] (x₁ : ∀ i, Val i) :
    Measurable (fun x₂ : ∀ i, Val i ↦ twinJoin x₁ x₂) :=
  measurable_pi_iff.mpr fun | .inl _ => measurable_const | .inr i => measurable_pi_apply i

private theorem twin_not_isEndoParent_inl_inr (M : CyclicSCM ι J Val Ex) (k i : ι) :
    ¬ M.twin.IsEndoParent (Sum.inr k) (Sum.inl i) := by
  intro h; apply h
  let ft : (∀ m : {m : ι ⊕ ι // m ≠ Sum.inr k}, twinVal Val m.val) → (∀ j, Ex j) → Val i :=
    fun u' e ↦ M.mech (fun i' ↦ u' ⟨Sum.inl i', by simp⟩) e i
  have hcomp : Measurable (fun p : (∀ m : {m : ι ⊕ ι // m ≠ Sum.inr k}, twinVal Val m.val) ×
      (∀ j, Ex j) ↦ ((fun i' ↦ p.1 ⟨Sum.inl i', by simp⟩), p.2)) :=
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
      measurable_snd
  exact ⟨ft, (measurable_pi_apply i).comp (M.measurable_mech.comp hcomp),
    Filter.Eventually.of_forall fun _ _ ↦ Iff.rfl⟩

private theorem twin_not_isEndoParent_inr_inl (M : CyclicSCM ι J Val Ex) (k i : ι) :
    ¬ M.twin.IsEndoParent (Sum.inl k) (Sum.inr i) := by
  intro h; apply h
  let ft : (∀ m : {m : ι ⊕ ι // m ≠ Sum.inl k}, twinVal Val m.val) → (∀ j, Ex j) → Val i :=
    fun u' e ↦ M.mech (fun i' ↦ u' ⟨Sum.inr i', by simp⟩) e i
  have hcomp : Measurable (fun p : (∀ m : {m : ι ⊕ ι // m ≠ Sum.inl k}, twinVal Val m.val) ×
      (∀ j, Ex j) ↦ ((fun i' ↦ p.1 ⟨Sum.inr i', by simp⟩), p.2)) :=
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
      measurable_snd
  exact ⟨ft, (measurable_pi_apply i).comp (M.measurable_mech.comp hcomp),
    Filter.Eventually.of_forall fun _ _ ↦ Iff.rfl⟩

private theorem twin_isEndoParent_inl_inl (M : CyclicSCM ι J Val Ex)
    (hval : Nonempty (∀ i', Val i')) (k i : ι) :
    M.twin.IsEndoParent (Sum.inl k) (Sum.inl i) ↔ M.IsEndoParent k i := by
  obtain ⟨x₀⟩ := hval
  constructor
  · intro h ⟨ft, hftm, hfta⟩; apply h
    have hcomp : Measurable (fun p : (∀ m : {m : ι ⊕ ι // m ≠ Sum.inl k}, twinVal Val m.val) ×
        (∀ j, Ex j) ↦ ((fun i' : {i' : ι // i' ≠
          k} ↦ p.1 ⟨.inl i'.val, by simp [i'.property]⟩), p.2)) :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    refine ⟨fun u' e ↦ ft (fun i' ↦ u' ⟨.inl i'.val, by simp [i'.property]⟩) e, hftm.comp hcomp, ?_⟩
    filter_upwards [hfta] with e he u
    exact he (fun i' ↦ u (.inl i'))
  · intro h ⟨ft', hftm, hfta⟩; apply h
    let lift : (∀ i' : {i' : ι // i' ≠ k}, Val i'.val) →
        ∀ m : {m : ι ⊕ ι // m ≠ Sum.inl k}, twinVal Val m.val := fun x' m ↦ match m with
      | ⟨.inl i', hi'⟩ => x' ⟨i', fun h' ↦ hi' (congrArg Sum.inl h')⟩
      | ⟨.inr i', _⟩ => x₀ i'
    have hlift : Measurable (fun p : (∀ i' : {i' : ι // i' ≠ k}, Val i'.val) × (∀ j, Ex j) ↦
        (lift p.1, p.2)) := by
      refine Measurable.prodMk (measurable_pi_iff.mpr ?_) measurable_snd
      rintro ⟨(i' | i'), hi'⟩
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_const
    refine ⟨fun x' e ↦ ft' (lift x') e, hftm.comp hlift, ?_⟩
    filter_upwards [hfta] with e he x
    have harg : lift (dropEndo Val k x) = dropEndo (twinVal Val) (.inl k) (twinJoin x x₀) := by
      ext ⟨(i' | i'), hi'⟩ <;> rfl
    rw [harg]
    exact he (twinJoin x x₀)

private theorem twin_isEndoParent_inr_inr (M : CyclicSCM ι J Val Ex)
    (hval : Nonempty (∀ i', Val i')) (k i : ι) :
    M.twin.IsEndoParent (Sum.inr k) (Sum.inr i) ↔ M.IsEndoParent k i := by
  obtain ⟨x₀⟩ := hval
  constructor
  · intro h ⟨ft, hftm, hfta⟩; apply h
    have hcomp : Measurable (fun p : (∀ m : {m : ι ⊕ ι // m ≠ Sum.inr k}, twinVal Val m.val) ×
        (∀ j, Ex j) ↦ ((fun i' : {i' : ι // i' ≠
          k} ↦ p.1 ⟨.inr i'.val, by simp [i'.property]⟩), p.2)) :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    refine ⟨fun u' e ↦ ft (fun i' ↦ u' ⟨.inr i'.val, by simp [i'.property]⟩) e, hftm.comp hcomp, ?_⟩
    filter_upwards [hfta] with e he u
    exact he (fun i' ↦ u (.inr i'))
  · intro h ⟨ft', hftm, hfta⟩; apply h
    let lift : (∀ i' : {i' : ι // i' ≠ k}, Val i'.val) →
        ∀ m : {m : ι ⊕ ι // m ≠ Sum.inr k}, twinVal Val m.val := fun x' m ↦ match m with
      | ⟨.inl i', _⟩ => x₀ i'
      | ⟨.inr i', hi'⟩ => x' ⟨i', fun h' ↦ hi' (congrArg Sum.inr h')⟩
    have hlift : Measurable (fun p : (∀ i' : {i' : ι // i' ≠ k}, Val i'.val) × (∀ j, Ex j) ↦
        (lift p.1, p.2)) := by
      refine Measurable.prodMk (measurable_pi_iff.mpr ?_) measurable_snd
      rintro ⟨(i' | i'), hi'⟩
      · exact measurable_const
      · exact (measurable_pi_apply _).comp measurable_fst
    refine ⟨fun x' e ↦ ft' (lift x') e, hftm.comp hlift, ?_⟩
    filter_upwards [hfta] with e he x
    have harg : lift (dropEndo Val k x) = dropEndo (twinVal Val) (.inr k) (twinJoin x₀ x) := by
      ext ⟨(i' | i'), hi'⟩ <;> rfl
    rw [harg]
    exact he (twinJoin x₀ x)

private theorem twin_isExoParent_inl (M : CyclicSCM ι J Val Ex)
    (hval : Nonempty (∀ i', Val i')) (k : J) (i : ι) :
    M.twin.IsExoParent k (Sum.inl i) ↔ M.IsExoParent k i := by
  obtain ⟨x₀⟩ := hval
  constructor
  · intro h ⟨ft, hftm, hfta⟩; apply h
    have hcomp : Measurable (fun p : (∀ m : ι ⊕ ι, twinVal Val m) ×
        (∀ j' : {j' : J // j' ≠ k}, Ex j'.val) ↦ ((fun i' ↦ p.1 (.inl i')), p.2)) :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    refine ⟨fun u e' ↦ ft (fun i' ↦ u (.inl i')) e', hftm.comp hcomp, ?_⟩
    filter_upwards [hfta] with e he u
    exact he (fun i' ↦ u (.inl i'))
  · intro h ⟨ft', hftm, hfta⟩; apply h
    refine ⟨fun x e' ↦ ft' (twinJoin x x₀) e',
      hftm.comp ((measurable_twinJoin_left x₀).comp measurable_fst |>.prodMk measurable_snd), ?_⟩
    filter_upwards [hfta] with e he x
    exact he (twinJoin x x₀)

private theorem twin_isExoParent_inr (M : CyclicSCM ι J Val Ex)
    (hval : Nonempty (∀ i', Val i')) (k : J) (i : ι) :
    M.twin.IsExoParent k (Sum.inr i) ↔ M.IsExoParent k i := by
  obtain ⟨x₀⟩ := hval
  constructor
  · intro h ⟨ft, hftm, hfta⟩; apply h
    have hcomp : Measurable (fun p : (∀ m : ι ⊕ ι, twinVal Val m) ×
        (∀ j' : {j' : J // j' ≠ k}, Ex j'.val) ↦ ((fun i' ↦ p.1 (.inr i')), p.2)) :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    refine ⟨fun u e' ↦ ft (fun i' ↦ u (.inr i')) e', hftm.comp hcomp, ?_⟩
    filter_upwards [hfta] with e he u
    exact he (fun i' ↦ u (.inr i'))
  · intro h ⟨ft', hftm, hfta⟩; apply h
    refine ⟨fun x e' ↦ ft' (twinJoin x₀ x) e',
      hftm.comp ((measurable_twinJoin_right x₀).comp measurable_fst |>.prodMk measurable_snd), ?_⟩
    filter_upwards [hfta] with e he x
    exact he (twinJoin x₀ x)

/-- **Closure of simple cyclic SCMs under the twin-network construction**
(Bongers, Forré, Peters, and Mooij 2021, Prop. 8.2): if `M` is simple, then `M.twin` is simple. -/
theorem isSimple_twin (M : CyclicSCM ι J Val Ex) (hM : M.IsSimple) :
    M.twin.IsSimple := by
  classical
  have hval : Nonempty (∀ i', Val i') := hM.nonempty_val
  intro O
  let O₁ : Set ι := Sum.inl ⁻¹' O
  let O₂ : Set ι := Sum.inr ⁻¹' O
  obtain ⟨g₁, hg₁_meas, hg₁_eq⟩ := hM O₁
  obtain ⟨g₂, hg₂_meas, hg₂_eq⟩ := hM O₂
  have hendo_inl (k : ι) :
      Sum.inl k ∈ M.twin.endoParents O \ O ↔ k ∈ M.endoParents O₁ \ O₁ := by
    simp only [mem_sdiff, mem_endoParents_iff, Sum.exists]
    constructor
    · rintro ⟨⟨i, hi, hpar⟩ | ⟨i, _, hpar⟩, hkO⟩
      · exact ⟨⟨i, hi, (twin_isEndoParent_inl_inl M hval k i).mp hpar⟩, hkO⟩
      · exact absurd hpar (twin_not_isEndoParent_inr_inl M k i)
    · rintro ⟨⟨i, hi, hpar⟩, hkO₁⟩
      exact ⟨Or.inl ⟨i, hi, (twin_isEndoParent_inl_inl M hval k i).mpr hpar⟩, hkO₁⟩
  have hendo_inr (k : ι) :
      Sum.inr k ∈ M.twin.endoParents O \ O ↔ k ∈ M.endoParents O₂ \ O₂ := by
    simp only [mem_sdiff, mem_endoParents_iff, Sum.exists]
    constructor
    · rintro ⟨⟨i, _, hpar⟩ | ⟨i, hi, hpar⟩, hkO⟩
      · exact absurd hpar (twin_not_isEndoParent_inl_inr M k i)
      · exact ⟨⟨i, hi, (twin_isEndoParent_inr_inr M hval k i).mp hpar⟩, hkO⟩
    · rintro ⟨⟨i, hi, hpar⟩, hkO₂⟩
      exact ⟨Or.inr ⟨i, hi, (twin_isEndoParent_inr_inr M hval k i).mpr hpar⟩, hkO₂⟩
  have hexo_sub₁ : M.exoParents O₁ ⊆ M.twin.exoParents O := fun j ⟨i, hi, hpar⟩ ↦
    ⟨Sum.inl i, hi, (twin_isExoParent_inl M hval j i).mpr hpar⟩
  have hexo_sub₂ : M.exoParents O₂ ⊆ M.twin.exoParents O := fun j ⟨i, hi, hpar⟩ ↦
    ⟨Sum.inr i, hi, (twin_isExoParent_inr M hval j i).mpr hpar⟩
  let split₁ : (∀ m : ↥(M.twin.endoParents O \ O), twinVal Val m.val) →
      (∀ i : ↥(M.endoParents O₁ \ O₁), Val i.val) :=
    fun u i ↦ u ⟨Sum.inl i.val, (hendo_inl i.val).mpr i.property⟩
  let split₂ : (∀ m : ↥(M.twin.endoParents O \ O), twinVal Val m.val) →
      (∀ i : ↥(M.endoParents O₂ \ O₂), Val i.val) :=
    fun u i ↦ u ⟨Sum.inr i.val, (hendo_inr i.val).mpr i.property⟩
  let splitE₁ : (∀ j : ↥(M.twin.exoParents O), Ex j.val) → (∀ j : ↥(M.exoParents O₁), Ex j.val) :=
    fun e j ↦ e ⟨j.val, hexo_sub₁ j.property⟩
  let splitE₂ : (∀ j : ↥(M.twin.exoParents O), Ex j.val) → (∀ j : ↥(M.exoParents O₂), Ex j.val) :=
    fun e j ↦ e ⟨j.val, hexo_sub₂ j.property⟩
  let g : (∀ m : ↥(M.twin.endoParents O \ O), twinVal Val m.val) →
      (∀ j : ↥(M.twin.exoParents O), Ex j.val) → (∀ m : O, twinVal Val m.val) :=
    fun u e ↦ fun | ⟨Sum.inl i, hi⟩ => g₁ (split₁ u) (splitE₁ e) ⟨i, hi⟩
                  | ⟨Sum.inr i, hi⟩ => g₂ (split₂ u) (splitE₂ e) ⟨i, hi⟩
  refine ⟨g, ?_, ?_⟩
  · rw [measurable_pi_iff]
    rintro ⟨(i | i), hi⟩
    · have hp : Measurable (fun p : (∀ m : ↥(M.twin.endoParents O \ O), twinVal Val m.val) ×
          (∀ j : ↥(M.twin.exoParents O), Ex j.val) ↦ (split₁ p.1, splitE₁ p.2)) :=
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
      exact (measurable_pi_apply ⟨i, hi⟩).comp (hg₁_meas.comp hp)
    · have hp : Measurable (fun p : (∀ m : ↥(M.twin.endoParents O \ O), twinVal Val m.val) ×
          (∀ j : ↥(M.twin.exoParents O), Ex j.val) ↦ (split₂ p.1, splitE₂ p.2)) :=
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
      exact (measurable_pi_apply ⟨i, hi⟩).comp (hg₂_meas.comp hp)
  · filter_upwards [hg₁_eq, hg₂_eq] with e he₁ he₂ u
    let x₁ : ∀ i, Val i := fun i ↦ u (Sum.inl i)
    let x₂ : ∀ i, Val i := fun i ↦ u (Sum.inr i)
    have hmech_split :
        restrictEndo (twinVal Val) O u = restrictEndo (twinVal Val) O (M.twin.mech u e) ↔
        restrictEndo Val O₁ x₁ = restrictEndo Val O₁ (M.mech x₁ e) ∧
        restrictEndo Val O₂ x₂ = restrictEndo Val O₂ (M.mech x₂ e) := by
      refine ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h ⟨Sum.inl i.val, i.property⟩,
        funext fun i ↦ congr_fun h ⟨Sum.inr i.val, i.property⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      funext m; rcases m with ⟨(i | i), hi⟩
      · exact congr_fun h1 ⟨i, hi⟩
      · exact congr_fun h2 ⟨i, hi⟩
    have hg_split :
        restrictEndo (twinVal Val) O u =
          g (restrictEndo (twinVal Val) (M.twin.endoParents O \ O) u)
            (restrictExo Ex (M.twin.exoParents O) e) ↔
        restrictEndo Val O₁ x₁ =
          g₁ (restrictEndo Val (M.endoParents O₁ \ O₁) x₁) (restrictExo Ex (M.exoParents O₁) e) ∧
        restrictEndo Val O₂ x₂ =
          g₂ (restrictEndo Val (M.endoParents O₂ \ O₂) x₂) (restrictExo Ex (M.exoParents O₂) e) :=
      by
      refine ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h ⟨Sum.inl i.val, i.property⟩,
        funext fun i ↦ congr_fun h ⟨Sum.inr i.val, i.property⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      funext m; rcases m with ⟨(i | i), hi⟩
      · exact congr_fun h1 ⟨i, hi⟩
      · exact congr_fun h2 ⟨i, hi⟩
    rw [hg_split, hmech_split, he₁ x₁, he₂ x₂]

private theorem isEndoParent_imp_of_measurableEquiv {Val₁ Val₂ : ι → Type*}
    [∀ i, MeasurableSpace (Val₁ i)] [∀ i, MeasurableSpace (Val₂ i)]
    {M₁ : CyclicSCM ι J Val₁ Ex} {M₂ : CyclicSCM ι J Val₂ Ex}
    (eVal : ∀ i, Val₁ i ≃ᵐ Val₂ i) (hex : M₂.exMeasure = M₁.exMeasure)
    (hmech : ∀ x e i, M₂.mech (fun i' ↦ eVal i' (x i')) e i = eVal i (M₁.mech x e i))
    {k i : ι} (h : M₂.IsEndoParent k i) : M₁.IsEndoParent k i := by
  rintro ⟨ft₁, hft₁_meas, hft₁_ae⟩
  apply h
  let ft₂ : (∀ i' : {i' : ι // i' ≠ k}, Val₂ i'.val) → (∀ j, Ex j) → Val₂ i :=
    fun x' e ↦ eVal i (ft₁ (fun i' ↦ (eVal i'.val).symm (x' i')) e)
  have hcomp : Measurable (fun p : (∀ i' : {i' : ι // i' ≠ k}, Val₂ i'.val) × (∀ j, Ex j) ↦
      ((fun i' : {i' : ι // i' ≠ k} ↦ (eVal i'.val).symm (p.1 i')), p.2)) :=
    (measurable_pi_iff.mpr fun i' ↦
      (eVal i'.val).symm.measurable.comp ((measurable_pi_apply i').comp measurable_fst)).prodMk
      measurable_snd
  refine ⟨ft₂, (eVal i).measurable.comp (hft₁_meas.comp hcomp), ?_⟩
  rw [hex]
  filter_upwards [hft₁_ae] with e he y
  let x : ∀ i', Val₁ i' := fun i' ↦ (eVal i').symm (y i')
  have hy_eq : y = fun i' ↦ eVal i' (x i') := by funext i'; simp [x]
  have hdrop : (fun i' : {i' : ι // i' ≠ k} ↦
      (eVal i'.val).symm (dropEndo Val₂ k (fun i' ↦ eVal i' (x i')) i')) = dropEndo Val₁ k x := by
    ext i'; simp [dropEndo]
  rw [hy_eq, hmech x e i]
  dsimp only [ft₂]
  rw [hdrop, (eVal i).injective.eq_iff, (eVal i).injective.eq_iff]
  exact he x

private theorem isExoParent_imp_of_measurableEquiv {Val₁ Val₂ : ι → Type*}
    [∀ i, MeasurableSpace (Val₁ i)] [∀ i, MeasurableSpace (Val₂ i)]
    {M₁ : CyclicSCM ι J Val₁ Ex} {M₂ : CyclicSCM ι J Val₂ Ex}
    (eVal : ∀ i, Val₁ i ≃ᵐ Val₂ i) (hex : M₂.exMeasure = M₁.exMeasure)
    (hmech : ∀ x e i, M₂.mech (fun i' ↦ eVal i' (x i')) e i = eVal i (M₁.mech x e i))
    {k : J} {i : ι} (h : M₂.IsExoParent k i) : M₁.IsExoParent k i := by
  rintro ⟨ft₁, hft₁_meas, hft₁_ae⟩
  apply h
  let ft₂ : (∀ i', Val₂ i') → (∀ j' : {j' : J // j' ≠ k}, Ex j'.val) → Val₂ i :=
    fun y e' ↦ eVal i (ft₁ (fun i' ↦ (eVal i').symm (y i')) e')
  have hcomp : Measurable (fun p : (∀ i', Val₂ i') × (∀ j' : {j' : J // j' ≠ k}, Ex j'.val) ↦
      ((fun i' ↦ (eVal i').symm (p.1 i')), p.2)) :=
    (measurable_pi_iff.mpr fun i' ↦
      (eVal i').symm.measurable.comp ((measurable_pi_apply i').comp measurable_fst)).prodMk
      measurable_snd
  refine ⟨ft₂, (eVal i).measurable.comp (hft₁_meas.comp hcomp), ?_⟩
  rw [hex]
  filter_upwards [hft₁_ae] with e he y
  let x : ∀ i', Val₁ i' := fun i' ↦ (eVal i').symm (y i')
  have hy_eq : y = fun i' ↦ eVal i' (x i') := by funext i'; simp [x]
  rw [hy_eq, hmech x e i]
  dsimp only [ft₂]
  have hcomp_eq : (fun i' ↦ (eVal i').symm (eVal i' (x i'))) = x := by funext i'; simp
  rw [hcomp_eq, (eVal i).injective.eq_iff, (eVal i).injective.eq_iff]
  exact he x

/-- Simplicity transfers across coordinatewise measurable equivalences
`eVal : ∀ i, Val₁ i ≃ᵐ Val₂ i` intertwining the structural mechanisms and sharing `exMeasure`. -/
theorem IsSimple.of_measurableEquiv {Val₁ Val₂ : ι → Type*}
    [∀ i, MeasurableSpace (Val₁ i)] [∀ i, MeasurableSpace (Val₂ i)]
    {M₁ : CyclicSCM ι J Val₁ Ex} {M₂ : CyclicSCM ι J Val₂ Ex}
    (hM₁ : M₁.IsSimple) (eVal : ∀ i, Val₁ i ≃ᵐ Val₂ i) (hex : M₂.exMeasure = M₁.exMeasure)
    (hmech : ∀ x e i, M₂.mech (fun i' ↦ eVal i' (x i')) e i = eVal i (M₁.mech x e i)) :
    M₂.IsSimple := by
  have hmech' : ∀ y e i, M₁.mech (fun i' ↦ (eVal i').symm (y i')) e i =
      (eVal i).symm (M₂.mech y e i) := fun y e i ↦ by
    let x : ∀ i', Val₁ i' := fun i' ↦ (eVal i').symm (y i')
    have hy : y = fun i' ↦ eVal i' (x i') := by funext i'; simp [x]
    calc M₁.mech (fun i' ↦ (eVal i').symm (y i')) e i
        = (eVal i).symm (eVal i (M₁.mech x e i)) := ((eVal i).symm_apply_apply _).symm
      _ = (eVal i).symm (M₂.mech (fun i' ↦ eVal i' (x i')) e i) := by rw [hmech x e i]
      _ = (eVal i).symm (M₂.mech y e i) := by rw [← hy]
  have hendo_iff (k i : ι) : M₂.IsEndoParent k i ↔ M₁.IsEndoParent k i :=
    ⟨isEndoParent_imp_of_measurableEquiv eVal hex hmech,
      isEndoParent_imp_of_measurableEquiv (fun i ↦ (eVal i).symm) hex.symm hmech'⟩
  have hexo_iff (k : J) (i : ι) : M₂.IsExoParent k i ↔ M₁.IsExoParent k i :=
    ⟨isExoParent_imp_of_measurableEquiv eVal hex hmech,
      isExoParent_imp_of_measurableEquiv (fun i ↦ (eVal i).symm) hex.symm hmech'⟩
  intro O
  have hE_set : M₂.endoParents O = M₁.endoParents O := by
    ext k; simp only [mem_endoParents_iff, hendo_iff]
  have hX_set : M₂.exoParents O = M₁.exoParents O := by
    ext k; simp only [mem_exoParents_iff, hexo_iff]
  obtain ⟨g₁, hg₁_meas, hg₁_eq⟩ := hM₁ O
  let lift₁ : (∀ i : ↥(M₂.endoParents O \ O), Val₂ i.val) →
      (∀ i : ↥(M₁.endoParents O \ O), Val₁ i.val) :=
    fun y₁ k ↦ (eVal k.val).symm (y₁ ⟨k.val, ⟨by rw [hE_set]; exact k.property.1, k.property.2⟩⟩)
  let liftE₁ : (∀ j : ↥(M₂.exoParents O), Ex j.val) → (∀ j : ↥(M₁.exoParents O), Ex j.val) :=
    fun e₁ j ↦ e₁ ⟨j.val, by rw [hX_set]; exact j.property⟩
  let g₂ : (∀ i : ↥(M₂.endoParents O \ O), Val₂ i.val) →
      (∀ j : ↥(M₂.exoParents O), Ex j.val) → (∀ i : O, Val₂ i.val) :=
    fun y₁ e₁ i ↦ eVal i.val (g₁ (lift₁ y₁) (liftE₁ e₁) i)
  refine ⟨g₂, ?_, ?_⟩
  · have hcomp : Measurable (fun p :
        (∀ i' : ↥(M₂.endoParents O \ O), Val₂ i'.val) × (∀ j : ↥(M₂.exoParents O), Ex j.val) ↦
        (lift₁ p.1, liftE₁ p.2)) :=
      (measurable_pi_iff.mpr fun k ↦ (eVal k.val).symm.measurable.comp
        ((measurable_pi_apply (⟨k.val, ⟨by rw [hE_set]; exact k.property.1, k.property.2⟩⟩ :
          ↥(M₂.endoParents O \ O))).comp measurable_fst)).prodMk
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
    rw [measurable_pi_iff]; intro i
    exact (eVal i.val).measurable.comp ((measurable_pi_apply i).comp (hg₁_meas.comp hcomp))
  · rw [hex]
    filter_upwards [hg₁_eq] with e he y
    let x : ∀ i, Val₁ i := fun i ↦ (eVal i).symm (y i)
    have hy : y = fun i ↦ eVal i (x i) := by funext i; simp [x]
    have hlift_eq : lift₁ (restrictEndo Val₂ (M₂.endoParents O \ O) y) =
        restrictEndo Val₁ (M₁.endoParents O \ O) x := by ext k; simp [lift₁, restrictEndo, x]
    have hg₂_eq : g₂ (restrictEndo Val₂ (M₂.endoParents O \ O) y)
          (restrictExo Ex (M₂.exoParents O) e) =
        fun i ↦ eVal i.val (g₁ (restrictEndo Val₁ (M₁.endoParents O \ O) x)
          (restrictExo Ex (M₁.exoParents O) e) i) := by ext i; dsimp only [g₂]; rw [hlift_eq]; rfl
    rw [hg₂_eq, hy, funext_iff, funext_iff]
    have he_x := he x; rw [funext_iff, funext_iff] at he_x
    exact ⟨fun hL i ↦ by
      simpa [restrictEndo, hmech x e i.val] using
        congrArg (eVal i.val) (he_x.mp (fun k ↦ (eVal k.val).injective (hL k)) i),
      fun hR i ↦ by
      simpa [restrictEndo] using
        congrArg (eVal i.val) (he_x.mpr (fun k ↦ (eVal k.val).injective
          (by simpa [restrictEndo, hmech x e k.val] using hR k)) i)⟩

/-- **Closure of constant-fiber simple cyclic SCMs under `twinConst`**: if `M` is simple,
then `M.twinConst` is simple. -/
theorem isSimple_twinConst {α : Type*} [MeasurableSpace α]
    (M : CyclicSCM ι J (fun _ ↦ α) Ex) (hM : M.IsSimple) :
    M.twinConst.IsSimple := by
  let eVal : ∀ k : ι ⊕ ι, twinVal (fun _ : ι ↦ α) k ≃ᵐ α
    | .inl _ => MeasurableEquiv.refl α
    | .inr _ => MeasurableEquiv.refl α
  refine IsSimple.of_measurableEquiv (M.isSimple_twin hM) eVal rfl ?_
  rintro x e (i | i) <;> rfl

/-! ### 5. Canonical Solution Map and Fubini Non-Parent Coordinate Reduction -/

theorem exists_solutionMap_of_isUniquelySolvable_univ {M : CyclicSCM ι J Val Ex}
    (h : M.IsUniquelySolvable Set.univ) :
    ∃ g : (∀ j, Ex j) → (∀ i, Val i),
      Measurable g ∧
      ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = g e ↔ x = M.mech x e := by
  obtain ⟨g₀, hg₀_meas, hg₀_eq⟩ := h
  let x_emp : ∀ i : ↥(M.endoParents Set.univ \ Set.univ), Val i.val :=
    fun i ↦ False.elim (i.property.2 (Set.mem_univ i.val))
  let g : (∀ j, Ex j) → (∀ i, Val i) :=
    fun e i ↦ g₀ x_emp (restrictExo Ex (M.exoParents Set.univ) e) ⟨i, Set.mem_univ i⟩
  have hcomp : Measurable (fun e : ∀ j, Ex j ↦
      (x_emp, restrictExo Ex (M.exoParents Set.univ) e)) :=
    measurable_const.prodMk (measurable_restrictExo (M.exoParents Set.univ))
  refine ⟨g, by
    rw [measurable_pi_iff]; intro i
    exact (measurable_pi_apply (⟨i, Set.mem_univ i⟩ : Set.univ)).comp (hg₀_meas.comp hcomp), ?_⟩
  filter_upwards [hg₀_eq] with e he x
  have he' := he x
  have he_emp : restrictEndo Val (M.endoParents Set.univ \ Set.univ) x = x_emp := by
    ext i; exact False.elim (i.property.2 (Set.mem_univ i.val))
  rw [he_emp] at he'
  constructor <;> intro hx
  · have hLHS : restrictEndo Val Set.univ x =
        g₀ x_emp (restrictExo Ex (M.exoParents Set.univ) e) := by
      ext i; simpa [g, restrictEndo] using congr_fun hx i.val
    ext i; exact congr_fun (he'.mp hLHS) ⟨i, Set.mem_univ i⟩
  · have hRHS : restrictEndo Val Set.univ x = restrictEndo Val Set.univ (M.mech x e) := by
      ext i; exact congr_fun hx i.val
    ext i; simpa [g, restrictEndo] using congr_fun (he'.mpr hRHS) ⟨i, Set.mem_univ i⟩

/-- Any solution `(X, E)` of an SCM admitting a global solution map `g` satisfies
`X =ᵐ[P] g ∘ E`. -/
theorem solution_ae_eq_solutionMap {M : CyclicSCM ι J Val Ex}
    {g : (∀ j, Ex j) → (∀ i, Val i)}
    (hg : ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = g e ↔ x = M.mech x e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ∀ i, Val i} {E : Ω → ∀ j, Ex j}
    (hsol : M.IsSolution P X E) :
    X =ᵐ[P] g ∘ E := by
  have hE_ae : ∀ᵐ ω ∂P, ∀ x : ∀ i, Val i, x = g (E ω) ↔ x = M.mech x (E ω) :=
    ae_of_ae_map hsol.2.1.aemeasurable (by rw [hsol.2.1.map_eq]; exact hg)
  filter_upwards [hsol.2.2, hE_ae] with ω hfix hchar
  exact (hchar (X ω)).mpr hfix

/-- If `g` is a measurable global solution map for `M`, then `(g ∘ E, E)` is a solution of `M`
for any measurable `E` with law `M.exMeasure`. -/
theorem isSolution_solutionMap {M : CyclicSCM ι J Val Ex}
    {g : (∀ j, Ex j) → (∀ i, Val i)} (hg_meas : Measurable g)
    (hg : ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = g e ↔ x = M.mech x e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ∀ j, Ex j} (hE_meas : Measurable E) (hE : HasLaw E M.exMeasure P) :
    M.IsSolution P (g ∘ E) E := by
  refine ⟨hg_meas.comp hE_meas, hE, ?_⟩
  have hE_ae : ∀ᵐ ω ∂P, ∀ x : ∀ i, Val i, x = g (E ω) ↔ x = M.mech x (E ω) :=
    ae_of_ae_map hE.aemeasurable (by rw [hE.map_eq]; exact hg)
  filter_upwards [hE_ae] with ω hchar
  exact (hchar (g (E ω))).mp rfl

private def patchFinsetEndo [DecidableEq ι] (F : Finset ι) (x x₀ : ∀ i, Val i) : ∀ i, Val i :=
  fun i ↦ if i ∈ F then x₀ i else x i

private def patchFinsetExo [DecidableEq J] (F : Finset J) (e e₀ : ∀ j, Ex j) : ∀ j, Ex j :=
  fun j ↦ if j ∈ F then e₀ j else e j

private theorem endo_nonparent_finset_reduction (M : CyclicSCM ι J Val Ex) (O : Set ι)
    (x₀ : ∀ i, Val i) [DecidableEq ι] :
    ∀ F : Finset ι, (∀ k ∈ F, k ∉ O ∧ ∀ i ∈ O, ¬ M.IsEndoParent k i) →
      ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i,
        (∀ i ∈ O, x i = M.mech x e i) ↔
          (∀ i ∈ O, patchFinsetEndo F x x₀ i = M.mech (patchFinsetEndo F x x₀) e i) := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _; filter_upwards with e x
    have h0 : patchFinsetEndo (∅ : Finset ι) x x₀ = x := by ext i; simp [patchFinsetEndo]
    rw [h0]
  | insert k F hkF ih =>
    intro hF
    have hk_notO : k ∉ O := (hF k (Finset.mem_insert_self k F)).1
    have h_step : ∀ i ∈ O, ∃ ftilde :
        (∀ i' : {i' : ι // i' ≠ k}, Val i'.val) → (∀ j, Ex j) → Val i,
        Measurable (Function.uncurry ftilde) ∧
        ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i', Val i',
          x i = M.mech x e i ↔ x i = ftilde (dropEndo Val k x) e := fun i hi ↦ by
      have hnp := (hF k (Finset.mem_insert_self k F)).2 i hi
      unfold IsEndoParent at hnp; push Not at hnp; exact hnp
    choose ftilde _ hftilde_ae using h_step
    have h_all : ∀ᵐ e ∂M.exMeasure, ∀ i : O, ∀ x : ∀ i', Val i',
        x i.val = M.mech x e i.val ↔ x i.val = ftilde i.val i.property (dropEndo Val k x) e :=
      ae_all_iff.mpr fun i ↦ hftilde_ae i.val i.property
    filter_upwards [ih fun k' hk' ↦ hF k' (Finset.mem_insert_of_mem hk'), h_all] with e he_ih he_k x
    have hdrop_eq : ∀ y : ∀ i', Val i',
        dropEndo Val k (Function.update y k (x₀ k)) = dropEndo Val k y := fun y ↦ by
      ext i'; simp [dropEndo, Function.update_of_ne i'.property]
    have hpatch_eq : patchFinsetEndo (insert k F) x x₀ =
        Function.update (patchFinsetEndo F x x₀) k (x₀ k) := by
      ext i; by_cases hik : i = k
      · subst hik; simp [patchFinsetEndo]
      · simp [patchFinsetEndo, hik, Function.update_of_ne]
    rw [he_ih x, hpatch_eq]
    constructor <;> intro h i hi <;> have hne : i ≠ k := fun heq ↦ hk_notO (heq ▸ hi)
    · have h1 := (he_k ⟨i, hi⟩ (patchFinsetEndo F x x₀)).mp (h i hi)
      rw [← hdrop_eq (patchFinsetEndo F x x₀)] at h1
      have h1' : Function.update (patchFinsetEndo F x x₀) k (x₀ k) i =
          ftilde i hi (dropEndo Val k (Function.update (patchFinsetEndo F x x₀) k (x₀ k))) e := by
        simpa [Function.update_of_ne hne] using h1
      exact (he_k ⟨i, hi⟩ (Function.update (patchFinsetEndo F x x₀) k (x₀ k))).mpr h1'
    · have h1 := (he_k ⟨i, hi⟩ (Function.update (patchFinsetEndo F x x₀) k (x₀ k))).mp (h i hi)
      rw [hdrop_eq, Function.update_of_ne hne] at h1
      exact (he_k ⟨i, hi⟩ (patchFinsetEndo F x x₀)).mpr h1

private theorem ae_update_of_measure_pi_full (P : ∀ j, Measure (Ex j))
    [∀ j, IsProbabilityMeasure (P j)] [DecidableEq J] (k : J) {S : Set (∀ j, Ex j)}
    (hS_meas : MeasurableSet S) (hS_full : Measure.pi P Sᶜ = 0) :
    ∀ᵐ a ∂(P k), Measure.pi P {e | Function.update e k a ∉ S} = 0 := by
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd Ex (fun j ↦ j = k)
  let eqk : (∀ j : {j : J // j = k}, Ex j.val) ≃ᵐ Ex k :=
    { toFun := fun v ↦ v ⟨k, rfl⟩
      invFun := fun a j ↦ j.property.symm ▸ a
      left_inv := fun v ↦ by ext ⟨j, hj⟩; subst hj; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_apply (⟨k, rfl⟩ : {j : J // j = k})
      measurable_invFun := by
        rw [measurable_pi_iff]; rintro ⟨j, hj⟩; subst hj; exact measurable_id }
  have hmp := measurePreserving_piEquivPiSubtypeProd P (fun j ↦ j = k)
  have hmeas_fst := measurePreserving_fst.comp hmp
  have hmeas_snd := measurePreserving_snd.comp hmp
  let μ₁ : Measure (∀ j : {j : J // j = k}, Ex j.val) := (Measure.pi P).map (Prod.fst ∘ eqv)
  let μ₂ : Measure (∀ j : {j : J // ¬ j = k}, Ex j.val) := (Measure.pi P).map (Prod.snd ∘ eqv)
  have : IsProbabilityMeasure μ₂ := by
    change IsProbabilityMeasure ((Measure.pi P).map (Prod.snd ∘ eqv))
    rw [hmeas_snd.map_eq]; infer_instance
  let T : Set ((∀ j : {j : J // j = k}, Ex j.val) × (∀ j : {j : J // ¬ j = k}, Ex j.val)) :=
    eqv.symm ⁻¹' Sᶜ
  have hT_meas : MeasurableSet T := hS_meas.compl.preimage eqv.symm.measurable
  have hT_null : (μ₁.prod μ₂) T = 0 := by
    change (((Measure.pi P).map (Prod.fst ∘ eqv)).prod
      ((Measure.pi P).map (Prod.snd ∘ eqv))) T = 0
    rw [hmeas_fst.map_eq, hmeas_snd.map_eq, ← hmp.map_eq, Measure.map_apply eqv.measurable hT_meas]
    convert hS_full; ext e; simp [T]
  have hae_P₁ : ∀ᵐ v ∂μ₁, μ₂ (Prod.mk v ⁻¹' T) = 0 := (Measure.measure_prod_null hT_meas).mp hT_null
  have hP₁_map : μ₁.map eqk = P k := by
    change ((Measure.pi P).map (Prod.fst ∘ eqv)).map eqk = P k
    rw [Measure.map_map eqk.measurable hmeas_fst.measurable]
    have hcomp : (⇑eqk ∘ (Prod.fst ∘ ⇑eqv)) = Function.eval k := by ext e; rfl
    rw [hcomp]; exact (measurePreserving_eval P k).map_eq
  have hae_Pk : ∀ᵐ a ∂(P k), μ₂ {w | (eqk.symm a, w) ∈ T} = 0 := by
    rw [← hP₁_map, ae_map_iff eqk.measurable.aemeasurable]
    · filter_upwards [hae_P₁] with v hv; rw [eqk.symm_apply_apply]; exact hv
    · exact ((measurable_measure_prodMk_left hT_meas) (measurableSet_singleton 0)).preimage
        eqk.symm.measurable
  filter_upwards [hae_Pk] with a ha
  have hset_eq : (eqv.symm ∘ (fun w ↦ (eqk.symm a, w)) ∘ (Prod.snd ∘ eqv)) =
      fun e ↦ Function.update e k a := by
    ext e j; by_cases hjk : j = k
    · subst hjk; rfl
    · simp [eqv, hjk, MeasurableEquiv.piEquivPiSubtypeProd, Function.update_of_ne]
  have hpre : {e : ∀ j, Ex j | Function.update e k a ∉ S} =
      (Prod.snd ∘ eqv) ⁻¹' {w | (eqk.symm a, w) ∈ T} := by
    ext e; change Function.update e k a ∉ S ↔ eqv.symm (eqk.symm a, (eqv e).2) ∉ S
    rw [← congr_fun hset_eq e]; rfl
  rw [hpre]
  have hW_meas : MeasurableSet {w | (eqk.symm a, w) ∈ T} :=
    hT_meas.preimage (measurable_const.prodMk measurable_id)
  change ((Measure.pi P).map (Prod.snd ∘ eqv)) {w | (eqk.symm a, w) ∈ T} = 0 at ha
  rwa [Measure.map_apply hmeas_snd.measurable hW_meas] at ha

private theorem exo_nonparent_finset_reduction (M : CyclicSCM ι J Val Ex)
    (P : ∀ j, Measure (Ex j)) [∀ j, IsProbabilityMeasure (P j)] (hex : M.exMeasure = Measure.pi P)
    (O : Set ι) [DecidableEq J] :
    ∀ F : Finset J, (∀ k ∈ F, ∀ i ∈ O, ¬ M.IsExoParent k i) →
      ∃ (e₀ : ∀ j, Ex j) (G : Set (∀ j, Ex j)),
        MeasurableSet G ∧ Measure.pi P Gᶜ = 0 ∧
        ∀ e ∈ G, ∀ x : ∀ i, Val i,
          (∀ i ∈ O, x i = M.mech x e i) ↔
            (∀ i ∈ O, x i = M.mech x (patchFinsetExo F e e₀) i) := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _; obtain ⟨e_init⟩ := M.nonempty_ex
    refine ⟨e_init, Set.univ, MeasurableSet.univ, by simp, fun e _ x ↦ ?_⟩
    have h0 : patchFinsetExo (∅ : Finset J) e e_init = e := by ext j; simp [patchFinsetExo]
    rw [h0]
  | insert k F hkF ih =>
    intro hF
    obtain ⟨e₀_F, G_F, hGF_meas, hGF_null, hGF_eq⟩ :=
      ih fun k' hk' ↦ hF k' (Finset.mem_insert_of_mem hk')
    have h_step : ∀ i ∈ O, ∃ ftilde :
        (∀ i', Val i') → (∀ j' : {j' : J // j' ≠ k}, Ex j'.val) → Val i,
        Measurable (Function.uncurry ftilde) ∧
        ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i', Val i',
          x i = M.mech x e i ↔ x i = ftilde x (dropExo Ex k e) := fun i hi ↦ by
      have hnp := hF k (Finset.mem_insert_self k F) i hi
      unfold IsExoParent at hnp; push Not at hnp; exact hnp
    choose ftilde _ hftilde_ae using h_step
    have h_all : ∀ᵐ e ∂(Measure.pi P), ∀ i : O, ∀ x : ∀ i', Val i',
        x i.val = M.mech x e i.val ↔ x i.val = ftilde i.val i.property x (dropExo Ex k e) := by
      rw [← hex, ae_all_iff]; exact fun i ↦ hftilde_ae i.val i.property
    obtain ⟨N_k, hNk_sub, hNk_meas, hNk_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp h_all)
    let W : Set (∀ j, Ex j) := G_F ∩ N_kᶜ
    have hW_meas : MeasurableSet W := hGF_meas.inter hNk_meas.compl
    have hW_null : Measure.pi P Wᶜ = 0 := by
      have hcompl : Wᶜ = G_Fᶜ ∪ N_k := by ext e; simp [W]
      rw [hcompl]; exact measure_union_null hGF_null hNk_null
    obtain ⟨a₀, ha₀_null⟩ := (ae_update_of_measure_pi_full P k hW_meas hW_null).exists
    let upd : (∀ j, Ex j) → ∀ j, Ex j := fun e ↦ Function.update e k a₀
    have hupd_meas : Measurable upd := measurable_pi_iff.mpr fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [upd]
      · simp only [upd, Function.update_of_ne hjk]; exact measurable_pi_apply j
    let G : Set (∀ j, Ex j) := W ∩ upd ⁻¹' W
    have hG_null : Measure.pi P Gᶜ = 0 := by
      have hcompl : Gᶜ = Wᶜ ∪ {e | Function.update e k a₀ ∉ W} := by ext e; simp [G, upd]
      rw [hcompl]; exact measure_union_null hW_null ha₀_null
    let e₀ : ∀ j, Ex j := Function.update e₀_F k a₀
    refine ⟨e₀, G, hW_meas.inter (hW_meas.preimage hupd_meas), hG_null, fun e heG x ↦ ?_⟩
    have h_drop : dropExo Ex k (upd e) = dropExo Ex k e := by
      ext j'; simp [dropExo, upd, Function.update_of_ne j'.property]
    have h_step_k :
        (∀ i ∈ O, x i = M.mech x e i) ↔ (∀ i ∈ O, x i = M.mech x (upd e) i) := by
      have he_char : ∀ i : O, x i.val = M.mech x e i.val ↔
          x i.val = ftilde i.val i.property x (dropExo Ex k e) := by
        by_contra hcon; exact heG.1.2 (hNk_sub fun h ↦ hcon fun i ↦ h i x)
      have he1_char : ∀ i : O, x i.val = M.mech x (upd e) i.val ↔
          x i.val = ftilde i.val i.property x (dropExo Ex k (upd e)) := by
        by_contra hcon; exact heG.2.2 (hNk_sub fun h ↦ hcon fun i ↦ h i x)
      constructor <;> intro h i hi
      · have h1 := (he_char ⟨i, hi⟩).mp (h i hi); rw [← h_drop] at h1
        exact (he1_char ⟨i, hi⟩).mpr h1
      · have h1 := (he1_char ⟨i, hi⟩).mp (h i hi); rw [h_drop] at h1
        exact (he_char ⟨i, hi⟩).mpr h1
    have hpatch_eq : patchFinsetExo F (upd e) e₀_F = patchFinsetExo (insert k F) e e₀ := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp [patchFinsetExo, hkF, upd, e₀]
      · simp [patchFinsetExo, hjk, upd, e₀, Function.update_of_ne]
    rw [h_step_k, hGF_eq (upd e) heG.2.1 x, hpatch_eq]

/-- **Fubini non-parent coordinate reduction**: under `M.IsProductExogenous` and nonempty
endogenous coordinate domains, for every subset `O : Set ι` there exist fixed dummy configurations
`x₀ : ∀ i, Val i` and `e₀ : ∀ j, Ex j` such that replacing all non-`O`, non-parent endogenous
coordinates by `x₀` and all non-parent exogenous coordinates by `e₀` preserves the structural
equation system `∀ i ∈ O, x i = M.mech x e i` for `M.exMeasure`-almost every `e` and all `x`. -/
theorem exists_dummy_endo_exo_of_not_isParent {M : CyclicSCM ι J Val Ex}
    (hprod : M.IsProductExogenous) (hval : Nonempty (∀ i, Val i)) (O : Set ι) :
    ∃ (x₀ : ∀ i, Val i) (e₀ : ∀ j, Ex j),
      ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i,
        (∀ i ∈ O, x i = M.mech x e i) ↔
          (∀ i ∈ O,
            (@ite _ (i ∈ O ∨ i ∈ M.endoParents O)
              (Classical.propDecidable _) (x i) (x₀ i)) =
              M.mech (fun i' ↦ @ite _ (i' ∈ O ∨ i' ∈ M.endoParents O)
                (Classical.propDecidable _) (x i') (x₀ i'))
                (fun j ↦ @ite _ (j ∈ M.exoParents O)
                  (Classical.propDecidable _) (e j) (e₀ j)) i) := by
  classical
  obtain ⟨x₀⟩ := hval
  rcases hprod with ⟨P, _, hex⟩
  let F_endo : Finset ι := Finset.univ.filter fun k ↦ k ∉ O ∧ k ∉ M.endoParents O
  let F_exo : Finset J := Finset.univ.filter fun k ↦ k ∉ M.exoParents O
  have hendo := endo_nonparent_finset_reduction M O x₀ F_endo fun k hk ↦ by simpa [F_endo] using hk
  obtain ⟨e₀, G, _, hG_null, hexo⟩ := exo_nonparent_finset_reduction M P hex O F_exo
    fun k hk i hi ↦ by
      simp only [F_exo, Finset.mem_filter, Finset.mem_univ, true_and, mem_exoParents_iff,
        not_exists, not_and] at hk
      exact hk i hi
  have hae_G : ∀ᵐ e ∂M.exMeasure, e ∈ G := by rw [hex, ae_iff]; exact hG_null
  refine ⟨x₀, e₀, ?_⟩
  filter_upwards [hendo, hae_G] with e he_endo heG x
  have h_patch_endo : patchFinsetEndo F_endo x x₀ =
      fun i' ↦ if i' ∈ O ∨ i' ∈ M.endoParents O then x i' else x₀ i' := by
    ext i'; dsimp only [patchFinsetEndo, F_endo]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hmem : i' ∈ O ∨ i' ∈ M.endoParents O
    · rcases hmem with h | h <;> simp [h]
    · push Not at hmem; simp [hmem.1, hmem.2]
  have h_patch_exo : patchFinsetExo F_exo e e₀ =
      fun j ↦ if j ∈ M.exoParents O then e j else e₀ j := by
    ext j; dsimp only [patchFinsetExo, F_exo]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j ∈ M.exoParents O <;> simp [hj]
  rw [he_endo x, h_patch_endo]; refine (hexo e heG _).trans ?_; rw [h_patch_exo]; convert Iff.rfl

end Core

end CyclicSCM

/-! ### 6. Concrete Non-Vacuity Witness -/

private noncomputable def twoVarCyclicMech (x : Fin 2 → ℝ) (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 / 2 : ℝ) * x 1 + e 0, (1 / 2 : ℝ) * x 0 + e 1]

private lemma measurable_twoVarCyclicMech :
    Measurable (Function.uncurry twoVarCyclicMech) := by
  rw [measurable_pi_iff]; intro i; fin_cases i
  · exact (measurable_const.mul ((measurable_pi_apply 1).comp measurable_fst)).add
      ((measurable_pi_apply 0).comp measurable_snd)
  · exact (measurable_const.mul ((measurable_pi_apply 0).comp measurable_fst)).add
      ((measurable_pi_apply 1).comp measurable_snd)

private noncomputable def twoVarCyclicSCM :
    CyclicSCM (Fin 2) (Fin 2) (fun _ ↦ ℝ) (fun _ ↦ ℝ) :=
  CyclicSCM.ofProduct twoVarCyclicMech measurable_twoVarCyclicMech (fun _ ↦ Measure.dirac 0)

private lemma twoVarCyclicSCM_mech (x e : Fin 2 → ℝ) :
    twoVarCyclicSCM.mech x e = twoVarCyclicMech x e := by rfl

private noncomputable def twoVarCyclicSolMap (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(4 / 3 : ℝ) * (e 0 + (1 / 2 : ℝ) * e 1), (4 / 3 : ℝ) * (e 1 + (1 / 2 : ℝ) * e 0)]

private lemma twoVarCyclic_fixed_iff (x e : Fin 2 → ℝ) :
    x = twoVarCyclicSolMap e ↔ x = twoVarCyclicMech x e := by
  constructor <;> intro hx
  · subst hx; ext i; fin_cases i <;> simp [twoVarCyclicSolMap, twoVarCyclicMech] <;> ring
  · have h0 := congr_fun hx 0; have h1 := congr_fun hx 1
    simp [twoVarCyclicMech] at h0 h1
    ext i; fin_cases i <;> simp [twoVarCyclicSolMap] <;> linarith

/-- **Non-vacuity witness for `CyclicSCM.IsSimple` and `CyclicSCM.IsSolution`**: a concrete
two-variable cyclic linear structural causal model $X_0 = \tfrac{1}{2} X_1 + E_0$,
$X_1 = \tfrac{1}{2} X_0 + E_1$ is `IsProductExogenous`, `IsSimple`, and admits an explicit
solution `(X, E)`. -/
theorem exists_cyclicSCM_isSimple_witness :
    ∃ (M : CyclicSCM (Fin 2) (Fin 2) (fun _ ↦ ℝ) (fun _ ↦ ℝ))
      (X : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      M.IsProductExogenous ∧ M.IsSimple ∧ M.IsSolution M.exMeasure X id := by
  refine ⟨twoVarCyclicSCM, twoVarCyclicSolMap,
    CyclicSCM.isProductExogenous_ofProduct _ _ _, ?_, ?_⟩
  · intro O
    classical
    have hdirac_ae : ∀ᵐ e ∂twoVarCyclicSCM.exMeasure, e = 0 := by
      have h1 : (Measure.pi (fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ))) {(0 : Fin 2 → ℝ)} = 1 := by
        rw [Measure.pi_singleton]; simp
      change (Measure.pi (fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ))) {(0 : Fin 2 → ℝ)}ᶜ = 0
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, h1,
        tsub_self]
    have h0_in_endo1 : (0 : Fin 2) ∈ twoVarCyclicSCM.endoParents ({1} : Set (Fin 2)) := by
      refine ⟨1, rfl, fun ⟨ftilde, _, hft_ae⟩ ↦ ?_⟩
      obtain ⟨e, he0, he_eq⟩ := (hdirac_ae.and hft_ae).exists; subst he0
      let x₁ : Fin 2 → ℝ := ![0, 0]; let x₂ : Fin 2 → ℝ := ![2, 0]
      have hdrop : CyclicSCM.dropEndo (fun _ ↦ ℝ) 0 x₁ = CyclicSCM.dropEndo (fun _ ↦ ℝ) 0 x₂ := by
        ext ⟨i', hi'⟩; fin_cases i' <;> first | exact absurd rfl hi' | rfl
      have h1 := (he_eq x₁).mp (by simp [x₁, twoVarCyclicSCM_mech, twoVarCyclicMech])
      have h2 : x₂ 1 ≠ ftilde (CyclicSCM.dropEndo (fun _ ↦ ℝ) 0 x₂) 0 := fun hcon ↦ by
        have hbad := (he_eq x₂).mpr hcon; simp [x₂, twoVarCyclicSCM_mech, twoVarCyclicMech] at hbad
      rw [hdrop] at h1; exact h2 (by simpa [x₁, x₂] using h1)
    have h1_in_endo0 : (1 : Fin 2) ∈ twoVarCyclicSCM.endoParents ({0} : Set (Fin 2)) := by
      refine ⟨0, rfl, fun ⟨ftilde, _, hft_ae⟩ ↦ ?_⟩
      obtain ⟨e, he0, he_eq⟩ := (hdirac_ae.and hft_ae).exists; subst he0
      let x₁ : Fin 2 → ℝ := ![0, 0]; let x₂ : Fin 2 → ℝ := ![0, 2]
      have hdrop : CyclicSCM.dropEndo (fun _ ↦ ℝ) 1 x₁ = CyclicSCM.dropEndo (fun _ ↦ ℝ) 1 x₂ := by
        ext ⟨i', hi'⟩; fin_cases i' <;> first | exact absurd rfl hi' | rfl
      have h1 := (he_eq x₁).mp (by simp [x₁, twoVarCyclicSCM_mech, twoVarCyclicMech])
      have h2 : x₂ 0 ≠ ftilde (CyclicSCM.dropEndo (fun _ ↦ ℝ) 1 x₂) 0 := fun hcon ↦ by
        have hbad := (he_eq x₂).mpr hcon; simp [x₂, twoVarCyclicSCM_mech, twoVarCyclicMech] at hbad
      rw [hdrop] at h1; exact h2 (by simpa [x₁, x₂] using h1)
    by_cases h0 : (0 : Fin 2) ∈ O <;> by_cases h1 : (1 : Fin 2) ∈ O
    · have hO : O = ({0, 1} : Set (Fin 2)) := by ext i; fin_cases i <;> simp [h0, h1]
      subst hO; refine ⟨fun _ _ _ ↦ 0, measurable_const, ?_⟩
      filter_upwards [hdirac_ae] with e he x; subst he
      have hsol : x = 0 ↔ x = twoVarCyclicMech x 0 := by
        rw [← twoVarCyclic_fixed_iff x 0]
        constructor <;> intro hx <;> ext i <;> fin_cases i <;> simp_all [twoVarCyclicSolMap]
      constructor <;> intro hx
      · have hx0 : x = 0 := by ext i; fin_cases i <;> exact congr_fun hx ⟨_, by simp⟩
        ext i; simpa [twoVarCyclicSCM_mech] using congr_fun (hsol.mp hx0) i.val
      · have hx0 : x = twoVarCyclicMech x 0 := by
          ext i; fin_cases i <;> simpa [twoVarCyclicSCM_mech] using congr_fun hx ⟨_, by simp⟩
        ext i; exact congr_fun (hsol.mpr hx0) i.val
    · have hO : O = ({0} : Set (Fin 2)) := by ext i; fin_cases i <;> simp [h0, h1]
      subst hO
      refine ⟨fun x₁ _ _ ↦ (1 / 2 : ℝ) * x₁ ⟨1, h1_in_endo0, by simp⟩,
        measurable_pi_iff.mpr fun _ ↦ measurable_const.mul
          ((measurable_pi_apply _).comp measurable_fst), ?_⟩
      filter_upwards [hdirac_ae] with e he x; subst he
      simp [funext_iff, twoVarCyclicSCM_mech, twoVarCyclicMech]
    · have hO : O = ({1} : Set (Fin 2)) := by ext i; fin_cases i <;> simp [h0, h1]
      subst hO
      refine ⟨fun x₁ _ _ ↦ (1 / 2 : ℝ) * x₁ ⟨0, h0_in_endo1, by simp⟩,
        measurable_pi_iff.mpr fun _ ↦ measurable_const.mul
          ((measurable_pi_apply _).comp measurable_fst), ?_⟩
      filter_upwards [hdirac_ae] with e he x; subst he
      simp [funext_iff, twoVarCyclicSCM_mech, twoVarCyclicMech]
    · have hO : O = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hO
      refine ⟨fun _ _ i ↦ False.elim i.property,
        measurable_pi_iff.mpr fun i ↦ False.elim i.property,
        Filter.Eventually.of_forall fun _ _ ↦ by simp only [funext_iff, IsEmpty.forall_iff]⟩
  · refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, ⟨aemeasurable_id, Measure.map_id⟩,
      Filter.Eventually.of_forall fun e ↦ (twoVarCyclic_fixed_iff (twoVarCyclicSolMap e) e).mp rfl⟩
    fin_cases i <;> exact measurable_const.mul
      ((measurable_pi_apply _).add (measurable_const.mul (measurable_pi_apply _)))

end ProbabilityTheory
