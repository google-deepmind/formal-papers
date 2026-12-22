module

public import PaperLib.Dynamics.FixedPoints.MultivaluedIndex
public import PaperLib.AlgebraicTopology.ConfigurationSpace.OrbitCovering

import Mathlib.Topology.LocallyConstant.Basic

/-!
# Multivalued Lift-Factor Classes, Nielsen Numbers, and Staecker Orbit Decomposition

Let `p : E → X` be a regular quotient covering map (`hp : IsQuotientCoveringMap p π`) with
nonempty preconnected Hausdorff total space `E` over a compact metric base `X`, and let `I` be a
finite index type. Lifting a continuous multivalued map `f : C(X, UnorderedConfigurationSpace X I)`
to `F : C(E, CoveringOrbitConfigurationSpace p I)` (`proj ∘ F = f ∘ p`) yields single-valued
lift-factor maps `liftFactorMap F α i : e ↦ α • F e i` on `E`.

This module develops multivalued Nielsen fixed-point theory in standard Lean axioms:

1. **Lift-factors, conjugacy, and fixed-point classes (`Section 1–2`)**:
   uniqueness of wreath transitions between basic liftings (`existsUnique_wreath_of_lifts`,
   `existsUnique_liftFactorMap_eq`), lift-factor conjugacy `liftFactorConjRel` matching
   `CoveringOrbitConfigurationSpace.liftFactorSetoid`, equality and disjointness of projected
   fixed-point sets (`projectedFixedPoints_eq_of_liftFactorSetoid`,
   `liftFactorSetoid_of_nonempty_inter_projectedFixedPoints`), and the partition of `fixedPoints f`
   into finitely many compact isolated `fixedPointClass` subsets.
2. **Cover-conjugation index formulas (`Section 3`)**:
   evaluation of `multivaluedFixedPointIndex f (fixedPointClass hp f F hF ⟦(α, i)⟧)` via the
   total-space fixed-point index `anrFixedPointIndex (liftFactorMap F α i) W` on evenly mapped open
   sets `W ⊆ E` (`multivaluedFixedPointIndex_fixedPointClass_eq_anrFixedPointIndex`) and open
   neighborhoods of singleton lift-factor fixed points
   (`multivaluedFixedPointIndex_fixedPointClass_of_singleton`).
3. **Multivalued Reidemeister and Nielsen numbers (`Section 4`)**:
   `multivaluedReidemeisterNumber` (`ℕ∞`), `multivaluedNielsenNumber` (`ℕ`), lifting-independent
   wrappers `reidemeisterNumberOfCover` and `nielsenNumberOfCover`, independence of basic lifting,
   bounds `N(f) ≤ R(f)` and `N(f) ≤ ENat.card (fixedPoints f)`, and homotopy invariance of both
   invariants (`multivaluedReidemeisterNumber_homotopic`, `multivaluedNielsenNumber_homotopic`).
4. **Staecker orbit submap decomposition and circle witness (`Section 5–6`)**:
   `σ`-orbit submaps `orbitSubmap` partitioning `(f x).support` and `fixedPoints f`, irreducibility
   over simply connected locally path-connected covers (`isIrreducibleMap_orbitSubmap`), additivity
   `R(f) = ∑ᶠ O, R(f_O)` and `N(f) = ∑ᶠ O, N(f_O)`, and an explicit 2-valued witness on
   `AddCircle (1 : ℝ)` with `IsIrreducibleMap`, `fixedPoints = {0}`, index `1`, `R = 1`, `N = 1`.

## Main declarations

- `Dynamics.liftFactorMap`, `Dynamics.liftFactorConjRel`, `Dynamics.existsUnique_wreath_of_lifts`,
  `Dynamics.existsUnique_liftFactorMap_eq`, `Dynamics.projectedFixedPoints`,
  `Dynamics.projectedFixedPoints_eq_of_liftFactorSetoid`,
  `Dynamics.liftFactorSetoid_of_nonempty_inter_projectedFixedPoints`, `Dynamics.fixedPointClass`,
  `Dynamics.isIsolatedFixedPointSubset_fixedPointClass`, `Dynamics.finite_nonempty_fixedPointClass`
- `Dynamics.multivaluedFixedPointIndex_fixedPointClass_eq_anrFixedPointIndex`,
  `Dynamics.multivaluedFixedPointIndex_fixedPointClass_of_singleton`
- `Dynamics.multivaluedReidemeisterNumber`, `Dynamics.multivaluedNielsenNumber`,
  `Dynamics.reidemeisterNumberOfCover`, `Dynamics.nielsenNumberOfCover`,
  `Dynamics.multivaluedReidemeisterNumber_eq_of_lifts`,
  `Dynamics.multivaluedNielsenNumber_eq_of_lifts`,
  `Dynamics.coe_multivaluedNielsenNumber_le_multivaluedReidemeisterNumber`,
  `Dynamics.coe_multivaluedNielsenNumber_le_enatCard_fixedPoints`,
  `Dynamics.multivaluedNielsenNumber_eq_zero_of_fixedPoints_eq_empty`,
  `Dynamics.multivaluedReidemeisterNumber_homotopic`, `Dynamics.multivaluedNielsenNumber_homotopic`
- `Dynamics.orbitIndex`, `Dynamics.orbitLift`, `Dynamics.orbitSubmap`,
  `Dynamics.isIrreducibleMap_orbitSubmap`,
  `Dynamics.multivaluedReidemeisterNumber_eq_finsum_orbitSubmap`,
  `Dynamics.multivaluedNielsenNumber_eq_finsum_orbitSubmap`,
  `Dynamics.isAbsoluteNeighborhoodRetractForMetrizable_addCircle_one`,
  `Dynamics.exists_addCircle_fin2_multivaluedNielsen_witness`

## References

* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open ContinuousMap Function Set Filter Topology PaperLib.Topology Metric TopologicalSpace
open CoveringOrbitConfigurationSpace

universe u v w

/-! ### 1. Lift-Factors, Change of Basic Lifting, and Fixed-Point Classes -/

section LiftFactorsDefs

variable {E : Type u} [TopologicalSpace E] {X : Type v} {p : E → X} {I : Type w}
  {π : Type*} [Group π] [MulAction π E]

/-- Lift-factor map `e ↦ α • F e i` on `E` associated to `(α, i) : π × I`. -/
def liftFactorMap (F : C(E, CoveringOrbitConfigurationSpace p I)) (α : π) (i : I) : E → E :=
  fun e ↦ α • F e i

theorem liftFactorMap_def (F : C(E, CoveringOrbitConfigurationSpace p I)) (α : π) (i : I) :
    liftFactorMap F α i = fun e ↦ α • F e i := rfl

@[simp, grind =]
theorem liftFactorMap_apply (F : C(E, CoveringOrbitConfigurationSpace p I)) (α : π) (i : I)
    (e : E) : liftFactorMap F α i e = α • F e i := rfl

@[continuity, fun_prop]
theorem continuous_liftFactorMap [ContinuousConstSMul π E]
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (α : π) (i : I) :
    Continuous (liftFactorMap F α i) :=
  (continuous_const_smul α).comp
      ((CoveringOrbitConfigurationSpace.continuous_eval i).comp F.continuous_toFun)

/-- Lift-factor conjugacy `g₁ ~_{lf} g₂`: `∃ γ : π, ∀ e : E, g₁ e = γ • g₂ (γ⁻¹ • e)`. -/
def liftFactorConjRel (g₁ g₂ : E → E) : Prop :=
  ∃ γ : π, ∀ e : E, g₁ e = γ • g₂ (γ⁻¹ • e)

omit [TopologicalSpace E] in
theorem liftFactorConjRel_def (g₁ g₂ : E → E) :
    liftFactorConjRel (π := π) g₁ g₂ = ∃ γ : π, ∀ e : E, g₁ e = γ • g₂ (γ⁻¹ • e) := rfl

omit [TopologicalSpace E] in
theorem liftFactorConjRel_equivalence : Equivalence (liftFactorConjRel (π := π) (E := E)) where
  refl g := ⟨1, fun e ↦ by simp⟩
  symm := fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, fun e ↦ by
    have h := congrArg (γ⁻¹ • ·) (hγ (γ • e)); simpa [inv_smul_smul] using h.symm⟩
  trans := fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦ ⟨γ₁ * γ₂, fun e ↦ by
    rw [h₁ e, h₂ (γ₁⁻¹ • e), mul_inv_rev, mul_smul, mul_smul]⟩

@[simp, grind =]
theorem liftFactorConjRel_liftFactorMap_iff_liftFactorActionRel
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (a b : π × I) :
    liftFactorConjRel (π := π) (liftFactorMap F a.1 a.2) (liftFactorMap F b.1 b.2) ↔
      liftFactorActionRel (π := π) F a b := Iff.rfl

/-- Projected fixed-point set `p '' {e : E | liftFactorMap F α i e = e}` in `X`. -/
def projectedFixedPoints (p : E → X) (F : C(E, CoveringOrbitConfigurationSpace p I))
    (α : π) (i : I) : Set X :=
  p '' {e : E | liftFactorMap F α i e = e}

theorem projectedFixedPoints_def (p : E → X) (F : C(E, CoveringOrbitConfigurationSpace p I))
    (α : π) (i : I) :
    projectedFixedPoints p F α i = p '' {e : E | liftFactorMap F α i e = e} := rfl

@[simp, grind =]
theorem mem_projectedFixedPoints_iff {F : C(E, CoveringOrbitConfigurationSpace p I)} {α : π}
    {i : I} {x : X} :
    x ∈ projectedFixedPoints p F α i ↔ ∃ e : E, α • F e i = e ∧ p e = x := Iff.rfl

end LiftFactorsDefs

section FixedPointClasses

variable {E : Type u} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  {X : Type v} [TopologicalSpace X] [T2Space X]
  {p : E → X} {I : Type w} [Finite I] {π : Type*} [Group π] [MulAction π E]

/-- Any two continuous basic liftings `F, F'` of `f` over a preconnected nonempty `E` differ by a
unique wreath-product element `w : TauCeti.WreathProduct π I`. -/
theorem existsUnique_wreath_of_lifts (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F F' : C(E, CoveringOrbitConfigurationSpace p I))
    (hF : proj ∘ F = f ∘ p) (hF' : proj ∘ F' = f ∘ p) :
    ∃! w : TauCeti.WreathProduct π I, ∀ (e : E) (j : I), F' e j = w.left j • F e (w.right⁻¹ j) := by
  let _ := wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  have _ := hp.toContinuousConstSMul
  have _ := continuousConstSMul_wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  have _ := hp.isCancelSMul
  have _ := isCancelSMul_wreathMulAction (I := I) (fun g _ ↦ hp.map_smul g)
  let e₀ : E := Classical.arbitrary E
  have hproj₀ : (F' e₀).proj = (F e₀).proj := (congrFun hF' e₀).trans (congrFun hF e₀).symm
  obtain ⟨w, hw₀⟩ := (proj_eq_proj_iff_mem_orbit hp).mp hproj₀
  refine ⟨w, fun e j ↦ ?_, fun w' hw' ↦ IsCancelSMul.right_cancel w' w (F e₀) ?_⟩
  · have hcomp : proj ∘ (⇑F') = proj ∘ (fun y ↦ w • F y) := funext fun y ↦
      (congrFun hF' y).trans ((congrFun hF y).symm.trans
        (proj_wreathSMul (fun g _ ↦ hp.map_smul g) w (F y)).symm)
    have hfe := congrFun ((isCoveringMap_proj hp).eq_of_comp_eq F'.continuous
      ((continuous_const_smul w).comp F.continuous) hcomp e₀ hw₀.symm) e
    simpa only [Function.comp_apply, wreathMulAction_smul_apply] using DFunLike.congr_fun hfe j
  · exact (CoveringOrbitConfigurationSpace.ext fun j ↦ hw' e₀ j).symm.trans hw₀.symm

/-- Every lift-factor `liftFactorMap F' β j` of any basic lifting `F'` of `f` coincides with
`liftFactorMap F α i` for a unique pair `(α, i) : π × I`. -/
theorem existsUnique_liftFactorMap_eq (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F F' : C(E, CoveringOrbitConfigurationSpace p I))
    (hF : proj ∘ F = f ∘ p) (hF' : proj ∘ F' = f ∘ p) (β : π) (j : I) :
    ∃! ai : π × I, liftFactorMap F' β j = liftFactorMap F ai.1 ai.2 := by
  have _ := hp.isCancelSMul
  obtain ⟨w, hw, _⟩ := existsUnique_wreath_of_lifts hp f F F' hF hF'
  refine ⟨(β * w.left j, w.right⁻¹ j), funext fun e ↦ by simp [liftFactorMap, hw e j, mul_smul], ?_⟩
  rintro ⟨α, i⟩ hEq
  let e₀ : E := Classical.arbitrary E
  have he₀ : α • F e₀ i = (β * w.left j) • F e₀ (w.right⁻¹ j) := by
    have h1 := congrFun hEq.symm e₀
    simpa [liftFactorMap, hw e₀ j, mul_smul] using h1
  have hi : i = w.right⁻¹ j := (F e₀).injective_comp <| by
    simpa only [Function.comp_apply, hp.map_smul] using congrArg p he₀
  subst hi
  exact Prod.ext (IsCancelSMul.right_cancel α (β * w.left j) (F e₀ (w.right⁻¹ j)) he₀) rfl

/-- Lift-factor conjugacy `~_{lf}` coincides with
`CoveringOrbitConfigurationSpace.liftFactorSetoid`. -/
theorem liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (a b : π × I) :
    liftFactorConjRel (π := π) (liftFactorMap F a.1 a.2) (liftFactorMap F b.1 b.2) ↔
      (liftFactorSetoid hp f F hF).r a b :=
  liftFactorActionRel_iff_liftFactorSetoid hp f F hF a b

omit [PreconnectedSpace E] [Nonempty E] [TopologicalSpace X] [T2Space X] [Finite I] in
/-- Every projected lift-factor fixed point is a fixed point of `f`. -/
theorem projectedFixedPoints_subset_fixedPoints (hp : ∀ (g : π) (e : E), p (g • e) = p e)
    {f : X → UnorderedConfigurationSpace X I}
    {F : C(E, CoveringOrbitConfigurationSpace p I)} (hF : proj ∘ F = f ∘ p) (α : π) (i : I) :
    projectedFixedPoints p F α i ⊆ UnorderedConfigurationSpace.fixedPoints f := by
  rintro _ ⟨e, hfix, rfl⟩
  have hpe : p e = p (F e i) := (congrArg p hfix).symm.trans (hp α (F e i))
  have hsupp : (f (p e)).support = Set.range (p ∘ F e) := by
    rw [← Function.comp_apply (f := f), ← hF, Function.comp_apply, support_proj]
  rw [UnorderedConfigurationSpace.mem_fixedPoints_iff, hsupp]; exact ⟨i, hpe.symm⟩

omit [PreconnectedSpace E] [Nonempty E] [T2Space X] [Finite I] in
/-- Every fixed point of `f` belongs to `projectedFixedPoints p F α i` for some `(α, i) : π × I`. -/
theorem exists_mem_projectedFixedPoints_of_mem_fixedPoints (hp : IsQuotientCoveringMap p π)
    {f : C(X, UnorderedConfigurationSpace X I)}
    {F : C(E, CoveringOrbitConfigurationSpace p I)} (hF : proj ∘ F = f ∘ p) {x : X}
    (hx : x ∈ UnorderedConfigurationSpace.fixedPoints f) :
    ∃ (α : π) (i : I), x ∈ projectedFixedPoints p F α i := by
  obtain ⟨e, rfl⟩ := hp.surjective x
  have hsupp : (f (p e)).support = Set.range (p ∘ F e) := by
    rw [← Function.comp_apply (f := f), ← hF, Function.comp_apply, support_proj]
  rw [UnorderedConfigurationSpace.mem_fixedPoints_iff, hsupp] at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨α, hα⟩ := hp.apply_eq_iff_mem_orbit.mp hi.symm
  exact ⟨α, i, e, by simpa [liftFactorMap] using hα, rfl⟩

/-- **Theorem 2.1(a)**: equivalent lift-factors have equal projected fixed-point sets in `X`. -/
theorem projectedFixedPoints_eq_of_liftFactorSetoid (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {a b : π × I} (hab : (liftFactorSetoid hp f F hF).r a b) :
    projectedFixedPoints p F a.1 a.2 = projectedFixedPoints p F b.1 b.2 := by
  have hsub : ∀ {u v : π × I}, (liftFactorSetoid hp f F hF).r u v →
      projectedFixedPoints p F u.1 u.2 ⊆ projectedFixedPoints p F v.1 v.2 := by
    intro u v huv
    obtain ⟨γ, hγ⟩ := (liftFactorActionRel_iff_liftFactorSetoid hp f F hF u v).mpr huv
    rintro _ ⟨e, hfix, rfl⟩
    refine ⟨γ⁻¹ • e, MulAction.injective γ ?_, hp.map_smul γ⁻¹⟩
    dsimp only [liftFactorMap]; rw [← hγ e, smul_inv_smul]; exact hfix
  exact Subset.antisymm (hsub hab) (hsub ((liftFactorSetoid hp f F hF).symm hab))

/-- **Theorem 2.1(b)**: if `projectedFixedPoints p F α i` and `projectedFixedPoints p F β j`
intersect, then `(α, i)` and `(β, j)` are equivalent under `liftFactorSetoid`. -/
theorem liftFactorSetoid_of_nonempty_inter_projectedFixedPoints (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {α β : π} {i j : I}
    (hne : (projectedFixedPoints p F α i ∩ projectedFixedPoints p F β j).Nonempty) :
    (liftFactorSetoid hp f F hF).r (α, i) (β, j) := by
  have hcancel := hp.isCancelSMul
  obtain ⟨x, ⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, hp₁₂⟩⟩ := hne
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.mp hp₁₂.symm
  change α • F e₁ i = e₁ at he₁; change β • F e₂ j = e₂ at he₂; change γ • e₂ = e₁ at hγ
  have he₂_eq : e₂ = γ⁻¹ • e₁ := by rw [← hγ, inv_smul_smul]
  have hinv_idx : (liftDeckHom hp f F hF γ⁻¹).right⁻¹ j = liftPermHom hp f F hF γ j := by
    rw [← liftPermHom_apply, map_inv, inv_inv]
  have hway2 : e₁ = (γ * β * (liftDeckHom hp f F hF γ⁻¹).left j) •
      F e₁ (liftPermHom hp f F hF γ j) := by
    calc e₁ = γ • e₂ := hγ.symm
      _ = γ • (β • F e₂ j) := congrArg (γ • ·) he₂.symm
      _ = γ • (β • F (γ⁻¹ • e₁) j) := by rw [he₂_eq]
      _ = (γ * β * (liftDeckHom hp f F hF γ⁻¹).left j) •
            F e₁ (liftPermHom hp f F hF γ j) := by
        rw [liftDeckHom_apply_eval hp f F hF γ⁻¹ e₁ j, hinv_idx, mul_smul, mul_smul]
  have hcomb := he₁.trans hway2
  have hij : liftPermHom hp f F hF γ j = i := (F e₁).injective_comp <| by
    simpa only [Function.comp_apply, hp.map_smul] using (congrArg p hcomb).symm
  rw [hij] at hcomb
  exact (liftFactorSetoid_iff hp f F hF (α, i) (β, j)).mpr
    ⟨γ, hij, IsCancelSMul.right_cancel _ _ (F e₁ i) hcomb⟩

/-- Fixed-point class `fixedPointClass hp f F hF c ⊆ X` indexed by a lift-factor equivalence class
`c : Quotient (liftFactorSetoid hp f F hF)`. -/
noncomputable def fixedPointClass (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (c : Quotient (liftFactorSetoid hp f F hF)) : Set X :=
  Quotient.liftOn c (fun a ↦ projectedFixedPoints p F a.1 a.2)
    fun _ _ hab ↦ projectedFixedPoints_eq_of_liftFactorSetoid hp f F hF hab

theorem fixedPointClass_def (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (c : Quotient (liftFactorSetoid hp f F hF)) :
    fixedPointClass hp f F hF c =
      Quotient.liftOn c (fun a ↦ projectedFixedPoints p F a.1 a.2)
        fun _ _ hab ↦ projectedFixedPoints_eq_of_liftFactorSetoid hp f F hF hab := rfl

@[simp, grind =]
theorem fixedPointClass_mk (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (α : π) (i : I) :
    fixedPointClass hp f F hF (Quotient.mk (liftFactorSetoid hp f F hF) (α, i)) =
      projectedFixedPoints p F α i := rfl

theorem fixedPointClass_subset_fixedPoints (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (c : Quotient (liftFactorSetoid hp f F hF)) :
    fixedPointClass hp f F hF c ⊆ UnorderedConfigurationSpace.fixedPoints f := by
  induction c using Quotient.inductionOn with | h a => ?_
  exact projectedFixedPoints_subset_fixedPoints (fun g _ ↦ hp.map_smul g) hF a.1 a.2

theorem iUnion_fixedPointClass (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    (⋃ c, fixedPointClass hp f F hF c) = UnorderedConfigurationSpace.fixedPoints f := by
  refine Subset.antisymm (iUnion_subset (fixedPointClass_subset_fixedPoints hp f F hF)) ?_
  intro x hx
  obtain ⟨α, i, hxi⟩ := exists_mem_projectedFixedPoints_of_mem_fixedPoints hp hF hx
  exact mem_iUnion.mpr ⟨Quotient.mk _ (α, i), hxi⟩

theorem pairwise_disjoint_fixedPointClass (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {c₁ c₂ : Quotient (liftFactorSetoid hp f F hF)} (hne : c₁ ≠ c₂) :
    Disjoint (fixedPointClass hp f F hF c₁) (fixedPointClass hp f F hF c₂) := by
  induction c₁ using Quotient.inductionOn with | h a => ?_
  induction c₂ using Quotient.inductionOn with | h b => ?_
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hnon
  exact hne (Quotient.sound (liftFactorSetoid_of_nonempty_inter_projectedFixedPoints hp f F hF
    (Set.ne_empty_iff_nonempty.mp hnon)))

end FixedPointClasses

/-! ### 2. Clopen Isolation, Compactness, and Finiteness of Fixed-Point Classes -/

section IsolatedFixedPointClasses

variable {E : Type u} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  {X : Type v} [MetricSpace X] [CompactSpace X]
  {p : E → X} {I : Type w} [Finite I] {π : Type*} [Group π] [MulAction π E]

/-- Around each `x₀ ∈ fixedPoints f`, there exists an open neighborhood `V ⊆ X` intersecting
`fixedPoints f` solely inside a single fixed-point class `fixedPointClass hp f F hF c₀`. -/
theorem exists_isOpen_inter_fixedPoints_eq_fixedPointClass (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {x₀ : X} (hx₀ : x₀ ∈ UnorderedConfigurationSpace.fixedPoints f) :
    ∃ (V : Set X) (c₀ : Quotient (liftFactorSetoid hp f F hF)),
      IsOpen V ∧ x₀ ∈ V ∧
        V ∩ UnorderedConfigurationSpace.fixedPoints f = V ∩ fixedPointClass hp f F hF c₀ := by
  have _ := hp.toContinuousConstSMul
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := UnorderedConfigurationSpace.exists_sheetGap f
  obtain ⟨α₀, i₀, e₀, he₀_fix, rfl⟩ := exists_mem_projectedFixedPoints_of_mem_fixedPoints hp hF hx₀
  obtain ⟨φ, he₀_src, hp_eq⟩ := hp.isCoveringMap.isLocalHomeomorph e₀
  have hx₀_tgt : p e₀ ∈ φ.target := by rw [hp_eq]; exact φ.map_source he₀_src
  let ψ : ↥φ.target → E := fun y ↦ α₀ • F (φ.symm y.val) i₀
  have hψ_cont : Continuous ψ :=
    (continuous_const_smul α₀).comp <|
      (CoveringOrbitConfigurationSpace.continuous_eval i₀).comp <|
        F.continuous.comp (φ.continuousOn_symm.comp_continuous continuous_subtypeVal fun y ↦
            y.property)
  let V_sub : Set ↥φ.target := {y | ψ y ∈ φ.source ∧ dist (p (ψ y)) y.val < δ / 2}
  have hV_open : IsOpen V_sub :=
    (φ.open_source.preimage hψ_cont).inter
      (isOpen_lt (Continuous.dist (hp.continuous.comp hψ_cont) continuous_subtypeVal)
        continuous_const)
  have hψ_x₀ : ψ ⟨p e₀, hx₀_tgt⟩ = e₀ := by
    have hsymm : φ.symm (p e₀) = e₀ := by rw [hp_eq]; exact φ.left_inv he₀_src
    simpa [ψ, hsymm] using he₀_fix
  have hx₀_Vsub : (⟨p e₀, hx₀_tgt⟩ : ↥φ.target) ∈ V_sub :=
    ⟨by rwa [hψ_x₀], by simpa [hψ_x₀] using half_pos hδ_pos⟩
  refine ⟨Subtype.val '' V_sub, Quotient.mk _ (α₀, i₀),
    φ.open_target.isOpenMap_subtypeVal _ hV_open, ⟨⟨p e₀, hx₀_tgt⟩, hx₀_Vsub, rfl⟩, ?_⟩
  refine Subset.antisymm ?_
    (inter_subset_inter_right _ (fixedPointClass_subset_fixedPoints hp f F hF _))
  rintro _ ⟨⟨y, ⟨hy_src, hy_dist⟩, rfl⟩, hy_fix⟩
  refine ⟨⟨y, ⟨hy_src, hy_dist⟩, rfl⟩, ?_⟩
  let e : E := φ.symm y.val
  have he_src : e ∈ φ.source := φ.map_target y.property
  have hpe : p e = y.val := by rw [hp_eq]; exact φ.right_inv y.property
  have hpψ_mem : p (ψ y) ∈ (f y.val).support := by
    have hsupp : (f y.val).support = Set.range (p ∘ F e) := by
      rw [← hpe, ← Function.comp_apply (f := f), ← hF, Function.comp_apply, support_proj]
    rw [hsupp]; exact ⟨i₀, (hp.map_smul α₀).symm⟩
  have hpψ_eq : p (ψ y) = y.val := by
    by_contra hne; linarith [hδ_gap y.val (p (ψ y)) hpψ_mem y.val hy_fix hne]
  have hψ_eq_e : ψ y = e := φ.injOn hy_src he_src (by rw [← hp_eq, hpψ_eq, ← hpe, hp_eq])
  exact ⟨e, hψ_eq_e, hpe⟩

/-- Every fixed-point class `fixedPointClass hp f F hF c` is an isolated fixed-point subset of `f`
(both `fixedPointClass ... c` and `fixedPoints f \ fixedPointClass ... c` are compact in `X`). -/
theorem isIsolatedFixedPointSubset_fixedPointClass (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (c : Quotient (liftFactorSetoid hp f F hF)) :
    IsIsolatedFixedPointSubset f (fixedPointClass hp f F hF c) := by
  have hclosed_class : ∀ d : Quotient (liftFactorSetoid hp f F hF),
      IsClosed (fixedPointClass hp f F hF d) := fun d ↦ by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    by_cases hxF : x ∈ UnorderedConfigurationSpace.fixedPoints f
    · obtain ⟨V, c₀, hV_o, hxV, hVF⟩ :=
        exists_isOpen_inter_fixedPoints_eq_fixedPointClass hp f F hF hxF
      have hne : c₀ ≠ d := fun hEq ↦ hx ((hVF ▸ ⟨hxV, hxF⟩ : x ∈ V ∩ fixedPointClass _ _ _ _ c₀).2
        |> fun h ↦ hEq ▸ h)
      refine ⟨V, fun y hyV hyd ↦ ?_, hV_o, hxV⟩
      have hyc₀ : y ∈ fixedPointClass hp f F hF c₀ :=
        (Set.ext_iff.mp hVF y |>.mp ⟨hyV, fixedPointClass_subset_fixedPoints hp f F hF d hyd⟩).2
      exact disjoint_left.mp (pairwise_disjoint_fixedPointClass hp f F hF hne) hyc₀ hyd
    · exact ⟨(UnorderedConfigurationSpace.fixedPoints f)ᶜ,
        compl_subset_compl.mpr (fixedPointClass_subset_fixedPoints hp f F hF d),
        (UnorderedConfigurationSpace.isClosed_fixedPoints f).isOpen_compl, hxF⟩
  have hclosed_diff : IsClosed
      (UnorderedConfigurationSpace.fixedPoints f \ fixedPointClass hp f F hF c) := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    by_cases hxF : x ∈ UnorderedConfigurationSpace.fixedPoints f
    · have hxc : x ∈ fixedPointClass hp f F hF c := by by_contra hnc; exact hx ⟨hxF, hnc⟩
      obtain ⟨V, c₀, hV_o, hxV, hVF⟩ :=
        exists_isOpen_inter_fixedPoints_eq_fixedPointClass hp f F hF hxF
      have hc₀ : c₀ = c := by
        by_contra hne
        exact disjoint_left.mp (pairwise_disjoint_fixedPointClass hp f F hF hne)
          ((Set.ext_iff.mp hVF x).mp ⟨hxV, hxF⟩).2 hxc
      subst hc₀
      exact ⟨V, fun y hyV ⟨hyF, hync⟩ ↦ hync ((Set.ext_iff.mp hVF y).mp ⟨hyV, hyF⟩).2, hV_o, hxV⟩
    · exact ⟨(UnorderedConfigurationSpace.fixedPoints f)ᶜ, fun _ hy h ↦ hy h.1,
        (UnorderedConfigurationSpace.isClosed_fixedPoints f).isOpen_compl, hxF⟩
  exact ⟨fixedPointClass_subset_fixedPoints hp f F hF c, (hclosed_class c).isCompact,
    hclosed_diff.isCompact⟩

theorem isCompact_fixedPointClass (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (c : Quotient (liftFactorSetoid hp f F hF)) :
    IsCompact (fixedPointClass hp f F hF c) :=
  (isIsolatedFixedPointSubset_fixedPointClass hp f F hF c).2.1

/-- Only finitely many fixed-point classes `fixedPointClass hp f F hF c` are nonempty. -/
theorem finite_nonempty_fixedPointClass (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    {c : Quotient (liftFactorSetoid hp f F hF) |
      (fixedPointClass hp f F hF c).Nonempty}.Finite := by
  classical
  let FP := UnorderedConfigurationSpace.fixedPoints f
  choose V c_of hV_o hxV hVF using fun x : FP ↦
    exists_isOpen_inter_fixedPoints_eq_fixedPointClass hp f F hF x.property
  obtain ⟨t, ht_cov⟩ := (UnorderedConfigurationSpace.isCompact_fixedPoints f).elim_finite_subcover
    V (fun x ↦ hV_o x) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  refine (t.image c_of).finite_toSet.subset fun c ⟨y, hyc⟩ ↦ ?_
  have hyF : y ∈ FP := fixedPointClass_subset_fixedPoints hp f F hF c hyc
  obtain ⟨x, hxt, hyVx⟩ := mem_iUnion₂.mp (ht_cov hyF)
  have hycx : y ∈ fixedPointClass hp f F hF (c_of x) :=
    ((Set.ext_iff.mp (hVF x) y).mp ⟨hyVx, hyF⟩).2
  have hceq : c = c_of x := by_contra fun hne ↦
    disjoint_left.mp (pairwise_disjoint_fixedPointClass hp f F hF hne) hyc hycx
  exact Finset.mem_coe.mpr (hceq ▸ Finset.mem_image_of_mem c_of hxt)

end IsolatedFixedPointClasses

/-! ### 3. Cover-Conjugation Index Formulas -/

section CoverConjugation

variable {E : Type u} [TopologicalSpace E] [T2Space E] [PreconnectedSpace E] [Nonempty E]
  {X : Type v} [MetricSpace X] [CompactSpace X]
  {p : E → X} {I : Type w} [Finite I] {π : Type*} [Group π] [MulAction π E]

/-- **Cover-conjugation index formula**: if `W ⊆ E` is open, `p` is injective on `W`, and
`{e ∈ W | liftFactorMap F α i e = e}` projects onto `fixedPointClass hp f F hF ⟦(α, i)⟧`, then
`multivaluedFixedPointIndex f (fixedPointClass hp f F hF ⟦(α, i)⟧) =
anrFixedPointIndex (liftFactorMap F α i) W`. -/
theorem multivaluedFixedPointIndex_fixedPointClass_eq_anrFixedPointIndex
    (hp : IsQuotientCoveringMap p π) (hX : IsAbsoluteNeighborhoodRetractForMetrizable X)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (α : π) (i : I) {W : Set E} (hW : IsOpen W) (hW_inj : Set.InjOn p W)
    (hW_fix : p '' {e ∈ W | liftFactorMap F α i e = e} =
      fixedPointClass hp f F hF (Quotient.mk _ (α, i))) :
    multivaluedFixedPointIndex f (fixedPointClass hp f F hF (Quotient.mk _ (α, i))) =
      anrFixedPointIndex (liftFactorMap F α i) W := by
  classical
  have _ := hp.toContinuousConstSMul
  have hE : IsAbsoluteNeighborhoodRetractForMetrizable E :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_isQuotientCoveringMap hp hX
  have _ : LocallyCompactSpace E := locallyCompactSpace_of_isLocalHomeomorph hp.isLocalHomeomorph
  set K_X := fixedPointClass hp f F hF (Quotient.mk _ (α, i))
  set g_E := liftFactorMap F α i
  have hgE_cont : Continuous g_E := continuous_liftFactorMap F α i
  let U_X : Set X := p '' W
  have hUX_o : IsOpen U_X := hp.isOpenQuotientMap.isOpenMap W hW
  let s : X → E := fun x ↦ if hx : x ∈ U_X then hx.choose else Classical.arbitrary E
  have hs_mem : ∀ x ∈ U_X, s x ∈ W := fun x hx ↦ by
    simp only [s, hx, ↓reduceDIte]; exact hx.choose_spec.1
  have hps : ∀ x ∈ U_X, p (s x) = x := fun x hx ↦ by
    simp only [s, hx, ↓reduceDIte]; exact hx.choose_spec.2
  have hsp : ∀ e ∈ W, s (p e) = e := fun e he ↦
    hW_inj (hs_mem (p e) ⟨e, he, rfl⟩) he (hps (p e) ⟨e, he, rfl⟩)
  have hs_cont : ContinuousOn s U_X := hUX_o.continuousOn_iff.mpr fun x hx ↦
    Filter.tendsto_def.mpr fun O hO ↦ by
      obtain ⟨A, hAO, hA_o, hsxA⟩ := mem_nhds_iff.mp hO
      refine Filter.mem_of_superset ((hp.isOpenQuotientMap.isOpenMap _ (hW.inter hA_o)).mem_nhds
        ⟨s x, ⟨hs_mem x hx, hsxA⟩, hps x hx⟩) ?_
      rintro _ ⟨e, ⟨heW, heA⟩, rfl⟩; exact hAO ((hsp e heW).symm ▸ heA)
  let K_E : Set E := {e ∈ W | g_E e = e}
  have hKE_eq : K_E = s '' K_X := by
    ext e; constructor
    · intro he; exact ⟨p e, hW_fix ▸ ⟨e, he, rfl⟩, hsp e he.1⟩
    · rintro ⟨x, hxK, rfl⟩; obtain ⟨e', he', rfl⟩ := hW_fix.symm ▸ hxK; rwa [hsp e' he'.1]
  have hKE_comp : IsCompact K_E :=
    hKE_eq ▸ (isCompact_fixedPointClass hp f F hF _).image_of_continuousOn
      (hs_cont.mono (by change K_X ⊆ U_X; rw [← hW_fix]; exact image_mono fun _ h ↦ h.1))
  obtain ⟨L, hL_comp, hKL, hLW⟩ := exists_compact_between hKE_comp hW fun _ h ↦ h.1
  let W₀ : Set E := interior L
  have hW₀_o : IsOpen W₀ := isOpen_interior
  have hW₀_sub : W₀ ⊆ W := interior_subset.trans hLW
  have hfix_W₀ : {e ∈ W₀ | g_E e = e} = K_E :=
    Set.ext fun e ↦ ⟨fun ⟨he, hfe⟩ ↦ ⟨hW₀_sub he, hfe⟩, fun he ↦ ⟨hKL he, he.2⟩⟩
  have hadm_W₀ : IsCompactAdmissibleMapOn g_E W₀ :=
    ⟨hW₀_o, hgE_cont.continuousOn,
      (hL_comp.image hgE_cont).of_isClosed_subset isClosed_closure
        (closure_minimal (image_mono interior_subset) (hL_comp.image hgE_cont).isClosed),
      hfix_W₀.symm ▸ hKE_comp⟩
  have hloc_W : IsLocallyCompactAdmissibleMapOn g_E W :=
    ⟨hW, hgE_cont.continuousOn, hKE_comp, W₀, hW₀_o, hW₀_sub, hKL, hadm_W₀.2.2.1⟩
  have hexc_W : anrFixedPointIndex g_E W = anrFixedPointIndex g_E W₀ :=
    anrFixedPointIndex_excision_of_locallyCompact hE hloc_W hW₀_o hW₀_sub hKL
  let U₀_X : Set X := p '' W₀
  have hU₀X_o : IsOpen U₀_X := hp.isOpenQuotientMap.isOpenMap W₀ hW₀_o
  have hs_maps₀ : MapsTo s U₀_X W₀ := by
    rintro _ ⟨e, heW₀, rfl⟩; rwa [hsp e (hW₀_sub heW₀)]
  obtain ⟨hadm_V₀, hconj⟩ := anrFixedPointIndex_conj_of_continuous_inv hE hX hW₀_o hU₀X_o hadm_W₀
    (hs_cont.mono (image_mono hW₀_sub)) hp.continuous hs_maps₀ (mapsTo_image p W₀)
    fun e he ↦ hsp e (hW₀_sub he)
  let V₀_X : Set X := U₀_X ∩ (g_E ∘ s) ⁻¹' W₀
  have hmem_V₀ : ∀ x ∈ V₀_X, (p ∘ g_E ∘ s) x ∈ (f x).support := fun x ⟨hxU₀, _⟩ ↦ by
    have hxU : x ∈ U_X := image_mono hW₀_sub hxU₀
    have hsupp : (f x).support = Set.range (p ∘ F (s x)) := by
      rw [← hps x hxU, ← Function.comp_apply (f := f), ← hF, Function.comp_apply, support_proj,
        hps x hxU]
    rw [hsupp]; exact ⟨i, (hp.map_smul α).symm⟩
  have hfix_V₀ : {x ∈ V₀_X | (p ∘ g_E ∘ s) x = x} = K_X := by
    ext x; constructor
    · rintro ⟨⟨hxU₀, hgs⟩, hpfix⟩
      have hxU : x ∈ U_X := image_mono hW₀_sub hxU₀
      have hge : g_E (s x) = s x := hW_inj (hW₀_sub hgs) (hs_mem x hxU)
        (hpfix.trans (hps x hxU).symm)
      rw [← hW_fix]; exact ⟨s x, ⟨hs_mem x hxU, hge⟩, hps x hxU⟩
    · intro hxK
      obtain ⟨e, heK, rfl⟩ := hW_fix.symm ▸ hxK
      have hspe : s (p e) = e := hsp e heK.1
      refine ⟨⟨⟨e, hKL heK, rfl⟩, ?_⟩, ?_⟩
      · change g_E (s (p e)) ∈ W₀; rw [hspe, heK.2]; exact hKL heK
      · change p (g_E (s (p e))) = p e; rw [hspe, heK.2]
  exact (multivaluedFixedPointIndex_eq_anrFixedPointIndex hadm_V₀.1 hadm_V₀.2.1 hmem_V₀ hfix_V₀
    (isCompact_fixedPointClass hp f F hF _)).trans (hconj.trans hexc_W.symm)

/-- **Singleton fixed-point cover-conjugation**: if `liftFactorMap F α i` has a unique fixed point
`e₀` in `E`, then `multivaluedFixedPointIndex f (fixedPointClass hp f F hF ⟦(α, i)⟧)` equals
`anrFixedPointIndex (liftFactorMap F α i) U` for every open neighborhood `U ⊆ E` of `e₀`. -/
theorem multivaluedFixedPointIndex_fixedPointClass_of_singleton
    (hp : IsQuotientCoveringMap p π) (hX : IsAbsoluteNeighborhoodRetractForMetrizable X)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (α : π) (i : I) {e₀ : E} (hfix_eq : {e : E | liftFactorMap F α i e = e} = {e₀})
    {U : Set E} (hU : IsOpen U) (he₀ : e₀ ∈ U) :
    multivaluedFixedPointIndex f (fixedPointClass hp f F hF (Quotient.mk _ (α, i))) =
      anrFixedPointIndex (liftFactorMap F α i) U := by
  have _ := hp.toContinuousConstSMul
  have hE : IsAbsoluteNeighborhoodRetractForMetrizable E :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_isQuotientCoveringMap hp hX
  have _ : LocallyCompactSpace E := locallyCompactSpace_of_isLocalHomeomorph hp.isLocalHomeomorph
  obtain ⟨φ, he₀_src, hp_eq⟩ := hp.isCoveringMap.isLocalHomeomorph e₀
  let W : Set E := U ∩ φ.source
  have hW_o : IsOpen W := hU.inter φ.open_source
  have he₀W : e₀ ∈ W := ⟨he₀, he₀_src⟩
  have hW_inj : Set.InjOn p W := fun _ ha _ hb hab ↦ φ.injOn ha.2 hb.2 (by rwa [← hp_eq])
  have hW_fix_set : {e ∈ W | liftFactorMap F α i e = e} = {e₀} :=
    Set.ext fun e ↦ ⟨fun h ↦ Set.ext_iff.mp hfix_eq e |>.mp h.2,
      fun h ↦ ⟨h.symm ▸ he₀W, Set.ext_iff.mp hfix_eq e |>.mpr h⟩⟩
  have hU_fix_set : {e ∈ U | liftFactorMap F α i e = e} = {e₀} :=
    Set.ext fun e ↦ ⟨fun h ↦ Set.ext_iff.mp hfix_eq e |>.mp h.2,
      fun h ↦ ⟨h.symm ▸ he₀, Set.ext_iff.mp hfix_eq e |>.mpr h⟩⟩
  have hW_fix : p '' {e ∈ W | liftFactorMap F α i e = e} =
      fixedPointClass hp f F hF (Quotient.mk _ (α, i)) := by
    rw [hW_fix_set, fixedPointClass_mk, projectedFixedPoints_def, hfix_eq]
  obtain ⟨L, hL_comp, hKL, hLW⟩ :=
    exists_compact_between (isCompact_singleton (x := e₀)) hW_o (singleton_subset_iff.mpr he₀W)
  have hloc_U : IsLocallyCompactAdmissibleMapOn (liftFactorMap F α i) U :=
    ⟨hU, (continuous_liftFactorMap F α i).continuousOn, hU_fix_set.symm ▸ isCompact_singleton,
      interior L, isOpen_interior, interior_subset.trans (hLW.trans inter_subset_left),
      hU_fix_set.symm ▸ hKL,
      ((hL_comp.image (continuous_liftFactorMap F α i)).of_isClosed_subset isClosed_closure
        (closure_minimal (image_mono interior_subset)
          (hL_comp.image (continuous_liftFactorMap F α i)).isClosed))⟩
  exact (multivaluedFixedPointIndex_fixedPointClass_eq_anrFixedPointIndex hp hX f F hF α i hW_o
    hW_inj hW_fix).trans
    (anrFixedPointIndex_excision_of_locallyCompact hE hloc_U hW_o inter_subset_left
      (hU_fix_set.symm ▸ singleton_subset_iff.mpr he₀W)).symm

end CoverConjugation

/-! ### 4. Multivalued Reidemeister and Nielsen Numbers, Bounds, and Homotopy Invariance -/

section ReidemeisterAndNielsen

variable {E : Type u} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  {X : Type v} [MetricSpace X]
  {p : E → X} {I : Type w} [Finite I] {π : Type*} [Group π] [MulAction π E]

/-- **Multivalued Reidemeister number** `R(f) ∈ ℕ∞`: extended cardinality of
`Quotient (liftFactorSetoid hp f F hF)`. -/
noncomputable def multivaluedReidemeisterNumber (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) : ℕ∞ :=
  ENat.card (Quotient (liftFactorSetoid hp f F hF))

theorem multivaluedReidemeisterNumber_def (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    multivaluedReidemeisterNumber hp f F hF =
      ENat.card (Quotient (liftFactorSetoid hp f F hF)) := rfl

/-- Canonical bijection between lift-factor quotients induced by changing basic lifting from `F₂`
to `F₁`, preserving `fixedPointClass`. -/
@[no_expose] noncomputable def liftFactorQuotientChangeLiftEquiv (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F₁ F₂ : C(E, CoveringOrbitConfigurationSpace p I))
    (hF₁ : proj ∘ F₁ = f ∘ p) (hF₂ : proj ∘ F₂ = f ∘ p) :
    Quotient (liftFactorSetoid hp f F₂ hF₂) ≃ Quotient (liftFactorSetoid hp f F₁ hF₁) := by
  let w := (existsUnique_wreath_of_lifts hp f F₁ F₂ hF₁ hF₂).choose
  have hw : ∀ (e : E) (j : I), F₂ e j = w.left j • F₁ e (w.right⁻¹ j) :=
    (existsUnique_wreath_of_lifts hp f F₁ F₂ hF₁ hF₂).choose_spec.1
  let φ : π × I ≃ π × I :=
    { toFun := fun bj ↦ (bj.1 * w.left bj.2, w.right⁻¹ bj.2)
      invFun := fun ai ↦ (ai.1 * (w.left (w.right ai.2))⁻¹, w.right ai.2)
      left_inv := fun ⟨β, j⟩ ↦ by simp
      right_inv := fun ⟨α, i⟩ ↦ by simp }
  have hmap : ∀ bj : π × I, liftFactorMap F₂ bj.1 bj.2 = liftFactorMap F₁ (φ bj).1 (φ bj).2 :=
    fun ⟨β, j⟩ ↦ funext fun e ↦ by simp [φ, liftFactorMap, hw e j, mul_smul]
  refine Quotient.congr φ fun a b ↦ ?_
  rw [← liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid hp f F₂ hF₂,
    ← liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid hp f F₁ hF₁, hmap a, hmap b]

@[simp]
theorem fixedPointClass_liftFactorQuotientChangeLiftEquiv (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F₁ F₂ : C(E, CoveringOrbitConfigurationSpace p I))
    (hF₁ : proj ∘ F₁ = f ∘ p) (hF₂ : proj ∘ F₂ = f ∘ p)
    (c : Quotient (liftFactorSetoid hp f F₂ hF₂)) :
    fixedPointClass hp f F₁ hF₁ (liftFactorQuotientChangeLiftEquiv hp f F₁ F₂ hF₁ hF₂ c) =
      fixedPointClass hp f F₂ hF₂ c := by
  induction c using Quotient.inductionOn with | h bj => ?_
  have hw := (existsUnique_wreath_of_lifts hp f F₁ F₂ hF₁ hF₂).choose_spec.1
  change projectedFixedPoints p F₁
      (bj.1 * (existsUnique_wreath_of_lifts hp f F₁ F₂ hF₁ hF₂).choose.left bj.2)
      ((existsUnique_wreath_of_lifts hp f F₁ F₂ hF₁ hF₂).choose.right⁻¹ bj.2) =
    projectedFixedPoints p F₂ bj.1 bj.2
  have hEq : liftFactorMap F₁
      (bj.1 * (existsUnique_wreath_of_lifts hp f F₁ F₂ hF₁ hF₂).choose.left bj.2)
      ((existsUnique_wreath_of_lifts hp f F₁ F₂ hF₁ hF₂).choose.right⁻¹ bj.2) =
    liftFactorMap F₂ bj.1 bj.2 := funext fun e ↦ by simp [liftFactorMap, hw e bj.2, mul_smul]
  rw [projectedFixedPoints_def, projectedFixedPoints_def, hEq]

/-- Independence of `multivaluedReidemeisterNumber` from the choice of basic lifting `F`. -/
theorem multivaluedReidemeisterNumber_eq_of_lifts (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F₁ F₂ : C(E, CoveringOrbitConfigurationSpace p I))
    (hF₁ : proj ∘ F₁ = f ∘ p) (hF₂ : proj ∘ F₂ = f ∘ p) :
    multivaluedReidemeisterNumber hp f F₁ hF₁ = multivaluedReidemeisterNumber hp f F₂ hF₂ :=
  (ENat.card_congr (liftFactorQuotientChangeLiftEquiv hp f F₁ F₂ hF₁ hF₂)).symm

/-- Lift-independent Reidemeister number `reidemeisterNumberOfCover hp f : ℕ∞` (returns `0` when
`f ∘ p` admits no continuous lift). -/
noncomputable def reidemeisterNumberOfCover (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I)) : ℕ∞ := by
  classical
  exact if h : ∃ F : C(E, CoveringOrbitConfigurationSpace p I), proj ∘ F = f ∘ p then
    multivaluedReidemeisterNumber hp f h.choose h.choose_spec
  else 0

theorem reidemeisterNumberOfCover_def (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I)) :
    reidemeisterNumberOfCover hp f = (by
      classical
      exact if h : ∃ F : C(E, CoveringOrbitConfigurationSpace p I), proj ∘ F = f ∘ p then
        multivaluedReidemeisterNumber hp f h.choose h.choose_spec
      else 0) := rfl

theorem reidemeisterNumberOfCover_eq (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    reidemeisterNumberOfCover hp f = multivaluedReidemeisterNumber hp f F hF := by
  classical
  have hex : ∃ F' : C(E, CoveringOrbitConfigurationSpace p I), proj ∘ F' = f ∘ p := ⟨F, hF⟩
  rw [reidemeisterNumberOfCover, dite_eq_left hex]
  exact multivaluedReidemeisterNumber_eq_of_lifts hp f hex.choose F hex.choose_spec hF

/-- **Homotopy invariance of `multivaluedReidemeisterNumber`** along homotopic multivalued maps. -/
theorem multivaluedReidemeisterNumber_homotopic (hp : IsQuotientCoveringMap p π)
    {f₀ f₁ : C(X, UnorderedConfigurationSpace X I)} (h : f₀.Homotopic f₁)
    (F₀ F₁ : C(E, CoveringOrbitConfigurationSpace p I))
    (hF₀ : proj ∘ F₀ = f₀ ∘ p) (hF₁ : proj ∘ F₁ = f₁ ∘ p) :
    multivaluedReidemeisterNumber hp f₀ F₀ hF₀ = multivaluedReidemeisterNumber hp f₁ F₁ hF₁ := by
  obtain ⟨H⟩ := h
  let H_E : C(unitInterval × E, UnorderedConfigurationSpace X I) :=
    H.toContinuousMap.comp (ContinuousMap.prodMap (ContinuousMap.id _) ⟨p, hp.continuous⟩)
  have H_E0 : ∀ e : E, H_E (0, e) = (F₀ e).proj := fun e ↦
    (H.apply_zero (p e)).trans (congrFun hF₀ e).symm
  let L := CoveringOrbitConfigurationSpace.liftHomotopy hp H_E F₀ H_E0
  let L₁ : C(E, CoveringOrbitConfigurationSpace p I) :=
    ⟨fun e ↦ L (1, e), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hL_lifts : proj ∘ L = H.toContinuousMap ∘ Prod.map id p :=
    CoveringOrbitConfigurationSpace.liftHomotopy_lifts hp H_E F₀ H_E0
  have hL₁ : proj ∘ L₁ = f₁ ∘ p := funext fun e ↦
    (congrFun hL_lifts (1, e)).trans (H.apply_one (p e))
  have hdeck : liftDeckHom hp f₀ F₀ hF₀ = liftDeckHom hp f₁ L₁ hL₁ :=
    liftDeckHom_eq_of_homotopy hp H.toContinuousMap L hL_lifts
      (CoveringOrbitConfigurationSpace.liftHomotopy_zero hp H_E F₀ H_E0) fun _ ↦ rfl
  have hsetoid : liftFactorSetoid hp f₀ F₀ hF₀ = liftFactorSetoid hp f₁ L₁ hL₁ := by
    ext a b; simp only [liftFactorSetoid_iff, liftPermHom_apply, hdeck]
  have heq_L₁ : multivaluedReidemeisterNumber hp f₀ F₀ hF₀ =
      multivaluedReidemeisterNumber hp f₁ L₁ hL₁ := by
    rw [multivaluedReidemeisterNumber_def, multivaluedReidemeisterNumber_def, hsetoid]
  exact heq_L₁.trans (multivaluedReidemeisterNumber_eq_of_lifts hp f₁ L₁ F₁ hL₁ hF₁)

variable [CompactSpace X]

/-- **Multivalued Nielsen number** `N(f) ∈ ℕ`: number of lift-factor classes `c` with
`multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0`. -/
noncomputable def multivaluedNielsenNumber (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) : ℕ :=
  Nat.card {c : Quotient (liftFactorSetoid hp f F hF) //
    multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0}

theorem multivaluedNielsenNumber_def (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    multivaluedNielsenNumber hp f F hF =
      Nat.card {c : Quotient (liftFactorSetoid hp f F hF) //
        multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0} := rfl

/-- Essential fixed-point classes form a finite type. -/
theorem finite_essentialFixedPointClass (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    Finite {c : Quotient (liftFactorSetoid hp f F hF) //
      multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0} := by
  let S : Set (Quotient (liftFactorSetoid hp f F hF)) :=
    {c | multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0}
  exact ((finite_nonempty_fixedPointClass hp f F hF).subset
    (t := S) fun _ hc ↦ nonempty_of_multivaluedFixedPointIndex_ne_zero hc).to_subtype

/-- Independence of `multivaluedNielsenNumber` from the choice of basic lifting `F`. -/
theorem multivaluedNielsenNumber_eq_of_lifts (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F₁ F₂ : C(E, CoveringOrbitConfigurationSpace p I))
    (hF₁ : proj ∘ F₁ = f ∘ p) (hF₂ : proj ∘ F₂ = f ∘ p) :
    multivaluedNielsenNumber hp f F₁ hF₁ = multivaluedNielsenNumber hp f F₂ hF₂ :=
  (Nat.card_congr (Equiv.subtypeEquiv (liftFactorQuotientChangeLiftEquiv hp f F₁ F₂ hF₁ hF₂)
    fun _ ↦ by rw [fixedPointClass_liftFactorQuotientChangeLiftEquiv])).symm

/-- Lift-independent Nielsen number `nielsenNumberOfCover hp f : ℕ` (returns `0` when `f ∘ p`
admits no continuous lift). -/
noncomputable def nielsenNumberOfCover (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I)) : ℕ := by
  classical
  exact if h : ∃ F : C(E, CoveringOrbitConfigurationSpace p I), proj ∘ F = f ∘ p then
    multivaluedNielsenNumber hp f h.choose h.choose_spec
  else 0

theorem nielsenNumberOfCover_def (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I)) :
    nielsenNumberOfCover hp f = (by
      classical
      exact if h : ∃ F : C(E, CoveringOrbitConfigurationSpace p I), proj ∘ F = f ∘ p then
        multivaluedNielsenNumber hp f h.choose h.choose_spec
      else 0) := rfl

theorem nielsenNumberOfCover_eq (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    nielsenNumberOfCover hp f = multivaluedNielsenNumber hp f F hF := by
  classical
  have hex : ∃ F' : C(E, CoveringOrbitConfigurationSpace p I), proj ∘ F' = f ∘ p := ⟨F, hF⟩
  rw [nielsenNumberOfCover, dite_eq_left hex]
  exact multivaluedNielsenNumber_eq_of_lifts hp f hex.choose F hex.choose_spec hF

/-- Fundamental upper bound `(N(f) : ℕ∞) ≤ R(f)`. -/
theorem coe_multivaluedNielsenNumber_le_multivaluedReidemeisterNumber
    (hp : IsQuotientCoveringMap p π) (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    (multivaluedNielsenNumber hp f F hF : ℕ∞) ≤ multivaluedReidemeisterNumber hp f F hF := by
  have _ := finite_essentialFixedPointClass hp f F hF
  rw [multivaluedNielsenNumber_def, ← ENat.card_eq_coe_natCard, multivaluedReidemeisterNumber_def]
  exact ENat.card_le_card_of_injective Subtype.val_injective

/-- **Multivalued Nielsen fixed-point lower bound**: `(N(f) : ℕ∞) ≤ ENat.card (fixedPoints f)`. -/
theorem coe_multivaluedNielsenNumber_le_enatCard_fixedPoints
    (hp : IsQuotientCoveringMap p π) (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    (multivaluedNielsenNumber hp f F hF : ℕ∞) ≤
      ENat.card (UnorderedConfigurationSpace.fixedPoints f) := by
  have _ := finite_essentialFixedPointClass hp f F hF
  rw [multivaluedNielsenNumber_def, ← ENat.card_eq_coe_natCard]
  have hex : ∀ c : {c : Quotient (liftFactorSetoid hp f F hF) //
      multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0},
      ∃ x : UnorderedConfigurationSpace.fixedPoints f,
        x.val ∈ fixedPointClass hp f F hF c.val := fun c ↦
    let ⟨x, hxc⟩ := nonempty_of_multivaluedFixedPointIndex_ne_zero c.property
    ⟨⟨x, fixedPointClass_subset_fixedPoints hp f F hF c.val hxc⟩, hxc⟩
  choose pt hpt using hex
  refine ENat.card_le_card_of_injective (f := pt) fun c₁ c₂ hEq ↦ Subtype.ext ?_
  by_contra hne
  exact disjoint_left.mp (pairwise_disjoint_fixedPointClass hp f F hF hne)
    (hpt c₁) (hEq ▸ hpt c₂)

/-- If `fixedPoints f = ∅`, then `multivaluedNielsenNumber hp f F hF = 0`. -/
theorem multivaluedNielsenNumber_eq_zero_of_fixedPoints_eq_empty
    (hp : IsQuotientCoveringMap p π) (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (hempty : UnorderedConfigurationSpace.fixedPoints f = ∅) :
    multivaluedNielsenNumber hp f F hF = 0 := by
  have hle := coe_multivaluedNielsenNumber_le_enatCard_fixedPoints hp f F hF
  rw [hempty, (by simp : ENat.card (∅ : Set X) = 0)] at hle
  exact nonpos_iff_eq_zero.mp (WithTop.coe_le_coe.mp hle)

/-- **Homotopy invariance of `multivaluedNielsenNumber`** along homotopic multivalued maps. -/
theorem multivaluedNielsenNumber_homotopic (hp : IsQuotientCoveringMap p π)
    {f₀ f₁ : C(X, UnorderedConfigurationSpace X I)} (h : f₀.Homotopic f₁)
    (F₀ F₁ : C(E, CoveringOrbitConfigurationSpace p I))
    (hF₀ : proj ∘ F₀ = f₀ ∘ p) (hF₁ : proj ∘ F₁ = f₁ ∘ p) :
    multivaluedNielsenNumber hp f₀ F₀ hF₀ = multivaluedNielsenNumber hp f₁ F₁ hF₁ := by
  have _ := hp.toContinuousConstSMul
  obtain ⟨H⟩ := h
  let H_E : C(unitInterval × E, UnorderedConfigurationSpace X I) :=
    H.toContinuousMap.comp (ContinuousMap.prodMap (ContinuousMap.id _) ⟨p, hp.continuous⟩)
  have H_E0 : ∀ e : E, H_E (0, e) = (F₀ e).proj := fun e ↦
    (H.apply_zero (p e)).trans (congrFun hF₀ e).symm
  let L := CoveringOrbitConfigurationSpace.liftHomotopy hp H_E F₀ H_E0
  have hL_lifts : proj ∘ L = H.toContinuousMap ∘ Prod.map id p :=
    CoveringOrbitConfigurationSpace.liftHomotopy_lifts hp H_E F₀ H_E0
  have hL0 : ∀ e : E, L (0, e) = F₀ e :=
    CoveringOrbitConfigurationSpace.liftHomotopy_zero hp H_E F₀ H_E0
  let H_t (t : unitInterval) : C(X, UnorderedConfigurationSpace X I) :=
    multivaluedHomotopySlice H.toContinuousMap t
  let L_t (t : unitInterval) : C(E, CoveringOrbitConfigurationSpace p I) :=
    ⟨fun e ↦ L (t, e), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hLt (t : unitInterval) : proj ∘ L_t t = H_t t ∘ p := funext fun e ↦ congrFun hL_lifts (t, e)
  have hdeck_t : ∀ t : unitInterval,
      liftDeckHom hp f₀ F₀ hF₀ = liftDeckHom hp (H_t t) (L_t t) (hLt t) := fun t ↦ by
    let mul_t : C(unitInterval, unitInterval) :=
      ⟨fun s ↦ ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1, by nlinarith [s.property.1,
          s.property.2, t.property.1, t.property.2]⟩,
        (continuous_subtypeVal.mul continuous_const).subtype_mk _⟩
    let H' : C(unitInterval × X, UnorderedConfigurationSpace X I) :=
      H.toContinuousMap.comp (ContinuousMap.prodMap mul_t (ContinuousMap.id X))
    let L' : C(unitInterval × E, CoveringOrbitConfigurationSpace p I) :=
      L.comp (ContinuousMap.prodMap mul_t (ContinuousMap.id E))
    have hL' : proj ∘ L' = H' ∘ Prod.map id p := funext fun ⟨s, e⟩ ↦ congrFun hL_lifts (mul_t s, e)
    have hL'0 : ∀ e : E, L' (0, e) = F₀ e := fun e ↦ by
      have hm0 : mul_t 0 = 0 := by ext; simp [mul_t]
      change L (mul_t 0, e) = F₀ e; rw [hm0]; exact hL0 e
    have hL'1 : ∀ e : E, L' (1, e) = L_t t e := fun e ↦ by
      have hm1 : mul_t 1 = t := by ext; simp [mul_t]
      change L (mul_t 1, e) = L (t, e); rw [hm1]
    exact liftDeckHom_eq_of_homotopy hp H' L' hL' hL'0 hL'1
  have hsetoid_t : ∀ t : unitInterval,
      liftFactorSetoid hp (H_t t) (L_t t) (hLt t) = liftFactorSetoid hp f₀ F₀ hF₀ := fun t ↦ by
    ext a b; simp only [liftFactorSetoid_iff, liftPermHom_apply, ← hdeck_t t]
  obtain ⟨δ, hδ_pos, hδ_gap⟩ :=
    UnorderedConfigurationSpace.exists_pos_le_dist_of_ne_mem_support H.toContinuousMap
  let ℱ : Set (unitInterval × X) :=
    {q : unitInterval × X | q.2 ∈ UnorderedConfigurationSpace.fixedPoints (H_t q.1)}
  have hℱ_closed : IsClosed ℱ := isClosed_homotopyFixedPoints H.toContinuousMap
  have hlocal_ℱ : ∀ q₀ ∈ ℱ, ∃ (V : Set (unitInterval × X)) (a₀ : π × I),
      IsOpen V ∧ q₀ ∈ V ∧
        ∀ q ∈ V ∩ ℱ, q.2 ∈ projectedFixedPoints p (L_t q.1) a₀.1 a₀.2 := by
    rintro ⟨t₀, x₀⟩ hq₀
    obtain ⟨α₀, i₀, e₀, he₀_fix, rfl⟩ :=
      exists_mem_projectedFixedPoints_of_mem_fixedPoints hp (hLt t₀) hq₀
    obtain ⟨φ, he₀_src, hp_eq⟩ := hp.isCoveringMap.isLocalHomeomorph e₀
    have hx₀_tgt : p e₀ ∈ φ.target := by rw [hp_eq]; exact φ.map_source he₀_src
    let Dom : Set (unitInterval × X) := univ ×ˢ φ.target
    have hDom_o : IsOpen Dom := isOpen_univ.prod φ.open_target
    let ψ : ↥Dom → E := fun q ↦ α₀ • L (q.val.1, φ.symm q.val.2) i₀
    have hψ_cont : Continuous ψ := (continuous_const_smul α₀).comp <|
      (CoveringOrbitConfigurationSpace.continuous_eval i₀).comp <| L.continuous.comp
        ((continuous_fst.comp continuous_subtypeVal).prodMk
          (φ.continuousOn_symm.comp_continuous (continuous_snd.comp continuous_subtypeVal)
            fun q ↦ q.property.2))
    let V_sub : Set ↥Dom := {q | ψ q ∈ φ.source ∧ dist (p (ψ q)) q.val.2 < δ / 2}
    have hV_o : IsOpen V_sub := (φ.open_source.preimage hψ_cont).inter
      (isOpen_lt (Continuous.dist (hp.continuous.comp hψ_cont)
        (continuous_snd.comp continuous_subtypeVal)) continuous_const)
    have hψ_0 : ψ ⟨(t₀, p e₀), trivial, hx₀_tgt⟩ = e₀ := by
      have hsymm : φ.symm (p e₀) = e₀ := by rw [hp_eq]; exact φ.left_inv he₀_src
      dsimp only [ψ]; rw [hsymm]; exact he₀_fix
    refine ⟨Subtype.val '' V_sub, (α₀, i₀), hDom_o.isOpenMap_subtypeVal _ hV_o,
      ⟨⟨(t₀, p e₀), trivial, hx₀_tgt⟩,
        ⟨by rwa [hψ_0], by simpa [hψ_0] using half_pos hδ_pos⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨⟨⟨t, x⟩, _, hx_tgt⟩, ⟨hψ_src, hψ_dist⟩, rfl⟩, htx_ℱ⟩
    let e : E := φ.symm x
    have he_src : e ∈ φ.source := φ.map_target hx_tgt
    have hpe : p e = x := by rw [hp_eq]; exact φ.right_inv hx_tgt
    have hpψ_mem : p (α₀ • L (t, e) i₀) ∈ (H.toContinuousMap (t, x)).support := by
      have hsupp : (H.toContinuousMap (t, x)).support = Set.range (p ∘ L (t, e)) := by
        change (H_t t x).support = _
        rw [← hpe, ← Function.comp_apply (f := H_t t), ← hLt t, Function.comp_apply, support_proj]
        rfl
      rw [hsupp]; exact ⟨i₀, (hp.map_smul α₀).symm⟩
    have hpψ_eq : p (α₀ • L (t, e) i₀) = x := by
      by_contra hne; linarith [hδ_gap (t, x) _ hpψ_mem x htx_ℱ hne]
    exact ⟨e, φ.injOn hψ_src he_src (by rw [← hp_eq, hpψ_eq, ← hpe, hp_eq]), hpe⟩
  have hidx_eq : ∀ a : π × I,
      multivaluedFixedPointIndex f₀ (projectedFixedPoints p F₀ a.1 a.2) =
        multivaluedFixedPointIndex f₁ (projectedFixedPoints p (L_t 1) a.1 a.2) := fun a ↦ by
    let K : unitInterval → Set X := fun t ↦ projectedFixedPoints p (L_t t) a.1 a.2
    have hK_closed : IsClosed {q : unitInterval × X | q.2 ∈ K q.1} := by
      rw [← isOpen_compl_iff]
      refine isOpen_iff_forall_mem_open.mpr fun q₀ hq₀ ↦ ?_
      by_cases hq₀F : q₀ ∈ ℱ
      · obtain ⟨V, a₀, hV_o, hq₀V, hVF⟩ := hlocal_ℱ q₀ hq₀F
        have hnot_rel : ¬ (liftFactorSetoid hp f₀ F₀ hF₀).r a₀ a := fun hr ↦ hq₀ <| by
          have hr_t : (liftFactorSetoid hp (H_t q₀.1) (L_t q₀.1) (hLt q₀.1)).r a₀ a :=
            (hsetoid_t q₀.1).symm ▸ hr
          change q₀.2 ∈ projectedFixedPoints p (L_t q₀.1) a.1 a.2
          rw [← projectedFixedPoints_eq_of_liftFactorSetoid hp (H_t q₀.1) (L_t q₀.1)
            (hLt q₀.1) hr_t]
          exact hVF q₀ ⟨hq₀V, hq₀F⟩
        refine ⟨V, fun q hqV hqK ↦ hnot_rel ?_, hV_o, hq₀V⟩
        have hqF : q ∈ ℱ :=
          projectedFixedPoints_subset_fixedPoints (fun g _ ↦ hp.map_smul g) (hLt q.1) a.1 a.2 hqK
        have hr_t := liftFactorSetoid_of_nonempty_inter_projectedFixedPoints hp (H_t q.1)
          (L_t q.1) (hLt q.1) ⟨q.2, hVF q ⟨hqV, hqF⟩, hqK⟩
        exact hsetoid_t q.1 ▸ hr_t
      · exact ⟨ℱᶜ, fun q hqnot hqK ↦ hqnot (projectedFixedPoints_subset_fixedPoints
          (fun g _ ↦ hp.map_smul g) (hLt q.1) a.1 a.2 hqK), hℱ_closed.isOpen_compl, hq₀F⟩
    have hD_closed : IsClosed {q : unitInterval × X | q.2 ∈
        UnorderedConfigurationSpace.fixedPoints (H_t q.1) \ K q.1} := by
      rw [← isOpen_compl_iff]
      refine isOpen_iff_forall_mem_open.mpr fun q₀ hq₀ ↦ ?_
      by_cases hq₀F : q₀ ∈ ℱ
      · have hq₀K : q₀.2 ∈ K q₀.1 := by by_contra hnk; exact hq₀ ⟨hq₀F, hnk⟩
        obtain ⟨V, a₀, hV_o, hq₀V, hVF⟩ := hlocal_ℱ q₀ hq₀F
        have hrel : (liftFactorSetoid hp f₀ F₀ hF₀).r a₀ a := by
          have hr_t := liftFactorSetoid_of_nonempty_inter_projectedFixedPoints hp (H_t q₀.1)
            (L_t q₀.1) (hLt q₀.1) ⟨q₀.2, hVF q₀ ⟨hq₀V, hq₀F⟩, hq₀K⟩
          exact hsetoid_t q₀.1 ▸ hr_t
        refine ⟨V, fun q hqV ⟨hqF, hqnk⟩ ↦ hqnk ?_, hV_o, hq₀V⟩
        have hr_t : (liftFactorSetoid hp (H_t q.1) (L_t q.1) (hLt q.1)).r a₀ a :=
          (hsetoid_t q.1).symm ▸ hrel
        change q.2 ∈ projectedFixedPoints p (L_t q.1) a.1 a.2
        rw [← projectedFixedPoints_eq_of_liftFactorSetoid hp (H_t q.1) (L_t q.1) (hLt q.1) hr_t]
        exact hVF q ⟨hqV, hqF⟩
      · exact ⟨ℱᶜ, fun _ hqnot h ↦ hqnot h.1, hℱ_closed.isOpen_compl, hq₀F⟩
    have hhom := multivaluedFixedPointIndex_homotopy_slice H.toContinuousMap K
      (fun t ↦ projectedFixedPoints_subset_fixedPoints (fun g _ ↦ hp.map_smul g) (hLt t) a.1 a.2)
      hK_closed.isCompact hD_closed.isCompact 0 1
    have hH0 : H_t 0 = f₀ := ContinuousMap.ext fun x ↦ H.apply_zero x
    have hH1 : H_t 1 = f₁ := ContinuousMap.ext fun x ↦ H.apply_one x
    have hL0_eq : L_t 0 = F₀ := ContinuousMap.ext hL0
    simpa only [H_t, K, hH0, hH1, hL0_eq] using hhom
  have hH1 : H_t 1 = f₁ := ContinuousMap.ext fun x ↦ H.apply_one x
  have hL₁ : proj ∘ L_t 1 = f₁ ∘ p :=
    (hLt 1).trans (congrArg (fun g : C(X, UnorderedConfigurationSpace X I) ↦ ⇑g ∘ p) hH1)
  have hsetoid1 : ∀ a b : π × I, (liftFactorSetoid hp f₀ F₀ hF₀).r a b ↔
      (liftFactorSetoid hp f₁ (L_t 1) hL₁).r a b := fun a b ↦ by
    rw [← Setoid.ext_iff.mp (hsetoid_t 1) a b,
      ← liftFactorActionRel_iff_liftFactorSetoid, ← liftFactorActionRel_iff_liftFactorSetoid]
  let eqQ : Quotient (liftFactorSetoid hp f₀ F₀ hF₀) ≃
      Quotient (liftFactorSetoid hp f₁ (L_t 1) hL₁) :=
    Quotient.congr (Equiv.refl (π × I)) hsetoid1
  have heq_N : multivaluedNielsenNumber hp f₀ F₀ hF₀ =
      multivaluedNielsenNumber hp f₁ (L_t 1) hL₁ := by
    refine Nat.card_congr (Equiv.subtypeEquiv eqQ fun c ↦ ?_)
    induction c using Quotient.inductionOn with | h a => ?_
    change multivaluedFixedPointIndex f₀ (projectedFixedPoints p F₀ a.1 a.2) ≠ 0 ↔
      multivaluedFixedPointIndex f₁ (projectedFixedPoints p (L_t 1) a.1 a.2) ≠ 0
    rw [hidx_eq a]
  exact heq_N.trans (multivaluedNielsenNumber_eq_of_lifts hp f₁ (L_t 1) F₁ hL₁ hF₁)

end ReidemeisterAndNielsen

/-! ### 5. Staecker Orbit Submaps, Irreducibility, and Additivity -/

section StaeckerDecomposition

variable {E : Type u} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  {X : Type v} [TopologicalSpace X] [T2Space X]
  {p : E → X} {I : Type w} [Finite I] {π : Type*} [Group π] [MulAction π E]

/-- Index subtype `{i : I // Quotient.mk (permOrbitSetoid hp f F hF) i = O}` of a `σ`-orbit `O`. -/
def orbitIndex (hp : IsQuotientCoveringMap p π) (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) : Type w :=
  {i : I // Quotient.mk (permOrbitSetoid hp f F hF) i = O}

theorem orbitIndex_def (hp : IsQuotientCoveringMap p π) (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    orbitIndex hp f F hF O = {i : I // Quotient.mk (permOrbitSetoid hp f F hF) i = O} := rfl

instance instFiniteOrbitIndex (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) : Finite (orbitIndex hp f F hF O) :=
  Subtype.finite

instance instNonemptyOrbitIndex (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) : Nonempty (orbitIndex hp f F hF O) := by
  induction O using Quotient.inductionOn with | h i => exact ⟨⟨i, rfl⟩⟩

/-- Restricted orbit lift `F_O : C(E, CoveringOrbitConfigurationSpace p (orbitIndex ... O))`. -/
def orbitLift (hp : IsQuotientCoveringMap p π) (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    C(E, CoveringOrbitConfigurationSpace p (orbitIndex hp f F hF O)) :=
  ⟨fun e ↦ ⟨fun i ↦ F e i.val, (F e).injective_comp.comp Subtype.val_injective⟩,
    CoveringOrbitConfigurationSpace.continuous_iff.mpr fun i ↦
      (CoveringOrbitConfigurationSpace.continuous_eval i.val).comp F.continuous⟩

@[simp, grind =]
theorem orbitLift_apply (hp : IsQuotientCoveringMap p π) (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) (e : E) (i : orbitIndex hp f F hF O) :
    orbitLift hp f F hF O e i = F e i.val := rfl

private lemma proj_orbitLift_smul (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) (γ : π) (e : E) :
    (orbitLift hp f F hF O (γ • e)).proj = (orbitLift hp f F hF O e).proj := by
  let σ : Equiv.Perm (orbitIndex hp f F hF O) :=
    { toFun := fun i ↦ ⟨liftPermHom hp f F hF γ i.val,
        (Quotient.sound ((permOrbitSetoid_iff hp f F hF _ _).mpr ⟨γ, rfl⟩)).trans i.property⟩
      invFun := fun i ↦ ⟨(liftPermHom hp f F hF γ)⁻¹ i.val,
        (Quotient.sound ((permOrbitSetoid_iff hp f F hF _ _).mpr ⟨γ⁻¹, by simp⟩)).trans i.property⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun i ↦ Subtype.ext (by simp) }
  let w : TauCeti.WreathProduct π (orbitIndex hp f F hF O) :=
    ⟨fun i ↦ (liftDeckHom hp f F hF γ).left i.val, σ⟩
  have hsmul : orbitLift hp f F hF O (γ • e) =
      @HSMul.hSMul _ _ _
        (@instHSMul _ _ (wreathMulAction (I := orbitIndex hp f F hF O)
          (fun g _ ↦ hp.map_smul g)).toSMul) w (orbitLift hp f F hF O e) := by
    ext i; exact liftDeckHom_apply_eval hp f F hF γ e i.val
  rw [hsmul, proj_wreathSMul]

/-- Descended continuous orbit submap `f_O : C(X, UnorderedConfigurationSpace X (orbitIndex ... O))`
associated to a `σ`-orbit `O`. -/
noncomputable def orbitSubmap (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    C(X, UnorderedConfigurationSpace X (orbitIndex hp f F hF O)) :=
  let g : C(E, UnorderedConfigurationSpace X (orbitIndex hp f F hF O)) :=
    ⟨proj ∘ orbitLift hp f F hF O,
      (CoveringOrbitConfigurationSpace.continuous_proj hp.continuous).comp
        (orbitLift hp f F hF O).continuous⟩
  ⟨fun x ↦ g (hp.surjective x).choose,
    hp.toIsQuotientMap.continuous_iff.mpr <| by
      have hcomp : (fun x ↦ g (hp.surjective x).choose) ∘ p = g := funext fun e ↦ by
        obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.mp (hp.surjective (p e)).choose_spec
        exact (congrArg g hγ.symm).trans (proj_orbitLift_smul hp f F hF O γ e)
      rw [hcomp]; exact g.continuous⟩

theorem orbitSubmap_def (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    orbitSubmap hp f F hF O =
      ⟨fun x ↦ (orbitLift hp f F hF O (hp.surjective x).choose).proj,
        (orbitSubmap hp f F hF O).continuous⟩ := rfl

/-- `orbitLift hp f F hF O` lifts `orbitSubmap hp f F hF O` along `p`. -/
theorem orbitLift_proj (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    proj ∘ orbitLift hp f F hF O = orbitSubmap hp f F hF O ∘ p := funext fun e ↦ by
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.mp (hp.surjective (p e)).choose_spec
  change (orbitLift hp f F hF O e).proj = (orbitLift hp f F hF O (hp.surjective (p e)).choose).proj
  rw [← hγ, proj_orbitLift_smul]

theorem support_orbitSubmap_comp (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) (e : E) :
    (orbitSubmap hp f F hF O (p e)).support =
      Set.range fun i : orbitIndex hp f F hF O ↦ p (F e i.val) := by
  have h1 := congrArg UnorderedConfigurationSpace.support
    (congrFun (orbitLift_proj hp f F hF O) e).symm
  rw [Function.comp_apply, Function.comp_apply, support_proj] at h1
  exact h1

/-- Every `orbitSubmap hp f F hF O` is a continuous submap of `f`. -/
theorem isSubmap_orbitSubmap (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    UnorderedConfigurationSpace.IsSubmap (orbitSubmap hp f F hF O) f := fun x ↦ by
  obtain ⟨e, rfl⟩ := hp.surjective x
  rw [support_orbitSubmap_comp]
  have hsupp : (f (p e)).support = Set.range (p ∘ F e) := by
    rw [← Function.comp_apply (f := f), ← hF, Function.comp_apply, support_proj]
  rw [hsupp]; rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩

/-- Pointwise support partition `(f x).support = ⋃ O, (orbitSubmap hp f F hF O x).support`. -/
theorem iUnion_support_orbitSubmap (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) (x : X) :
    (⋃ O, (orbitSubmap hp f F hF O x).support) = (f x).support := by
  refine Subset.antisymm (iUnion_subset fun O ↦ isSubmap_orbitSubmap hp f F hF O x) ?_
  obtain ⟨e, rfl⟩ := hp.surjective x
  have hsupp : (f (p e)).support = Set.range (p ∘ F e) := by
    rw [← Function.comp_apply (f := f), ← hF, Function.comp_apply, support_proj]
  rw [hsupp]; rintro _ ⟨i, rfl⟩
  exact mem_iUnion.mpr ⟨Quotient.mk _ i, (support_orbitSubmap_comp hp f F hF _ e).symm ▸
    ⟨⟨i, rfl⟩, rfl⟩⟩

/-- Pairwise disjointness of `(orbitSubmap hp f F hF O x).support` across distinct `σ`-orbits. -/
theorem pairwise_disjoint_support_orbitSubmap (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {O₁ O₂ : Quotient (permOrbitSetoid hp f F hF)} (hne : O₁ ≠ O₂) (x : X) :
    Disjoint (orbitSubmap hp f F hF O₁ x).support (orbitSubmap hp f F hF O₂ x).support := by
  obtain ⟨e, rfl⟩ := hp.surjective x
  rw [support_orbitSubmap_comp, support_orbitSubmap_comp]
  refine disjoint_left.mpr ?_
  rintro _ ⟨i₁, rfl⟩ ⟨i₂, hEq⟩
  exact hne (i₁.property.symm.trans (((F e).injective_comp hEq.symm) ▸ i₂.property))

/-- Fixed-point partition `fixedPoints f = ⋃ O, fixedPoints (orbitSubmap hp f F hF O)`. -/
theorem iUnion_fixedPoints_orbitSubmap (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    (⋃ O, UnorderedConfigurationSpace.fixedPoints (orbitSubmap hp f F hF O)) =
      UnorderedConfigurationSpace.fixedPoints f := by
  ext x; simp [← iUnion_support_orbitSubmap hp f F hF x]

theorem pairwise_disjoint_fixedPoints_orbitSubmap (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    {O₁ O₂ : Quotient (permOrbitSetoid hp f F hF)} (hne : O₁ ≠ O₂) :
    Disjoint (UnorderedConfigurationSpace.fixedPoints (orbitSubmap hp f F hF O₁))
      (UnorderedConfigurationSpace.fixedPoints (orbitSubmap hp f F hF O₂)) :=
  disjoint_left.mpr fun x hx₁ hx₂ ↦
    disjoint_left.mp (pairwise_disjoint_support_orbitSubmap hp f F hF hne x) hx₁ hx₂

/-- **Irreducibility of `σ`-orbit submaps**: over a locally path-connected simply connected cover
`E`, every `orbitSubmap hp f F hF O` is irreducible. -/
theorem isIrreducibleMap_orbitSubmap [LocallyPathConnectedSpace E] [SimplyConnectedSpace E]
    (hp : IsQuotientCoveringMap p π) (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    UnorderedConfigurationSpace.IsIrreducibleMap (orbitSubmap hp f F hF O) := by
  refine ⟨inferInstance, fun K _ _ hcard g hsub ↦ ?_⟩
  obtain ⟨G, hG⟩ := CoveringOrbitConfigurationSpace.exists_lift_of_continuousMap hp
    (g.comp ⟨p, hp.continuous⟩)
  let IO := orbitIndex hp f F hF O
  have hex_idx : ∀ (e : E) (k : K), ∃ i : IO, p (G e k) = p (F e i.val) := fun e k ↦ by
    have hmem : p (G e k) ∈ (g (p e)).support := by
      have hs : (g (p e)).support = Set.range (p ∘ G e) := by
        simpa only [Function.comp_apply, ContinuousMap.coe_comp, ContinuousMap.coe_mk,
          support_proj] using congrArg UnorderedConfigurationSpace.support (congrFun hG e).symm
      rw [hs]; exact ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := (support_orbitSubmap_comp hp f F hF O e) ▸ hsub (p e) hmem
    exact ⟨i, hi.symm⟩
  choose idx hidx using hex_idx
  have hidx_loc : ∀ k : K, IsLocallyConstant (fun e : E ↦ idx e k) := fun k ↦ by
    rw [IsLocallyConstant.iff_eventually_eq]; intro e₀
    let i₀ : IO := idx e₀ k
    let S : Set E := ⋂ i : {i : IO // i ≠ i₀}, {e : E | p (G e k) ≠ p (F e i.val.val)}
    have hS_o : IsOpen S := isOpen_iInter_of_finite fun i ↦
      isOpen_ne_fun
        (hp.continuous.comp ((CoveringOrbitConfigurationSpace.continuous_eval k).comp
            G.continuous_toFun))
        (hp.continuous.comp ((CoveringOrbitConfigurationSpace.continuous_eval i.val.val).comp
            F.continuous_toFun))
    have he₀S : e₀ ∈ S := mem_iInter.mpr fun i hEq ↦
      i.property (Subtype.ext ((F e₀).injective_comp (hEq.symm.trans (hidx e₀ k))))
    refine Filter.eventually_of_mem (hS_o.mem_nhds he₀S) fun e heS ↦ ?_
    by_contra hne
    exact mem_iInter.mp heS ⟨idx e k, hne⟩ (hidx e k)
  let e₀ : E := Classical.arbitrary E
  let τ : K → IO := fun k ↦ idx e₀ k
  have hτ_eq : ∀ (e : E) (k : K), p (G e k) = p (F e (τ k).val) := fun e k ↦ by
    have hc : idx e k = τ k := (hidx_loc k).apply_eq_of_preconnectedSpace e e₀
    rw [← hc]; exact hidx e k
  have hτ_inj : Function.Injective τ := fun k₁ k₂ hk ↦
    (G e₀).injective_comp ((hτ_eq e₀ k₁).trans ((congrArg (fun i : IO ↦ p (F e₀ i.val)) hk).trans
      (hτ_eq e₀ k₂).symm))
  have hτ_surj : Function.Surjective τ := fun i ↦ by
    let k₀ : K := Classical.arbitrary K
    have hrel : (permOrbitSetoid hp f F hF).r i.val (τ k₀).val :=
      Quotient.exact (i.property.trans (τ k₀).property.symm)
    obtain ⟨γ, hγ⟩ := (permOrbitSetoid_iff hp f F hF i.val (τ k₀).val).mp hrel
    let k' : K := liftPermHom hp g G hG γ k₀
    refine ⟨k', Subtype.ext ?_⟩
    have hp1 : p (F (γ • e₀) (τ k').val) = p (F (γ • e₀) i.val) := by
      calc p (F (γ • e₀) (τ k').val) = p (G (γ • e₀) k') := (hτ_eq (γ • e₀) k').symm
        _ = p (G e₀ k₀) := by
          rw [liftPermHom_apply_eval hp g G hG γ e₀ k', hp.map_smul]; simp [k']
        _ = p (F e₀ (τ k₀).val) := hτ_eq e₀ k₀
        _ = p (F (γ • e₀) i.val) := by
          rw [liftPermHom_apply_eval hp f F hF γ e₀ i.val, hp.map_smul]; simp [← hγ]
    exact (F (γ • e₀)).injective_comp hp1
  exact Nat.lt_irrefl _
    ((Nat.card_congr (Equiv.ofBijective τ ⟨hτ_inj, hτ_surj⟩)).symm.trans_lt hcard)

/-- Canonical equivalence between the sigma-type of orbit lift-factor quotients and
`Quotient (liftFactorSetoid hp f F hF)`. -/
@[no_expose] noncomputable def orbitLiftFactorSigmaEquiv (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    (Σ O : Quotient (permOrbitSetoid hp f F hF),
      Quotient (liftFactorSetoid hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
        (orbitLift_proj hp f F hF O))) ≃
      Quotient (liftFactorSetoid hp f F hF) := by
  have hrel : ∀ (O : Quotient (permOrbitSetoid hp f F hF))
      (a b : π × orbitIndex hp f F hF O),
      (liftFactorSetoid hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
        (orbitLift_proj hp f F hF O)).r a b ↔
        (liftFactorSetoid hp f F hF).r (a.1, a.2.val) (b.1, b.2.val) := fun O a b ↦ by
    rw [← liftFactorActionRel_iff_liftFactorSetoid, ← liftFactorActionRel_iff_liftFactorSetoid]
    rfl
  refine Equiv.ofBijective
    (fun s ↦ Quotient.liftOn s.2 (fun a ↦ Quotient.mk (liftFactorSetoid hp f F hF) (a.1, a.2.val))
      fun a b hab ↦ Quotient.sound ((hrel s.1 a b).mp hab))
    ⟨fun ⟨O₁, c₁⟩ ⟨O₂, c₂⟩ hEq ↦ ?_, fun q ↦ ?_⟩
  · induction c₁ using Quotient.inductionOn with | h a₁ => ?_
    induction c₂ using Quotient.inductionOn with | h a₂ => ?_
    have hr : (liftFactorSetoid hp f F hF).r (a₁.1, a₁.2.val) (a₂.1, a₂.2.val) := Quotient.exact hEq
    obtain ⟨γ, hγ, _⟩ := (liftFactorSetoid_iff hp f F hF _ _).mp hr
    have hO : O₁ = O₂ := a₁.2.property.symm.trans
      ((Quotient.sound ((permOrbitSetoid_iff hp f F hF _ _).mpr ⟨γ, hγ⟩)).trans a₂.2.property)
    subst hO
    exact congrArg (Sigma.mk O₁) (Quotient.sound ((hrel O₁ a₁ a₂).mpr hr))
  · induction q using Quotient.inductionOn with | h ai => ?_
    exact ⟨⟨Quotient.mk _ ai.2, Quotient.mk _ (ai.1, ⟨ai.2, rfl⟩)⟩, rfl⟩

@[simp]
theorem fixedPointClass_orbitLiftFactorSigmaEquiv (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p)
    (s : Σ O : Quotient (permOrbitSetoid hp f F hF),
      Quotient (liftFactorSetoid hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
        (orbitLift_proj hp f F hF O))) :
    fixedPointClass hp f F hF (orbitLiftFactorSigmaEquiv hp f F hF s) =
      fixedPointClass hp (orbitSubmap hp f F hF s.1) (orbitLift hp f F hF s.1)
        (orbitLift_proj hp f F hF s.1) s.2 := by
  rcases s with ⟨O, c⟩
  induction c using Quotient.inductionOn with | h a => rfl

end StaeckerDecomposition

section StaeckerAdditivity

variable {E : Type u} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  {X : Type v} [MetricSpace X]
  {p : E → X} {I : Type w} [Finite I] {π : Type*} [Group π] [MulAction π E]

private lemma enatCard_sigma_fin {r : ℕ} (γ : Fin r → Type*) :
    ENat.card (Σ k : Fin r, γ k) = ∑ k : Fin r, ENat.card (γ k) := by
  induction r with
  | zero => simp [ENat.card_eq_zero_iff_empty]
  | succ r ih =>
    let s : (Σ k : Fin (r + 1), γ k) ≃ γ 0 ⊕ (Σ k : Fin r, γ k.succ) :=
      { toFun := fun ⟨k, x⟩ ↦ match k with
          | ⟨0, _⟩ => Sum.inl x
          | ⟨j + 1, hj⟩ => Sum.inr ⟨⟨j, Nat.succ_lt_succ_iff.mp hj⟩, x⟩
        invFun := Sum.elim (fun x ↦ ⟨0, x⟩) (fun ⟨j, y⟩ ↦ ⟨j.succ, y⟩)
        left_inv := fun ⟨⟨k, _⟩, _⟩ ↦ by cases k <;> rfl
        right_inv := fun z ↦ by rcases z with _ | ⟨_, _⟩ <;> rfl }
    rw [ENat.card_congr s, ENat.card_sum, ih (fun j ↦ γ j.succ), Fin.sum_univ_succ]

private lemma enatCard_sigma_of_finite {α : Type*} [Finite α] (β : α → Type*) :
    ENat.card (Σ a : α, β a) = ∑ᶠ a : α, ENat.card (β a) := by
  let e : Fin (Nat.card α) ≃ α := (Finite.equivFin α).symm
  rw [← ENat.card_congr (Equiv.sigmaCongrLeft e), enatCard_sigma_fin, ← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv e (f := fun a : α ↦ ENat.card (β a))

/-- **Orbit additivity of `multivaluedReidemeisterNumber` (`R(f) = ∑ᶠ O, R(f_O)`)**. -/
theorem multivaluedReidemeisterNumber_eq_finsum_orbitSubmap (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    multivaluedReidemeisterNumber hp f F hF =
      ∑ᶠ O : Quotient (permOrbitSetoid hp f F hF),
        multivaluedReidemeisterNumber hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
          (orbitLift_proj hp f F hF O) := by
  have _ : Finite (Quotient (permOrbitSetoid hp f F hF)) := Quotient.finite _
  rw [multivaluedReidemeisterNumber_def,
    ← ENat.card_congr (orbitLiftFactorSigmaEquiv hp f F hF), enatCard_sigma_of_finite]
  rfl

variable [CompactSpace X]

/-- **Orbit additivity of `multivaluedNielsenNumber` (`N(f) = ∑ᶠ O, N(f_O)`)**. -/
theorem multivaluedNielsenNumber_eq_finsum_orbitSubmap (hp : IsQuotientCoveringMap p π)
    (f : C(X, UnorderedConfigurationSpace X I))
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (hF : proj ∘ F = f ∘ p) :
    multivaluedNielsenNumber hp f F hF =
      ∑ᶠ O : Quotient (permOrbitSetoid hp f F hF),
        multivaluedNielsenNumber hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
          (orbitLift_proj hp f F hF O) := by
  classical
  have _ : Finite (Quotient (permOrbitSetoid hp f F hF)) := Quotient.finite _
  cases nonempty_fintype (Quotient (permOrbitSetoid hp f F hF))
  let P_orb (O : Quotient (permOrbitSetoid hp f F hF))
      (c : Quotient (liftFactorSetoid hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
        (orbitLift_proj hp f F hF O))) : Prop :=
    multivaluedFixedPointIndex (orbitSubmap hp f F hF O)
      (fixedPointClass hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
        (orbitLift_proj hp f F hF O) c) ≠ 0
  have _ : ∀ O, Finite {c // P_orb O c} := fun O ↦ finite_essentialFixedPointClass hp _ _ _
  have _ : ∀ O, Fintype {c // P_orb O c} := fun _ ↦ Fintype.ofFinite _
  let e_sig : (Σ O, {c // P_orb O c}) ≃ {s : Σ O, _ // P_orb s.1 s.2} :=
    { toFun := fun ⟨O, ⟨c, hc⟩⟩ ↦ ⟨⟨O, c⟩, hc⟩
      invFun := fun ⟨⟨O, c⟩, hc⟩ ↦ ⟨O, ⟨c, hc⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let e_tot : (Σ O, {c // P_orb O c}) ≃
      {c // multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0} :=
    e_sig.trans <| Equiv.subtypeEquiv (orbitLiftFactorSigmaEquiv hp f F hF) fun s ↦ by
      dsimp only [P_orb]
      rw [fixedPointClass_orbitLiftFactorSigmaEquiv]
      have hiso := isIsolatedFixedPointSubset_fixedPointClass hp (orbitSubmap hp f F hF s.1)
        (orbitLift hp f F hF s.1) (orbitLift_proj hp f F hF s.1) s.2
      rw [(multivaluedFixedPointIndex_eq_of_isSubmap (isSubmap_orbitSubmap hp f F hF s.1) hiso).2]
  rw [multivaluedNielsenNumber_def, ← Nat.card_congr e_tot, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  rw [multivaluedNielsenNumber_def, Nat.card_eq_fintype_card]

end StaeckerAdditivity

/-! ### 6. Domain-Authentic Witness on `AddCircle (1 : ℝ)` -/

section AddCircleWitness

/-- `AddCircle (1 : ℝ)` is a metrizable absolute neighborhood retract. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_addCircle_one :
    IsAbsoluteNeighborhoodRetractForMetrizable (AddCircle (1 : ℝ)) := by
  let _ := CoveringOrbitConfigurationSpace.intAddCircleMulAction
  let hp := isQuotientCoveringMap_addCircle_coe
  exact (hp.isCoveringMap.isAbsoluteNeighborhoodRetractForMetrizable_iff_of_surjective
    hp.surjective).mp
      (isAbsoluteRetractForMetrizable_of_normedSpace ℝ).isAbsoluteNeighborhoodRetractForMetrizable

/-- Concrete domain-authentic 2-valued witness on `AddCircle (1 : ℝ)`: the antipodal 2-braid map
descended from `x ↦ ![x / 2, (x + 1) / 2]` is irreducible, has singleton fixed-point set `{0}` of
Schirmer fixed-point index `1`, and has `multivaluedReidemeisterNumber = 1` and
`multivaluedNielsenNumber = 1`. -/
theorem exists_addCircle_fin2_multivaluedNielsen_witness :
    let _ := CoveringOrbitConfigurationSpace.intAddCircleMulAction
    let p : ℝ → AddCircle (1 : ℝ) := (↑)
    let hp := isQuotientCoveringMap_addCircle_coe
    ∃ (f₁ : C(AddCircle (1 : ℝ), UnorderedConfigurationSpace (AddCircle (1 : ℝ)) (Fin 2)))
      (F₁ : C(ℝ, CoveringOrbitConfigurationSpace p (Fin 2)))
      (hF₁ : proj ∘ F₁ = f₁ ∘ p),
      (∀ x : ℝ, (F₁ x : Fin 2 → ℝ) = ![x / 2, (x + 1) / 2]) ∧
      UnorderedConfigurationSpace.IsIrreducibleMap f₁ ∧
      UnorderedConfigurationSpace.fixedPoints f₁ = {(0 : AddCircle (1 : ℝ))} ∧
      multivaluedFixedPointIndex f₁ (UnorderedConfigurationSpace.fixedPoints f₁) = 1 ∧
      multivaluedReidemeisterNumber hp f₁ F₁ hF₁ = 1 ∧
      multivaluedNielsenNumber hp f₁ F₁ hF₁ = 1 := by
  let _ := CoveringOrbitConfigurationSpace.intAddCircleMulAction
  let p : ℝ → AddCircle (1 : ℝ) := (↑)
  let hp := isQuotientCoveringMap_addCircle_coe
  obtain ⟨_, f₁, _, F₁, _, hF₁, _, hF₁_eval, _, _, _, _, _, horb₁_card, _, _, hcard₁⟩ :=
    exists_addCircle_fin2_orbitCovering_lifts
  have hsubOrb : Subsingleton (Quotient (permOrbitSetoid hp f₁ F₁ hF₁)) :=
    (Nat.card_eq_one_iff_unique.mp horb₁_card).1
  let O₀ : Quotient (permOrbitSetoid hp f₁ F₁ hF₁) := Quotient.mk _ 0
  have hirr_O₀ : UnorderedConfigurationSpace.IsIrreducibleMap (orbitSubmap hp f₁ F₁ hF₁ O₀) :=
    isIrreducibleMap_orbitSubmap hp f₁ F₁ hF₁ O₀
  have hirr_f₁ : UnorderedConfigurationSpace.IsIrreducibleMap f₁ := by
    have heq_supp : ∀ x, (orbitSubmap hp f₁ F₁ hF₁ O₀ x).support = (f₁ x).support := fun x ↦ by
      rw [← iUnion_support_orbitSubmap hp f₁ F₁ hF₁ x]
      refine Subset.antisymm
        (subset_iUnion (fun O ↦ (orbitSubmap hp f₁ F₁ hF₁ O x).support) O₀)
        (iUnion_subset fun O ↦ ?_)
      rw [Subsingleton.elim O O₀]
    have hcard_O₀ : Nat.card (orbitIndex hp f₁ F₁ hF₁ O₀) = Nat.card (Fin 2) := by
      have heq : Function.Bijective (Subtype.val : orbitIndex hp f₁ F₁ hF₁ O₀ → Fin 2) :=
        ⟨Subtype.val_injective, fun i ↦ ⟨⟨i, Subsingleton.elim _ _⟩, rfl⟩⟩
      exact Nat.card_congr (Equiv.ofBijective _ heq)
    refine ⟨inferInstance, fun K _ _ hcard g hsub ↦ hirr_O₀.2 K (hcard_O₀.symm ▸ hcard) g ?_⟩
    exact fun x ↦ (hsub x).trans (heq_supp x).symm.subset
  have hF₁_0 : ∀ x : ℝ, F₁ x 0 = x / 2 := fun x ↦ by simpa using congrFun (hF₁_eval x) 0
  have hfix_lift : {x : ℝ | liftFactorMap F₁ (1 : Multiplicative ℤ) 0 x = x} = {0} := by
    ext x; change (1 : Multiplicative ℤ) • F₁ x 0 = x ↔ x = 0
    rw [one_smul, hF₁_0 x]
    exact ⟨fun h ↦ by linarith, fun h ↦ by subst h; norm_num⟩
  obtain ⟨huniqQ⟩ := ENat.card_eq_one_iff_unique.mp hcard₁
  have hsubQ : Subsingleton (Quotient (liftFactorSetoid hp f₁ F₁ hF₁)) := inferInstance
  let c₀ : Quotient (liftFactorSetoid hp f₁ F₁ hF₁) := Quotient.mk _ (1, 0)
  have hclass_eq_fix : fixedPointClass hp f₁ F₁ hF₁ c₀ =
      UnorderedConfigurationSpace.fixedPoints f₁ := by
    rw [← iUnion_fixedPointClass hp f₁ F₁ hF₁]
    refine Subset.antisymm (subset_iUnion (fixedPointClass hp f₁ F₁ hF₁) c₀)
      (iUnion_subset fun c ↦ ?_)
    rw [Subsingleton.elim c c₀]
  have hfix_f₁ : UnorderedConfigurationSpace.fixedPoints f₁ = {(0 : AddCircle (1 : ℝ))} := by
    rw [← hclass_eq_fix, fixedPointClass_mk, projectedFixedPoints_def, hfix_lift, image_singleton]
    rfl
  have hidx_ball : anrFixedPointIndex (liftFactorMap F₁ (1 : Multiplicative ℤ) 0)
      (Metric.ball (0 : ℝ) 1) = 1 := by
    have hR : IsAbsoluteNeighborhoodRetractForMetrizable ℝ :=
      (isAbsoluteRetractForMetrizable_of_normedSpace ℝ).isAbsoluteNeighborhoodRetractForMetrizable
    let H_lin : ℝ → ℝ → ℝ := fun t x ↦ (1 - t) * (x / 2)
    have hH_adm : IsCompactAdmissibleMapHomotopyOn H_lin (Metric.ball (0 : ℝ) 1) := by
      refine ⟨isOpen_ball, (by fun_prop : Continuous fun q : ℝ × ℝ ↦ H_lin q.1 q.2).continuousOn,
        (isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset isClosed_closure
          (closure_minimal ?_ isClosed_closedBall), ?_⟩
      · rintro _ ⟨⟨t, x⟩, ⟨⟨ht0, ht1⟩, hx⟩, rfl⟩
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_mul]
        have hx1 : |x| < 1 := by simpa [mem_ball, Real.dist_eq] using hx
        have ht_abs : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hx2 : |x / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith [abs_nonneg x]
        nlinarith [abs_nonneg (1 - t), abs_nonneg (x / 2)]
      · have hzero : {x ∈ Metric.ball (0 : ℝ) 1 | ∃ t ∈ Icc (0 : ℝ) 1, H_lin t x = x} = {0} := by
          ext x; constructor
          · rintro ⟨_, t, ⟨ht0, _⟩, hfx⟩
            change (1 - t) * (x / 2) = x at hfx
            exact (mul_eq_zero.mp (by linarith : (1 + t) * x = 0)).resolve_left (by linarith)
          · rintro rfl; exact ⟨mem_ball_self zero_lt_one, 0, ⟨le_rfl, zero_le_one⟩, by simp [H_lin]⟩
        rw [hzero]; exact isCompact_singleton
    have hEq0 : EqOn (liftFactorMap F₁ (1 : Multiplicative ℤ) 0) (H_lin 0)
        (Metric.ball (0 : ℝ) 1) := fun x _ ↦ by
      change (1 : Multiplicative ℤ) • F₁ x 0 = (1 - 0) * (x / 2)
      rw [one_smul, hF₁_0 x]; ring
    have hEq1 : EqOn (H_lin 1) (fun _ : ℝ ↦ (0 : ℝ)) (Metric.ball (0 : ℝ) 1) :=
      fun x _ ↦ by simp [H_lin]
    rw [anrFixedPointIndex_congr_eqOn hEq0, anrFixedPointIndex_homotopy hR hH_adm,
      anrFixedPointIndex_congr_eqOn hEq1,
      anrFixedPointIndex_const_of_mem hR isOpen_ball (mem_ball_self zero_lt_one)]
  have hidx_f₁ :
      multivaluedFixedPointIndex f₁ (UnorderedConfigurationSpace.fixedPoints f₁) = 1 := by
    rw [← hclass_eq_fix, multivaluedFixedPointIndex_fixedPointClass_of_singleton hp
      isAbsoluteNeighborhoodRetractForMetrizable_addCircle_one f₁ F₁ hF₁ 1 0 hfix_lift isOpen_ball
      (mem_ball_self zero_lt_one), hidx_ball]
  have hc₀_ess : multivaluedFixedPointIndex f₁ (fixedPointClass hp f₁ F₁ hF₁ c₀) ≠ 0 := by
    rw [hclass_eq_fix, hidx_f₁]; decide
  have hN_f₁ : multivaluedNielsenNumber hp f₁ F₁ hF₁ = 1 :=
    (multivaluedNielsenNumber_def hp f₁ F₁ hF₁).trans <| Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩, ⟨⟨c₀, hc₀_ess⟩⟩⟩
  exact ⟨f₁, F₁, hF₁, hF₁_eval, hirr_f₁, hfix_f₁, hidx_f₁, hcard₁, hN_f₁⟩

end AddCircleWitness

end Dynamics
