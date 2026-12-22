module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.EquivariantRigidity.Defs
public import PaperLib.LinearAlgebra.Trace.Intertwining
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.LinearAlgebra.Trace.Reynolds
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Equivariant Rigidity: Intertwining, Idempotent Splitting, and Maxwell--Calladine Counting

This module establishes equivariance of the Asimow--Roth rigidity operator, ambient rigid-motion
conjugation, group-algebra idempotent splittings, Reynolds averaging of symmetric trivial flexes,
and the cyclic symmetry-adapted Maxwell--Calladine index and mechanism-forcing theorems:

* **Equivariance and ambient conjugation**: equivariance of `asimowRothRigidityMap` and
  `symRigidityMap`, ambient conjugation `EuclideanGeometry.conjRigidMotion` on $\mathcal{R}(V)$ and
  $\mathfrak{so}(V) \times V$, and $\Gamma$-invariance of infinitesimal and trivial flex submodules.
* **Group-algebra idempotent splitting and Reynolds averaging**: group-algebra intertwining via
  `Representation.asAlgebraHom`, kernel splitting along idempotents $e = e^2 \in
  \mathbb{R}[\Gamma]$, and Reynolds averaging producing $\Gamma$-equivariant ambient rigid motions
  for finite $\Gamma$.
* **Cyclic Maxwell--Calladine mechanism forcing**:
  `EuclideanGeometry.cyclic_maxwell_calladine_index` and
  `EuclideanGeometry.exists_nontrivial_symmetric_flex_of_lt`.

## Main declarations

* `EuclideanGeometry.asimowRothRigidityMap_comp_velocityRep`,
  `EuclideanGeometry.symRigidityMap_comp_velocityRep`,
  `EuclideanGeometry.isIntertwining_asimowRothRigidityMap`,
  `EuclideanGeometry.isIntertwining_symRigidityMap`, `EuclideanGeometry.conjRigidMotion`,
  `EuclideanGeometry.IsInfinitesimalRigidMotion.conjRigidMotion`,
  `EuclideanGeometry.conjSkewSymmetricLinearMap`,
  `EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_conjRigidMotion`,
  `EuclideanGeometry.restrictToConfig_conjRigidMotion`,
  `EuclideanGeometry.trivial_inf_invariants_le_flex_inf_invariants`,
  `EuclideanGeometry.IsInfinitesimallyRigid.isSymmetricallyRigid`.
* `EuclideanGeometry.asimowRothRigidityMap_comp_asAlgebraHom`,
  `EuclideanGeometry.symRigidityMap_comp_asAlgebraHom`,
  `EuclideanGeometry.map_range_asAlgebraHom_le`,
  `EuclideanGeometry.infinitesimalFlexSubmodule_inf_range_asAlgebraHom`,
  `EuclideanGeometry.ker_domRestrict_range_asAlgebraHom`,
  `EuclideanGeometry.exists_equivariant_rigidMotion_of_mem_trivial_inf_invariants`.
* `EuclideanGeometry.cyclic_maxwell_calladine_index`,
  `EuclideanGeometry.exists_nontrivial_symmetric_flex_of_lt`.

## References

* Bernd Schulze, Cameron Millar, Arek Mazurek, William Baker, *States of self-stress in
  symmetric frameworks and applications*, arXiv:2108.06620 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace

namespace EuclideanGeometry

/-! ### Intertwining of the rigidity operator and ambient rigid-motion conjugation -/

section IntertwiningAndConjugation

section ConjugationMonoid

variable {Γ V : Type*} [Group Γ] [AddCommMonoid V] [Module ℝ V]

/-- Conjugation action $v \mapsto \tau(\gamma) \circ v \circ \tau(\gamma^{-1})$ of $\gamma \in
\Gamma$ on ambient vector fields $v \colon V \to V$. -/
def conjRigidMotion (τ : Representation ℝ Γ V) (γ : Γ) (v : V → V) : V → V :=
  fun x ↦ τ γ (v (τ γ⁻¹ x))

/-- Definitional unfolding of `EuclideanGeometry.conjRigidMotion`. -/
theorem conjRigidMotion_def (τ : Representation ℝ Γ V) (γ : Γ) (v : V → V) :
    conjRigidMotion τ γ v = fun x ↦ τ γ (v (τ γ⁻¹ x)) := rfl

/-- Evaluation of `EuclideanGeometry.conjRigidMotion` at a vector $x \in V$. -/
@[simp, grind =]
theorem conjRigidMotion_apply (τ : Representation ℝ Γ V) (γ : Γ) (v : V → V) (x : V) :
    conjRigidMotion τ γ v x = τ γ (v (τ γ⁻¹ x)) := rfl

/-- On an affine motion $x \mapsto A x + b$, `conjRigidMotion τ γ` acts by sending $(A, b)$ to
$(\tau(\gamma) A \tau(\gamma^{-1}), \tau(\gamma) b)$. -/
theorem conjRigidMotion_skewSymmetric_add_const (τ : Representation ℝ Γ V) (γ : Γ)
    (A : V →ₗ[ℝ] V) (b : V) :
    conjRigidMotion τ γ (fun x ↦ A x + b) = fun x ↦ (τ γ ∘ₗ A ∘ₗ τ γ⁻¹) x + τ γ b := by
  ext x; simp [conjRigidMotion_apply]

end ConjugationMonoid

section ConjugationInnerProduct

variable {Γ ι V : Type*} [Group Γ] [MulAction Γ ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Equivariance of the Asimow--Roth rigidity operator.** For any graph symmetry action $h_G$,
orthogonal representation $\tau$, and $(\Gamma, \tau)$-equivariant configuration $p$,
$R_{G, p} \circ \rho_{\mathrm{vel}}(\gamma) = \rho_{\mathrm{edge}}(\gamma) \circ R_{G, p}$ for all
$\gamma \in \Gamma$. -/
theorem asimowRothRigidityMap_comp_velocityRep {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (γ : Γ) :
    asimowRothRigidityMap G p ∘ₗ velocityRep ι τ γ =
      directedEdgeRep hG γ ∘ₗ asimowRothRigidityMap G p := by
  ext u ⟨⟨i, j⟩, hij⟩
  simp only [LinearMap.comp_apply, asimowRothRigidityMap_apply, velocityRep_apply,
    directedEdgeRep_apply]
  rw [← hp.map_apply_inv_smul γ i, ← hp.map_apply_inv_smul γ j, ← map_sub, ← map_sub, hτ γ]

/-- **Equivariance of the corestricted rigidity operator $R^{\mathrm{sym}}_{G, p}$.** -/
theorem symRigidityMap_comp_velocityRep {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (γ : Γ) :
    symRigidityMap G p ∘ₗ velocityRep ι τ γ =
      symEdgeRep hG γ ∘ₗ symRigidityMap G p := by
  ext u ⟨⟨i, j⟩, hij⟩
  exact congr_fun (DFunLike.congr_fun (asimowRothRigidityMap_comp_velocityRep hG hτ hp γ) u)
    ⟨(i, j), hij⟩

/-- `asimowRothRigidityMap G p` intertwines `velocityRep ι τ γ` and `directedEdgeRep hG γ`. -/
theorem isIntertwining_asimowRothRigidityMap {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (γ : Γ) :
    LinearMap.IsIntertwining (velocityRep ι τ γ) (directedEdgeRep hG γ)
      (asimowRothRigidityMap G p) :=
  (asimowRothRigidityMap_comp_velocityRep hG hτ hp γ).symm

/-- `symRigidityMap G p` intertwines `velocityRep ι τ γ` and `symEdgeRep hG γ`. -/
theorem isIntertwining_symRigidityMap {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (γ : Γ) :
    LinearMap.IsIntertwining (velocityRep ι τ γ) (symEdgeRep hG γ) (symRigidityMap G p) :=
  (symRigidityMap_comp_velocityRep hG hτ hp γ).symm

/-- Conjugation by an orthogonal representation preserves ambient infinitesimal rigid motions: if
$v \in \mathcal{R}(V)$, then $\tau(\gamma) \circ v \circ \tau(\gamma^{-1}) \in \mathcal{R}(V)$. -/
theorem IsInfinitesimalRigidMotion.conjRigidMotion {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) (γ : Γ) {v : V → V}
    (hv : IsInfinitesimalRigidMotion v) :
    IsInfinitesimalRigidMotion (EuclideanGeometry.conjRigidMotion τ γ v) := by
  rw [isInfinitesimalRigidMotion_iff] at hv ⊢
  intro x y
  have hsub : EuclideanGeometry.conjRigidMotion τ γ v x -
      EuclideanGeometry.conjRigidMotion τ γ v y = τ γ (v (τ γ⁻¹ x) - v (τ γ⁻¹ y)) := by
    simp [EuclideanGeometry.conjRigidMotion_apply, map_sub]
  have hxy : x - y = τ γ (τ γ⁻¹ x - τ γ⁻¹ y) := by
    rw [map_sub, τ.self_inv_apply, τ.self_inv_apply]
  rw [hsub, hxy, hτ γ]
  exact hv (τ γ⁻¹ x) (τ γ⁻¹ y)

/-- Conjugating a skew-symmetric linear map $A \in \mathfrak{so}(V)$ by an orthogonal operator
$\tau(\gamma)$ preserves skew-symmetry: $\tau(\gamma) A \tau(\gamma^{-1}) \in \mathfrak{so}(V)$. -/
theorem IsSkewSymmetricLinearMap.conj {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) (γ : Γ) {A : V →ₗ[ℝ] V}
    (hA : IsSkewSymmetricLinearMap A) :
    IsSkewSymmetricLinearMap (τ γ ∘ₗ A ∘ₗ τ γ⁻¹) := by
  rw [isSkewSymmetricLinearMap_iff] at hA ⊢
  intro x y
  simp only [LinearMap.comp_apply, hτ.inner_map_left_eq_inv γ, hτ.inner_map_right_eq_inv γ]
  exact hA (τ γ⁻¹ x) (τ γ⁻¹ y)

/-- Conjugation endomorphism $A \mapsto \tau(\gamma) A \tau(\gamma^{-1})$ on
`skewSymmetricLinearSubmodule V` induced by an orthogonal representation $\tau$. -/
def conjSkewSymmetricLinearMap {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    (γ : Γ) : skewSymmetricLinearSubmodule V →ₗ[ℝ] skewSymmetricLinearSubmodule V where
  toFun A := ⟨τ γ ∘ₗ A.val ∘ₗ τ γ⁻¹, A.property.conj hτ γ⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp

/-- Definitional unfolding of `EuclideanGeometry.conjSkewSymmetricLinearMap`. -/
theorem conjSkewSymmetricLinearMap_def {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) (γ : Γ) (A : skewSymmetricLinearSubmodule V) :
    (conjSkewSymmetricLinearMap hτ γ A : V →ₗ[ℝ] V) = τ γ ∘ₗ A.val ∘ₗ τ γ⁻¹ := rfl

/-- Pointwise evaluation of `EuclideanGeometry.conjSkewSymmetricLinearMap` at $x \in V$. -/
@[simp, grind =]
theorem coe_conjSkewSymmetricLinearMap_apply {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) (γ : Γ) (A : skewSymmetricLinearSubmodule V) (x : V) :
    ((conjSkewSymmetricLinearMap hτ γ A : skewSymmetricLinearSubmodule V) : V →ₗ[ℝ] V) x =
      τ γ (A.val (τ γ⁻¹ x)) := rfl

/-- Under `infinitesimalRigidMotionLinearEquiv V : R(V) ≃ₗ[ℝ] so(V) × V`, ambient conjugation
`conjRigidMotion τ γ` acts on $(A, b) \in \mathfrak{so}(V) \times V$ via
$(\tau(\gamma) A \tau(\gamma^{-1}), \tau(\gamma) b)$. -/
theorem infinitesimalRigidMotionLinearEquiv_conjRigidMotion {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) (γ : Γ) (v : infinitesimalRigidMotionSubmodule V) :
    infinitesimalRigidMotionLinearEquiv V ⟨conjRigidMotion τ γ v.val, v.property.conjRigidMotion
        hτ γ⟩ =
      (conjSkewSymmetricLinearMap hτ γ (infinitesimalRigidMotionLinearEquiv V v).1,
        τ γ (infinitesimalRigidMotionLinearEquiv V v).2) :=
  Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ by simp [conjRigidMotion_apply, map_sub]))
    (by simp [conjRigidMotion_apply])

/-- For any $(\Gamma, \tau)$-equivariant configuration $p \colon \iota \to V$, restricting a
conjugated ambient field $v^\gamma = \tau(\gamma) \circ v \circ \tau(\gamma^{-1})$ to $p$ agrees
with $\rho_{\mathrm{vel}}(\gamma)(v \circ p)$. -/
theorem restrictToConfig_conjRigidMotion {τ : Representation ℝ Γ V} {p : ι → V}
    (hp : IsEquivariantConfig τ p) (γ : Γ) (v : V → V) :
    restrictToConfig p (conjRigidMotion τ γ v) = velocityRep ι τ γ (restrictToConfig p v) := by
  ext i; simp [restrictToConfig_apply, conjRigidMotion_apply, hp.apply_inv_smul]

/-- The infinitesimal flex submodule $\ker(R_{G, p})$ is $\rho_{\mathrm{vel}}(\Gamma)$-invariant. -/
theorem velocityRep_mem_infinitesimalFlexSubmodule {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (γ : Γ) {u : ι → V}
    (hu : u ∈ infinitesimalFlexSubmodule G p) :
    velocityRep ι τ γ u ∈ infinitesimalFlexSubmodule G p := by
  rw [infinitesimalFlexSubmodule_def] at hu ⊢
  exact (isIntertwining_asimowRothRigidityMap hG hτ hp γ).map_ker_le (Submodule.mem_map_of_mem hu)

/-- Submodule-comap form of $\Gamma$-invariance of `infinitesimalFlexSubmodule G p`. -/
theorem le_comap_infinitesimalFlexSubmodule_velocityRep {G : SimpleGraph ι}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (γ : Γ) :
    infinitesimalFlexSubmodule G p ≤
      (infinitesimalFlexSubmodule G p).comap (velocityRep ι τ γ) :=
  fun _ hu ↦ velocityRep_mem_infinitesimalFlexSubmodule hG hτ hp γ hu

/-- The trivial flex submodule $T_p$ is $\rho_{\mathrm{vel}}(\Gamma)$-invariant when $\tau$ is
orthogonal and $p$ is $(\Gamma, \tau)$-equivariant. -/
theorem velocityRep_mem_trivialFlexSubmodule {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) {p : ι → V} (hp : IsEquivariantConfig τ p)
    (γ : Γ) {u : ι → V} (hu : u ∈ trivialFlexSubmodule p) :
    velocityRep ι τ γ u ∈ trivialFlexSubmodule p := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨conjRigidMotion τ γ v, hv.conjRigidMotion hτ γ, restrictToConfig_conjRigidMotion hp γ v⟩

/-- Submodule-comap form of $\Gamma$-invariance of `trivialFlexSubmodule p`. -/
theorem le_comap_trivialFlexSubmodule_velocityRep {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) {p : ι → V} (hp : IsEquivariantConfig τ p) (γ : Γ) :
    trivialFlexSubmodule p ≤ (trivialFlexSubmodule p).comap (velocityRep ι τ γ) :=
  fun _ hu ↦ velocityRep_mem_trivialFlexSubmodule hτ hp γ hu

/-- Every $\Gamma$-symmetric trivial flex is a $\Gamma$-symmetric infinitesimal flex:
$T_p^\Gamma \subseteq \ker(R_{G, p})^\Gamma$. -/
theorem trivial_inf_invariants_le_flex_inf_invariants (G : SimpleGraph ι)
    (τ : Representation ℝ Γ V) (p : ι → V) :
    trivialFlexSubmodule p ⊓ (velocityRep ι τ).invariants ≤
      infinitesimalFlexSubmodule G p ⊓ (velocityRep ι τ).invariants := by
  rw [infinitesimalFlexSubmodule_def]
  exact inf_le_inf_right _ (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)

/-- Every infinitesimally rigid bar-joint framework $(\ker(R_{G, p}) = T_p)$ is automatically
fully symmetrically infinitesimally rigid $(\ker(R_{G, p})^\Gamma = T_p^\Gamma)$. -/
theorem IsInfinitesimallyRigid.isSymmetricallyRigid {G : SimpleGraph ι}
    (τ : Representation ℝ Γ V) {p : ι → V} (hrig : IsInfinitesimallyRigid G p) :
    IsSymmetricallyRigid G τ p := by
  rw [isSymmetricallyRigid_iff, infinitesimalFlexSubmodule_def, isInfinitesimallyRigid_iff.mp hrig]

end ConjugationInnerProduct

end IntertwiningAndConjugation

/-! ### Group-algebra idempotent splitting and Reynolds averaging of symmetric trivial motions -/

section IdempotentAndReynolds

variable {Γ ι V : Type*} [Group Γ] [MulAction Γ ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Extending $\rho_{\mathrm{vel}}$ and $\rho_{\mathrm{edge}}$ $\mathbb{R}$-linearly to the group
algebra $\mathbb{R}[\Gamma]$, the Asimow--Roth rigidity operator intertwines the action of every
group-algebra element $a \in \mathbb{R}[\Gamma]$. -/
theorem asimowRothRigidityMap_comp_asAlgebraHom {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (a : MonoidAlgebra ℝ Γ) :
    asimowRothRigidityMap G p ∘ₗ (velocityRep ι τ).asAlgebraHom a =
      (directedEdgeRep hG).asAlgebraHom a ∘ₗ asimowRothRigidityMap G p := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | single γ r =>
    simp [LinearMap.comp_smul, LinearMap.smul_comp,
      asimowRothRigidityMap_comp_velocityRep hG hτ hp γ]

/-- Group-algebra equivariance of the corestricted rigidity operator $R^{\mathrm{sym}}_{G, p}$ over
$\mathbb{R}[\Gamma]$. -/
theorem symRigidityMap_comp_asAlgebraHom {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (a : MonoidAlgebra ℝ Γ) :
    symRigidityMap G p ∘ₗ (velocityRep ι τ).asAlgebraHom a =
      (symEdgeRep hG).asAlgebraHom a ∘ₗ symRigidityMap G p := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | single γ r =>
    simp [LinearMap.comp_smul, LinearMap.smul_comp, symRigidityMap_comp_velocityRep hG hτ hp γ]

/-- For every $a \in \mathbb{R}[\Gamma]$, the rigidity operator carries the image of
$\rho_{\mathrm{vel}}(a)$ into the image of $\rho_{\mathrm{edge}}(a)$:
$R_{G, p}(\mathrm{im}(\rho_{\mathrm{vel}}(a))) \subseteq \mathrm{im}(\rho_{\mathrm{edge}}(a))$. -/
theorem map_range_asAlgebraHom_le {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) (a : MonoidAlgebra ℝ Γ) :
    (LinearMap.range ((velocityRep ι τ).asAlgebraHom a)).map (asimowRothRigidityMap G p) ≤
      LinearMap.range ((directedEdgeRep hG).asAlgebraHom a) := by
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨asimowRothRigidityMap G p u,
    (DFunLike.congr_fun (asimowRothRigidityMap_comp_asAlgebraHom hG hτ hp a) u).symm⟩

/-- **Group-algebra idempotent kernel splitting.** For any idempotent $e = e^2 \in
\mathbb{R}[\Gamma]$, the intersection of $\ker(R_{G, p})$ with $\mathrm{im}(\rho_{\mathrm{vel}}(e))$
equals $\rho_{\mathrm{vel}}(e)(\ker(R_{G, p}))$. -/
theorem infinitesimalFlexSubmodule_inf_range_asAlgebraHom {G : SimpleGraph ι}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) {e : MonoidAlgebra ℝ Γ}
    (he : IsIdempotentElem e) :
    infinitesimalFlexSubmodule G p ⊓ LinearMap.range ((velocityRep ι τ).asAlgebraHom e) =
      (infinitesimalFlexSubmodule G p).map ((velocityRep ι τ).asAlgebraHom e) := by
  have he_end : IsIdempotentElem ((velocityRep ι τ).asAlgebraHom e) :=
    he.map (velocityRep ι τ).asAlgebraHom
  refine le_antisymm (fun u ⟨hu_ker, v, hv⟩ ↦
    ⟨u, hu_ker, by rw [← hv, ← mul_apply_eq_comp, he_end.eq]⟩) ?_
  rintro _ ⟨u, hu_ker, rfl⟩
  refine ⟨?_, ⟨u, rfl⟩⟩
  have hu0 : asimowRothRigidityMap G p u = 0 := hu_ker
  change asimowRothRigidityMap G p ((velocityRep ι τ).asAlgebraHom e u) = 0
  have hcomm := DFunLike.congr_fun (asimowRothRigidityMap_comp_asAlgebraHom hG hτ hp e) u
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hu0, map_zero]

/-- **Kernel of the restricted rigidity operator on an idempotent block.** Mapping the kernel of
$R_{G, p}|_{\mathrm{im}(\rho_{\mathrm{vel}}(e))}$ into $V^\iota$ yields
$\ker(R_{G, p}) \cap \mathrm{im}(\rho_{\mathrm{vel}}(e)) = \rho_{\mathrm{vel}}(e)(\ker(R_{G, p}))$.
-/
theorem ker_domRestrict_range_asAlgebraHom {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p) {e : MonoidAlgebra ℝ Γ}
    (he : IsIdempotentElem e) :
    (LinearMap.ker ((asimowRothRigidityMap G p).domRestrict
      (LinearMap.range ((velocityRep ι τ).asAlgebraHom e)))).map
        (LinearMap.range ((velocityRep ι τ).asAlgebraHom e)).subtype =
      (infinitesimalFlexSubmodule G p).map ((velocityRep ι τ).asAlgebraHom e) := by
  rw [← infinitesimalFlexSubmodule_inf_range_asAlgebraHom hG hτ hp he,
    infinitesimalFlexSubmodule_def]
  ext u
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
    Submodule.coe_subtype, Submodule.mem_inf]
  exact ⟨fun ⟨⟨w, hw⟩, hker, hwu⟩ ↦ hwu ▸ ⟨hker, hw⟩, fun ⟨hker, hw⟩ ↦ ⟨⟨u, hw⟩, hker, rfl⟩⟩

/-- **Reynolds averaging of symmetric trivial motions.** When $\Gamma$ is finite, every
$\Gamma$-symmetric trivial flex $u \in T_p^\Gamma$ is the restriction $v \circ p$ of a
$\Gamma$-equivariant ambient infinitesimal rigid motion $v \in \mathcal{R}(V)^\Gamma$ satisfying
$v(\tau(\gamma) x) = \tau(\gamma)(v(x))$ for all $\gamma \in \Gamma$ and $x \in V$. -/
theorem exists_equivariant_rigidMotion_of_mem_trivial_inf_invariants [Finite Γ]
    {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → V} (hp : IsEquivariantConfig τ p)
    {u : ι → V} (hu : u ∈ trivialFlexSubmodule p ⊓ (velocityRep ι τ).invariants) :
    ∃ v : V → V, IsInfinitesimalRigidMotion v ∧
      (∀ (γ : Γ) (x : V), v (τ γ x) = τ γ (v x)) ∧ restrictToConfig p v = u := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨⟨v₀, hv₀, rfl⟩, hu_inv⟩ := Submodule.mem_inf.mp hu
  let vbar : V → V := (Fintype.card Γ : ℝ)⁻¹ • ∑ γ : Γ, conjRigidMotion τ γ v₀
  have hcard : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨vbar, (infinitesimalRigidMotionSubmodule V).smul_mem _
    ((infinitesimalRigidMotionSubmodule V).sum_mem fun γ _ ↦ hv₀.conjRigidMotion hτ γ), ?_, ?_⟩
  · intro δ x
    simp only [vbar, Pi.smul_apply, Finset.sum_apply, map_smul, map_sum, conjRigidMotion_apply]
    congr 1
    refine (Fintype.sum_bijective (δ * ·) (Group.mulLeft_bijective δ) _ _ fun γ ↦ ?_).symm
    simp only [map_mul, mul_inv_rev, mul_apply_eq_comp, τ.inv_self_apply]
  · ext i
    have hsum : (∑ γ : Γ, conjRigidMotion τ γ v₀) (p i) =
        ∑ γ : Γ, velocityRep ι τ γ (restrictToConfig p v₀) i :=
      (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun γ _ ↦
        congr_fun (restrictToConfig_conjRigidMotion hp γ v₀) i)
    simp only [vbar, restrictToConfig_apply, Pi.smul_apply, hsum, hu_inv _,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]

end IdempotentAndReynolds

/-! ### Cyclic symmetry-adapted Maxwell--Calladine mechanism forcing -/

section CyclicMaxwellCalladine

/-- **Cyclic symmetry-adapted Maxwell--Calladine index equation.** On a finite vertex set $\iota$ in
$V = \mathbb{R}^d$, if $\gamma \in \Gamma$ satisfies $\gamma^n = 1_\Gamma$ ($n \ge 1$), then the
dimensions of the $\gamma$-fixed subspaces of nontrivial infinitesimal flexes
$\ker(R^{\mathrm{sym}}_{G, p}) / T_p$ and reversal-invariant self-stresses
$\mathrm{coker}(R^{\mathrm{sym}}_{G, p})$ satisfy
$\dim (\ker(R_{G, p}) / T_p)^{\langle \gamma \rangle} -
\dim \mathrm{coker}(R^{\mathrm{sym}}_{G, p})^{\langle \gamma \rangle} =
\dim (V^\iota)^{\langle \gamma \rangle} -
\dim (\mathbb{R}^{E(G)}_{\mathrm{sym}})^{\langle \gamma \rangle} -
\dim T_p^{\langle \gamma \rangle}$. -/
theorem cyclic_maxwell_calladine_index {Γ ι : Type*} [Group Γ] [Finite ι] [MulAction Γ ι]
    {d : ℕ} {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ (EuclideanSpace ℝ (Fin d))} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : IsEquivariantConfig τ p)
    {γ : Γ} {n : ℕ} (hn : 0 < n) (hγ : γ ^ n = 1) :
    (Module.finrank ℝ
      (((isIntertwining_symRigidityMap hG hτ hp γ).relKerEndo
        (fun _ hu ↦ velocityRep_mem_trivialFlexSubmodule hτ hp γ hu)).eigenspace 1) : ℤ) -
      (Module.finrank ℝ
        (Module.End.eigenspace (isIntertwining_symRigidityMap hG hτ hp γ).cokerEndo 1) : ℤ) =
      (Module.finrank ℝ (Module.End.eigenspace (velocityRep ι τ γ) 1) : ℤ) -
        (Module.finrank ℝ (Module.End.eigenspace (symEdgeRep hG γ) 1) : ℤ) -
        (Module.finrank ℝ
          (Module.End.eigenspace
            ((velocityRep ι τ γ).restrict
              (fun _ hu ↦ velocityRep_mem_trivialFlexSubmodule hτ hp γ hu)) 1) : ℤ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have : Fintype {e : ι × ι // G.Adj e.1 e.2} := Fintype.ofFinite _
  have hA : (velocityRep ι τ γ) ^ n = 1 := by rw [← map_pow, hγ, map_one]
  have hB : (symEdgeRep hG γ) ^ n = 1 := by rw [← map_pow, hγ, map_one]
  have hR₀ : trivialFlexSubmodule p ≤ LinearMap.ker (symRigidityMap G p) := by
    rw [ker_symRigidityMap]
    exact trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
  exact (isIntertwining_symRigidityMap hG hτ hp γ).eigenspace_one_relKerEndo_sub_cokerEndo_eq
    hR₀ (fun _ hu ↦ velocityRep_mem_trivialFlexSubmodule hτ hp γ hu) hn hA hB

/-- **Symmetry-adapted Maxwell--Calladine mechanism forcing.** On a finite vertex set $\iota$ in
$\mathbb{R}^d$ with $\gamma^n = 1_\Gamma$ ($n \ge 1$), whenever
$\dim (\mathbb{R}^{E(G)}_{\mathrm{sym}})^{\langle \gamma \rangle} +
\dim T_p^{\langle \gamma \rangle} < \dim (V^\iota)^{\langle \gamma \rangle}$, there exists a
nontrivial $\gamma$-symmetric infinitesimal flex $u \in \ker(R_{G, p}) \setminus T_p$ satisfying
$\rho_{\mathrm{vel}}(\gamma) u = u$. -/
theorem exists_nontrivial_symmetric_flex_of_lt {Γ ι : Type*} [Group Γ] [Finite ι] [MulAction Γ ι]
    {d : ℕ} {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ (EuclideanSpace ℝ (Fin d))} (hτ : IsOrthogonalRepresentation τ)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : IsEquivariantConfig τ p)
    {γ : Γ} {n : ℕ} (hn : 0 < n) (hγ : γ ^ n = 1)
    (hlt : Module.finrank ℝ (Module.End.eigenspace (symEdgeRep hG γ) 1) +
      Module.finrank ℝ
        (Module.End.eigenspace
          ((velocityRep ι τ γ).restrict
            (fun _ hu ↦ velocityRep_mem_trivialFlexSubmodule hτ hp γ hu)) 1) <
      Module.finrank ℝ (Module.End.eigenspace (velocityRep ι τ γ) 1)) :
    ∃ u : ι → EuclideanSpace ℝ (Fin d),
      u ∈ infinitesimalFlexSubmodule G p ∧ velocityRep ι τ γ u = u ∧
        u ∉ trivialFlexSubmodule p := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have : Fintype {e : ι × ι // G.Adj e.1 e.2} := Fintype.ofFinite _
  have hA : (velocityRep ι τ γ) ^ n = 1 := by rw [← map_pow, hγ, map_one]
  have hB : (symEdgeRep hG γ) ^ n = 1 := by rw [← map_pow, hγ, map_one]
  have hR₀ : trivialFlexSubmodule p ≤ LinearMap.ker (symRigidityMap G p) := by
    rw [ker_symRigidityMap]
    exact trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
  obtain ⟨u, hu_ker, hu_fix, hu_not⟩ :=
    (isIntertwining_symRigidityMap hG hτ hp γ).exists_mem_ker_fixed_notMem_of_lt
      hR₀ (fun _ hu ↦ velocityRep_mem_trivialFlexSubmodule hτ hp γ hu) hn hA hB hlt
  rw [ker_symRigidityMap, ← infinitesimalFlexSubmodule_def] at hu_ker
  exact ⟨u, hu_ker, hu_fix, hu_not⟩

end CyclicMaxwellCalladine

end EuclideanGeometry
