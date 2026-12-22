module

public import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
public import PaperLib.GroupTheory.AsymptoticRigidity.MetricMargulis.Packing
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.Module.CompactQuotient

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Algebra.Monoid

/-!
# Euclidean Isometry Decomposition, Crystallographic Groups, and Lattices

This module develops the canonical semidirect-product decomposition of Euclidean isometries on
$\mathbb{R}^k$ (`EuclideanSpace ℝ (Fin k)`), the closed normal subgroup of pure translations,
the metric/topological characterization of crystallographic groups, and the lattice structure of
abelian crystallographic groups:

* **Isometry action and canonical affine decomposition**: equips `X ≃ᵢ X` with its canonical
  faithful isometric action on `X`, defines the linear orthogonal part `EuclideanGeometry.eucRot`
  and translation vector `EuclideanGeometry.eucTrans` via Mazur--Ulam, establishes the group
  homomorphism `EuclideanGeometry.eucRotHom`, algebraic identities for products, inverses, powers,
  and commutators, and continuity in the compact-open topology.
* **Translation subgroup**: defines `EuclideanGeometry.translationSubgroup k` as the kernel of
  `EuclideanGeometry.eucRotHom`, proves normality and closedness, and constructs the topological
  group isomorphism `EuclideanGeometry.translationEquiv` with
  `Multiplicative (EuclideanSpace ℝ (Fin k))`.
* **Crystallographic groups and Euclidean lattices**: defines
  `EuclideanGeometry.IsCrystallographic` (metrical properness and cocompactness), proves
  equivalence of metrical properness with `DiscreteTopology G` in the compact-open topology,
  defines `EuclideanGeometry.maximalTranslationLattice` and
  `EuclideanGeometry.translationSubmodule`, and proves that every abelian cocompact group of
  Euclidean isometries acts purely by translations and—when discrete—forms a full-rank
  $\mathbb{Z}$-lattice (`IsZLattice ℝ`) isomorphic to `Multiplicative (Fin k → ℤ)`.

## Main declarations

* `EuclideanGeometry.eucRot`, `EuclideanGeometry.eucTrans`, `EuclideanGeometry.eucRotHom`,
  `EuclideanGeometry.apply_eq_eucRot_add_eucTrans`, `EuclideanGeometry.eucTrans_pow`,
  `EuclideanGeometry.eucTrans_commutator`, `EuclideanGeometry.continuous_eucTrans`,
  `EuclideanGeometry.continuous_eucRot_toContinuousLinearMap`.
* `EuclideanGeometry.translationSubgroup`, `EuclideanGeometry.isClosed_translationSubgroup`,
  `EuclideanGeometry.translationEquiv`,
  `EuclideanGeometry.eucTrans_conj_of_mem_translationSubgroup`.
* `EuclideanGeometry.IsCrystallographic`, `EuclideanGeometry.isCrystallographic_iff`,
  `EuclideanGeometry.isMetricallyProperAction_iff_discreteTopology`,
  `EuclideanGeometry.maximalTranslationLattice`, `EuclideanGeometry.translationSubmodule`,
  `EuclideanGeometry.maximalTranslationLatticeEquiv`,
  `EuclideanGeometry.isCrystallographic_of_finiteIndex_le`,
  `EuclideanGeometry.le_translationSubgroup_of_commute_of_cocompact`,
  `EuclideanGeometry.isZLattice_translationSubmodule_of_le_translationSubgroup`,
  `EuclideanGeometry.mulEquiv_multiplicative_fin_int_of_le_translationSubgroup`,
  `EuclideanGeometry.isZLattice_translationSubmodule_of_isCrystallographic_of_commute`.

## References

* Nicola Cavallucci, Andrea Sambusetti, *Convergence and collapsing of CAT$(0)$-lattices*,
  arXiv:2405.01595 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Topology

/-! ### Canonical Euclidean isometry decomposition -/

namespace EuclideanGeometry

section Decomposition

variable {k : ℕ}

/-- The orthogonal linear part of an isometry $g \colon \mathbb{R}^k \xrightarrow{\sim}
\mathbb{R}^k$, extracted via the Mazur--Ulam theorem as $x \mapsto g(x) - g(0)$. -/
noncomputable def eucRot (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  g.toRealLinearIsometryEquiv

/-- Definitional unfolding of `EuclideanGeometry.eucRot`. -/
theorem eucRot_def (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    eucRot g = g.toRealLinearIsometryEquiv := rfl

/-- The translation vector $g(0) \in \mathbb{R}^k$ of a Euclidean isometry $g$. -/
def eucTrans (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  g 0

/-- Definitional unfolding of `EuclideanGeometry.eucTrans`. -/
theorem eucTrans_def (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    eucTrans g = g 0 := rfl

@[simp]
theorem eucRot_apply (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    eucRot g x = g x - g 0 :=
  g.toRealLinearIsometryEquiv_apply x

/-- Every Euclidean isometry $g$ decomposes canonically as $g(x) = R(g)x + t(g)$. -/
theorem apply_eq_eucRot_add_eucTrans (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    g x = eucRot g x + eucTrans g := by
  simp [eucTrans]

/-- Two Euclidean isometries with the same orthogonal part and translation vector are equal. -/
theorem isometryEquiv_ext_eucRot_eucTrans
    {g h : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)}
    (hR : eucRot g = eucRot h) (ht : eucTrans g = eucTrans h) : g = h := by
  ext x
  rw [apply_eq_eucRot_add_eucTrans, apply_eq_eucRot_add_eucTrans, hR, ht]

@[simp]
theorem eucRot_one :
    eucRot (1 : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) = 1 := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  simp

@[simp]
theorem eucTrans_one :
    eucTrans (1 : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) = 0 :=
  rfl

@[simp]
theorem eucRot_mul (g h : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    eucRot (g * h) = eucRot g * eucRot h := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  change g (h x) - g (h 0) = eucRot g (h x - h 0)
  rw [apply_eq_eucRot_add_eucTrans g (h x), apply_eq_eucRot_add_eucTrans g (h 0),
    add_sub_add_right_eq_sub, ← map_sub]

@[simp]
theorem eucTrans_mul (g h : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    eucTrans (g * h) = eucRot g (eucTrans h) + eucTrans g := by
  change g (h 0) = eucRot g (h 0) + eucTrans g
  exact apply_eq_eucRot_add_eucTrans g (h 0)

/-- The group homomorphism sending a Euclidean isometry to its orthogonal linear part
$g \mapsto R(g) \in \mathrm{O}(k)$. -/
noncomputable def eucRotHom :
    (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) →*
      (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) where
  toFun := eucRot
  map_one' := eucRot_one
  map_mul' := eucRot_mul

/-- Definitional unfolding of `EuclideanGeometry.eucRotHom`. -/
theorem eucRotHom_def : (eucRotHom (k := k) : _ → _) = eucRot := rfl

@[simp]
theorem eucRotHom_apply (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    eucRotHom g = eucRot g := rfl

@[simp]
theorem eucRot_inv (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    eucRot g⁻¹ = (eucRot g)⁻¹ :=
  eucRotHom.map_inv g

@[simp]
theorem eucTrans_inv (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    eucTrans g⁻¹ = -((eucRot g)⁻¹ (eucTrans g)) := by
  have h := eucTrans_mul g⁻¹ g
  rw [inv_mul_cancel, eucTrans_one, eucRot_inv] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp]
theorem eucRot_pow (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    eucRot (g ^ n) = (eucRot g) ^ n :=
  eucRotHom.map_pow g n

@[simp]
theorem eucRot_zpow (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (n : ℤ) :
    eucRot (g ^ n) = (eucRot g) ^ n :=
  eucRotHom.map_zpow g n

/-- Iterated power formula for the translation vector of a Euclidean isometry:
$t(g^n) = \sum_{i = 0}^{n - 1} R(g)^i t(g)$. -/
theorem eucTrans_pow (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    eucTrans (g ^ n) = ∑ i ∈ Finset.range n, ((eucRot g) ^ i) (eucTrans g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', eucTrans_mul, ih, map_sum, Finset.sum_range_succ']
    simp only [pow_zero, LinearIsometryEquiv.coe_one, id_eq, pow_succ',
      LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- Explicit formula for the translation vector of the commutator $g h g^{-1} h^{-1}$:
$t(g h g^{-1} h^{-1}) = R(g) R(h) (I - R(g)^{-1}) R(h)^{-1} t(h) +
R(g) (I - R(h)) R(g)^{-1} t(g)$. -/
theorem eucTrans_commutator (g h : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    eucTrans (g * h * g⁻¹ * h⁻¹) =
      (eucRot g * eucRot h) ((eucRot h)⁻¹ (eucTrans h) -
        (eucRot g)⁻¹ ((eucRot h)⁻¹ (eucTrans h))) +
      eucRot g ((eucRot g)⁻¹ (eucTrans g) - eucRot h ((eucRot g)⁻¹ (eucTrans g))) := by
  have hcancel : ∀ (A : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
      (v : EuclideanSpace ℝ (Fin k)), A (A⁻¹ v) = v := fun A v ↦ A.apply_symm_apply v
  simp only [mul_assoc, eucTrans_mul, eucRot_inv, eucTrans_inv, map_add, map_neg, map_sub,
    LinearIsometryEquiv.coe_mul, Function.comp_apply, hcancel]
  abel

@[simp]
theorem eucRot_addRight (v : EuclideanSpace ℝ (Fin k)) :
    eucRot (IsometryEquiv.addRight v) = 1 := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  simp

@[simp]
theorem eucTrans_addRight (v : EuclideanSpace ℝ (Fin k)) :
    eucTrans (IsometryEquiv.addRight v) = v := by
  simp [eucTrans]

/-- Conjugating a pure translation by any Euclidean isometry rotates its translation vector by
$R(g)$. -/
theorem conj_addRight (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) :
    g * IsometryEquiv.addRight v * g⁻¹ = IsometryEquiv.addRight (eucRot g v) := by
  apply isometryEquiv_ext_eucRot_eucTrans
  · simp
  · have hcancel : eucRot g ((eucRot g)⁻¹ (eucTrans g)) = eucTrans g :=
      (eucRot g).apply_symm_apply _
    rw [mul_assoc, eucTrans_mul, eucTrans_mul, eucTrans_inv, eucRot_addRight,
      LinearIsometryEquiv.coe_one, id_eq, map_add, map_neg, eucTrans_addRight, hcancel,
      eucTrans_addRight]
    abel

/-- The translation map $g \mapsto t(g) = g(0)$ is continuous in the compact-open topology. -/
theorem continuous_eucTrans :
    Continuous (eucTrans (k := k)) :=
  continuous_eval_const (0 : EuclideanSpace ℝ (Fin k))

/-- For each vector $x \in \mathbb{R}^k$, the map $g \mapsto R(g)x$ is continuous. -/
theorem continuous_eucRot_apply (x : EuclideanSpace ℝ (Fin k)) :
    Continuous (fun g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) ↦ eucRot g x) := by
  have h : (fun g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) ↦ eucRot g x) =
      fun g ↦ g x - g 0 := funext fun g ↦ eucRot_apply g x
  rw [h]
  exact (continuous_eval_const x).sub (continuous_eval_const 0)

/-- The map $g \mapsto R(g)$ into bounded linear operators $\mathbb{R}^k \to_L \mathbb{R}^k$ is
continuous in the compact-open topology. -/
theorem continuous_eucRot_toContinuousLinearMap :
    Continuous (fun g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) ↦
      (eucRot g).toContinuousLinearMap) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let evalB : (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
      (Fin k → EuclideanSpace ℝ (Fin k)) :=
    { toFun := fun T i ↦ T (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective evalB := by
    intro T₁ T₂ h
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx : T₁.toLinearMap = T₂.toLinearMap :=
      b.toBasis.ext fun i ↦ congrFun h i
    exact congrArg (fun f ↦ f x) hx
  let e : (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) ≃L[ℝ]
      LinearMap.range evalB :=
    (LinearEquiv.ofInjective evalB hinj).toContinuousLinearEquiv
  have hcomp : Continuous (fun g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) ↦
      e (eucRot g).toContinuousLinearMap) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ ?_
    simpa [e, evalB] using continuous_eucRot_apply (b i)
  have heq : (fun g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) ↦
      (eucRot g).toContinuousLinearMap) =
      fun g ↦ e.symm (e (eucRot g).toContinuousLinearMap) :=
    funext fun g ↦ (e.symm_apply_apply _).symm
  rw [heq]
  exact e.symm.continuous.comp hcomp

end Decomposition

/-! ### Translation subgroup and topological group equivalence -/

section Translations

variable (k : ℕ)

/-- The normal subgroup $\mathrm{Transl}(\mathbb{R}^k) \le \mathrm{Isom}(\mathbb{R}^k)$ of all
pure translations of $\mathbb{R}^k$, defined as the kernel of `EuclideanGeometry.eucRotHom`. -/
noncomputable def translationSubgroup :
    Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :=
  (eucRotHom (k := k)).ker

/-- Definitional unfolding of `EuclideanGeometry.translationSubgroup`. -/
theorem translationSubgroup_def :
    translationSubgroup k = (eucRotHom (k := k)).ker := rfl

variable {k}

@[simp, grind =]
theorem mem_translationSubgroup_iff
    {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)} :
    g ∈ translationSubgroup k ↔ eucRot g = 1 := Iff.rfl

/-- An isometry is a pure translation if and only if $g(x) = x + g(0)$ for all $x$. -/
theorem mem_translationSubgroup_iff_forall
    {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)} :
    g ∈ translationSubgroup k ↔ ∀ x : EuclideanSpace ℝ (Fin k), g x = x + eucTrans g := by
  rw [mem_translationSubgroup_iff]
  constructor
  · intro h x
    rw [apply_eq_eucRot_add_eucTrans, h, LinearIsometryEquiv.coe_one, id_eq]
  · intro h
    refine LinearIsometryEquiv.ext fun x ↦ ?_
    rw [eucRot_apply, h x, eucTrans_def, add_sub_cancel_right, LinearIsometryEquiv.coe_one, id_eq]

/-- An isometry lies in `EuclideanGeometry.translationSubgroup` if and only if it is
`IsometryEquiv.addRight v` for some $v \in \mathbb{R}^k$. -/
theorem mem_translationSubgroup_iff_exists
    {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)} :
    g ∈ translationSubgroup k ↔ ∃ v : EuclideanSpace ℝ (Fin k), g = IsometryEquiv.addRight v := by
  constructor
  · intro hg
    refine ⟨eucTrans g, IsometryEquiv.ext fun x ↦ ?_⟩
    rw [mem_translationSubgroup_iff_forall.mp hg x, IsometryEquiv.addRight_apply]
  · rintro ⟨v, rfl⟩
    simp

theorem addRight_mem_translationSubgroup (v : EuclideanSpace ℝ (Fin k)) :
    IsometryEquiv.addRight v ∈ translationSubgroup k :=
  mem_translationSubgroup_iff.mpr (eucRot_addRight v)

/-- Conjugating a pure translation by any Euclidean isometry $g$ rotates its translation vector by
$R(g)$. -/
theorem eucTrans_conj_of_mem_translationSubgroup
    (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))
    {t : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)}
    (ht : t ∈ translationSubgroup k) :
    eucTrans (g * t * g⁻¹) = eucRot g (eucTrans t) := by
  obtain ⟨v, rfl⟩ := mem_translationSubgroup_iff_exists.mp ht
  rw [conj_addRight, eucTrans_addRight, eucTrans_addRight]

/-- The translation subgroup is normal in the full Euclidean isometry group. -/
instance instNormalTranslationSubgroup : (translationSubgroup k).Normal :=
  (eucRotHom (k := k)).normal_ker

/-- The translation subgroup is closed in the compact-open topology on
$\mathrm{Isom}(\mathbb{R}^k)$. -/
theorem isClosed_translationSubgroup :
    IsClosed (translationSubgroup k :
      Set (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) := by
  have hset : (translationSubgroup k :
      Set (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) =
      ⋂ x : EuclideanSpace ℝ (Fin k), {g | eucRot g x = x} := by
    ext g
    simp only [SetLike.mem_coe, mem_translationSubgroup_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hg x; simp [hg]
    · intro hx; exact LinearIsometryEquiv.ext fun x ↦ hx x
  rw [hset]
  exact isClosed_iInter fun x ↦ isClosed_eq (continuous_eucRot_apply x) continuous_const

variable (k)

/-- The canonical topological group isomorphism between
$\mathrm{Multiplicative}(\mathbb{R}^k)$ and `EuclideanGeometry.translationSubgroup k`, sending
$v \in \mathbb{R}^k$ to the translation $x \mapsto x + v$. -/
noncomputable def translationEquiv :
    Multiplicative (EuclideanSpace ℝ (Fin k)) ≃ₜ* translationSubgroup k where
  toFun v := ⟨IsometryEquiv.addRight (Multiplicative.toAdd v), addRight_mem_translationSubgroup _⟩
  invFun g := Multiplicative.ofAdd (eucTrans g.val)
  left_inv v := by simp
  right_inv g := by
    ext x
    simp [mem_translationSubgroup_iff_forall.mp g.property x]
  map_mul' u v := by
    apply Subtype.ext
    refine IsometryEquiv.ext fun x ↦ ?_
    simp only [Subgroup.coe_mul, IsometryEquiv.mul_apply, IsometryEquiv.addRight_apply, toAdd_mul]
    abel
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [IsometryEquiv.continuous_iff]
    intro x
    exact continuous_const.add continuous_id
  continuous_invFun := continuous_eucTrans.comp continuous_subtypeVal

@[simp]
theorem translationEquiv_apply_coe (v : Multiplicative (EuclideanSpace ℝ (Fin k))) :
    (translationEquiv k v : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) =
      IsometryEquiv.addRight (Multiplicative.toAdd v) := rfl

@[simp]
theorem translationEquiv_symm_apply (g : translationSubgroup k) :
    (translationEquiv k).symm g = Multiplicative.ofAdd (eucTrans g.val) := rfl

end Translations

/-! ### Crystallographic groups and Euclidean lattices -/

section Crystallographic

variable {k : ℕ}

/-- A subgroup $G \le \mathrm{Isom}(\mathbb{R}^k)$ is **crystallographic** if its action on
$\mathbb{R}^k$ is metrically proper (equivalently, $G$ is discrete in the compact-open topology)
and cocompact (there exists $D \ge 0$ such that every point of $\mathbb{R}^k$ lies within distance
$D$ of the orbit $G \cdot 0$). -/
def IsCrystallographic
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) : Prop :=
  MulAction.IsMetricallyProperAction G (EuclideanSpace ℝ (Fin k)) ∧
    ∃ D ≥ 0, ∀ x : EuclideanSpace ℝ (Fin k), ∃ g ∈ G, dist x (g 0) ≤ D

/-- Definitional unfolding of `EuclideanGeometry.IsCrystallographic`. -/
theorem isCrystallographic_def
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    IsCrystallographic G =
      (MulAction.IsMetricallyProperAction G (EuclideanSpace ℝ (Fin k)) ∧
        ∃ D ≥ 0, ∀ x : EuclideanSpace ℝ (Fin k), ∃ g ∈ G, dist x (g 0) ≤ D) := rfl

@[simp, grind =]
theorem isCrystallographic_iff
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))} :
    IsCrystallographic G ↔
      MulAction.IsMetricallyProperAction G (EuclideanSpace ℝ (Fin k)) ∧
        ∃ D ≥ 0, ∀ x : EuclideanSpace ℝ (Fin k), ∃ g ∈ G, dist x (g 0) ≤ D := Iff.rfl

/-- Bounded distance to the single orbit $G \cdot 0$ is equivalent to uniformly bounded distance
between arbitrary orbits. -/
theorem exists_bounded_orbit_dist_iff_forall
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    (∃ D ≥ 0, ∀ x : EuclideanSpace ℝ (Fin k), ∃ g ∈ G, dist x (g 0) ≤ D) ↔
      (∃ D ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin k), ∃ g ∈ G, dist x (g y) ≤ D) := by
  constructor
  · rintro ⟨D, hD, hcov⟩
    refine ⟨D + D, by linarith, fun x y ↦ ?_⟩
    obtain ⟨g₁, hg₁, hx⟩ := hcov x
    obtain ⟨g₂, hg₂, hy⟩ := hcov y
    refine ⟨g₁ * g₂⁻¹, G.mul_mem hg₁ (G.inv_mem hg₂), ?_⟩
    calc dist x ((g₁ * g₂⁻¹) y)
        = dist (g₁⁻¹ x) (g₂⁻¹ y) := by
          rw [← g₁.dist_eq (g₁⁻¹ x) (g₂⁻¹ y), IsometryEquiv.apply_inv_self,
            IsometryEquiv.mul_apply]
      _ ≤ dist (g₁⁻¹ x) 0 + dist 0 (g₂⁻¹ y) := dist_triangle _ _ _
      _ = dist x (g₁ 0) + dist y (g₂ 0) := by
          rw [← g₁.dist_eq (g₁⁻¹ x) 0, IsometryEquiv.apply_inv_self,
            ← g₂.dist_eq 0 (g₂⁻¹ y), IsometryEquiv.apply_inv_self, dist_comm (g₂ 0) y]
      _ ≤ D + D := add_le_add hx hy
  · rintro ⟨D, hD, hcov⟩
    exact ⟨D, hD, fun x ↦ hcov x 0⟩

/-- Compactness of the set of Euclidean isometries with bounded displacement at a given point. -/
private theorem isCompact_dist_le (x : EuclideanSpace ℝ (Fin k)) (R : ℝ) :
    IsCompact {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) | dist (g x) x ≤ R} := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let Φ : (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) →
      (Fin k → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) :=
    fun g ↦ (fun i ↦ eucRot g (b i), eucTrans g)
  let Ψ : (Fin k → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) →
      (EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) :=
    fun p y ↦ (∑ i : Fin k, y i • p.1 i) + p.2
  have hΦ_cont : Continuous Φ :=
    (continuous_pi fun i ↦ continuous_eucRot_apply (b i)).prodMk continuous_eucTrans
  have hΨ_cont : Continuous Ψ := by
    refine continuous_pi fun y ↦ ?_
    refine Continuous.add ?_ continuous_snd
    exact continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).const_smul (y i)
  have hΨΦ : Ψ ∘ Φ = ((⇑) : (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) →
      EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) := by
    funext g y
    change (∑ i : Fin k, y i • eucRot g (b i)) + eucTrans g = g y
    rw [apply_eq_eucRot_add_eucTrans g y]
    congr 1
    have hy : y = ∑ i : Fin k, y i • b i := by
      simpa [b] using (b.sum_repr y).symm
    conv_rhs => rw [hy]
    simp [map_sum, map_smul]
  have hΦ_ind : Topology.IsInducing Φ :=
    Topology.IsInducing.of_comp hΦ_cont hΨ_cont (hΨΦ.symm ▸ IsometryEquiv.isInducing_coe)
  let K₁ : Set ((Fin k → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k)) :=
    {p | ∀ i j : Fin k, ⟪p.1 i, p.1 j⟫_ℝ = if i = j then 1 else 0}
  let K₂ : Set ((Fin k → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k)) :=
    {p | dist (Ψ p x) x ≤ R}
  let K : Set ((Fin k → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k)) := K₁ ∩ K₂
  have hK_closed : IsClosed K := by
    refine IsClosed.inter ?_
      (isClosed_le (((continuous_apply x).comp hΨ_cont).dist continuous_const) continuous_const)
    have hset : K₁ =
        ⋂ i : Fin k, ⋂ j : Fin k,
          {p : (Fin k → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) |
            ⟪p.1 i, p.1 j⟫_ℝ = if i = j then 1 else 0} := by
      ext p; simp [K₁]
    rw [hset]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (((continuous_apply i).comp continuous_fst).inner
        ((continuous_apply j).comp continuous_fst)) continuous_const
  have hK_range : K ⊆ Set.range Φ := by
    rintro ⟨v, t⟩ ⟨hvn, hdist⟩
    let Llin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      b.toBasis.constr ℝ v
    have hLnorm : ∀ y : EuclideanSpace ℝ (Fin k), ‖Llin y‖ = ‖y‖ := by
      intro y
      have hy : Llin y = ∑ i : Fin k, y i • v i := by
        simp [Llin, b]
      rw [hy]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        sum_inner, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      simp only [real_inner_smul_left, real_inner_smul_right, hvn i, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Real.norm_eq_abs, sq]
      rw [← sq, ← sq, sq_abs]
    let Liso : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
      { toLinearMap := Llin, norm_map' := hLnorm }
    have hLsurj : Function.Surjective Liso :=
      Liso.toLinearMap.surjective_of_injective Liso.injective
    let L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
      LinearIsometryEquiv.ofSurjective Liso hLsurj
    let g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) :=
      L.toIsometryEquiv.trans (IsometryEquiv.addRight t)
    refine ⟨g, Prod.ext ?_ ?_⟩
    · funext i
      change eucRot g (b i) = v i
      have hgi : g (b i) = v i + t := by
        simp [g, L, Liso, Llin, b]
      have hg0 : g 0 = t := by simp [g]
      rw [eucRot_apply, hgi, hg0, add_sub_cancel_right]
    · change g 0 = t
      simp [g]
  have hK_sub_box : K ⊆ (Set.univ.pi fun _ : Fin k ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (2 * ‖x‖ + max R 0) := by
    rintro p hp
    obtain ⟨g, rfl⟩ := hK_range hp
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · simp only [Φ, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
      have : ‖b i‖ = 1 := b.orthonormal.1 i
      linarith
    · simp only [Φ, Metric.mem_closedBall, dist_zero_right]
      have hgx : dist (g x) x ≤ R := by
        have := hp.2
        have hΨg : Ψ (Φ g) x = g x := congrFun (congrFun hΨΦ g) x
        rwa [Set.mem_ofPred_eq, hΨg] at this
      have htri : dist (g 0) 0 ≤ dist (g 0) (g x) + (dist (g x) x + dist x 0) :=
        (dist_triangle (g 0) (g x) 0).trans (by linarith [dist_triangle (g x) x 0])
      calc ‖eucTrans g‖ = dist (g 0) 0 := by rw [dist_zero_right, eucTrans_def]
        _ ≤ dist (g 0) (g x) + (dist (g x) x + dist x 0) := htri
        _ = ‖x‖ + (dist (g x) x + ‖x‖) := by rw [g.dist_eq, dist_zero_left, dist_zero_right]
        _ ≤ 2 * ‖x‖ + max R 0 := by linarith [le_max_left R 0]
  have hK_comp : IsCompact K :=
    ((isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)).of_isClosed_subset hK_closed hK_sub_box
  have hpre : Φ ⁻¹' K =
      {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) | dist (g x) x ≤ R} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, K, K₁, K₂, Φ]
    have hΨg : Ψ (fun i ↦ eucRot g (b i), eucTrans g) x = g x :=
      congrFun (congrFun hΨΦ g) x
    rw [hΨg]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i j ↦ ?_, h⟩⟩
    rw [(eucRot g).inner_map_map]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  rw [← hpre]
  exact hΦ_ind.isCompact_preimage' hK_comp hK_range

/-- For any subgroup $G \le \mathrm{Isom}(\mathbb{R}^k)$, metrical properness of the action on
$\mathbb{R}^k$ is equivalent to discreteness of $G$ in the compact-open topology. -/
theorem isMetricallyProperAction_iff_discreteTopology
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    MulAction.IsMetricallyProperAction G (EuclideanSpace ℝ (Fin k)) ↔ DiscreteTopology G := by
  constructor
  · intro hprop
    let U : Set G := {g : G | dist (g.val 0) 0 < 1}
    have hfin : U.Finite :=
      (hprop 0 1).subset fun g hg ↦ MulAction.mem_orbitReturnSet_iff.mpr (le_of_lt hg)
    have hopen : IsOpen U :=
      isOpen_lt ((continuous_eucTrans.comp continuous_subtypeVal).dist continuous_const)
        continuous_const
    have h1 : (1 : G) ∈ U := by simp [U]
    have hnhds : ({1} : Set G) ∈ 𝓝 (1 : G) := by
      have hsub : U \ (U \ {1}) = {1} := by
        ext g
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hg, hnot⟩
          by_contra hne
          exact hnot ⟨hg, hne⟩
        · rintro rfl
          exact ⟨h1, fun h ↦ h.2 rfl⟩
      rw [← hsub]
      exact (hopen.sdiff (hfin.subset Set.sdiff_subset).isClosed).mem_nhds ⟨h1, by simp⟩
    have hopen1 : IsOpen ({1} : Set G) :=
      isOpen_iff_mem_nhds.mpr fun y hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hnhds
    exact discreteTopology_of_isOpen_singleton_one hopen1
  · intro hdisc x R
    have hclosedG : IsClosed (G : Set (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :=
      G.isClosed_of_discreteTopology
    have hcomp : IsCompact
        ({g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) | dist (g x) x ≤ R} ∩
          (G : Set _)) :=
      (isCompact_dist_le x R).inter_right hclosedG
    have hcompSub : IsCompact (MulAction.orbitReturnSet G x R) := by
      have hpre : MulAction.orbitReturnSet G x R =
          ((↑) : G → EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) ⁻¹'
            ({g | dist (g x) x ≤ R} ∩ (G : Set _)) := by
        ext ⟨g, hg⟩; simp [MulAction.mem_orbitReturnSet_iff, hg]
      rw [hpre]
      exact Topology.IsInducing.subtypeVal.isCompact_preimage' hcomp (by simp)
    exact hcompSub.finite_of_discrete

/-- The maximal translation subgroup $\mathcal{L}(G) = G \cap \mathrm{Transl}(\mathbb{R}^k)$ of a
subgroup $G \le \mathrm{Isom}(\mathbb{R}^k)$. -/
noncomputable def maximalTranslationLattice
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :=
  G ⊓ translationSubgroup k

/-- Definitional unfolding of `EuclideanGeometry.maximalTranslationLattice`. -/
theorem maximalTranslationLattice_def
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    maximalTranslationLattice G = G ⊓ translationSubgroup k := rfl

@[simp, grind =]
theorem mem_maximalTranslationLattice_iff
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)} :
    g ∈ maximalTranslationLattice G ↔ g ∈ G ∧ eucRot g = 1 := Iff.rfl

/-- The maximal translation subgroup $\mathcal{L}(G)$ is normal inside $G$. -/
instance instNormalMaximalTranslationLatticeSubgroupOf
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    ((maximalTranslationLattice G).subgroupOf G).Normal := by
  have heq : (maximalTranslationLattice G).subgroupOf G = (eucRotHom.comp G.subtype).ker := by
    ext ⟨g, hg⟩
    simp [Subgroup.mem_subgroupOf, hg]
  rw [heq]
  exact (eucRotHom.comp G.subtype).normal_ker

/-- The $\mathbb{Z}$-submodule of $\mathbb{R}^k$ formed by the translation vectors of all pure
translations belonging to $G \le \mathrm{Isom}(\mathbb{R}^k)$. -/
def translationSubmodule
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin k)) where
  carrier := {v : EuclideanSpace ℝ (Fin k) | IsometryEquiv.addRight v ∈ G}
  zero_mem' := by
    have : IsometryEquiv.addRight (0 : EuclideanSpace ℝ (Fin k)) = 1 := by ext x; simp
    simp [this]
  add_mem' {u v} hu hv := by
    have hmul : IsometryEquiv.addRight (u + v) =
        IsometryEquiv.addRight u * IsometryEquiv.addRight v := by
      refine IsometryEquiv.ext fun x ↦ ?_
      simp only [IsometryEquiv.addRight_apply, IsometryEquiv.mul_apply]
      abel
    rw [Set.mem_ofPred_eq, hmul]
    exact G.mul_mem hu hv
  smul_mem' n {v} hv := by
    have hzpow : IsometryEquiv.addRight (n • v) = (IsometryEquiv.addRight v) ^ n := by
      have h : translationEquiv k (Multiplicative.ofAdd v ^ n) =
          (translationEquiv k (Multiplicative.ofAdd v)) ^ n :=
        map_zpow (translationEquiv k) (Multiplicative.ofAdd v) n
      have h1 : Multiplicative.ofAdd (n • v) = Multiplicative.ofAdd v ^ n := ofAdd_zsmul n v
      rw [← h1] at h
      have hcoe := congrArg (fun g : translationSubgroup k ↦ g.val) h
      rw [translationEquiv_apply_coe, Subgroup.coe_zpow, translationEquiv_apply_coe] at hcoe
      simpa using hcoe
    rw [Set.mem_ofPred_eq, hzpow]
    exact G.zpow_mem hv n

/-- Definitional unfolding of `EuclideanGeometry.translationSubmodule`. -/
theorem translationSubmodule_def
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    (translationSubmodule G : Set (EuclideanSpace ℝ (Fin k))) =
      {v | IsometryEquiv.addRight v ∈ G} := rfl

@[simp, grind =]
theorem mem_translationSubmodule_iff
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    {v : EuclideanSpace ℝ (Fin k)} :
    v ∈ translationSubmodule G ↔ IsometryEquiv.addRight v ∈ G := Iff.rfl

/-- The orthogonal part of every element $g \in G$ preserves
`EuclideanGeometry.translationSubmodule G`. -/
theorem eucRot_mem_translationSubmodule
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)} (hg : g ∈ G)
    {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ translationSubmodule G) :
    eucRot g v ∈ translationSubmodule G := by
  rw [mem_translationSubmodule_iff, ← conj_addRight g v]
  exact G.mul_mem (G.mul_mem hg hv) (G.inv_mem hg)

/-- Topological group isomorphism between `Multiplicative (translationSubmodule G)` and
`maximalTranslationLattice G`. -/
noncomputable def maximalTranslationLatticeEquiv
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    Multiplicative (translationSubmodule G) ≃ₜ* maximalTranslationLattice G where
  toFun v := ⟨IsometryEquiv.addRight (Multiplicative.toAdd v).val,
    (Multiplicative.toAdd v).property, addRight_mem_translationSubgroup _⟩
  invFun g := Multiplicative.ofAdd ⟨eucTrans g.val, by
    rw [mem_translationSubmodule_iff]
    obtain ⟨v, hv⟩ := mem_translationSubgroup_iff_exists.mp g.property.2
    have hveq : eucTrans g.val = v := by rw [hv, eucTrans_addRight]
    rw [hveq, ← hv]
    exact g.property.1⟩
  left_inv v := by
    apply Multiplicative.toAdd.injective
    ext
    simp
  right_inv g := by
    ext x
    simp [mem_translationSubgroup_iff_forall.mp g.property.2 x]
  map_mul' u v := by
    apply Subtype.ext
    refine IsometryEquiv.ext fun x ↦ ?_
    simp only [Subgroup.coe_mul, IsometryEquiv.mul_apply, IsometryEquiv.addRight_apply, toAdd_mul,
      Submodule.coe_add]
    abel
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [IsometryEquiv.continuous_iff]
    intro x
    exact continuous_const.add
      (continuous_subtypeVal (p := fun y : EuclideanSpace ℝ (Fin k) ↦ y ∈ translationSubmodule G))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_eucTrans.comp continuous_subtypeVal

@[simp]
theorem maximalTranslationLatticeEquiv_apply_coe
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)))
    (v : Multiplicative (translationSubmodule G)) :
    (maximalTranslationLatticeEquiv G v : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) =
      IsometryEquiv.addRight (Multiplicative.toAdd v).val := rfl

/-- If $G \le \mathrm{Isom}(\mathbb{R}^k)$ acts metrically properly on $\mathbb{R}^k$, then its
translation submodule is discrete. -/
theorem discreteTopology_translationSubmodule_of_isMetricallyProperAction
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hprop : MulAction.IsMetricallyProperAction G (EuclideanSpace ℝ (Fin k))) :
    DiscreteTopology (translationSubmodule G) := by
  have hdiscG : DiscreteTopology G :=
    (isMetricallyProperAction_iff_discreteTopology G).mp hprop
  have hdiscL : DiscreteTopology (maximalTranslationLattice G) := by
    let incl : maximalTranslationLattice G → G := fun x ↦ ⟨x.val, x.property.1⟩
    have hcont : Continuous incl := continuous_subtypeVal.subtype_mk _
    have hinj : Function.Injective incl := fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : G → _) hab)
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hpre : incl ⁻¹' {incl x} = {x} := by
      ext y
      simp [hinj.eq_iff]
    rw [← hpre]
    exact (isOpen_discrete {incl x}).preimage hcont
  exact (maximalTranslationLatticeEquiv G).toHomeomorph.discreteTopology_iff.mpr hdiscL

/-- A finite-index subgroup of a crystallographic group is again crystallographic. -/
theorem isCrystallographic_of_finiteIndex_le
    {H G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hHG : H ≤ G) (hG : IsCrystallographic G) (hfin : (H.subgroupOf G).FiniteIndex) :
    IsCrystallographic H := by
  refine ⟨?_, ?_⟩
  · intro x R
    have hsub : (fun h : H ↦ (⟨h.val, hHG h.property⟩ : G)) '' MulAction.orbitReturnSet H x R ⊆
        MulAction.orbitReturnSet G x R := by
      rintro _ ⟨h, hh, rfl⟩
      exact hh
    exact ((hG.1 x R).subset hsub).of_finite_image (fun a _ b _ hab ↦
      Subtype.ext (congrArg (Subtype.val : G → _) hab))
  · classical
    obtain ⟨D, hD, hcov⟩ := hG.2
    have : Finite (G ⧸ H.subgroupOf G) := Subgroup.finite_quotient_of_finiteIndex
    let : Fintype (G ⧸ H.subgroupOf G) := Fintype.ofFinite _
    let M : ℝ := (Finset.univ : Finset (G ⧸ H.subgroupOf G)).sup'
      ⟨QuotientGroup.mk 1, Finset.mem_univ _⟩
      fun q ↦ dist ((Quotient.out q).val⁻¹ 0) 0
    have hM_nonneg : 0 ≤ M :=
      le_trans dist_nonneg (Finset.le_sup' (f := fun q : G ⧸ H.subgroupOf G ↦
        dist ((Quotient.out q).val⁻¹ 0) 0) (Finset.mem_univ (QuotientGroup.mk 1)))
    refine ⟨D + M, by linarith, fun x ↦ ?_⟩
    obtain ⟨g, hg, hxg⟩ := hcov x
    let gG : G := ⟨g, hg⟩
    let q : G ⧸ H.subgroupOf G := QuotientGroup.mk gG⁻¹
    let r : G := Quotient.out q
    have hqr : QuotientGroup.mk r = QuotientGroup.mk gG⁻¹ := Quotient.out_eq q
    have hrg : r⁻¹ * gG⁻¹ ∈ H.subgroupOf G := QuotientGroup.eq.mp hqr
    have hgr : gG * r ∈ H.subgroupOf G := by
      have := (H.subgroupOf G).inv_mem hrg
      simpa [mul_inv_rev] using this
    let h : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) := g * r.val
    have hh : h ∈ H := hgr
    refine ⟨h, hh, ?_⟩
    have hdist_r : dist (r.val⁻¹ 0) 0 ≤ M :=
      Finset.le_sup' (f := fun q : G ⧸ H.subgroupOf G ↦
        dist ((Quotient.out q).val⁻¹ 0) 0) (Finset.mem_univ q)
    calc dist x (h 0)
        ≤ dist x (g 0) + dist (g 0) (h 0) := dist_triangle _ _ _
      _ = dist x (g 0) + dist (h (r.val⁻¹ 0)) (h 0) := by
          have hhr : h (r.val⁻¹ 0) = g 0 := by
            simp [h, IsometryEquiv.mul_apply]
          rw [hhr]
      _ = dist x (g 0) + dist (r.val⁻¹ 0) 0 := by rw [h.dist_eq]
      _ ≤ D + M := add_le_add hxg hdist_r

/-- If $G \le \mathrm{Isom}(\mathbb{R}^k)$ is crystallographic and consists purely of translations,
then `EuclideanGeometry.translationSubmodule G` is a full-rank $\mathbb{Z}$-lattice in
$\mathbb{R}^k$. -/
theorem isZLattice_translationSubmodule_of_le_translationSubgroup
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) (hle : G ≤ translationSubgroup k) :
    let : DiscreteTopology (translationSubmodule G) :=
      discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
    IsZLattice ℝ (translationSubmodule G) := by
  let : DiscreteTopology (translationSubmodule G) :=
    discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
  refine ⟨?_⟩
  obtain ⟨D, hD, hcov⟩ := hG.2
  have hcompQ : CompactSpace
      (EuclideanSpace ℝ (Fin k) ⧸ (translationSubmodule G).toAddSubgroup) := by
    refine ⟨?_⟩
    have hsurj : Set.univ ⊆
        (QuotientAddGroup.mk : EuclideanSpace ℝ (Fin k) →
          EuclideanSpace ℝ (Fin k) ⧸ (translationSubmodule G).toAddSubgroup) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) D := by
      intro q _
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨g, hg, hxg⟩ := hcov x
      obtain ⟨v, rfl⟩ := mem_translationSubgroup_iff_exists.mp (hle hg)
      refine ⟨x - v, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hxg
      · rw [QuotientAddGroup.eq]
        simpa [sub_eq_add_neg] using (translationSubmodule G).mem_toAddSubgroup.mpr hg
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) D |>.image
      QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ hsurj
  exact AddSubgroup.span_eq_top_of_compactSpace_quotient (translationSubmodule G).toAddSubgroup

/-- Every crystallographic group consisting purely of translations is isomorphic as a group to
`Multiplicative (Fin k → ℤ)`. -/
theorem mulEquiv_multiplicative_fin_int_of_le_translationSubgroup
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) (hle : G ≤ translationSubgroup k) :
    Nonempty (G ≃* Multiplicative (Fin k → ℤ)) := by
  let : DiscreteTopology (translationSubmodule G) :=
    discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
  let : IsZLattice ℝ (translationSubmodule G) :=
    isZLattice_translationSubmodule_of_le_translationSubgroup hG hle
  let : Module.Finite ℤ (translationSubmodule G) :=
    ZLattice.module_finite ℝ (translationSubmodule G)
  let : Module.Free ℤ (translationSubmodule G) :=
    ZLattice.module_free ℝ (translationSubmodule G)
  let b₀ := Module.Free.chooseBasis ℤ (translationSubmodule G)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (translationSubmodule G)) =
      Fintype.card (Fin k) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ (translationSubmodule G),
      finrank_euclideanSpace_fin, Fintype.card_fin]
  let b : Module.Basis (Fin k) ℤ (translationSubmodule G) :=
    b₀.reindex (Fintype.equivOfCardEq hcard)
  have hL : maximalTranslationLattice G = G := inf_eq_left.mpr hle
  let eGL : G ≃* maximalTranslationLattice G := MulEquiv.subgroupCongr hL.symm
  let eLM : maximalTranslationLattice G ≃* Multiplicative (translationSubmodule G) :=
    (maximalTranslationLatticeEquiv G).symm.toMulEquiv
  let eMZ : Multiplicative (translationSubmodule G) ≃* Multiplicative (Fin k → ℤ) :=
    AddEquiv.toMultiplicative (b.equivFun.toAddEquiv)
  exact ⟨(eGL.trans eLM).trans eMZ⟩

/-- For any linear isometry $A$ of $\mathbb{R}^k$, the range of $A - I$ is orthogonal to
$\ker(A - I)$. -/
private lemma inner_apply_sub_eq_zero_of_apply_eq
    (A : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    {w : EuclideanSpace ℝ (Fin k)} (hw : A w = w) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪A x - x, w⟫_ℝ = 0 := by
  rw [inner_sub_left, ← hw, A.inner_map_map, hw, sub_self]

/-- For any linear isometry $A$ of $\mathbb{R}^k$, the range of $A - I$ equals
$\ker(A - I)^\perp$. -/
theorem range_sub_one_eq_ker_orthogonal
    (A : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    LinearMap.range (A.toLinearMap - LinearMap.id) =
      (LinearMap.ker (A.toLinearMap - LinearMap.id))ᗮ := by
  set T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := A.toLinearMap - LinearMap.id
  have hle : LinearMap.range T ≤ (LinearMap.ker T)ᗮ := by
    rintro _ ⟨x, rfl⟩ w hw
    have hAw : A w = w := sub_eq_zero.mp hw
    simpa [T, real_inner_comm] using inner_apply_sub_eq_zero_of_apply_eq A hAw x
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
  omega

/-- Every abelian cocompact subgroup $G \le \mathrm{Isom}(\mathbb{R}^k)$ acts purely by
translations. -/
theorem le_translationSubgroup_of_commute_of_cocompact
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hcomm : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g)
    (hcoc : ∃ D ≥ 0, ∀ x : EuclideanSpace ℝ (Fin k), ∃ g ∈ G, dist x (g 0) ≤ D) :
    G ≤ translationSubgroup k := by
  intro g hg
  rw [mem_translationSubgroup_iff]
  set A := eucRot g
  set b := eucTrans g
  set T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := A.toLinearMap - LinearMap.id
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.ker T
  by_contra hA
  have hWne : W ≠ ⊤ := by
    intro htop
    apply hA
    refine LinearIsometryEquiv.ext fun x ↦ ?_
    have hx : x ∈ W := by rw [htop]; trivial
    exact sub_eq_zero.mp hx
  have hWperp_ne : Wᗮ ≠ ⊥ := by
    intro hbot
    apply hWne
    simpa [hbot] using W.orthogonal_orthogonal.symm
  -- Shift the origin to a point `p` where `g p - p ∈ W`.
  let bW : EuclideanSpace ℝ (Fin k) := W.starProjection b
  let bP : EuclideanSpace ℝ (Fin k) := Wᗮ.starProjection b
  have hb_split : b = bW + bP := (W.starProjection_add_starProjection_orthogonal b).symm
  have hbP_mem : -bP ∈ LinearMap.range T := by
    rw [range_sub_one_eq_ker_orthogonal]
    exact Wᗮ.neg_mem (Submodule.starProjection_apply_mem Wᗮ b)
  obtain ⟨p, hp⟩ := hbP_mem
  have hgp : g p = p + bW := by
    have hT : A p - p = -bP := hp
    rw [apply_eq_eucRot_add_eucTrans]
    change A p + b = p + bW
    rw [hb_split]
    have hAp : A p = p - bP := by
      rw [← sub_add_cancel (A p) p, hT]
      abel
    rw [hAp]
    abel
  -- Show that every `h ∈ G` maps `p` into `p + W`.
  have horbit : ∀ h ∈ G, h p - p ∈ W := by
    intro h hh
    set B := eucRot h
    have hAB : A * B = B * A := by
      have := congrArg eucRot (hcomm g hg h hh)
      simpa [A, B] using this
    have hgh : g (h p) = h (g p) := congrArg (fun f ↦ f p) (hcomm g hg h hh)
    have h1 : g (h p) = A (h p - p) + (p + bW) := by
      have : g (h p) - g p = A (h p - p) := by
        rw [apply_eq_eucRot_add_eucTrans g (h p), apply_eq_eucRot_add_eucTrans g p,
          add_sub_add_right_eq_sub, ← map_sub]
      rw [← hgp, ← this]; abel
    have h2 : h (g p) = B bW + h p := by
      have hsub : h (g p) - h p = B bW := by
        rw [apply_eq_eucRot_add_eucTrans h (g p), apply_eq_eucRot_add_eucTrans h p,
          add_sub_add_right_eq_sub, ← map_sub, hgp, add_sub_cancel_left]
      rw [← hsub]
      abel
    have heq : A (h p - p) - (h p - p) = B bW - bW := by
      have : A (h p - p) + (p + bW) = B bW + h p := by rw [← h1, ← h2, hgh]
      calc A (h p - p) - (h p - p)
          = (A (h p - p) + (p + bW)) - h p - bW := by abel
        _ = (B bW + h p) - h p - bW := by rw [this]
        _ = B bW - bW := by abel
    have hmemW : B bW - bW ∈ W := by
      have hbW_mem : bW ∈ W := Submodule.starProjection_apply_mem W b
      have hAbW : A bW = bW := sub_eq_zero.mp hbW_mem
      have hABbW : A (B bW) = B bW := by
        have := congrArg (fun f ↦ f bW) hAB
        simpa [LinearIsometryEquiv.coe_mul, Function.comp_apply, hAbW] using this
      exact W.sub_mem (show B bW ∈ LinearMap.ker T from sub_eq_zero.mpr hABbW) hbW_mem
    have hmemP : A (h p - p) - (h p - p) ∈ Wᗮ := by
      rw [← range_sub_one_eq_ker_orthogonal]
      exact ⟨h p - p, rfl⟩
    have hzero : A (h p - p) - (h p - p) = 0 := by
      have hboth : A (h p - p) - (h p - p) ∈ W ⊓ Wᗮ := ⟨heq ▸ hmemW, hmemP⟩
      simpa [Submodule.inf_orthogonal_eq_bot] using hboth
    exact hzero
  -- Contradict cocompactness by moving far along a unit vector in `Wᗮ`.
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWperp_ne
  let v : EuclideanSpace ℝ (Fin k) := (‖v₀‖)⁻¹ • v₀
  have hv_mem : v ∈ Wᗮ := Wᗮ.smul_mem _ hv₀_mem
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  obtain ⟨D, hD, hcov⟩ := hcoc
  let R : ℝ := D + ‖p‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨h, hh, hdist⟩ := hcov (p + R • v)
  have hdist_p : dist (p + R • v) (h p) ≤ D + ‖p‖ := by
    calc dist (p + R • v) (h p)
        ≤ dist (p + R • v) (h 0) + dist (h 0) (h p) := dist_triangle _ _ _
      _ = dist (p + R • v) (h 0) + dist 0 p := by rw [h.dist_eq]
      _ ≤ D + ‖p‖ := by
        simpa [dist_zero_left] using add_le_add_right hdist ‖p‖
  have horth : ⟪R • v, h p - p⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm]
    have := hv_mem (h p - p) (horbit h hh)
    simp [this]
  have hge : R ≤ dist (p + R • v) (h p) := by
    rw [dist_eq_norm]
    have hrew : (p + R • v) - h p = R • v - (h p - p) := by abel
    rw [hrew]
    have hsq : R ^ 2 ≤ ‖R • v - (h p - p)‖ ^ 2 := by
      rw [norm_sub_sq_real, horth, norm_smul, Real.norm_of_nonneg hR_pos.le, hv_norm, mul_one]
      nlinarith [sq_nonneg ‖h p - p‖]
    nlinarith [norm_nonneg (R • v - (h p - p))]
  linarith

/-- Every abelian crystallographic group $G \le \mathrm{Isom}(\mathbb{R}^k)$ acts purely by
translations and its translation vectors form a full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^k$. -/
theorem isZLattice_translationSubmodule_of_isCrystallographic_of_commute
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) (hcomm : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g) :
    let : DiscreteTopology (translationSubmodule G) :=
      discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
    G ≤ translationSubgroup k ∧ IsZLattice ℝ (translationSubmodule G) := by
  let : DiscreteTopology (translationSubmodule G) :=
    discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
  have hle : G ≤ translationSubgroup k :=
    le_translationSubgroup_of_commute_of_cocompact hcomm hG.2
  exact ⟨hle, isZLattice_translationSubmodule_of_le_translationSubgroup hG hle⟩

end Crystallographic

end EuclideanGeometry
