module

import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.MetricSpace.Completion
public import TauCeti.Analysis.Normed.Group.ConjInvariant

import Mathlib.Algebra.Group.Commutator
import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-!
# Conjugation-Invariant Group Norms, Norm Completions, and Profinite Criterion

This module develops conjugation-invariant group norms (`PaperLib.GroupNorm.ConjInvariant`,
bundling a `GroupNorm` with `GroupSeminorm.IsConjInvariant` from
`TauCeti.Analysis.Normed.Group.ConjInvariant`), their associated bi-invariant normed group carriers
(`PaperLib.GroupNorm.ConjInvariant.NormSpace`), norm-induced group topologies
(`PaperLib.GroupNorm.ConjInvariant.topology`) and discreteness
(`PaperLib.GroupNorm.ConjInvariant.IsDiscrete`), metric/norm completions
(`PaperLib.GroupNorm.ConjInvariant.Completion`), subgroup completion correspondences
(`PaperLib.GroupNorm.ConjInvariant.completionSubgroupEquiv`), finite-index closure properties, and
a profinite completion criterion
(`PaperLib.GroupNorm.ConjInvariant.profinite_completion_of_forall_pos_exists_finiteIndex`), together
with the discrete norm benchmark (`PaperLib.GroupNorm.ConjInvariant.discreteNorm`), all proved under
standard Lean axioms.

## Main definitions

* `PaperLib.GroupNorm.ConjInvariant`: conjugation-invariant `GroupNorm` on a group `G`, bundling
  `toGroupNorm.toGroupSeminorm.IsConjInvariant`, with `FunLike`, `GroupSeminormClass`,
  `GroupNormClass`, `isConjInvariant`, `ofIsConjInvariant`, `comap`, and `restrict`.
* `PaperLib.GroupNorm.ConjInvariant.NormSpace`, `PaperLib.GroupNorm.ConjInvariant.toNormSpace`,
  `PaperLib.GroupNorm.ConjInvariant.ofNormSpace`: bi-invariant normed group carrier.
* `PaperLib.GroupNorm.ConjInvariant.topology`, `PaperLib.GroupNorm.ConjInvariant.IsDiscrete`:
  norm-induced group topology and discreteness predicate on `G`.
* `PaperLib.GroupNorm.ConjInvariant.Completion`, `PaperLib.GroupNorm.ConjInvariant.toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.completionNorm`:
  metric/norm group completion with `MetricSpace`, `CompleteSpace`, `Group`, `NormedGroup`, and
  `IsTopologicalGroup` instances, together with the extended conjugation-invariant norm.
* `PaperLib.GroupNorm.ConjInvariant.completionSubgroupEquiv`: canonical topological group
  isomorphism `(ν.restrict K).Completion ≃ₜ* (K.map ν.toCompletion).topologicalClosure`.
* `PaperLib.GroupNorm.ConjInvariant.discreteNorm`: discrete conjugation-invariant norm benchmark.

## Main results

* `PaperLib.GroupNorm.ConjInvariant.map_conj`, `PaperLib.GroupNorm.ConjInvariant.map_conj_inv`,
  `PaperLib.GroupNorm.ConjInvariant.map_mul_comm`,
  `PaperLib.GroupNorm.ConjInvariant.abs_sub_le_map_inv_mul`,
  `PaperLib.GroupNorm.ConjInvariant.abs_sub_le_map_mul_inv`,
  `PaperLib.GroupNorm.ConjInvariant.map_commutatorElement_le_two_mul`,
  `PaperLib.GroupNorm.ConjInvariant.map_commutatorElement_le_two_mul_right`,
  `PaperLib.GroupNorm.ConjInvariant.map_list_prod_le`: algebraic identities and commutator bounds.
* `PaperLib.GroupNorm.ConjInvariant.dist_mul_left`,
  `PaperLib.GroupNorm.ConjInvariant.dist_mul_right`,
  `PaperLib.GroupNorm.ConjInvariant.dist_inv_inv`,
  `PaperLib.GroupNorm.ConjInvariant.dist_mul_mul_le`,
  `PaperLib.GroupNorm.ConjInvariant.uniformContinuous_mul`,
  `PaperLib.GroupNorm.ConjInvariant.uniformContinuous_inv`: bi-invariance and uniform continuity on
  `ν.NormSpace`.
* `PaperLib.GroupNorm.ConjInvariant.isTopologicalGroup_topology`,
  `PaperLib.GroupNorm.ConjInvariant.isometry_comap`,
  `PaperLib.GroupNorm.ConjInvariant.topology_comap`,
  `PaperLib.GroupNorm.ConjInvariant.isEmbedding_comap`,
  `PaperLib.GroupNorm.ConjInvariant.mem_nhds_one_topology_iff`,
  `PaperLib.GroupNorm.ConjInvariant.topology_eq_iff`,
  `PaperLib.GroupNorm.ConjInvariant.isDiscrete_iff`,
  `PaperLib.GroupNorm.ConjInvariant.not_isDiscrete_iff`,
  `PaperLib.GroupNorm.ConjInvariant.not_isDiscrete_iff_le`,
  `PaperLib.GroupNorm.ConjInvariant.isDiscrete_of_finite`,
  `PaperLib.GroupNorm.ConjInvariant.isDiscrete_comap_equiv`: topological group, pullback
  embedding, and discreteness characterizations.
* `PaperLib.GroupNorm.ConjInvariant.isometry_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.denseRange_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.injective_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.norm_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.dist_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.completion_dist_mul_left`,
  `PaperLib.GroupNorm.ConjInvariant.completion_dist_mul_right`,
  `PaperLib.GroupNorm.ConjInvariant.completion_dist_inv_inv`,
  `PaperLib.GroupNorm.ConjInvariant.completion_dist_mul_mul_le`,
  `PaperLib.GroupNorm.ConjInvariant.completion_norm_conj`,
  `PaperLib.GroupNorm.ConjInvariant.completion_norm_conj_inv`,
  `PaperLib.GroupNorm.ConjInvariant.completionNorm_apply`: isometric dense embedding,
  bi-invariance, and conjugation-invariant norm on `ν.Completion`.
* `PaperLib.GroupNorm.ConjInvariant.finiteIndex_topologicalClosure_map_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.isOpen_topologicalClosure_map_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.norm_le_of_mem_topologicalClosure_map_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.profinite_completion_of_forall_pos_exists_finiteIndex`:
  finite-index closure properties and the profinite completion criterion.
* `PaperLib.GroupNorm.ConjInvariant.isDiscrete_discreteNorm`: discreteness of the discrete norm.

## References

* Dmitri Burago, Sergei Ivanov, and Leonid Polterovich, *Conjugation-invariant norms on groups of
  geometric origin*, Adv. Stud. Pure Math. **52** (2008), 221–250, `doi:10.2969/aspm/05210221`.
* Luis Ribes and Pavel Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010,
  `doi:10.1007/978-3-642-01642-4`.
* John S. Wilson, *Profinite Groups*, Oxford University Press, 1998,
  `doi:10.1093/oso/9780198500827.001.0001`.
* Alexander Alois Trost, *The dichotomy property of ${\rm SL}_2(R)$-A short note*,
  arXiv:2202.08319 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped commutatorElement Pointwise

namespace PaperLib

namespace GroupNorm

/-- A conjugation-invariant norm on a group `G` is a `GroupNorm` whose underlying `GroupSeminorm`
satisfies `GroupSeminorm.IsConjInvariant`, i.e., `ν (a * b * a⁻¹) = ν b` for all `a, b : G`. -/
structure ConjInvariant (G : Type*) [Group G] extends _root_.GroupNorm G where
  /-- Conjugation invariance (`GroupSeminorm.IsConjInvariant`) of the underlying `GroupNorm`. -/
  protected isConjInvariant' : toGroupNorm.toGroupSeminorm.IsConjInvariant

namespace ConjInvariant

section Basic

variable {G H : Type*} [Group G] [Group H]

instance instFunLike : FunLike (ConjInvariant G) G ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := g
    congr

instance instGroupSeminormClass : GroupSeminormClass (ConjInvariant G) G ℝ where
  map_one_eq_zero f := f.map_one'
  map_mul_le_add f := f.mul_le'
  map_inv_eq_map f := f.inv'

instance instGroupNormClass : GroupNormClass (ConjInvariant G) G ℝ where
  eq_one_of_map_eq_zero f := f.eq_one_of_map_eq_zero' _

/-- Extensionality for `PaperLib.GroupNorm.ConjInvariant`. -/
@[ext]
theorem ext {ν₁ ν₂ : ConjInvariant G} (h : ∀ x, ν₁ x = ν₂ x) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

/-- Injectivity of coercion to `_root_.GroupNorm G`. -/
theorem toGroupNorm_injective :
    Function.Injective (toGroupNorm : ConjInvariant G → _root_.GroupNorm G) := by
  intro ν₁ ν₂ h
  ext x
  exact DFunLike.congr_fun h x

/-- Coercion of `ν.toGroupNorm` agrees with `ν`. -/
@[simp, grind =]
theorem coe_toGroupNorm (ν : ConjInvariant G) : ⇑ν.toGroupNorm = ν :=
  rfl

/-- The underlying `GroupSeminorm` of `ν` satisfies `GroupSeminorm.IsConjInvariant`. -/
theorem isConjInvariant (ν : ConjInvariant G) : ν.toGroupNorm.toGroupSeminorm.IsConjInvariant :=
  ν.isConjInvariant'

/-- Construct a `PaperLib.GroupNorm.ConjInvariant G` from a `GroupNorm G` and a proof of
`GroupSeminorm.IsConjInvariant`. -/
@[expose]
def ofIsConjInvariant (f : _root_.GroupNorm G) (hf : f.toGroupSeminorm.IsConjInvariant) :
    ConjInvariant G :=
  ⟨f, hf⟩

/-- Evaluating `ofIsConjInvariant f hf` agrees with `f`. -/
@[simp, grind =]
theorem ofIsConjInvariant_apply (f : _root_.GroupNorm G) (hf : f.toGroupSeminorm.IsConjInvariant)
    (x : G) : ofIsConjInvariant f hf x = f x :=
  rfl

/-- Evaluating a `PaperLib.GroupNorm.ConjInvariant` constructed via `mk` agrees with the underlying
`GroupNorm`. -/
@[simp, grind =]
theorem mk_apply (f : _root_.GroupNorm G) (hconj : f.toGroupSeminorm.IsConjInvariant) (x : G) :
    mk f hconj x = f x :=
  rfl

/-- Conjugation invariance of a `PaperLib.GroupNorm.ConjInvariant`. -/
@[simp, grind =]
theorem map_conj (ν : ConjInvariant G) (a b : G) : ν (a * b * a⁻¹) = ν b :=
  ν.isConjInvariant.map_conj b a

/-- Inverse-conjugation invariance of a `PaperLib.GroupNorm.ConjInvariant`. -/
@[simp, grind =]
theorem map_conj_inv (ν : ConjInvariant G) (a b : G) : ν (a⁻¹ * b * a) = ν b :=
  ν.isConjInvariant.map_inv_mul_mul b a

/-- A conjugation-invariant norm is invariant under swapping factors in a product. -/
theorem map_mul_comm (ν : ConjInvariant G) (a b : G) : ν (a * b) = ν (b * a) :=
  ν.isConjInvariant.map_mul_comm a b

/-- Reverse triangle inequality for a conjugation-invariant norm in left-quotient form. -/
theorem abs_sub_le_map_inv_mul (ν : ConjInvariant G) (a b : G) :
    |ν a - ν b| ≤ ν (a⁻¹ * b) := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : ν a ≤ ν b + ν (b⁻¹ * a) := by
      simpa [mul_assoc] using map_mul_le_add ν b (b⁻¹ * a)
    have hinv : ν (b⁻¹ * a) = ν (a⁻¹ * b) := by
      rw [← map_inv_eq_map ν (a⁻¹ * b), mul_inv_rev, inv_inv]
    linarith
  · have h2 : ν b ≤ ν a + ν (a⁻¹ * b) := by
      simpa [mul_assoc] using map_mul_le_add ν a (a⁻¹ * b)
    linarith

/-- Reverse triangle inequality for a conjugation-invariant norm in right-quotient form. -/
theorem abs_sub_le_map_mul_inv (ν : ConjInvariant G) (a b : G) :
    |ν a - ν b| ≤ ν (a * b⁻¹) := by
  have h := abs_sub_le_map_inv_mul ν a⁻¹ b⁻¹
  simpa [map_inv_eq_map, inv_inv] using h

/-- A conjugation-invariant norm bounds the commutator `⁅a, b⁆` by `2 * ν a`. -/
theorem map_commutatorElement_le_two_mul (ν : ConjInvariant G) (a b : G) :
    ν ⁅a, b⁆ ≤ 2 * ν a := by
  rw [commutatorElement_def, mul_assoc a b a⁻¹, mul_assoc a (b * a⁻¹) b⁻¹]
  calc
    ν (a * (b * a⁻¹ * b⁻¹)) ≤ ν a + ν (b * a⁻¹ * b⁻¹) := map_mul_le_add ν _ _
    _ = ν a + ν a⁻¹ := by rw [ν.map_conj]
    _ = 2 * ν a := by rw [map_inv_eq_map, two_mul]

/-- A conjugation-invariant norm bounds the commutator `⁅a, b⁆` by `2 * ν b`. -/
theorem map_commutatorElement_le_two_mul_right (ν : ConjInvariant G) (a b : G) :
    ν ⁅a, b⁆ ≤ 2 * ν b := by
  rw [commutatorElement_def]
  calc
    ν (a * b * a⁻¹ * b⁻¹) ≤ ν (a * b * a⁻¹) + ν b⁻¹ := map_mul_le_add ν _ _
    _ = ν b + ν b := by rw [ν.map_conj, map_inv_eq_map]
    _ = 2 * ν b := (two_mul _).symm

/-- Subadditivity of a conjugation-invariant norm along list products. -/
theorem map_list_prod_le (ν : ConjInvariant G) (l : List G) :
    ν l.prod ≤ (l.map ν).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa [List.prod_cons, List.map_cons, List.sum_cons] using
      (map_mul_le_add ν a l.prod).trans (add_le_add_right ih (ν a))

/-- Pullback of a conjugation-invariant group norm along an injective group homomorphism,
delegating to `GroupNorm.comp` and `GroupNorm.isConjInvariant_comp`. -/
def comap (ν : ConjInvariant G) (f : H →* G) (hf : Function.Injective f) :
    ConjInvariant H where
  toGroupNorm := ν.toGroupNorm.comp hf
  isConjInvariant' := _root_.GroupNorm.isConjInvariant_comp ν.isConjInvariant hf

/-- Underlying `GroupNorm` of `ν.comap f hf` is `ν.toGroupNorm.comp hf`. -/
@[simp, grind =]
theorem toGroupNorm_comap (ν : ConjInvariant G) (f : H →* G) (hf : Function.Injective f) :
    (ν.comap f hf).toGroupNorm = ν.toGroupNorm.comp hf := by
  rfl

/-- Evaluation of `PaperLib.GroupNorm.ConjInvariant.comap`. -/
@[simp, grind =]
theorem comap_apply (ν : ConjInvariant G) (f : H →* G) (hf : Function.Injective f)
    (x : H) : ν.comap f hf x = ν (f x) := by
  exact _root_.GroupNorm.comp_apply ν.toGroupNorm hf x

/-- Function-level unfolding of `PaperLib.GroupNorm.ConjInvariant.comap`. -/
theorem comap_def (ν : ConjInvariant G) (f : H →* G) (hf : Function.Injective f) :
    (ν.comap f hf : H → ℝ) = fun x ↦ ν (f x) :=
  funext (comap_apply ν f hf)

/-- Restriction of a conjugation-invariant group norm to a subgroup. -/
def restrict (ν : ConjInvariant G) (K : Subgroup G) : ConjInvariant K :=
  ν.comap K.subtype Subtype.val_injective

/-- Definitional unfolding of `PaperLib.GroupNorm.ConjInvariant.restrict`. -/
theorem restrict_def (ν : ConjInvariant G) (K : Subgroup G) :
    ν.restrict K = ν.comap K.subtype Subtype.val_injective := by
  rfl

/-- Evaluation of `PaperLib.GroupNorm.ConjInvariant.restrict`. -/
@[simp, grind =]
theorem restrict_apply (ν : ConjInvariant G) (K : Subgroup G) (x : K) :
    ν.restrict K x = ν x.val :=
  comap_apply ν K.subtype Subtype.val_injective x

end Basic

/-! ### 2. Bi-Invariant Normed Group Carrier, Topology, and Discreteness -/

section NormSpace

variable {G H : Type*} [Group G] [Group H]

/-- Type alias for `G` equipped with the bi-invariant normed group structure induced by `ν`. -/
def NormSpace (_ : ConjInvariant G) : Type _ := G

/-- Normed group structure on `ν.NormSpace` inherited directly from `GroupNorm.toNormedGroup`
applied to `ν.toGroupNorm`, with `‖x‖ = ν (ofNormSpace ν x)` and
`dist x y = ν ((ofNormSpace ν x)⁻¹ * ofNormSpace ν y)`. -/
@[no_expose]
noncomputable instance instNormedGroupNormSpace (ν : ConjInvariant G) :
    NormedGroup ν.NormSpace :=
  ν.toGroupNorm.toNormedGroup

/-- Canonical group isomorphism `G ≃* ν.NormSpace`. -/
noncomputable def toNormSpace (ν : ConjInvariant G) : G ≃* ν.NormSpace where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Canonical group isomorphism `ν.NormSpace ≃* G`. -/
noncomputable def ofNormSpace (ν : ConjInvariant G) : ν.NormSpace ≃* G :=
  (toNormSpace ν).symm

/-- The inverse of `toNormSpace ν` is `ofNormSpace ν`. -/
@[simp, grind =]
theorem toNormSpace_symm (ν : ConjInvariant G) :
    (toNormSpace ν).symm = ofNormSpace ν := by
  rfl

/-- The inverse of `ofNormSpace ν` is `toNormSpace ν`. -/
@[simp, grind =]
theorem ofNormSpace_symm (ν : ConjInvariant G) :
    (ofNormSpace ν).symm = toNormSpace ν := by
  rfl

/-- `toNormSpace ν` followed by `ofNormSpace ν` is the identity on `G`. -/
@[simp, grind =]
theorem ofNormSpace_toNormSpace (ν : ConjInvariant G) (g : G) :
    ofNormSpace ν (toNormSpace ν g) = g := by
  rfl

/-- `ofNormSpace ν` followed by `toNormSpace ν` is the identity on `ν.NormSpace`. -/
@[simp, grind =]
theorem toNormSpace_ofNormSpace (ν : ConjInvariant G) (x : ν.NormSpace) :
    toNormSpace ν (ofNormSpace ν x) = x := by
  rfl

/-- Formula for the norm on `ν.NormSpace`. -/
@[simp, grind =]
theorem normSpace_norm_eq (ν : ConjInvariant G) (x : ν.NormSpace) :
    ‖x‖ = ν (ofNormSpace ν x) := by
  rfl

/-- Formula for the distance on `ν.NormSpace`. -/
@[simp, grind =]
theorem normSpace_dist_eq (ν : ConjInvariant G) (x y : ν.NormSpace) :
    dist x y = ν ((ofNormSpace ν x)⁻¹ * ofNormSpace ν y) := by
  rfl

/-- Left-invariance of the metric on `ν.NormSpace`. -/
theorem dist_mul_left (ν : ConjInvariant G) (z x y : ν.NormSpace) :
    dist (z * x) (z * y) = dist x y := by
  simp only [normSpace_dist_eq, map_mul]
  congr 1
  group

/-- Right-invariance of the metric on `ν.NormSpace`, via
`GroupNorm.isConjInvariant_iff_dist_mul_right`. -/
theorem dist_mul_right (ν : ConjInvariant G) (x y z : ν.NormSpace) :
    dist (x * z) (y * z) = dist x y := by
  exact (_root_.GroupNorm.isConjInvariant_iff_dist_mul_right ν.toGroupNorm).mp
    ν.isConjInvariant x y z

/-- Inversion is an isometry on `ν.NormSpace`. -/
theorem dist_inv_inv (ν : ConjInvariant G) (x y : ν.NormSpace) :
    dist x⁻¹ y⁻¹ = dist x y := by
  simp only [normSpace_dist_eq, map_inv, inv_inv]
  rw [ν.map_mul_comm (ofNormSpace ν x) (ofNormSpace ν y)⁻¹, ← map_inv_eq_map ν]
  congr 1
  group

/-- Product distance bound on `ν.NormSpace`. -/
theorem dist_mul_mul_le (ν : ConjInvariant G) (x₁ x₂ y₁ y₂ : ν.NormSpace) :
    dist (x₁ * y₁) (x₂ * y₂) ≤ dist x₁ x₂ + dist y₁ y₂ := by
  calc
    dist (x₁ * y₁) (x₂ * y₂) ≤ dist (x₁ * y₁) (x₂ * y₁) + dist (x₂ * y₁) (x₂ * y₂) :=
      dist_triangle _ _ _
    _ = dist x₁ x₂ + dist y₁ y₂ := by rw [dist_mul_right, dist_mul_left]

/-- Multiplication on `ν.NormSpace` is jointly uniformly continuous. -/
theorem uniformContinuous_mul (ν : ConjInvariant G) :
    UniformContinuous (fun p : ν.NormSpace × ν.NormSpace ↦ p.1 * p.2) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun {p q} hpq ↦ ?_⟩
  have h1 : dist p.1 q.1 < ε / 2 := (le_max_left _ _).trans_lt hpq
  have h2 : dist p.2 q.2 < ε / 2 := (le_max_right _ _).trans_lt hpq
  calc
    dist (p.1 * p.2) (q.1 * q.2) ≤ dist p.1 q.1 + dist p.2 q.2 := dist_mul_mul_le ν _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Inversion on `ν.NormSpace` is uniformly continuous. -/
theorem uniformContinuous_inv (ν : ConjInvariant G) :
    UniformContinuous (Inv.inv : ν.NormSpace → ν.NormSpace) :=
  (Isometry.of_dist_eq (dist_inv_inv ν)).uniformContinuous

/-- `ν.NormSpace` is a uniform group. -/
instance instIsUniformGroupNormSpace (ν : ConjInvariant G) :
    IsUniformGroup ν.NormSpace where
  uniformContinuous_div := by
    have hcomp : UniformContinuous
        ((fun p : ν.NormSpace × ν.NormSpace ↦ p.1 * p.2) ∘
          fun p : ν.NormSpace × ν.NormSpace ↦ (p.1, p.2⁻¹)) :=
      (uniformContinuous_mul ν).comp
        (uniformContinuous_fst.prodMk ((uniformContinuous_inv ν).comp uniformContinuous_snd))
    simpa [Function.comp_def, div_eq_mul_inv] using hcomp

/-- `ν.NormSpace` is a topological group. -/
instance instIsTopologicalGroupNormSpace (ν : ConjInvariant G) :
    IsTopologicalGroup ν.NormSpace where
  continuous_mul := (uniformContinuous_mul ν).continuous
  continuous_inv := (uniformContinuous_inv ν).continuous

/-- The group topology on `G` induced by a conjugation-invariant group norm `ν`. -/
@[instance_reducible]
noncomputable def topology (ν : ConjInvariant G) : TopologicalSpace G :=
  TopologicalSpace.induced (toNormSpace ν) inferInstance

/-- The topology `ν.topology` makes `G` a topological group. -/
theorem isTopologicalGroup_topology (ν : ConjInvariant G) :
    @IsTopologicalGroup G ν.topology _ :=
  let _ := ν.topology
  Topology.IsInducing.isTopologicalGroup (toNormSpace ν) ⟨rfl⟩

/-- For any injective homomorphism `f : H →* G`, `f` is an isometry for the induced metric spaces
from `(ν.comap f hf).NormSpace` and `ν.NormSpace`. -/
theorem isometry_comap (ν : ConjInvariant G) (f : H →* G) (hf : Function.Injective f) :
    @Isometry H G
      (MetricSpace.induced (toNormSpace (ν.comap f hf))
        (toNormSpace (ν.comap f hf)).injective inferInstance).toPseudoEMetricSpace
      (MetricSpace.induced (toNormSpace ν)
        (toNormSpace ν).injective inferInstance).toPseudoEMetricSpace f := by
  let _mH : MetricSpace H :=
    MetricSpace.induced (toNormSpace (ν.comap f hf))
      (toNormSpace (ν.comap f hf)).injective inferInstance
  let _mG : MetricSpace G :=
    MetricSpace.induced (toNormSpace ν) (toNormSpace ν).injective inferInstance
  refine @Isometry.of_dist_eq H G _mH.toPseudoMetricSpace _mG.toPseudoMetricSpace f fun x y ↦ ?_
  change dist (toNormSpace ν (f x)) (toNormSpace ν (f y)) =
    dist (toNormSpace (ν.comap f hf) x) (toNormSpace (ν.comap f hf) y)
  simp only [normSpace_dist_eq, ofNormSpace_toNormSpace, comap_apply, map_inv, map_mul]

/-- For any injective homomorphism `f : H →* G`, the pullback norm topology
`(ν.comap f hf).topology` equals the topology induced from `ν.topology` along `f`. -/
theorem topology_comap (ν : ConjInvariant G) (f : H →* G) (hf : Function.Injective f) :
    (ν.comap f hf).topology = TopologicalSpace.induced f ν.topology := by
  let _mH : MetricSpace H :=
    MetricSpace.induced (toNormSpace (ν.comap f hf))
      (toNormSpace (ν.comap f hf)).injective inferInstance
  let _mG : MetricSpace G :=
    MetricSpace.induced (toNormSpace ν) (toNormSpace ν).injective inferInstance
  exact (@Isometry.isEmbedding H G _mH.toEMetricSpace _mG.toPseudoEMetricSpace f
    (isometry_comap ν f hf)).eq_induced

/-- For any injective homomorphism `f : H →* G`, `f` is a topological embedding from
`(H, (ν.comap f hf).topology)` into `(G, ν.topology)`. -/
theorem isEmbedding_comap (ν : ConjInvariant G) (f : H →* G) (hf : Function.Injective f) :
    @Topology.IsEmbedding H G (ν.comap f hf).topology ν.topology f :=
  @Topology.IsEmbedding.mk H G (ν.comap f hf).topology ν.topology f
    (@Topology.IsInducing.mk H G (ν.comap f hf).topology ν.topology f (topology_comap ν f hf))
    hf

/-- Neighborhoods of `1` in `ν.topology` are precisely supersets of open `ν`-balls around `1`. -/
theorem mem_nhds_one_topology_iff (ν : ConjInvariant G) {s : Set G} :
    s ∈ @nhds G ν.topology 1 ↔ ∃ ε > 0, {g : G | ν g < ε} ⊆ s := by
  let _ := ν.topology
  have hind : Topology.IsInducing (toNormSpace ν) := ⟨rfl⟩
  rw [hind.nhds_eq_comap, Filter.mem_comap]
  have h1 : toNormSpace ν 1 = 1 := map_one _
  rw [h1]
  have hbas := (NormedGroup.nhds_one_basis_norm_lt (E := ν.NormSpace))
  constructor
  · rintro ⟨t, ht, hsub⟩
    obtain ⟨ε, hε, hts⟩ := hbas.mem_iff.mp ht
    refine ⟨ε, hε, fun g hg ↦ hsub (hts ?_)⟩
    change ‖toNormSpace ν g‖ < ε
    simpa using hg
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨(toNormSpace ν) ⁻¹' s, hbas.mem_iff.mpr ⟨ε, hε, fun x (hx : ‖x‖ < ε) ↦ ?_⟩,
      fun _ hg ↦ hg⟩
    exact hsub (show ν ((toNormSpace ν).symm x) < ε from by simpa using hx)

/-- A topological group topology on `G` equals `ν.topology` if and only if the open `ν`-balls
around `1` form a neighborhood basis of `1`. -/
theorem topology_eq_iff [tG : TopologicalSpace G] [IsTopologicalGroup G]
    (ν : ConjInvariant G) :
    ν.topology = tG ↔
      (∀ ε > 0, {g : G | ν g < ε} ∈ nhds (1 : G)) ∧
        (∀ U ∈ nhds (1 : G), ∃ ε > 0, {g : G | ν g < ε} ⊆ U) := by
  have htop : @IsTopologicalGroup G ν.topology _ := isTopologicalGroup_topology ν
  rw [IsTopologicalGroup.ext_iff htop ‹_›, Filter.ext_iff]
  constructor
  · intro h
    refine ⟨fun ε hε ↦ (h _).mp ((mem_nhds_one_topology_iff ν).mpr ⟨ε, hε, Set.Subset.rfl⟩),
      fun U hU ↦ (mem_nhds_one_topology_iff ν).mp ((h U).mpr hU)⟩
  · rintro ⟨h1, h2⟩ U
    rw [mem_nhds_one_topology_iff ν]
    exact ⟨fun ⟨ε, hε, hsub⟩ ↦ mem_of_superset (h1 ε hε) hsub, h2 U⟩

/-- A conjugation-invariant group norm `ν` is discrete if `ν.topology` is the discrete
topology. -/
@[expose]
def IsDiscrete (ν : ConjInvariant G) : Prop :=
  @DiscreteTopology G ν.topology

/-- Definitional unfolding of `PaperLib.GroupNorm.ConjInvariant.IsDiscrete`. -/
theorem isDiscrete_def (ν : ConjInvariant G) :
    ν.IsDiscrete = @DiscreteTopology G ν.topology :=
  rfl

/-- A conjugation-invariant group norm is discrete if and only if its values on nontrivial
elements are bounded away from `0`. -/
@[grind =]
theorem isDiscrete_iff (ν : ConjInvariant G) :
    ν.IsDiscrete ↔ ∃ ε > 0, ∀ g : G, g ≠ 1 → ε ≤ ν g := by
  let _ := ν.topology
  have _ : IsTopologicalGroup G := isTopologicalGroup_topology ν
  constructor
  · intro h
    have _ : DiscreteTopology G := h
    have hmem : ({1} : Set G) ∈ 𝓝 (1 : G) := isOpen_discrete {1} |>.mem_nhds rfl
    obtain ⟨ε, hε, hsub⟩ := (mem_nhds_one_topology_iff ν).mp hmem
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    by_contra! hlt
    exact hg (hsub hlt)
  · rintro ⟨ε, hε, hle⟩
    have hns : DiscreteTopology ν.NormSpace :=
      DiscreteTopology.of_forall_le_norm' hε fun x hx ↦
        hle (ofNormSpace ν x) (fun h1 ↦ hx ((ofNormSpace ν).injective (by simpa using h1)))
    exact (Topology.IsEmbedding.discreteTopology
      ⟨⟨rfl⟩, (toNormSpace ν).injective⟩)

/-- Negated characterization of `IsDiscrete` using strict inequality `< ε`. -/
theorem not_isDiscrete_iff (ν : ConjInvariant G) :
    ¬ ν.IsDiscrete ↔ ∀ ε > 0, ∃ g : G, g ≠ 1 ∧ ν g < ε := by
  rw [isDiscrete_iff]
  push Not
  rfl

/-- Negated characterization of `IsDiscrete` using weak inequality `≤ ε`. -/
theorem not_isDiscrete_iff_le (ν : ConjInvariant G) :
    ¬ ν.IsDiscrete ↔ ∀ ε > 0, ∃ g : G, g ≠ 1 ∧ ν g ≤ ε := by
  rw [not_isDiscrete_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨g, hg, hlt⟩ := h ε hε
    exact ⟨g, hg, hlt.le⟩
  · obtain ⟨g, hg, hle⟩ := h (ε / 2) (half_pos hε)
    exact ⟨g, hg, hle.trans_lt (half_lt_self hε)⟩

/-- Every conjugation-invariant group norm on a finite group is discrete. -/
theorem isDiscrete_of_finite [Finite G] (ν : ConjInvariant G) : ν.IsDiscrete := by
  let _ := ν.topology
  have _ : T1Space G :=
    Topology.IsEmbedding.t1Space ⟨⟨rfl⟩, (toNormSpace ν).injective⟩
  exact Finite.instDiscreteTopology

/-- Discreteness of a conjugation-invariant group norm is preserved under group isomorphism. -/
theorem isDiscrete_comap_equiv (ν : ConjInvariant G) (e : H ≃* G) :
    (ν.comap e.toMonoidHom e.injective).IsDiscrete ↔ ν.IsDiscrete := by
  simp only [isDiscrete_iff]
  constructor
  · rintro ⟨ε, hε, hle⟩
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    simpa using hle (e.symm g) (fun h1 ↦ hg (by simpa using congrArg e h1))
  · rintro ⟨ε, hε, hle⟩
    refine ⟨ε, hε, fun h hh ↦ ?_⟩
    simpa using hle (e h) (fun h1 ↦ hh (e.injective (by simpa using h1)))

end NormSpace

/-! ### 3. Metric/Norm Completion and Profinite Criterion -/

section Completion

variable {G : Type*} [Group G]

/-- The uniform/metric completion of `G` with respect to the bi-invariant metric induced by `ν`. -/
def Completion (ν : ConjInvariant G) : Type _ :=
  UniformSpace.Completion ν.NormSpace

@[instance_reducible]
private noncomputable def completionMetricSpace (ν : ConjInvariant G) :
    MetricSpace ν.Completion :=
  inferInstanceAs (MetricSpace (UniformSpace.Completion ν.NormSpace))

/-- Uniform embedding of `ν.NormSpace` into `ν.Completion`. -/
private noncomputable def coeCompletion (ν : ConjInvariant G) (x : ν.NormSpace) : ν.Completion :=
  (x : UniformSpace.Completion ν.NormSpace)

@[instance_reducible]
private noncomputable def completionGroup (ν : ConjInvariant G) : Group ν.Completion where
  mul := UniformSpace.Completion.map₂ (· * ·)
  one := ((1 : ν.NormSpace) : UniformSpace.Completion ν.NormSpace)
  inv := UniformSpace.Completion.map (·⁻¹)
  mul_assoc a b c := by
    let a' : UniformSpace.Completion ν.NormSpace := a
    let b' : UniformSpace.Completion ν.NormSpace := b
    let c' : UniformSpace.Completion ν.NormSpace := c
    change UniformSpace.Completion.map₂ (· * ·)
        (UniformSpace.Completion.map₂ (· * ·) a' b') c' =
      UniformSpace.Completion.map₂ (· * ·) a'
        (UniformSpace.Completion.map₂ (· * ·) b' c')
    refine UniformSpace.Completion.induction_on₃ a' b' c'
      (isClosed_eq
        (UniformSpace.Completion.continuous_map₂
          (UniformSpace.Completion.continuous_map₂ continuous_fst
            (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        (UniformSpace.Completion.continuous_map₂ continuous_fst
          (UniformSpace.Completion.continuous_map₂
            (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
      fun x y z ↦ ?_
    simp only [UniformSpace.Completion.map₂_coe_coe _ _ _ (uniformContinuous_mul ν), mul_assoc]
  one_mul a := by
    let a' : UniformSpace.Completion ν.NormSpace := a
    change UniformSpace.Completion.map₂ (· * ·)
        ((1 : ν.NormSpace) : UniformSpace.Completion ν.NormSpace) a' = a'
    refine UniformSpace.Completion.induction_on a'
      (isClosed_eq (UniformSpace.Completion.continuous_map₂ continuous_const continuous_id)
        continuous_id)
      fun x ↦ ?_
    rw [UniformSpace.Completion.map₂_coe_coe _ _ _ (uniformContinuous_mul ν), one_mul]
  mul_one a := by
    let a' : UniformSpace.Completion ν.NormSpace := a
    change UniformSpace.Completion.map₂ (· * ·) a'
        ((1 : ν.NormSpace) : UniformSpace.Completion ν.NormSpace) = a'
    refine UniformSpace.Completion.induction_on a'
      (isClosed_eq (UniformSpace.Completion.continuous_map₂ continuous_id continuous_const)
        continuous_id)
      fun x ↦ ?_
    rw [UniformSpace.Completion.map₂_coe_coe _ _ _ (uniformContinuous_mul ν), mul_one]
  inv_mul_cancel a := by
    let a' : UniformSpace.Completion ν.NormSpace := a
    change UniformSpace.Completion.map₂ (· * ·) (UniformSpace.Completion.map (·⁻¹) a') a' =
      ((1 : ν.NormSpace) : UniformSpace.Completion ν.NormSpace)
    refine UniformSpace.Completion.induction_on a'
      (isClosed_eq
        (UniformSpace.Completion.continuous_map₂ UniformSpace.Completion.continuous_map
          continuous_id)
        continuous_const)
      fun x ↦ ?_
    rw [UniformSpace.Completion.map_coe (uniformContinuous_inv ν),
      UniformSpace.Completion.map₂_coe_coe _ _ _ (uniformContinuous_mul ν), inv_mul_cancel]

private theorem coeCompletion_mul (ν : ConjInvariant G) (a b : ν.NormSpace) :
    @HMul.hMul ν.Completion ν.Completion ν.Completion
        (@instHMul ν.Completion (completionGroup ν).toMul)
        (coeCompletion ν a) (coeCompletion ν b) =
      coeCompletion ν (a * b) :=
  (UniformSpace.Completion.map₂_coe_coe a b (· * ·) (uniformContinuous_mul ν))

/-- Normed group structure on `ν.Completion`. -/
@[no_expose]
noncomputable instance instNormedGroupCompletion (ν : ConjInvariant G) :
    NormedGroup ν.Completion where
  toGroup := completionGroup ν
  toMetricSpace := completionMetricSpace ν
  norm := UniformSpace.Completion.extension (norm : ν.NormSpace → ℝ)
  dist_eq x y := by
    let _ := completionGroup ν
    let _ := completionMetricSpace ν
    let x' : UniformSpace.Completion ν.NormSpace := x
    let y' : UniformSpace.Completion ν.NormSpace := y
    change @dist (UniformSpace.Completion ν.NormSpace)
        UniformSpace.Completion.instMetricSpace.toPseudoMetricSpace.toDist x' y' =
      UniformSpace.Completion.extension (norm : ν.NormSpace → ℝ)
        (UniformSpace.Completion.map₂ (· * ·) (UniformSpace.Completion.map (·⁻¹) x') y')
    refine UniformSpace.Completion.induction_on₂ x' y' ?_ fun a b ↦ ?_
    · refine isClosed_eq UniformSpace.Completion.uniformContinuous_dist.continuous ?_
      refine (UniformSpace.Completion.continuous_extension
        (α := ν.NormSpace) (β := ℝ)).comp ?_
      exact UniformSpace.Completion.continuous_map₂
        (UniformSpace.Completion.continuous_map.comp continuous_fst) continuous_snd
    · rw [UniformSpace.Completion.map_coe (uniformContinuous_inv ν),
        UniformSpace.Completion.map₂_coe_coe _ _ _ (uniformContinuous_mul ν),
        UniformSpace.Completion.extension_coe (uniformContinuous_norm' (E := ν.NormSpace)),
        UniformSpace.Completion.dist_eq, dist_eq_norm_inv_mul]

/-- Metric space structure on `ν.Completion`. -/
noncomputable instance instMetricSpaceCompletion (ν : ConjInvariant G) :
    MetricSpace ν.Completion :=
  (instNormedGroupCompletion ν).toMetricSpace

/-- Group structure on `ν.Completion` extending multiplication and inversion from `ν.NormSpace`. -/
noncomputable instance instGroupCompletion (ν : ConjInvariant G) :
    Group ν.Completion :=
  (instNormedGroupCompletion ν).toGroup

/-- `ν.Completion` is a complete metric space. -/
instance instCompleteSpaceCompletion (ν : ConjInvariant G) :
    CompleteSpace ν.Completion :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion ν.NormSpace))

/-- `ν.Completion` is a topological group. -/
instance instIsTopologicalGroupCompletion (ν : ConjInvariant G) :
    IsTopologicalGroup ν.Completion where
  continuous_mul :=
    (UniformSpace.Completion.continuous_map₂
      (α := ν.NormSpace) (β := ν.NormSpace) (γ := ν.NormSpace) continuous_fst continuous_snd)
  continuous_inv :=
    (UniformSpace.Completion.continuous_map (α := ν.NormSpace) (β := ν.NormSpace))

/-- Canonical group homomorphism from `G` to its norm completion `ν.Completion`. -/
noncomputable def toCompletion (ν : ConjInvariant G) : G →* ν.Completion where
  toFun g := ((toNormSpace ν g : ν.NormSpace) : UniformSpace.Completion ν.NormSpace)
  map_one' := rfl
  map_mul' a b := by
    change coeCompletion ν (toNormSpace ν (a * b)) =
      coeCompletion ν (toNormSpace ν a) * coeCompletion ν (toNormSpace ν b)
    rw [map_mul]
    exact (coeCompletion_mul ν (toNormSpace ν a) (toNormSpace ν b)).symm

/-- The canonical map `ν.toCompletion` sends `g` to the completion coercion of `toNormSpace ν g`. -/
private theorem coe_toCompletion (ν : ConjInvariant G) (g : G) :
    (ν.toCompletion g : UniformSpace.Completion ν.NormSpace) =
      ((toNormSpace ν g : ν.NormSpace) : UniformSpace.Completion ν.NormSpace) := by
  rfl

/-- The canonical map `ν.toCompletion : G →* ν.Completion` is an isometry for the metric on `G`
induced from `ν.NormSpace`. -/
theorem isometry_toCompletion (ν : ConjInvariant G) :
    @Isometry G ν.Completion
      (MetricSpace.induced (toNormSpace ν) (toNormSpace ν).injective
        inferInstance).toPseudoEMetricSpace
      inferInstance ν.toCompletion := by
  let _mG : MetricSpace G :=
    MetricSpace.induced (toNormSpace ν) (toNormSpace ν).injective inferInstance
  exact @Isometry.of_dist_eq G ν.Completion _mG.toPseudoMetricSpace
    (instMetricSpaceCompletion ν).toPseudoMetricSpace ν.toCompletion fun g h ↦
    UniformSpace.Completion.dist_eq (toNormSpace ν g) (toNormSpace ν h)

/-- The image of `ν.toCompletion` is dense in `ν.Completion`. -/
theorem denseRange_toCompletion (ν : ConjInvariant G) :
    DenseRange ν.toCompletion := by
  intro z
  let z' : UniformSpace.Completion ν.NormSpace := z
  have hz : z' ∈ closure (Set.range ((↑) : ν.NormSpace → UniformSpace.Completion ν.NormSpace)) :=
    UniformSpace.Completion.denseRange_coe z'
  have hrange : Set.range (fun g : G ↦ (ν.toCompletion g : UniformSpace.Completion ν.NormSpace)) =
      Set.range ((↑) : ν.NormSpace → UniformSpace.Completion ν.NormSpace) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨toNormSpace ν g, (coe_toCompletion ν g).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨ofNormSpace ν x, coe_toCompletion ν (ofNormSpace ν x)⟩
  change z' ∈ closure
    (Set.range (fun g : G ↦ (ν.toCompletion g : UniformSpace.Completion ν.NormSpace)))
  rwa [hrange]

/-- The canonical map `ν.toCompletion : G →* ν.Completion` is injective. -/
theorem injective_toCompletion (ν : ConjInvariant G) :
    Function.Injective ν.toCompletion := by
  intro a b hab
  have hab' : ((toNormSpace ν a : ν.NormSpace) : UniformSpace.Completion ν.NormSpace) =
      ((toNormSpace ν b : ν.NormSpace) : UniformSpace.Completion ν.NormSpace) := hab
  exact (toNormSpace ν).injective (UniformSpace.Completion.coe_injective ν.NormSpace hab')

/-- The norm of `ν.toCompletion g` in `ν.Completion` equals `ν g`. -/
@[simp, grind =]
theorem norm_toCompletion (ν : ConjInvariant G) (g : G) :
    ‖ν.toCompletion g‖ = ν g := by
  have h : ‖ν.toCompletion g‖ =
      UniformSpace.Completion.extension (norm : ν.NormSpace → ℝ)
        ((toNormSpace ν g : ν.NormSpace) : UniformSpace.Completion ν.NormSpace) := by
    rfl
  rw [h, UniformSpace.Completion.extension_coe (uniformContinuous_norm' (E := ν.NormSpace))]
  rfl

/-- The distance between `ν.toCompletion g` and `ν.toCompletion h` in `ν.Completion` equals
`ν (g⁻¹ * h)`. -/
@[simp, grind =]
theorem dist_toCompletion (ν : ConjInvariant G) (g h : G) :
    dist (ν.toCompletion g) (ν.toCompletion h) = ν (g⁻¹ * h) := by
  rw [dist_eq_norm_inv_mul, ← map_inv, ← map_mul, norm_toCompletion]

/-- Left-invariance of the metric on `ν.Completion`. -/
theorem completion_dist_mul_left (ν : ConjInvariant G) (z x y : ν.Completion) :
    dist (z * x) (z * y) = dist x y := by
  simp only [dist_eq_norm_inv_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Right-invariance of the metric on `ν.Completion`. -/
theorem completion_dist_mul_right (ν : ConjInvariant G) (x y z : ν.Completion) :
    dist (x * z) (y * z) = dist x y := by
  let x' : UniformSpace.Completion ν.NormSpace := x
  let y' : UniformSpace.Completion ν.NormSpace := y
  let z' : UniformSpace.Completion ν.NormSpace := z
  have hclosed : IsClosed {q : ν.Completion × ν.Completion × ν.Completion |
      dist (q.1 * q.2.2) (q.2.1 * q.2.2) = dist q.1 q.2.1} :=
    isClosed_eq
      ((continuous_fst.mul (continuous_snd.comp continuous_snd)).dist
        ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)))
      (continuous_fst.dist (continuous_fst.comp continuous_snd))
  refine UniformSpace.Completion.induction_on₃ (α := ν.NormSpace) (β := ν.NormSpace)
    (γ := ν.NormSpace) (p := fun u v w : ν.Completion ↦ dist (u * w) (v * w) = dist u v)
    x' y' z' hclosed fun a b c ↦ ?_
  let a' : ν.Completion := (a : UniformSpace.Completion ν.NormSpace)
  let b' : ν.Completion := (b : UniformSpace.Completion ν.NormSpace)
  let c' : ν.Completion := (c : UniformSpace.Completion ν.NormSpace)
  have ha : a' = ν.toCompletion (ofNormSpace ν a) := rfl
  have hb : b' = ν.toCompletion (ofNormSpace ν b) := rfl
  have hc : c' = ν.toCompletion (ofNormSpace ν c) := rfl
  change dist (a' * c') (b' * c') = dist a' b'
  rw [ha, hb, hc, ← map_mul ν.toCompletion, ← map_mul ν.toCompletion, dist_toCompletion,
    dist_toCompletion]
  simpa only [normSpace_dist_eq, map_mul] using dist_mul_right ν a b c

/-- Inversion is an isometry on `ν.Completion`. -/
theorem completion_dist_inv_inv (ν : ConjInvariant G) (x y : ν.Completion) :
    dist x⁻¹ y⁻¹ = dist x y := by
  let x' : UniformSpace.Completion ν.NormSpace := x
  let y' : UniformSpace.Completion ν.NormSpace := y
  have hclosed : IsClosed {q : ν.Completion × ν.Completion | dist q.1⁻¹ q.2⁻¹ = dist q.1 q.2} :=
    isClosed_eq
      ((continuous_inv.comp continuous_fst).dist (continuous_inv.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  refine UniformSpace.Completion.induction_on₂ (α := ν.NormSpace) (β := ν.NormSpace)
    (p := fun u v : ν.Completion ↦ dist u⁻¹ v⁻¹ = dist u v)
    x' y' hclosed fun a b ↦ ?_
  let a' : ν.Completion := (a : UniformSpace.Completion ν.NormSpace)
  let b' : ν.Completion := (b : UniformSpace.Completion ν.NormSpace)
  have ha : a' = ν.toCompletion (ofNormSpace ν a) := rfl
  have hb : b' = ν.toCompletion (ofNormSpace ν b) := rfl
  change dist a'⁻¹ b'⁻¹ = dist a' b'
  rw [ha, hb, ← map_inv ν.toCompletion, ← map_inv ν.toCompletion, dist_toCompletion,
    dist_toCompletion]
  simpa only [normSpace_dist_eq, map_inv] using dist_inv_inv ν a b

/-- Product distance bound on `ν.Completion`. -/
theorem completion_dist_mul_mul_le (ν : ConjInvariant G) (x₁ x₂ y₁ y₂ : ν.Completion) :
    dist (x₁ * y₁) (x₂ * y₂) ≤ dist x₁ x₂ + dist y₁ y₂ := by
  calc
    dist (x₁ * y₁) (x₂ * y₂) ≤ dist (x₁ * y₁) (x₂ * y₁) + dist (x₂ * y₁) (x₂ * y₂) :=
      dist_triangle _ _ _
    _ = dist x₁ x₂ + dist y₁ y₂ := by
      rw [completion_dist_mul_right, completion_dist_mul_left]

/-- Conjugation invariance of the norm on `ν.Completion`. -/
@[simp, grind =]
theorem completion_norm_conj (ν : ConjInvariant G) (a b : ν.Completion) :
    ‖a * b * a⁻¹‖ = ‖b‖ := by
  calc
    ‖a * b * a⁻¹‖ = dist (a * b * a⁻¹) 1 := (dist_one_right _).symm
    _ = dist (a * b * a⁻¹) (a * 1 * a⁻¹) := by simp
    _ = dist (a * b) (a * 1) := completion_dist_mul_right ν (a * b) (a * 1) a⁻¹
    _ = dist b 1 := completion_dist_mul_left ν a b 1
    _ = ‖b‖ := dist_one_right _

/-- Inverse-conjugation invariance of the norm on `ν.Completion`. -/
@[simp, grind =]
theorem completion_norm_conj_inv (ν : ConjInvariant G) (a b : ν.Completion) :
    ‖a⁻¹ * b * a‖ = ‖b‖ := by
  simpa using completion_norm_conj ν a⁻¹ b

/-- The extended norm on `ν.Completion` bundled as a conjugation-invariant group norm. -/
noncomputable def completionNorm (ν : ConjInvariant G) : ConjInvariant ν.Completion :=
  ofIsConjInvariant
    { toFun := norm
      map_one' := norm_one'
      mul_le' := norm_mul_le'
      inv' := norm_inv'
      eq_one_of_map_eq_zero' := fun _ ↦ norm_eq_zero'.mp }
    ((GroupSeminorm.isConjInvariant_iff _).mpr fun b a ↦ completion_norm_conj ν a b)

/-- Evaluating `ν.completionNorm` agrees with the norm `‖·‖` on `ν.Completion`. -/
@[simp, grind =]
theorem completionNorm_apply (ν : ConjInvariant G) (z : ν.Completion) :
    ν.completionNorm z = ‖z‖ := by
  rfl

/-- Canonical topological group isomorphism between the completion of the restricted norm on a
subgroup `K ≤ G` and the topological closure of `K.map ν.toCompletion` in `ν.Completion`. -/
noncomputable def completionSubgroupEquiv (ν : ConjInvariant G) (K : Subgroup G) :
    (ν.restrict K).Completion ≃ₜ* (K.map ν.toCompletion).topologicalClosure := by
  let ι : (ν.restrict K).NormSpace →* ν.NormSpace :=
    (toNormSpace ν).toMonoidHom.comp (K.subtype.comp (ofNormSpace (ν.restrict K)).toMonoidHom)
  have hι_iso : Isometry ι := by
    refine MonoidHomClass.isometry_of_norm ι fun x ↦ ?_
    simp [ι]
  let φ : (ν.restrict K).Completion → ν.Completion := UniformSpace.Completion.map ι
  have hφ_iso : Isometry φ :=
    (hι_iso.completion_map : Isometry
      (UniformSpace.Completion.map ι :
        UniformSpace.Completion (ν.restrict K).NormSpace → UniformSpace.Completion ν.NormSpace))
  have hφ_closedEmb : Topology.IsClosedEmbedding φ := hφ_iso.isClosedEmbedding
  have hφ_coe : ∀ k : K, φ ((ν.restrict K).toCompletion k) = ν.toCompletion k.val := fun k ↦ by
    have hlhs : φ ((ν.restrict K).toCompletion k) =
        UniformSpace.Completion.map ι
          ((toNormSpace (ν.restrict K) k : (ν.restrict K).NormSpace) :
            UniformSpace.Completion (ν.restrict K).NormSpace) := by
      rfl
    rw [hlhs, UniformSpace.Completion.map_coe hι_iso.uniformContinuous]
    rfl
  let Φ : (ν.restrict K).Completion →* ν.Completion :=
    { toFun := φ
      map_one' := by
        rw [← map_one (ν.restrict K).toCompletion, hφ_coe, Subgroup.coe_one, map_one]
      map_mul' := fun x y ↦ by
        refine UniformSpace.Completion.induction_on₂ (α := (ν.restrict K).NormSpace)
          (β := (ν.restrict K).NormSpace)
          (p := fun u v : (ν.restrict K).Completion ↦ φ (u * v) = φ u * φ v)
          x y
          (isClosed_eq (hφ_iso.continuous.comp continuous_mul)
            ((hφ_iso.continuous.comp continuous_fst).mul
              (hφ_iso.continuous.comp continuous_snd)))
          fun a b ↦ ?_
        let a' : (ν.restrict K).Completion :=
          (a : UniformSpace.Completion (ν.restrict K).NormSpace)
        let b' : (ν.restrict K).Completion :=
          (b : UniformSpace.Completion (ν.restrict K).NormSpace)
        have ha' : a' = (ν.restrict K).toCompletion (ofNormSpace (ν.restrict K) a) := rfl
        have hb' : b' = (ν.restrict K).toCompletion (ofNormSpace (ν.restrict K) b) := rfl
        change φ (a' * b') = φ a' * φ b'
        rw [ha', hb', ← map_mul, hφ_coe, hφ_coe, hφ_coe, Subgroup.coe_mul, map_mul] }
  have hΦ_range : Φ.range = (K.map ν.toCompletion).topologicalClosure := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine UniformSpace.Completion.induction_on x
        ((Subgroup.isClosed_topologicalClosure _).preimage hφ_iso.continuous)
        fun a ↦ ?_
      have ha : (a : UniformSpace.Completion (ν.restrict K).NormSpace) =
          (ν.restrict K).toCompletion (ofNormSpace (ν.restrict K) a) := rfl
      change Φ ((a : UniformSpace.Completion (ν.restrict K).NormSpace) :
        (ν.restrict K).Completion) ∈ (K.map ν.toCompletion).topologicalClosure
      rw [ha]
      have hval : Φ ((ν.restrict K).toCompletion (ofNormSpace (ν.restrict K) a)) =
          ν.toCompletion (ofNormSpace (ν.restrict K) a).val := hφ_coe _
      rw [hval]
      exact Subgroup.le_topologicalClosure _ ⟨_, (ofNormSpace (ν.restrict K) a).property, rfl⟩
    · refine Subgroup.topologicalClosure_minimal _ ?_ hφ_closedEmb.isClosed_range
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨(ν.restrict K).toCompletion ⟨g, hg⟩, hφ_coe ⟨g, hg⟩⟩
  let e : (ν.restrict K).Completion →* (K.map ν.toCompletion).topologicalClosure :=
    Φ.codRestrict _ fun x ↦ hΦ_range ▸ ⟨x, rfl⟩
  have he_surj : Function.Surjective e := by
    rintro ⟨y, hy⟩
    rw [← hΦ_range] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have he_emb : Topology.IsEmbedding e :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hφ_closedEmb.isEmbedding
  exact ContinuousMulEquiv.mk' (he_emb.toHomeomorphOfSurjective he_surj) (map_mul e)

/-- Evaluating `completionSubgroupEquiv` on `(ν.restrict K).toCompletion k` returns
`ν.toCompletion k.1` inside `ν.Completion`. -/
@[simp, grind =]
theorem coe_completionSubgroupEquiv_toCompletion (ν : ConjInvariant G) (K : Subgroup G)
    (k : K) :
    ((ν.completionSubgroupEquiv K ((ν.restrict K).toCompletion k) : ν.Completion)) =
      ν.toCompletion k.val := by
  let ι : (ν.restrict K).NormSpace →* ν.NormSpace :=
    (toNormSpace ν).toMonoidHom.comp (K.subtype.comp (ofNormSpace (ν.restrict K)).toMonoidHom)
  have hι_iso : Isometry ι := by
    refine MonoidHomClass.isometry_of_norm ι fun x ↦ ?_
    simp [ι]
  have hsub : ((ν.completionSubgroupEquiv K ((ν.restrict K).toCompletion k) : ν.Completion)) =
      UniformSpace.Completion.map ι
        ((toNormSpace (ν.restrict K) k : (ν.restrict K).NormSpace) :
          UniformSpace.Completion (ν.restrict K).NormSpace) := by
    rfl
  rw [hsub, UniformSpace.Completion.map_coe hι_iso.uniformContinuous]
  rfl

/-- Evaluating `completionSubgroupEquiv` on `(ν.restrict K).toCompletion k` gives
`ν.toCompletion k.1` in `(K.map ν.toCompletion).topologicalClosure`. -/
theorem completionSubgroupEquiv_apply (ν : ConjInvariant G) (K : Subgroup G) (k : K) :
    ν.completionSubgroupEquiv K ((ν.restrict K).toCompletion k) =
      ⟨ν.toCompletion k.val, Subgroup.le_topologicalClosure _ ⟨k.val, k.property, rfl⟩⟩ :=
  Subtype.ext (coe_completionSubgroupEquiv_toCompletion ν K k)

/-- If `J ≤ G` has finite index, then `(J.map ν.toCompletion).topologicalClosure` has finite
index in `ν.Completion`. -/
theorem finiteIndex_topologicalClosure_map_toCompletion (ν : ConjInvariant G)
    (J : Subgroup G) [J.FiniteIndex] :
    (J.map ν.toCompletion).topologicalClosure.FiniteIndex := by
  let H : Subgroup ν.Completion := (J.map ν.toCompletion).topologicalClosure
  have hfinQ : Finite (G ⧸ J) := Subgroup.finite_quotient_of_finiteIndex
  let f : G ⧸ J → ν.Completion ⧸ H :=
    fun c ↦ QuotientGroup.mk (ν.toCompletion (Quotient.out c))
  suffices hsurj : Function.Surjective f from
    @Subgroup.finiteIndex_of_finite_quotient _ _ H (Finite.of_surjective f hsurj)
  let S : Set ν.Completion :=
    ⋃ c : G ⧸ J, (ν.toCompletion (Quotient.out c)) • (H : Set ν.Completion)
  have hS_closed : IsClosed S := by
    refine isClosed_iUnion_of_finite fun c ↦ ?_
    exact (Subgroup.isClosed_topologicalClosure _).leftCoset _
  have hS_range : Set.range ν.toCompletion ⊆ S := by
    rintro _ ⟨g, rfl⟩
    refine Set.mem_iUnion.mpr ⟨(QuotientGroup.mk g : G ⧸ J), ?_⟩
    rw [mem_leftCoset_iff, ← map_inv, ← map_mul]
    have hmemJ : (Quotient.out (QuotientGroup.mk g : G ⧸ J))⁻¹ * g ∈ J := by
      rw [← QuotientGroup.leftRel_apply]
      exact Quotient.exact (Quotient.out_eq (QuotientGroup.mk g : G ⧸ J))
    exact Subgroup.le_topologicalClosure _ ⟨_, hmemJ, rfl⟩
  have hS_univ : S = Set.univ := by
    rw [← Set.univ_subset_iff, ← (denseRange_toCompletion ν).closure_range]
    exact closure_minimal hS_range hS_closed
  intro q
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  have hzS : z ∈ S := hS_univ ▸ Set.mem_univ z
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hzS
  refine ⟨c, ?_⟩
  rw [mem_leftCoset_iff] at hc
  change QuotientGroup.mk (ν.toCompletion (Quotient.out c)) = QuotientGroup.mk z
  rw [QuotientGroup.eq]
  exact hc

/-- If `J ≤ G` has finite index, then `(J.map ν.toCompletion).topologicalClosure` is open in
`ν.Completion`. -/
theorem isOpen_topologicalClosure_map_toCompletion (ν : ConjInvariant G)
    (J : Subgroup G) [J.FiniteIndex] :
    IsOpen ((J.map ν.toCompletion).topologicalClosure : Set ν.Completion) := by
  have _ : (J.map ν.toCompletion).topologicalClosure.FiniteIndex :=
    finiteIndex_topologicalClosure_map_toCompletion ν J
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.isClosed_topologicalClosure _)

/-- If `ν g ≤ ε` for all `g ∈ J`, then `‖z‖ ≤ ε` for all
`z ∈ (J.map ν.toCompletion).topologicalClosure`. -/
theorem norm_le_of_mem_topologicalClosure_map_toCompletion (ν : ConjInvariant G)
    (J : Subgroup G) {ε : ℝ} (hε : ∀ g ∈ J, ν g ≤ ε)
    {z : ν.Completion} (hz : z ∈ (J.map ν.toCompletion).topologicalClosure) :
    ‖z‖ ≤ ε := by
  have hclosed : IsClosed {w : ν.Completion | ‖w‖ ≤ ε} :=
    isClosed_le continuous_norm' continuous_const
  have hsub : (J.map ν.toCompletion : Set ν.Completion) ⊆ {w : ν.Completion | ‖w‖ ≤ ε} := by
    rintro _ ⟨g, hg, rfl⟩
    simpa [norm_toCompletion] using hε g hg
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hz
  exact closure_minimal hsub hclosed hz

/-- **Profinite completion criterion.** If for every `ε > 0` there exists a finite-index subgroup
`U ≤ G` contained in the closed `ε`-ball `{g | ν g ≤ ε}`, then the completion `ν.Completion` is
compact and totally disconnected (hence profinite). -/
theorem profinite_completion_of_forall_pos_exists_finiteIndex
    (ν : ConjInvariant G)
    (h : ∀ ε > 0, ∃ U : Subgroup G, U.FiniteIndex ∧ ∀ u ∈ U, ν u ≤ ε) :
    CompactSpace ν.Completion ∧ TotallyDisconnectedSpace ν.Completion := by
  have htb : TotallyBounded (Set.univ : Set ν.Completion) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨U, hU_fi, hU_le⟩ := h (ε / 2) (half_pos hε)
    let H : Subgroup ν.Completion := (U.map ν.toCompletion).topologicalClosure
    have hH_fi : H.FiniteIndex := finiteIndex_topologicalClosure_map_toCompletion ν U
    have hfinQ : Finite (ν.Completion ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    refine ⟨Set.range (Quotient.out : ν.Completion ⧸ H → ν.Completion), Set.finite_range _, ?_⟩
    intro z _
    refine Set.mem_iUnion₂.mpr ⟨Quotient.out (QuotientGroup.mk z : ν.Completion ⧸ H),
      Set.mem_range_self _, ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm_inv_mul]
    have hmemH : (Quotient.out (QuotientGroup.mk z : ν.Completion ⧸ H))⁻¹ * z ∈ H := by
      rw [← QuotientGroup.leftRel_apply]
      exact Quotient.exact (Quotient.out_eq (QuotientGroup.mk z : ν.Completion ⧸ H))
    exact (norm_le_of_mem_topologicalClosure_map_toCompletion ν U hU_le hmemH).trans_lt
      (half_lt_self hε)
  have hcomp : CompactSpace ν.Completion :=
    isCompact_univ_iff.mp (isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isComplete_univ⟩)
  have hna : NonarchimedeanGroup ν.Completion := by
    refine ⟨fun V hV ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := (NormedGroup.nhds_one_basis_norm_lt (E := ν.Completion)).mem_iff.mp hV
    obtain ⟨U, hU_fi, hU_le⟩ := h (ε / 2) (half_pos hε)
    refine ⟨⟨(U.map ν.toCompletion).topologicalClosure,
      isOpen_topologicalClosure_map_toCompletion ν U⟩, fun z hz ↦ hball ?_⟩
    exact (norm_le_of_mem_topologicalClosure_map_toCompletion ν U hU_le hz).trans_lt
      (half_lt_self hε)
  have hts : TotallySeparatedSpace ν.Completion := NonarchimedeanGroup.instTotallySeparated
  exact ⟨hcomp, inferInstance⟩

end Completion

/-! ### 4. Discrete Norm Benchmark -/

section DiscreteNorm

/-- The discrete conjugation-invariant group norm on `G`, taking value `0` at `1` and `1` on
every non-identity element (packaging `(1 : GroupNorm G)`). -/
noncomputable def discreteNorm (G : Type*) [Group G] : ConjInvariant G := by
  classical
  exact ofIsConjInvariant (1 : _root_.GroupNorm G)
    ((GroupSeminorm.isConjInvariant_iff _).mpr fun b a ↦ by simp)

/-- Evaluating `discreteNorm G` at `1` returns `0`. -/
@[grind =]
theorem discreteNorm_apply_one (G : Type*) [Group G] : discreteNorm G 1 = 0 :=
  map_one_eq_zero (discreteNorm G)

/-- Evaluating `discreteNorm G` at a non-identity element returns `1`. -/
@[simp, grind =]
theorem discreteNorm_apply_of_ne_one {G : Type*} [Group G] {g : G} (hg : g ≠ 1) :
    discreteNorm G g = 1 := by
  classical
  simp [discreteNorm, hg]

/-- The discrete norm `discreteNorm G` induces the discrete topology on `G`. -/
theorem isDiscrete_discreteNorm (G : Type*) [Group G] : (discreteNorm G).IsDiscrete :=
  (isDiscrete_iff _).mpr ⟨1, one_pos, fun _ hg ↦ (discreteNorm_apply_of_ne_one hg).ge⟩

/-- Benchmark witness on the nontrivial group `Multiplicative (ZMod 2)`: the discrete norm takes
value `1` at the nontrivial element `Multiplicative.ofAdd 1`, is discrete, and has a compact
totally disconnected completion. -/
private theorem nontrivial_discreteNorm_multiplicative_zmodTwo :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      discreteNorm (Multiplicative (ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2)) = 1 ∧
      (discreteNorm (Multiplicative (ZMod 2))).IsDiscrete ∧
      CompactSpace (discreteNorm (Multiplicative (ZMod 2))).Completion ∧
      TotallyDisconnectedSpace (discreteNorm (Multiplicative (ZMod 2))).Completion := by
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  have hnt : Nontrivial (Multiplicative (ZMod 2)) := ⟨⟨Multiplicative.ofAdd 1, 1, hne⟩⟩
  have hfin : Finite (Multiplicative (ZMod 2)) :=
    Finite.of_equiv (ZMod 2) Multiplicative.toAdd.symm
  have hcomp_td :
      CompactSpace (discreteNorm (Multiplicative (ZMod 2))).Completion ∧
        TotallyDisconnectedSpace (discreteNorm (Multiplicative (ZMod 2))).Completion := by
    refine profinite_completion_of_forall_pos_exists_finiteIndex _ fun ε hε ↦ ?_
    refine ⟨⊥, Subgroup.finiteIndex_bot_iff.mpr hfin, fun u hu ↦ ?_⟩
    rw [Subgroup.mem_bot.mp hu, discreteNorm_apply_one]
    exact hε.le
  exact ⟨hnt, discreteNorm_apply_of_ne_one hne, isDiscrete_discreteNorm _, hcomp_td.1, hcomp_td.2⟩

end DiscreteNorm

end ConjInvariant

end GroupNorm

end PaperLib
