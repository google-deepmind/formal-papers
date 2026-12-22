/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.CliffordNormal
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Strong Semilattice Isomorphisms and Meldrum Nilpotency for Clifford Semigroups

This module formalizes Petrich's isomorphism theorem for strong semilattices of groups and
Meldrum's lower central series and nilpotency theory for inverse, Clifford, and additive inverse
semigroups, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Strong semilattice isomorphism theorem**: bundle equivalences `GroupBundleEquiv`,
   idempotent-poset and maximal-subgroup correspondences, and the bijection between
   `GroupBundleEquiv B₁ B₂` and multiplicative (or additive) semigroup isomorphisms.
2. **Commutators and lower central series**: inverse-semigroup commutators `[a, b] = a* b* a b`,
   commutator closures, Meldrum's lower central series `γ_n(S)`, and `IsNilpotentClifford`.
3. **Meldrum nilpotency**: normality and antitonicity of `γ_n(S)` in Clifford semigroups,
   commutativity characterization `γ_1(S) ⊆ E(S)`, fiberwise characterization on strong
   semilattices of groups, bounded nilpotency class characterizations, and finite simplification.
4. **Additive duality and witnesses**: additive counterparts on `AddInverseSemigroup`,
   `Multiplicative`/`Additive` bridges, and `[Nontrivial]` witnesses on `DihedralGroup 4`,
   `Equiv.Perm (Fin 3)`, and a two-fiber `Bool` bundle.

## Main definitions

- `Semigroup.IdempotentPoset.congr`, `Semigroup.StrongSemilattice.mulEquivToGroupInverse`,
  `Semigroup.StrongSemilattice.idempotentPosetOrderIso`,
  `Semigroup.StrongSemilattice.fiberMulEquivMaximalSubgroup`: idempotent-poset and fiber
  maximal-subgroup isomorphisms for strong semilattices of groups.
- `Semigroup.StrongSemilattice.GroupBundleEquiv`,
  `Semigroup.StrongSemilattice.GroupBundleEquiv.toMulEquiv`,
  `Semigroup.StrongSemilattice.GroupBundleEquiv.ofMulEquiv`,
  `Semigroup.StrongSemilattice.groupBundleEquivEquivMulEquiv`,
  `Semigroup.StrongSemilatticeBundle.ofAddGroup`: bundled group-bundle equivalences, their
  canonical equivalence with semigroup isomorphisms, and lifting of additive group bundles.
- `InverseSemigroup.comm`, `InverseSemigroup.commSubsemigroup`,
  `InverseSemigroup.commClosure`, `InverseSemigroup.lowerCentralSeries`,
  `InverseSemigroup.IsNilpotentClifford`: inverse-semigroup commutators, lower central series, and
  Meldrum nilpotency.
- `Semigroup.IsCliffordSemigroup.lowerCentralNormalSubset`: bundled normal subset `γ_n(S)` of a
  Clifford semigroup.
- `AddInverseSemigroup.addComm`, `AddInverseSemigroup.IsAddInverseSubsemigroup`,
  `AddInverseSemigroup.addClosure`, `AddInverseSemigroup.addCommClosure`,
  `AddInverseSemigroup.lowerCentralSeries`, `AddInverseSemigroup.IsNilpotentClifford`: additive
  commutators, closures, lower central series, and nilpotent Clifford predicate.

## Main results

- `Semigroup.StrongSemilattice.mulEquiv_iff_nonempty_groupBundleEquiv`,
  `Semigroup.StrongSemilattice.addEquiv_iff_nonempty_groupBundleEquiv`: Petrich's isomorphism
  theorem for strong semilattices of groups and its additive counterpart.
- `Semigroup.IsCliffordSemigroup.isNormalSubset_commClosure`,
  `Semigroup.IsCliffordSemigroup.isNormalSubset_lowerCentralSeries`,
  `Semigroup.IsCliffordSemigroup.lowerCentralSeries_antitone`,
  `Semigroup.IsCliffordSemigroup.lowerCentralSeries_one_subset_idempotents_iff`: normality,
  antitonicity, and commutativity criterion for `lowerCentralSeries` in Clifford semigroups.
- `Semigroup.StrongSemilatticeBundle.isInvariantNormalFamily_lowerCentralSeries`,
  `Semigroup.StrongSemilattice.mem_lowerCentralSeries_iff`,
  `InverseSemigroup.mem_lowerCentralSeries_groupAsInverseSemigroup_iff`,
  `InverseSemigroup.isNilpotentClifford_groupAsInverseSemigroup_iff`,
  `InverseSemigroup.isNilpotentClifford_strongSemilattice_iff`,
  `InverseSemigroup.isNilpotentClifford_strongSemilattice_iff_nilpotencyClass_bdd`,
  `InverseSemigroup.isNilpotentClifford_strongSemilattice_iff_forall_isNilpotent_of_finite`,
  `Semigroup.IsCliffordSemigroup.isNilpotentClifford_iff_bounded_class`: Meldrum's fiberwise and
  uniformly bounded nilpotency-class characterizations for strong semilattices and arbitrary
  Clifford semigroups.
- `AddInverseSemigroup.isNilpotentClifford_iff_multiplicative`,
  `AddInverseSemigroup.isNilpotentClifford_additive_iff`,
  `AddInverseSemigroup.isNilpotentClifford_congr`,
  `AddInverseSemigroup.isNilpotentClifford_of_addGroup_iff`,
  `AddInverseSemigroup.isNilpotentClifford_addGroup_iff`: additive duality and additive group
  specialization.
- `InverseSemigroup.exists_nontrivial_nilpotent_and_nonnilpotent_clifford`,
  `Semigroup.StrongSemilattice.exists_nontrivial_two_fiber_nilpotent_clifford_witness`,
  `AddInverseSemigroup.exists_nontrivial_nilpotent_clifford_witness`: `[Nontrivial]` separation
  witnesses on `DihedralGroup 4`, `Equiv.Perm (Fin 3)`, and a two-fiber `Bool` bundle.

## References

- A. H. Clifford, *Semigroups admitting relative inverses*, Ann. of Math. (2) **42** (1941),
  1037–1049, `doi:10.2307/1968781`.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Vol. I*, Mathematical
  Surveys **7**, American Mathematical Society, Providence, RI, 1961, ISBN 978-0-8218-0271-7,
  `doi:10.1090/surv/007.1`.
- M. Petrich, *Congruences on inverse semigroups*, J. Algebra **55** (1978), 231–256,
  `doi:10.1016/0021-8693(78)90219-3`.
- G. Kowol and H. Mitsch, *Nilpotent inverse semigroups with central idempotents*, Trans. Amer.
  Math. Soc. **271** (1982), 437–449, `doi:10.1090/s0002-9947-1982-0654843-3`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series **12**, Oxford University Press, 1995, ISBN 0-19-851194-9,
  `doi:10.1093/oso/9780198511946.001.0001`.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific,
  Singapore, 1998, ISBN 981-02-3316-7, `doi:10.1142/3645`.
* Francesco Catino, Marzia Mazzotta, Paola Stefanelli, *Solutions of the Yang-Baxter equation
  and strong semilattices of skew braces*, arXiv:2307.03540 (2023) (source licensed under CC BY
  4.0).

## Tags

Clifford semigroup, strong semilattice of groups, inverse semigroup, lower central series,
nilpotent Clifford semigroup, additive inverse semigroup
-/

public section

open scoped commutatorElement addCommutatorElement

/-! ### 1. Strong Semilattice Group Bundle Isomorphisms -/

namespace Semigroup

namespace IdempotentPoset

/-- Order isomorphism on `IdempotentPoset` induced by a semigroup isomorphism. -/
@[expose] def congr {S₁ S₂ : Type*} [Semigroup S₁] [Semigroup S₂] (e : S₁ ≃* S₂) :
    IdempotentPoset S₁ ≃o IdempotentPoset S₂ where
  toFun p := ⟨e p.val, by rw [IsIdempotentElem, ← map_mul, p.isIdempotent.eq]⟩
  invFun q := ⟨e.symm q.val, by rw [IsIdempotentElem, ← map_mul, q.isIdempotent.eq]⟩
  left_inv p := IdempotentPoset.ext (e.symm_apply_apply p.val)
  right_inv q := IdempotentPoset.ext (e.apply_symm_apply q.val)
  map_rel_iff' {p q} := by
    rw [IdempotentPoset.le_iff, IdempotentPoset.le_iff]
    change (e p.val * e q.val = e p.val ∧ e q.val * e p.val = e p.val) ↔
      (p.val * q.val = p.val ∧ q.val * p.val = p.val)
    exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨e.injective (by rw [map_mul]; exact h1), e.injective (by rw [map_mul]; exact h2)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rw [← map_mul, h1], by rw [← map_mul, h2]⟩⟩

@[simp, grind =] lemma congr_apply_val {S₁ S₂ : Type*} [Semigroup S₁] [Semigroup S₂]
    (e : S₁ ≃* S₂) (p : IdempotentPoset S₁) : (congr e p).val = e p.val := rfl

@[simp, grind =] lemma congr_symm_apply_val {S₁ S₂ : Type*} [Semigroup S₁] [Semigroup S₂]
    (e : S₁ ≃* S₂) (q : IdempotentPoset S₂) : ((congr e).symm q).val = e.symm q.val := rfl

end IdempotentPoset

namespace StrongSemilattice

private def groupCastEquiv {Y : Type*} {G : Y → Type*} [∀ α, Group (G α)]
    {α β : Y} (h : α = β) : G α ≃* G β := by subst h; exact MulEquiv.refl _

private lemma groupCastEquiv_rfl {Y : Type*} {G : Y → Type*} [∀ α, Group (G α)]
    (α : Y) (x : G α) : groupCastEquiv (G := G) rfl x = x := rfl

private lemma heq_groupCastEquiv {Y : Type*} {G : Y → Type*} [∀ α, Group (G α)]
    {α β : Y} (h : α = β) (x : G α) : HEq (groupCastEquiv (G := G) h x) x := by subst h; rfl

private lemma map_groupCastEquiv {Y : Type*} [SemilatticeInf Y] {G : Y → Type*}
    [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) {α₀ α₁ β₀ β₁ : Y}
    (hα : α₀ = α₁) (hβ : β₀ = β₁) (h₁ : β₁ ≤ α₁) (h₀ : β₀ ≤ α₀) (x : G α₀) :
    B.map h₁ (groupCastEquiv (G := G) hα x) = groupCastEquiv (G := G) hβ (B.map h₀ x) := by
  subst hα; subst hβ; rfl

private lemma mk_group_heq {Y : Type*} {G : Y → Type*} {α β : Y} (h : α = β)
    {x : G α} {y : G β} (hxy : HEq x y) :
    HEq (⟨x⟩ : GroupAsInverseSemigroup (G α)) (⟨y⟩ : GroupAsInverseSemigroup (G β)) := by
  subst h; cases hxy; rfl

private lemma heq_one_of_eq {Y : Type*} {G : Y → Type*} [∀ α, Group (G α)]
    {α β : Y} (h : α = β) : HEq (1 : G α) (1 : G β) := by subst h; rfl

private lemma heq_of_mk_eq {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]
    {B : StrongSemilatticeBundle Y G} {α₁ α₂ : Y} {x₁ : G α₁} {x₂ : G α₂}
    (h : (⟨α₁, ⟨x₁⟩⟩ : StrongSemilattice B.toGroupInverse) = ⟨α₂, ⟨x₂⟩⟩) : HEq x₁ x₂ := by
  have hi : α₁ = α₂ := congrArg StrongSemilattice.idx h; subst hi
  exact heq_of_eq (congrArg GroupAsInverseSemigroup.val
    ((StrongSemilattice.mk_inj_iff (B := B.toGroupInverse)).mp h))

private lemma eq_one_of_isIdempotentElem_group {G : Type*} [Group G]
    {g : GroupAsInverseSemigroup G} (hg : IsIdempotentElem g) : g.val = 1 :=
  mul_left_cancel ((congrArg GroupAsInverseSemigroup.val hg.eq).trans (mul_one g.val).symm)

section SingleBundle

variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]
  (B : StrongSemilatticeBundle Y G)

/-- Canonical isomorphism between `StrongSemilattice B` and `StrongSemilattice B.toGroupInverse`
for a bundle of groups `B`. -/
@[expose] def mulEquivToGroupInverse :
    StrongSemilattice B ≃* StrongSemilattice B.toGroupInverse where
  toFun p := ⟨p.idx, ⟨p.val⟩⟩; invFun q := ⟨q.idx, q.val.val⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] lemma mulEquivToGroupInverse_apply_idx (p : StrongSemilattice B) :
    (mulEquivToGroupInverse B p).idx = p.idx := rfl

@[simp, grind =] lemma mulEquivToGroupInverse_apply_val (p : StrongSemilattice B) :
    (mulEquivToGroupInverse B p).val.val = p.val := rfl

@[simp, grind =] lemma mulEquivToGroupInverse_symm_apply_idx
    (q : StrongSemilattice B.toGroupInverse) : ((mulEquivToGroupInverse B).symm q).idx = q.idx :=
  rfl

@[simp, grind =] lemma mulEquivToGroupInverse_symm_apply_val
    (q : StrongSemilattice B.toGroupInverse) :
    ((mulEquivToGroupInverse B).symm q).val = q.val.val := rfl

/-- Canonical order isomorphism $E(\mathcal{S}(Y; G_\alpha; \varphi_{\alpha,\beta})) \simeq_o Y$
between the idempotent poset of a strong semilattice of groups and its base semilattice. -/
def idempotentPosetOrderIso : IdempotentPoset (StrongSemilattice B.toGroupInverse) ≃o Y where
  toFun e := e.val.idx
  invFun α := ⟨⟨α, ⟨1⟩⟩, isIdempotentElem_iff.mpr (GroupAsInverseSemigroup.ext (mul_one 1))⟩
  left_inv e := IdempotentPoset.ext <| StrongSemilattice.ext rfl <| mk_group_heq rfl <|
    heq_of_eq (eq_one_of_isIdempotentElem_group (isIdempotentElem_iff.mp e.isIdempotent)).symm
  right_inv _ := rfl
  map_rel_iff' {e f} := by
    rw [IdempotentPoset.le_iff_mul_eq_left]
    have he1 : e.val.val.val = 1 :=
      eq_one_of_isIdempotentElem_group (isIdempotentElem_iff.mp e.isIdempotent)
    have hf1 : f.val.val.val = 1 :=
      eq_one_of_isIdempotentElem_group (isIdempotentElem_iff.mp f.isIdempotent)
    refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
    · have hidx : (e.val * f.val).idx = e.val.idx :=
        (mul_idx e.val f.val).trans (inf_eq_left.mpr hle)
      have hmul : (e.val * f.val).val.val = 1 := by
        change (B.toGroupInverse.map inf_le_left e.val.val *
          B.toGroupInverse.map inf_le_right f.val.val).val = 1
        rw [GroupAsInverseSemigroup.ext he1, GroupAsInverseSemigroup.ext hf1]
        change B.map inf_le_left 1 * B.map inf_le_right 1 = 1
        rw [B.map_one_of_group, B.map_one_of_group, mul_one]
      exact StrongSemilattice.ext hidx (mk_group_heq hidx
        ((heq_of_eq hmul).trans ((heq_one_of_eq hidx).trans (heq_of_eq he1.symm))))
    · have hidx := congrArg StrongSemilattice.idx h; rw [mul_idx] at hidx; exact inf_eq_left.mp hidx

@[simp, grind =] lemma idempotentPosetOrderIso_apply
    (e : IdempotentPoset (StrongSemilattice B.toGroupInverse)) :
    idempotentPosetOrderIso B e = e.val.idx := by rfl

@[simp, grind =] lemma idempotentPosetOrderIso_symm_apply_val (α : Y) :
    ((idempotentPosetOrderIso B).symm α).val = ⟨α, ⟨1⟩⟩ := by rfl

private lemma maximalSubgroup_idx_eq (α : Y)
    (p : IdempotentPoset.MaximalSubgroup ((idempotentPosetOrderIso B).symm α)) :
    p.val.idx = α := by
  have hp := ((isCliffordSemigroup_of_group B).mem_greenHClass_iff
    ((idempotentPosetOrderIso B).symm α).isIdempotent).mp p.mem
  have hi := congrArg StrongSemilattice.idx hp
  rwa [mul_idx, star_idx, inf_idem, idempotentPosetOrderIso_symm_apply_val] at hi

/-- Canonical group isomorphism between the $\alpha$-fiber $G_\alpha$ and the maximal subgroup
at the idempotent $\langle \alpha, 1 \rangle$ in `StrongSemilattice B.toGroupInverse`. -/
def fiberMulEquivMaximalSubgroup (α : Y) :
    G α ≃* IdempotentPoset.MaximalSubgroup ((idempotentPosetOrderIso B).symm α) where
  toFun x := ⟨⟨α, ⟨x⟩⟩, ((isCliffordSemigroup_of_group B).mem_greenHClass_iff
    ((idempotentPosetOrderIso B).symm α).isIdempotent).mpr (by
      rw [idempotentPosetOrderIso_symm_apply_val]
      change (⟨α, ⟨x⟩⟩ : StrongSemilattice B.toGroupInverse) * ⟨α, ⟨x⁻¹⟩⟩ = ⟨α, ⟨1⟩⟩
      rw [mk_mul_mk]; exact congrArg (mk α) (GroupAsInverseSemigroup.ext (mul_inv_cancel x)))⟩
  invFun p := groupCastEquiv (maximalSubgroup_idx_eq B α p) p.val.val.val
  left_inv x := groupCastEquiv_rfl α x
  right_inv p := IdempotentPoset.MaximalSubgroup.ext <|
    StrongSemilattice.ext (maximalSubgroup_idx_eq B α p).symm <|
      mk_group_heq (maximalSubgroup_idx_eq B α p).symm (heq_groupCastEquiv _ p.val.val.val)
  map_mul' x y := IdempotentPoset.MaximalSubgroup.ext <| by
    change (⟨α, ⟨x * y⟩⟩ : StrongSemilattice B.toGroupInverse) = ⟨α, ⟨x⟩⟩ * ⟨α, ⟨y⟩⟩
    exact (mk_mul_mk _ _).symm

@[simp, grind =] lemma fiberMulEquivMaximalSubgroup_apply_val (α : Y) (x : G α) :
    (fiberMulEquivMaximalSubgroup B α x).val = ⟨α, ⟨x⟩⟩ := by rfl

end SingleBundle

section GroupBundleEquivSection

variable {Y₁ Y₂ Y₃ : Type*} [SemilatticeInf Y₁] [SemilatticeInf Y₂] [SemilatticeInf Y₃]
variable {G₁ : Y₁ → Type*} {G₂ : Y₂ → Type*} {G₃ : Y₃ → Type*}
  [∀ α, Group (G₁ α)] [∀ α, Group (G₂ α)] [∀ α, Group (G₃ α)]
variable {B₁ : StrongSemilatticeBundle Y₁ G₁} {B₂ : StrongSemilatticeBundle Y₂ G₂}
  {B₃ : StrongSemilatticeBundle Y₃ G₃}

/-- Bundled isomorphism between strong semilattices of groups `B₁` and `B₂`, consisting of a
semilattice order isomorphism `idxEquiv : Y₁ ≃o Y₂` and compatible fiberwise group isomorphisms
`fiberEquiv α : G₁ α ≃* G₂ (idxEquiv α)`. -/
@[ext]
structure GroupBundleEquiv (B₁ : StrongSemilatticeBundle Y₁ G₁)
    (B₂ : StrongSemilatticeBundle Y₂ G₂) where
  /-- Order isomorphism between the underlying meet-semilattices. -/
  idxEquiv : Y₁ ≃o Y₂
  /-- Family of fiberwise group isomorphisms $G_{1,\alpha} \simeq^* G_{2,\eta(\alpha)}$. -/
  fiberEquiv : ∀ α : Y₁, G₁ α ≃* G₂ (idxEquiv α)
  /-- Compatibility of fiber isomorphisms with bundle connecting maps. -/
  comm : ∀ ⦃α β : Y₁⦄ (h : β ≤ α) (x : G₁ α),
    fiberEquiv β (B₁.map h x) = B₂.map (idxEquiv.map_rel_iff.mpr h) (fiberEquiv α x)

namespace GroupBundleEquiv

/-- Extensionality for `GroupBundleEquiv` from pointwise agreement on indices and fiber maps. -/
theorem ext_of_apply {φ ψ : GroupBundleEquiv B₁ B₂}
    (hidx : ∀ α : Y₁, φ.idxEquiv α = ψ.idxEquiv α)
    (hfiber : ∀ (α : Y₁) (x : G₁ α), HEq (φ.fiberEquiv α x) (ψ.fiberEquiv α x)) :
    φ = ψ := by
  rcases φ with ⟨η₁, f₁, c₁⟩; rcases ψ with ⟨η₂, f₂, c₂⟩
  have hη : η₁ = η₂ := OrderIso.ext (funext hidx); subst hη
  have hf : f₁ = f₂ := funext fun α ↦ MulEquiv.ext fun x ↦ eq_of_heq (hfiber α x)
  subst hf; rfl

/-- Identity group-bundle isomorphism on `B₁`. -/
@[expose] protected def refl (B₁ : StrongSemilatticeBundle Y₁ G₁) : GroupBundleEquiv B₁ B₁ where
  idxEquiv := OrderIso.refl Y₁; fiberEquiv α := MulEquiv.refl (G₁ α); comm _ _ _ _ := rfl

@[simp, grind =] lemma refl_idxEquiv (B₁ : StrongSemilatticeBundle Y₁ G₁) :
    (GroupBundleEquiv.refl B₁).idxEquiv = OrderIso.refl Y₁ := rfl

@[simp, grind =] lemma refl_fiberEquiv (B₁ : StrongSemilatticeBundle Y₁ G₁) (α : Y₁) :
    (GroupBundleEquiv.refl B₁).fiberEquiv α = MulEquiv.refl (G₁ α) := rfl

/-- Underlying `GroupHom` of a `GroupBundleEquiv`. -/
@[expose] def toGroupHom (φ : GroupBundleEquiv B₁ B₂) : GroupHom B₁ B₂ where
  idxHom := ⟨φ.idxEquiv, fun a b ↦ map_inf φ.idxEquiv a b⟩
  fiberHom α := (φ.fiberEquiv α).toMonoidHom
  comm _ _ h x := φ.comm h x

@[simp, grind =] lemma toGroupHom_idxHom_apply (φ : GroupBundleEquiv B₁ B₂) (α : Y₁) :
    φ.toGroupHom.idxHom α = φ.idxEquiv α := rfl

@[grind =] lemma toGroupHom_fiberHom_apply (φ : GroupBundleEquiv B₁ B₂) (α : Y₁) (x : G₁ α) :
    φ.toGroupHom.fiberHom α x = φ.fiberEquiv α x := rfl

/-- Inverse of a `GroupBundleEquiv`. -/
def symm (φ : GroupBundleEquiv B₁ B₂) : GroupBundleEquiv B₂ B₁ where
  idxEquiv := φ.idxEquiv.symm
  fiberEquiv β := (groupCastEquiv (φ.idxEquiv.apply_symm_apply β).symm).trans
    (φ.fiberEquiv (φ.idxEquiv.symm β)).symm
  comm {α β} h y := by
    let α' : Y₁ := φ.idxEquiv.symm α; let β' : Y₁ := φ.idxEquiv.symm β
    have h' : β' ≤ α' := φ.idxEquiv.symm.map_rel_iff.mpr h
    have hα : φ.idxEquiv α' = α := φ.idxEquiv.apply_symm_apply α
    have hβ : φ.idxEquiv β' = β := φ.idxEquiv.apply_symm_apply β
    apply (φ.fiberEquiv β').injective
    change (φ.fiberEquiv β')
        ((φ.fiberEquiv β').symm (groupCastEquiv hβ.symm (B₂.map h y))) =
      (φ.fiberEquiv β') (B₁.map h' ((φ.fiberEquiv α').symm (groupCastEquiv hα.symm y)))
    rw [MulEquiv.apply_symm_apply, φ.comm h', MulEquiv.apply_symm_apply,
      map_groupCastEquiv B₂ hα.symm hβ.symm (φ.idxEquiv.map_rel_iff.mpr h') h y]

@[simp, grind =] lemma symm_idxEquiv (φ : GroupBundleEquiv B₁ B₂) :
    φ.symm.idxEquiv = φ.idxEquiv.symm := by rfl

/-- Composition of `GroupBundleEquiv`s. -/
@[expose] def trans (φ : GroupBundleEquiv B₁ B₂) (ψ : GroupBundleEquiv B₂ B₃) :
    GroupBundleEquiv B₁ B₃ where
  idxEquiv := φ.idxEquiv.trans ψ.idxEquiv
  fiberEquiv α := (φ.fiberEquiv α).trans (ψ.fiberEquiv (φ.idxEquiv α))
  comm _ _ h x := by
    change (ψ.fiberEquiv (φ.idxEquiv _)) ((φ.fiberEquiv _) (B₁.map h x)) =
      B₃.map _ ((ψ.fiberEquiv (φ.idxEquiv _)) ((φ.fiberEquiv _) x))
    rw [φ.comm h x, ψ.comm (φ.idxEquiv.map_rel_iff.mpr h)]

@[simp, grind =] lemma trans_idxEquiv (φ : GroupBundleEquiv B₁ B₂) (ψ : GroupBundleEquiv B₂ B₃) :
    (φ.trans ψ).idxEquiv = φ.idxEquiv.trans ψ.idxEquiv := rfl

@[grind =] lemma trans_fiberEquiv_apply (φ : GroupBundleEquiv B₁ B₂)
    (ψ : GroupBundleEquiv B₂ B₃) (α : Y₁) (x : G₁ α) :
    (φ.trans ψ).fiberEquiv α x = ψ.fiberEquiv (φ.idxEquiv α) (φ.fiberEquiv α x) := rfl

private lemma fiber_symm_cast_heq (φ : GroupBundleEquiv B₁ B₂) {α' α : Y₁} (h : α' = α)
    (h2 : φ.idxEquiv α' = φ.idxEquiv α) (y : G₂ (φ.idxEquiv α)) :
    HEq ((φ.fiberEquiv α').symm (groupCastEquiv h2.symm y)) ((φ.fiberEquiv α).symm y) := by
  subst h; rfl

/-- Forward direction of Petrich's isomorphism theorem: a `GroupBundleEquiv B₁ B₂` induces
`StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse`. -/
def toMulEquiv (φ : GroupBundleEquiv B₁ B₂) :
    StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse where
  toFun := φ.toGroupHom.toMulHom
  invFun := φ.symm.toGroupHom.toMulHom
  left_inv := fun ⟨α, ⟨x⟩⟩ ↦ by
    have hidx : φ.idxEquiv.symm (φ.idxEquiv α) = α := φ.idxEquiv.left_inv α
    refine StrongSemilattice.ext hidx (mk_group_heq hidx ?_)
    exact (fiber_symm_cast_heq φ hidx (φ.idxEquiv.apply_symm_apply (φ.idxEquiv α))
      (φ.fiberEquiv α x)).trans (heq_of_eq (MulEquiv.symm_apply_apply (φ.fiberEquiv α) x))
  right_inv := fun ⟨β, ⟨y⟩⟩ ↦ by
    have hidx : φ.idxEquiv (φ.idxEquiv.symm β) = β := φ.idxEquiv.right_inv β
    refine StrongSemilattice.ext hidx (mk_group_heq hidx ?_)
    change (φ.fiberEquiv (φ.idxEquiv.symm β)) ((φ.fiberEquiv (φ.idxEquiv.symm β)).symm
      (groupCastEquiv (φ.idxEquiv.apply_symm_apply β).symm y)) ≍ y
    rw [MulEquiv.apply_symm_apply]; exact heq_groupCastEquiv _ y
  map_mul' := φ.toGroupHom.toMulHom.map_mul'

@[simp, grind =] lemma toMulEquiv_apply (φ : GroupBundleEquiv B₁ B₂) (α : Y₁) (x : G₁ α) :
    φ.toMulEquiv ⟨α, ⟨x⟩⟩ = ⟨φ.idxEquiv α, ⟨φ.fiberEquiv α x⟩⟩ := by rfl

@[simp, grind =] lemma toMulEquiv_idx (φ : GroupBundleEquiv B₁ B₂)
    (p : StrongSemilattice B₁.toGroupInverse) : (φ.toMulEquiv p).idx = φ.idxEquiv p.idx := by rfl

@[simp, grind =] lemma toMulEquiv_symm (φ : GroupBundleEquiv B₁ B₂) :
    φ.toMulEquiv.symm = φ.symm.toMulEquiv := MulEquiv.ext fun _ ↦ rfl

@[simp, grind =] lemma toMulEquiv_refl (B₁ : StrongSemilatticeBundle Y₁ G₁) :
    (GroupBundleEquiv.refl B₁).toMulEquiv = MulEquiv.refl _ := MulEquiv.ext fun ⟨_, ⟨_⟩⟩ ↦ rfl

@[simp, grind =] lemma toMulEquiv_trans (φ : GroupBundleEquiv B₁ B₂) (ψ : GroupBundleEquiv B₂ B₃) :
    (φ.trans ψ).toMulEquiv = φ.toMulEquiv.trans ψ.toMulEquiv :=
  MulEquiv.ext fun ⟨_, ⟨_⟩⟩ ↦ rfl

private lemma comp_ofMulHom_id_left
    (e : StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse) :
    (GroupHom.ofMulHom e.symm.toMulHom).comp (GroupHom.ofMulHom e.toMulHom) = GroupHom.id B₁ := by
  have hmul : ((GroupHom.ofMulHom e.symm.toMulHom).comp (GroupHom.ofMulHom e.toMulHom)).toMulHom =
      (GroupHom.id B₁).toMulHom := MulHom.ext fun ⟨α, ⟨x⟩⟩ ↦ by
    change (GroupHom.ofMulHom e.symm.toMulHom).toMulHom
      ((GroupHom.ofMulHom e.toMulHom).toMulHom ⟨α, ⟨x⟩⟩) = ⟨α, ⟨x⟩⟩
    rw [GroupHom.toMulHom_ofMulHom, GroupHom.toMulHom_ofMulHom]; exact e.symm_apply_apply ⟨α, ⟨x⟩⟩
  rw [← GroupHom.ofMulHom_toMulHom (GroupHom.id B₁), ← hmul, GroupHom.ofMulHom_toMulHom]

private lemma comp_ofMulHom_id_right
    (e : StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse) :
    (GroupHom.ofMulHom e.toMulHom).comp (GroupHom.ofMulHom e.symm.toMulHom) = GroupHom.id B₂ :=
  comp_ofMulHom_id_left e.symm

private lemma fiberHom_eq_of_eq_id {χ : GroupHom B₁ B₁} (hχ : χ = GroupHom.id B₁)
    (α : Y₁) (x : G₁ α) : HEq (χ.fiberHom α x) x := by subst hχ; rfl

/-- Inverse direction of Petrich's isomorphism theorem: reconstruct a `GroupBundleEquiv B₁ B₂`
from any semigroup isomorphism `e : StrongSemilattice B₁.toGroupInverse ≃*
StrongSemilattice B₂.toGroupInverse`, induced on `IdempotentPoset` and fiber groups. -/
def ofMulEquiv
    (e : StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse) :
    GroupBundleEquiv B₁ B₂ :=
  let φ := GroupHom.ofMulHom e.toMulHom
  let ψ := GroupHom.ofMulHom e.symm.toMulHom
  have hL : ∀ α : Y₁, ψ.idxHom (φ.idxHom α) = α := fun α ↦
    congrArg (fun χ : GroupHom B₁ B₁ ↦ χ.idxHom α) (comp_ofMulHom_id_left e)
  have hR : ∀ β : Y₂, φ.idxHom (ψ.idxHom β) = β := fun β ↦
    congrArg (fun χ : GroupHom B₂ B₂ ↦ χ.idxHom β) (comp_ofMulHom_id_right e)
  { idxEquiv :=
      { toFun := φ.idxHom, invFun := ψ.idxHom, left_inv := hL, right_inv := hR
        map_rel_iff' := fun {α₁ α₂} ↦ ⟨fun h ↦ by
          have hm := OrderHomClass.mono ψ.idxHom h
          change ψ.idxHom (φ.idxHom α₁) ≤ ψ.idxHom (φ.idxHom α₂) at hm
          rwa [hL α₁, hL α₂] at hm, fun h ↦ OrderHomClass.mono φ.idxHom h⟩ }
    fiberEquiv := fun α ↦
      { toFun := φ.fiberHom α
        invFun := fun y ↦ groupCastEquiv (hL α) (ψ.fiberHom (φ.idxHom α) y)
        left_inv := fun x ↦ eq_of_heq <| (heq_groupCastEquiv (hL α) _).trans
          (fiberHom_eq_of_eq_id (comp_ofMulHom_id_left e) α x)
        right_inv := fun y ↦ by
          have hmap : ∀ {γ₁ γ₂ : Y₁} (h : γ₁ = γ₂) (z : G₁ γ₁),
              HEq (φ.fiberHom γ₂ (groupCastEquiv h z)) (φ.fiberHom γ₁ z) := by
            intro γ₁ γ₂ h z; subst h; rfl
          exact eq_of_heq ((hmap (hL α) _).trans
            (fiberHom_eq_of_eq_id (comp_ofMulHom_id_right e) (φ.idxHom α) y))
        map_mul' := (φ.fiberHom α).map_mul }
    comm := fun _ _ h x ↦ φ.comm h x }

@[simp, grind =] lemma ofMulEquiv_idxEquiv_apply
    (e : StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse)
    (α : Y₁) : (ofMulEquiv e).idxEquiv α = (e ⟨α, ⟨1⟩⟩).idx := by rfl

/-- The index order isomorphism of `GroupBundleEquiv.ofMulEquiv e` agrees with the
conjugate of `IdempotentPoset.congr e` by `idempotentPosetOrderIso`. -/
theorem ofMulEquiv_idxEquiv_eq
    (e : StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse) :
    (ofMulEquiv e).idxEquiv = (idempotentPosetOrderIso B₁).symm.trans
      ((IdempotentPoset.congr e).trans (idempotentPosetOrderIso B₂)) :=
  OrderIso.ext (funext fun _ ↦ rfl)

@[simp] theorem toMulEquiv_ofMulEquiv
    (e : StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse) :
    (ofMulEquiv e).toMulEquiv = e := MulEquiv.ext fun ⟨α, ⟨x⟩⟩ ↦ by
  change (GroupHom.ofMulHom e.toMulHom).toMulHom ⟨α, ⟨x⟩⟩ = e.toMulHom ⟨α, ⟨x⟩⟩
  rw [GroupHom.toMulHom_ofMulHom]

@[simp] theorem ofMulEquiv_toMulEquiv (φ : GroupBundleEquiv B₁ B₂) :
    ofMulEquiv φ.toMulEquiv = φ := ext_of_apply (fun _ ↦ rfl) fun α x ↦ by
  have h1 : (ofMulEquiv φ.toMulEquiv).toMulEquiv ⟨α, ⟨x⟩⟩ = φ.toMulEquiv ⟨α, ⟨x⟩⟩ := by
    rw [toMulEquiv_ofMulEquiv]
  rw [toMulEquiv_apply, toMulEquiv_apply] at h1; exact heq_of_mk_eq h1

end GroupBundleEquiv

/-- Canonical equivalence between `GroupBundleEquiv B₁ B₂` and multiplicative isomorphisms
`StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse`. -/
def groupBundleEquivEquivMulEquiv (B₁ : StrongSemilatticeBundle Y₁ G₁)
    (B₂ : StrongSemilatticeBundle Y₂ G₂) :
    GroupBundleEquiv B₁ B₂ ≃
      (StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse) where
  toFun := GroupBundleEquiv.toMulEquiv; invFun := GroupBundleEquiv.ofMulEquiv
  left_inv := GroupBundleEquiv.ofMulEquiv_toMulEquiv
  right_inv := GroupBundleEquiv.toMulEquiv_ofMulEquiv

@[simp, grind =] lemma groupBundleEquivEquivMulEquiv_apply (B₁ : StrongSemilatticeBundle Y₁ G₁)
    (B₂ : StrongSemilatticeBundle Y₂ G₂) (φ : GroupBundleEquiv B₁ B₂) :
    groupBundleEquivEquivMulEquiv B₁ B₂ φ = φ.toMulEquiv := by rfl

@[simp, grind =] lemma groupBundleEquivEquivMulEquiv_symm_apply
    (B₁ : StrongSemilatticeBundle Y₁ G₁) (B₂ : StrongSemilatticeBundle Y₂ G₂)
    (e : StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse) :
    (groupBundleEquivEquivMulEquiv B₁ B₂).symm e = GroupBundleEquiv.ofMulEquiv e := by rfl

/-- **Petrich's isomorphism theorem for strong semilattices of groups**: two strong semilattices
of groups are isomorphic iff there exists a `GroupBundleEquiv` between their bundles. -/
theorem mulEquiv_iff_nonempty_groupBundleEquiv (B₁ : StrongSemilatticeBundle Y₁ G₁)
    (B₂ : StrongSemilatticeBundle Y₂ G₂) :
    Nonempty (StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse) ↔
      Nonempty (GroupBundleEquiv B₁ B₂) :=
  (groupBundleEquivEquivMulEquiv B₁ B₂).symm.nonempty_congr

/-- **Additive strong semilattice isomorphism theorem**: two additive strong semilattices of
groups are additively isomorphic iff there exists a `GroupBundleEquiv` between their bundles. -/
theorem addEquiv_iff_nonempty_groupBundleEquiv (B₁ : StrongSemilatticeBundle Y₁ G₁)
    (B₂ : StrongSemilatticeBundle Y₂ G₂) :
    Nonempty (Additive (StrongSemilattice B₁.toGroupInverse) ≃+
      Additive (StrongSemilattice B₂.toGroupInverse)) ↔
      Nonempty (GroupBundleEquiv B₁ B₂) :=
  MulEquiv.toAdditive.symm.nonempty_congr.trans (mulEquiv_iff_nonempty_groupBundleEquiv B₁ B₂)

end GroupBundleEquivSection

end StrongSemilattice

namespace StrongSemilatticeBundle

section AddGroupBundle

variable {Y : Type*} [SemilatticeInf Y] {A : Y → Type*} [∀ α, AddGroup (A α)]
  (map : ∀ ⦃α β : Y⦄, β ≤ α → AddHom (A α) (A β))
  (map_refl : ∀ (α : Y) (x : A α), map le_rfl x = x)
  (map_comp : ∀ ⦃α β γ : Y⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : A α),
    map h₂ (map h₁ x) = map (h₂.trans h₁) x)

/-- Lift a functorial family of `AddHom` connecting maps on additive groups `A α` to a
`StrongSemilatticeBundle` over `Multiplicative ∘ A`. -/
@[expose] def ofAddGroup : StrongSemilatticeBundle Y (fun α ↦ Multiplicative (A α)) where
  map _ _ h := ⟨fun x ↦ Multiplicative.ofAdd (map h x.toAdd),
    fun x y ↦ Multiplicative.ext ((map h).map_add x.toAdd y.toAdd)⟩
  map_refl α x := Multiplicative.ext (map_refl α x.toAdd)
  map_comp _ _ _ h₁ h₂ x := Multiplicative.ext (map_comp h₁ h₂ x.toAdd)

@[simp, grind =] lemma ofAddGroup_map_apply {α β : Y} (h : β ≤ α) (x : Multiplicative (A α)) :
    (ofAddGroup map map_refl map_comp).map h x = Multiplicative.ofAdd (map h x.toAdd) := rfl

end AddGroupBundle

end StrongSemilatticeBundle

end Semigroup

section PaperLibGroupBundleEquivAPI

open Semigroup Semigroup.StrongSemilattice Semigroup.StrongSemilattice.GroupBundleEquiv

namespace PaperLib.Semigroup.StrongSemilattice.GroupBundleEquiv

variable {Y₁ Y₂ : Type*} [SemilatticeInf Y₁] [SemilatticeInf Y₂]
  {G₁ : Y₁ → Type*} {G₂ : Y₂ → Type*} [∀ α, Group (G₁ α)] [∀ α, Group (G₂ α)]
  {B₁ : StrongSemilatticeBundle Y₁ G₁} {B₂ : StrongSemilatticeBundle Y₂ G₂}

/-- Pointwise left-inverse identity on fiber elements for `(φ.symm).fiberEquiv`. -/
@[grind =] lemma symm_fiberEquiv_apply (φ : GroupBundleEquiv B₁ B₂) (α : Y₁) (x : G₁ α) :
    HEq (φ.symm.fiberEquiv (φ.idxEquiv α) (φ.fiberEquiv α x)) x := by
  have h : φ.symm.toMulEquiv ⟨φ.idxEquiv α, ⟨φ.fiberEquiv α x⟩⟩ = ⟨α, ⟨x⟩⟩ := by
    rw [← toMulEquiv_symm, ← toMulEquiv_apply, MulEquiv.symm_apply_apply]
  rw [toMulEquiv_apply] at h; exact heq_of_mk_eq h

/-- Pointwise evaluation of `GroupBundleEquiv.ofMulEquiv e` on `⟨α, ⟨x⟩⟩`. -/
@[simp, grind =] lemma ofMulEquiv_apply_mk
    (e : StrongSemilattice B₁.toGroupInverse ≃* StrongSemilattice B₂.toGroupInverse)
    (α : Y₁) (x : G₁ α) :
    (⟨(ofMulEquiv e).idxEquiv α, ⟨(ofMulEquiv e).fiberEquiv α x⟩⟩ :
      StrongSemilattice B₂.toGroupInverse) = e ⟨α, ⟨x⟩⟩ := by
  change (GroupHom.ofMulHom e.toMulHom).toMulHom ⟨α, ⟨x⟩⟩ = e.toMulHom ⟨α, ⟨x⟩⟩
  rw [GroupHom.toMulHom_ofMulHom]

/-- `GroupBundleEquiv.symm` is an involution. -/
@[simp, grind =] theorem symm_symm (φ : GroupBundleEquiv B₁ B₂) : φ.symm.symm = φ := by
  rw [← ofMulEquiv_toMulEquiv φ.symm.symm, ← toMulEquiv_symm, ← toMulEquiv_symm,
    MulEquiv.symm_symm, ofMulEquiv_toMulEquiv]

end PaperLib.Semigroup.StrongSemilattice.GroupBundleEquiv

end PaperLibGroupBundleEquivAPI

/-! ### 2. Commutators and Lower Central Series on Inverse Semigroups -/

namespace InverseSemigroup

section CommutatorsAndLCS

variable {S : Type*} [InverseSemigroup S]

/-- Inverse-semigroup commutator $[a, b] = a^* b^* a b$. -/
@[expose] def comm (a b : S) : S := star a * star b * a * b

/-- Definitional unfolding of `InverseSemigroup.comm`. -/
lemma comm_def (a b : S) : comm a b = star a * star b * a * b := rfl

@[simp, grind =] theorem star_comm (a b : S) : star (comm a b) = comm b a := by
  simp only [comm_def, star_mul, star_star, mul_assoc]

/-- On an idempotent $e \in E(S)$, $\mathrm{comm}\, e\, e = e$. -/
theorem comm_self_of_mem_idempotents {e : S} (he : e ∈ idempotents S) : comm e e = e := by
  rw [comm_def, star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he,
    mem_idempotents_iff.mp he, mem_idempotents_iff.mp he]

/-- Every semigroup homomorphism between inverse semigroups preserves `comm`. -/
theorem map_comm {T : Type*} [InverseSemigroup T] (f : S →ₙ* T) (a b : S) :
    f (comm a b) = comm (f a) (f b) := by simp only [comm_def, map_mul, map_star]

/-- In `GroupAsInverseSemigroup G`, `comm a b` corresponds to the group commutator `⁅a⁻¹, b⁻¹⁆`. -/
theorem comm_of_group {G : Type*} [Group G] (a b : Semigroup.GroupAsInverseSemigroup G) :
    (comm a b).val = ⁅a.val⁻¹, b.val⁻¹⁆ := by
  simp only [comm_def, commutatorElement_def, inv_inv]; rfl

/-- Inverse subsemigroup generated by commutators
$\{\mathrm{comm}\, a\, b \mid a \in A, b \in B\}$. -/
@[expose] def commSubsemigroup (A B : Set S) : InverseSubsemigroup S where
  carrier := {x : S | ∀ T : InverseSubsemigroup S, (∀ a ∈ A, ∀ b ∈ B, comm a b ∈ T) → x ∈ T}
  mul_mem' {_ _} ha hb T hT := T.mul_mem (ha T hT) (hb T hT)
  star_mem' {_} ha T hT := T.star_mem (ha T hT)

/-- Underlying carrier of `commSubsemigroup A B`. -/
@[expose] def commClosure (A B : Set S) : Set S := (commSubsemigroup A B : Set S)

/-- Definitional unfolding of `InverseSemigroup.commClosure`. -/
lemma commClosure_def (A B : Set S) : commClosure A B =
    {x : S | ∀ T : InverseSubsemigroup S, (∀ a ∈ A, ∀ b ∈ B, comm a b ∈ T) → x ∈ T} := rfl

@[simp, grind =] lemma coe_commSubsemigroup (A B : Set S) :
    (commSubsemigroup A B : Set S) = commClosure A B := rfl

@[simp, grind =] lemma mem_commSubsemigroup_iff (A B : Set S) {x : S} :
    x ∈ commSubsemigroup A B ↔ x ∈ commClosure A B := Iff.rfl

/-- `commClosure A B` is an inverse subsemigroup of `S`. -/
theorem isInverseSubsemigroup_commClosure (A B : Set S) :
    IsInverseSubsemigroup (commClosure A B) := (commSubsemigroup A B).isInverseSubsemigroup_coe

/-- Every commutator `comm a b` with `a ∈ A` and `b ∈ B` belongs to `commClosure A B`. -/
theorem comm_mem_commClosure {A B : Set S} {a b : S} (ha : a ∈ A) (hb : b ∈ B) :
    comm a b ∈ commClosure A B := fun _ hT ↦ hT a ha b hb

/-- Galois characterization for `commClosure A B` into an `InverseSubsemigroup`. -/
@[simp, grind =] theorem commClosure_subset_iff {A B : Set S} {T : InverseSubsemigroup S} :
    commClosure A B ⊆ T ↔ ∀ a ∈ A, ∀ b ∈ B, comm a b ∈ T :=
  ⟨fun h _ ha _ hb ↦ h (comm_mem_commClosure ha hb), fun h _ hx ↦ hx T h⟩

/-- Structural induction principle for membership in `commClosure A B`. -/
@[elab_as_elim]
theorem commClosure_induction {A B : Set S} {p : S → Prop}
    (mem : ∀ a ∈ A, ∀ b ∈ B, p (comm a b)) (mul : ∀ x y : S, p x → p y → p (x * y))
    (star : ∀ x : S, p x → p (star x)) {x : S} (hx : x ∈ commClosure A B) : p x :=
  hx ⟨{y : S | p y}, fun _ _ ha hb ↦ mul _ _ ha hb, fun _ ha ↦ star _ ha⟩ mem

/-- Monotonicity of `commClosure` in both arguments. -/
theorem commClosure_mono {A₁ A₂ B₁ B₂ : Set S} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    commClosure A₁ B₁ ⊆ commClosure A₂ B₂ :=
  (commClosure_subset_iff (T := commSubsemigroup A₂ B₂)).mpr fun _ ha _ hb ↦
    comm_mem_commClosure (hA ha) (hB hb)

/-- Symmetry of `commClosure`: `commClosure A B = commClosure B A`. -/
theorem commClosure_symm (A B : Set S) : commClosure A B = commClosure B A := Set.Subset.antisymm
  (commClosure_subset_iff.mpr fun a ha b hb ↦ by
    rw [← star_comm b a]; exact (commSubsemigroup B A).star_mem (comm_mem_commClosure hb ha))
  (commClosure_subset_iff.mpr fun b hb a ha ↦ by
    rw [← star_comm a b]; exact (commSubsemigroup A B).star_mem (comm_mem_commClosure ha hb))

/-- Any inverse-semigroup homomorphism transports `commClosure` on images. -/
theorem image_commClosure {T : Type*} [InverseSemigroup T] (f : S →ₙ* T) (A B : Set S) :
    f '' commClosure A B = commClosure (f '' A) (f '' B) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine (commClosure_subset_iff (T := InverseSubsemigroup.ofSet
      ((isInverseSubsemigroup_commClosure (f '' A) (f '' B)).preimage f))).mpr
      (fun a ha b hb ↦ ?_) hx
    change f (comm a b) ∈ commClosure (f '' A) (f '' B); rw [map_comm]
    exact comm_mem_commClosure (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb)
  · refine (commClosure_subset_iff (T := InverseSubsemigroup.ofSet
      ((isInverseSubsemigroup_commClosure A B).image f))).mpr ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨comm a b, comm_mem_commClosure ha hb, map_comm f a b⟩

/-- If `A` and `B` contain all idempotents, so does `commClosure A B`. -/
theorem idempotents_subset_commClosure_of_subset {A B : Set S}
    (hA : idempotents S ⊆ A) (hB : idempotents S ⊆ B) :
    idempotents S ⊆ commClosure A B := fun e he ↦ by
  rw [← comm_self_of_mem_idempotents he]; exact comm_mem_commClosure (hA he) (hB he)

/-- If `N` is a normal subset of `S`, then `commClosure N B ⊆ N`. -/
theorem IsNormalSubset.commClosure_subset_left {N : Set S} (hN : IsNormalSubset N) (B : Set S) :
    commClosure N B ⊆ N :=
  (commClosure_subset_iff (T := InverseSubsemigroup.ofSet hN.isInverseSubsemigroup)).mpr
    fun a ha b _ ↦ by
      rw [comm_def, mul_assoc (star a), mul_assoc (star a)]
      exact hN.mul_mem (hN.star_mem ha) (hN.star_conj_mem ha b)

/-- If `N` is a normal subset of `S`, then `commClosure A N ⊆ N`. -/
theorem IsNormalSubset.commClosure_subset_right {N : Set S} (hN : IsNormalSubset N) (A : Set S) :
    commClosure A N ⊆ N := by rw [commClosure_symm]; exact hN.commClosure_subset_left A

end CommutatorsAndLCS

/-- **Meldrum's lower central series** on an inverse semigroup `S`: $\gamma_0(S) = S$ and
$\gamma_{n+1}(S) = \langle \{ [a, b] \mid a \in \gamma_n(S), b \in S \} \rangle_{\mathrm{inv}}$. -/
@[expose] def lowerCentralSeries (S : Type*) [InverseSemigroup S] : ℕ → Set S
  | 0 => Set.univ
  | n + 1 => commClosure (lowerCentralSeries S n) Set.univ

@[simp, grind =] theorem lowerCentralSeries_zero (S : Type*) [InverseSemigroup S] :
    lowerCentralSeries S 0 = Set.univ := rfl

@[simp, grind =] theorem lowerCentralSeries_succ (S : Type*) [InverseSemigroup S] (n : ℕ) :
    lowerCentralSeries S (n + 1) = commClosure (lowerCentralSeries S n) Set.univ := rfl

/-- Every term of `lowerCentralSeries S` contains all idempotents of `S`. -/
theorem idempotents_subset_lowerCentralSeries (S : Type*) [InverseSemigroup S] (n : ℕ) :
    idempotents S ⊆ lowerCentralSeries S n :=
  Nat.rec (Set.subset_univ _)
    (fun _ ih ↦ idempotents_subset_commClosure_of_subset ih (Set.subset_univ _)) n

/-- Every term of `lowerCentralSeries S` is an inverse subsemigroup of `S`. -/
theorem isInverseSubsemigroup_lowerCentralSeries (S : Type*) [InverseSemigroup S] (n : ℕ) :
    IsInverseSubsemigroup (lowerCentralSeries S n) :=
  Nat.casesOn n ⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
    (fun _ ↦ isInverseSubsemigroup_commClosure _ _)

/-- Surjective inverse-semigroup homomorphisms map `lowerCentralSeries S n` onto
`lowerCentralSeries T n`. -/
theorem image_lowerCentralSeries {S T : Type*} [InverseSemigroup S] [InverseSemigroup T]
    (f : S →ₙ* T) (hf : Function.Surjective f) (n : ℕ) :
    f '' lowerCentralSeries S n = lowerCentralSeries T n := by
  induction n with
  | zero => simp only [lowerCentralSeries_zero, Set.image_univ_of_surjective hf]
  | succ n ih =>
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ, image_commClosure, ih,
      Set.image_univ_of_surjective hf]

/-- Multiplicative isomorphisms preserve and reflect membership in `lowerCentralSeries`. -/
@[simp, grind =] theorem mem_lowerCentralSeries_congr {S T : Type*} [InverseSemigroup S]
    [InverseSemigroup T] (e : S ≃* T) (n : ℕ) (x : S) :
    e x ∈ lowerCentralSeries T n ↔ x ∈ lowerCentralSeries S n := by
  rw [← image_lowerCentralSeries e.toMulHom e.surjective n]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- **Meldrum nilpotency**: an inverse semigroup `S` is a *nilpotent Clifford semigroup* if it is
Clifford and some term $\gamma_n(S)$ of its lower central series is contained in $E(S)$. -/
@[expose] def IsNilpotentClifford (S : Type*) [InverseSemigroup S] : Prop :=
  Semigroup.IsCliffordSemigroup S ∧ ∃ n : ℕ, lowerCentralSeries S n ⊆ idempotents S

/-- Definitional unfolding of `InverseSemigroup.IsNilpotentClifford`. -/
lemma isNilpotentClifford_def (S : Type*) [InverseSemigroup S] : IsNilpotentClifford S =
    (Semigroup.IsCliffordSemigroup S ∧ ∃ n : ℕ, lowerCentralSeries S n ⊆ idempotents S) := rfl

@[simp, grind =] theorem isNilpotentClifford_iff {S : Type*} [InverseSemigroup S] :
    IsNilpotentClifford S ↔
      Semigroup.IsCliffordSemigroup S ∧ ∃ n : ℕ, lowerCentralSeries S n ⊆ idempotents S := Iff.rfl

/-- Every nilpotent Clifford semigroup is a Clifford semigroup. -/
theorem IsNilpotentClifford.isCliffordSemigroup {S : Type*} [InverseSemigroup S]
    (h : IsNilpotentClifford S) : Semigroup.IsCliffordSemigroup S := h.1

/-- Equivalently, `IsNilpotentClifford S` holds iff `S` is Clifford and $\gamma_n(S) = E(S)$
for some $n$. -/
theorem isNilpotentClifford_iff_exists_eq_idempotents (S : Type*) [InverseSemigroup S] :
    IsNilpotentClifford S ↔
      Semigroup.IsCliffordSemigroup S ∧ ∃ n : ℕ, lowerCentralSeries S n = idempotents S :=
  ⟨fun ⟨hC, n, hn⟩ ↦ ⟨hC, n, Set.Subset.antisymm hn (idempotents_subset_lowerCentralSeries S n)⟩,
   fun ⟨hC, n, hn⟩ ↦ ⟨hC, n, hn ▸ Set.Subset.rfl⟩⟩

/-- `IsNilpotentClifford` is invariant under semigroup isomorphism. -/
theorem isNilpotentClifford_congr {S T : Type*} [InverseSemigroup S] [InverseSemigroup T]
    (e : S ≃* T) : IsNilpotentClifford S ↔ IsNilpotentClifford T := by
  have himg : e '' idempotents S = idempotents T := by
    ext t; refine ⟨?_, fun ht ↦ ⟨e.symm t, ?_, e.apply_symm_apply t⟩⟩
    · rintro ⟨s, hs, rfl⟩; rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp hs]
    · rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp ht]
  refine ⟨fun ⟨hC, n, hn⟩ ↦ ⟨hC.of_mulEquiv e, n, ?_⟩,
    fun ⟨hC, n, hn⟩ ↦ ⟨hC.of_mulEquiv e.symm, n, ?_⟩⟩
  · rw [← image_lowerCentralSeries e.toMulHom e.surjective n, ← himg]; exact Set.image_mono hn
  · rw [← image_lowerCentralSeries e.symm.toMulHom e.symm.surjective n]
    rintro _ ⟨t, ht, rfl⟩; rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp (hn ht)]

private lemma lowerCentralSeries_one_subset_idempotents_of_comm {S : Type*} [InverseSemigroup S]
    (hComm : ∀ a b : S, a * b = b * a) : lowerCentralSeries S 1 ⊆ idempotents S :=
  (commClosure_subset_iff
    (T := InverseSubsemigroup.ofSet (isInverseSubsemigroup_idempotents S))).mpr fun a _ b _ ↦ by
    change comm a b ∈ idempotents S
    rw [show comm a b = (star a * a) * (star b * b) from by
      rw [comm_def, mul_assoc (star a), hComm (star b) a]; simp only [mul_assoc]]
    exact mul_mem_idempotents (star_mul_self_mem_idempotents a) (star_mul_self_mem_idempotents b)

/-- Every commutative Clifford semigroup is nilpotent Clifford (of class at most $1$). -/
theorem isNilpotentClifford_of_comm {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) (hComm : ∀ a b : S, a * b = b * a) :
    IsNilpotentClifford S :=
  ⟨hC, 1, lowerCentralSeries_one_subset_idempotents_of_comm hComm⟩

end InverseSemigroup

/-! ### 3. Normality of Lower Central Series and Strong Semilattice Nilpotency -/

namespace Semigroup

section CliffordLowerCentralSeries

open _root_.InverseSemigroup

variable {S : Type*} [InverseSemigroup S]

private lemma star_conj_mul_of_clifford (hC : IsCliffordSemigroup S) (c x y : S) :
    star c * (x * y) * c = (star c * x * c) * (star c * y * c) := by
  calc star c * (x * y) * c
      = (star c * c * star c) * (x * y) * c := by rw [InverseSemigroup.star_mul_self_mul_star]
    _ = star c * ((c * star c) * x) * y * c := by simp only [mul_assoc]
    _ = star c * (x * (c * star c)) * y * c := by
          rw [hC (c * star c) (mul_star_self_mem_idempotents c) x]
    _ = (star c * x * c) * (star c * y * c) := by simp only [mul_assoc]

private lemma star_conj_star_of_clifford (c x : S) :
    star c * star x * c = star (star c * x * c) := by simp only [star_mul, star_star, mul_assoc]

/-- In a Clifford semigroup, `commClosure A B` of two normal subsets is a normal subset. -/
theorem IsCliffordSemigroup.isNormalSubset_commClosure (hC : IsCliffordSemigroup S)
    {A B : Set S} (hA : IsNormalSubset A) (hB : IsNormalSubset B) :
    IsNormalSubset (commClosure A B) := by
  have hI := isInverseSubsemigroup_commClosure A B
  refine hC.isNormalSubset_iff.mpr
    ⟨idempotents_subset_commClosure_of_subset hA.idempotents_subset hB.idempotents_subset, hI,
     fun n hn c ↦ ?_⟩
  refine commClosure_induction (A := A) (B := B)
    (p := fun m ↦ star c * m * c ∈ commClosure A B) (fun a ha b hb ↦ ?_)
    (fun x y hx hy ↦ by rw [star_conj_mul_of_clifford hC]; exact hI.mul_mem hx hy)
    (fun x hx ↦ by rw [star_conj_star_of_clifford]; exact hI.star_mem hx) hn
  have hconj : star c * comm a b * c = comm (star c * a * c) (star c * b * c) := by
    rw [comm_def, comm_def, star_conj_mul_of_clifford hC, star_conj_mul_of_clifford hC,
      star_conj_mul_of_clifford hC, star_conj_star_of_clifford, star_conj_star_of_clifford]
  rw [hconj]; exact comm_mem_commClosure (hA.star_conj_mem ha c) (hB.star_conj_mem hb c)

/-- In every Clifford semigroup, every term `lowerCentralSeries S n` is a normal subset. -/
theorem IsCliffordSemigroup.isNormalSubset_lowerCentralSeries (hC : IsCliffordSemigroup S)
    (n : ℕ) : InverseSemigroup.IsNormalSubset (InverseSemigroup.lowerCentralSeries S n) :=
  Nat.rec (isNormalSubset_univ S)
    (fun _ ih ↦ hC.isNormalSubset_commClosure ih (isNormalSubset_univ S)) n

/-- Bundled `CliffordNormalSubset S` corresponding to `lowerCentralSeries S n`. -/
@[expose] def IsCliffordSemigroup.lowerCentralNormalSubset (hC : IsCliffordSemigroup S) (n : ℕ) :
    CliffordNormalSubset S := CliffordNormalSubset.ofSet (hC.isNormalSubset_lowerCentralSeries n)

@[simp, grind =] lemma IsCliffordSemigroup.coe_lowerCentralNormalSubset
    (hC : IsCliffordSemigroup S) (n : ℕ) :
    (hC.lowerCentralNormalSubset n : Set S) = InverseSemigroup.lowerCentralSeries S n := rfl

/-- In a Clifford semigroup, `lowerCentralSeries S` is antitone. -/
theorem IsCliffordSemigroup.lowerCentralSeries_antitone (hC : IsCliffordSemigroup S) :
    Antitone (InverseSemigroup.lowerCentralSeries S) :=
  antitone_nat_of_succ_le fun n ↦
    (hC.isNormalSubset_lowerCentralSeries n).commClosure_subset_left Set.univ

/-- In a Clifford semigroup, $\gamma_1(S) \subseteq E(S)$ holds iff $S$ is commutative. -/
theorem IsCliffordSemigroup.lowerCentralSeries_one_subset_idempotents_iff
    (hC : IsCliffordSemigroup S) :
    InverseSemigroup.lowerCentralSeries S 1 ⊆ idempotents S ↔ ∀ a b : S, a * b = b * a := by
  refine ⟨fun h a b ↦ ?_, fun hComm ↦ lowerCentralSeries_one_subset_idempotents_of_comm hComm⟩
  have he_idem : comm a b = idem (comm a b) := (idem_eq_self_of_mem_idempotents
    (h (comm_mem_commClosure (Set.mem_univ a) (Set.mem_univ b)))).symm
  have hidem_ba : idem (comm a b) = idem (b * a) := by
    rw [comm_def, hC.idem_mul, hC.idem_mul, hC.idem_mul, hC.idem_star, hC.idem_star,
      mul_assoc (idem a), comm_of_idempotent (idem_mem_idempotents b) (idem_mem_idempotents a),
      ← mul_assoc (idem a), mul_assoc (idem a * idem a), idem_mul_idem, idem_mul_idem,
      comm_of_idempotent (idem_mem_idempotents a) (idem_mem_idempotents b), ← hC.idem_mul b a]
  calc a * b
      = (a * star a) * (b * star b) * (a * b) := by
          rw [← idem_def, ← idem_def, ← hC.idem_mul a b, idem_mul_self]
    _ = b * a * comm a b := by
          rw [← mul_assoc (a * star a) b (star b),
            hC (a * star a) (mul_star_self_mem_idempotents a) b, comm_def]; simp only [mul_assoc]
    _ = b * a := by rw [he_idem.trans hidem_ba, hC.mul_idem_self]

end CliffordLowerCentralSeries

section StrongSemilatticeLowerCentralSeries

open _root_.InverseSemigroup

/-- On a strong semilattice bundle of groups `B`, the fiberwise lower central series
$\alpha \mapsto \gamma_n(G_\alpha)$ forms an invariant normal family. -/
theorem StrongSemilatticeBundle.isInvariantNormalFamily_lowerCentralSeries
    {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]
    (B : StrongSemilatticeBundle Y G) (n : ℕ) :
    B.IsInvariantNormalFamily (fun α ↦ (⊤ : Subgroup (G α)).lowerCentralSeries n) := by
  refine ⟨fun α ↦ inferInstance, fun α β hle x hx ↦ ?_⟩
  let f : G α →* G β := MonoidHom.mk' (B.map hle) (B.map hle).map_mul'
  have hsub : ((⊤ : Subgroup (G α)).lowerCentralSeries n).map f ≤
      (⊤ : Subgroup (G β)).lowerCentralSeries n := by
    rw [Subgroup.map_lowerCentralSeries]; exact Subgroup.lowerCentralSeries_mono n le_top
  exact hsub (Subgroup.mem_map_of_mem f hx)

private lemma strongSemilattice_comm_mk {Y : Type*} [SemilatticeInf Y] {G : Y → Type*}
    [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) {α β : Y} (u : G α) (v : G β) :
    comm (⟨α, ⟨u⟩⟩ : StrongSemilattice B.toGroupInverse) ⟨β, ⟨v⟩⟩ =
      ⟨α ⊓ β, ⟨⁅(B.map (inf_le_left : α ⊓ β ≤ α) u)⁻¹,
        (B.map (inf_le_right : α ⊓ β ≤ β) v)⁻¹⁆⟩⟩ := by
  have h1 : (⟨α, ⟨u⁻¹⟩⟩ : StrongSemilattice B.toGroupInverse) * ⟨β, ⟨v⁻¹⟩⟩ =
      ⟨α ⊓ β, ⟨B.map inf_le_left u⁻¹ * B.map inf_le_right v⁻¹⟩⟩ := rfl
  change (⟨α, ⟨u⁻¹⟩⟩ : StrongSemilattice B.toGroupInverse) * ⟨β, ⟨v⁻¹⟩⟩ *
    ⟨α, ⟨u⟩⟩ * ⟨β, ⟨v⟩⟩ = _
  rw [h1, StrongSemilattice.mul_of_ge (B := B.toGroupInverse) inf_le_left,
    StrongSemilattice.mul_of_ge (B := B.toGroupInverse) inf_le_right]
  refine congrArg (StrongSemilattice.mk (α ⊓ β)) (GroupAsInverseSemigroup.ext ?_)
  change B.map inf_le_left u⁻¹ * B.map inf_le_right v⁻¹ * B.map inf_le_left u *
      B.map inf_le_right v =
    ⁅(B.map (inf_le_left : α ⊓ β ≤ α) u)⁻¹, (B.map (inf_le_right : α ⊓ β ≤ β) v)⁻¹⁆
  rw [B.map_inv_of_group, B.map_inv_of_group, commutatorElement_def, inv_inv, inv_inv]

/-- **Fiberwise characterization of the lower central series** on a strong semilattice of groups:
$\langle \alpha, x \rangle \in \gamma_n(\mathcal{S})$ iff $x \in \gamma_n(G_\alpha)$. -/
theorem StrongSemilattice.mem_lowerCentralSeries_iff {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) (n : ℕ)
    (x : StrongSemilattice B.toGroupInverse) :
    x ∈ InverseSemigroup.lowerCentralSeries (StrongSemilattice B.toGroupInverse) n ↔
      x.val.val ∈ (⊤ : Subgroup (G x.idx)).lowerCentralSeries n := by
  induction n generalizing x with
  | zero =>
    simp only [lowerCentralSeries_zero, Subgroup.lowerCentralSeries_zero, Set.mem_univ,
      Subgroup.mem_top]
  | succ n ih =>
    let S := StrongSemilattice B.toGroupInverse
    let N : CliffordNormalSubset S := (cliffordNormalSubsetStrongSemilatticeOrderIso B).symm
      ⟨_, B.isInvariantNormalFamily_lowerCentralSeries (n + 1)⟩
    constructor
    · -- Step 1: Forward inclusion `γ_{n+1}(S) ⊆ N_{n+1}` via `commClosure_subset_iff`.
      intro hx
      refine (commClosure_subset_iff (T := N.toInverseSubsemigroup)).mpr (fun a ha b _ ↦ ?_) hx
      rcases a with ⟨α, ⟨u⟩⟩; rcases b with ⟨β, ⟨v⟩⟩
      change comm (⟨α, ⟨u⟩⟩ : S) ⟨β, ⟨v⟩⟩ ∈ N
      rw [mem_cliffordNormalSubsetStrongSemilatticeOrderIso_symm_iff,
        strongSemilattice_comm_mk B u v]
      exact Subgroup.commutator_mem_commutator (Subgroup.inv_mem _
        ((B.isInvariantNormalFamily_lowerCentralSeries n).2 inf_le_left ((ih ⟨α, ⟨u⟩⟩).mp ha)))
        (Subgroup.mem_top _)
    · -- Step 2: Reverse inclusion via the fiber slice subgroup `K ≤ G α`.
      rcases x with ⟨α, ⟨g⟩⟩; intro hg
      let K : Subgroup (G α) :=
        { carrier := {z : G α | (⟨α, ⟨z⟩⟩ : S) ∈ lowerCentralSeries S (n + 1)}
          one_mem' := idempotents_subset_lowerCentralSeries S (n + 1)
            (StrongSemilattice.mem_idempotents_iff.mpr (GroupAsInverseSemigroup.ext (mul_one 1)))
          mul_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
            have hmul : (⟨α, ⟨z₁ * z₂⟩⟩ : S) = ⟨α, ⟨z₁⟩⟩ * ⟨α, ⟨z₂⟩⟩ :=
              (StrongSemilattice.mk_mul_mk (B := B.toGroupInverse)
                (⟨z₁⟩ : GroupAsInverseSemigroup (G α)) ⟨z₂⟩).symm
            change (⟨α, ⟨z₁ * z₂⟩⟩ : S) ∈ lowerCentralSeries S (n + 1)
            rw [hmul]; exact (isInverseSubsemigroup_lowerCentralSeries S (n + 1)).mul_mem hz₁ hz₂
          inv_mem' := fun {z} hz ↦
            (isInverseSubsemigroup_lowerCentralSeries S (n + 1)).star_mem hz }
      have hsub : (⊤ : Subgroup (G α)).lowerCentralSeries (n + 1) ≤ K := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
        intro a ha b _
        have hcomm_eq : (⟨α, ⟨⁅a, b⁆⟩⟩ : S) = comm (⟨α, ⟨a⁻¹⟩⟩ : S) ⟨α, ⟨b⁻¹⟩⟩ := by
          change _ = (⟨α, ⟨(a⁻¹)⁻¹⟩⟩ : S) * ⟨α, ⟨(b⁻¹)⁻¹⟩⟩ * ⟨α, ⟨a⁻¹⟩⟩ * ⟨α, ⟨b⁻¹⟩⟩
          simp only [StrongSemilattice.mk_mul_mk, inv_inv]; rfl
        change (⟨α, ⟨⁅a, b⁆⟩⟩ : S) ∈ lowerCentralSeries S (n + 1); rw [hcomm_eq]
        exact comm_mem_commClosure ((ih ⟨α, ⟨a⁻¹⟩⟩).mpr (Subgroup.inv_mem _ ha)) (Set.mem_univ _)
      exact hsub hg

end StrongSemilatticeLowerCentralSeries

end Semigroup

namespace InverseSemigroup

open _root_.Semigroup

/-- On `GroupAsInverseSemigroup G`, `lowerCentralSeries _ n` agrees with
`(⊤ : Subgroup G).lowerCentralSeries n`. -/
theorem mem_lowerCentralSeries_groupAsInverseSemigroup_iff {G : Type*} [Group G] (n : ℕ)
    (x : GroupAsInverseSemigroup G) :
    x ∈ lowerCentralSeries (GroupAsInverseSemigroup G) n ↔
      x.val ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  let B := StrongSemilatticeBundle.const Unit G
  let e : GroupAsInverseSemigroup G ≃* StrongSemilattice B.toGroupInverse :=
    { toFun := fun a ↦ ⟨(), a⟩, invFun := fun p ↦ p.val, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨(), _⟩ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  rw [← mem_lowerCentralSeries_congr e n x, StrongSemilattice.mem_lowerCentralSeries_iff B n]; rfl

/-- A group `G` viewed as `GroupAsInverseSemigroup G` is nilpotent Clifford iff `G` is nilpotent. -/
theorem isNilpotentClifford_groupAsInverseSemigroup_iff (G : Type*) [Group G] :
    IsNilpotentClifford (GroupAsInverseSemigroup G) ↔ Group.IsNilpotent G := by
  rw [isNilpotentClifford_iff, Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨fun ⟨_, n, hn⟩ ↦ ⟨n, (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_⟩,
    fun ⟨n, hn⟩ ↦ ⟨GroupAsInverseSemigroup.isCliffordSemigroup G, n, fun x hx ↦ ?_⟩⟩
  · have hidem : (⟨g⟩ : GroupAsInverseSemigroup G) ∈ idempotents (GroupAsInverseSemigroup G) :=
      hn ((mem_lowerCentralSeries_groupAsInverseSemigroup_iff n ⟨g⟩).mpr hg)
    exact mul_left_cancel ((congrArg GroupAsInverseSemigroup.val hidem).trans (mul_one g).symm)
  · have hg : x.val = 1 := ((Subgroup.eq_bot_iff_forall _).mp hn) x.val
      ((mem_lowerCentralSeries_groupAsInverseSemigroup_iff n x).mp hx)
    exact GroupAsInverseSemigroup.ext (by change x.val * x.val = x.val; rw [hg, mul_one])

section StrongSemilatticeNilpotent

variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]
  (B : StrongSemilatticeBundle Y G)

/-- **Meldrum's characterization for strong semilattices of groups**: `StrongSemilattice
B.toGroupInverse` is nilpotent Clifford iff the fibers $G_\alpha$ have uniformly bounded
lower-central-series termination length. -/
theorem isNilpotentClifford_strongSemilattice_iff :
    IsNilpotentClifford (StrongSemilattice B.toGroupInverse) ↔
      ∃ n : ℕ, ∀ α : Y, (⊤ : Subgroup (G α)).lowerCentralSeries n = ⊥ := by
  rw [isNilpotentClifford_iff]
  refine ⟨fun ⟨_, n, hn⟩ ↦ ⟨n, fun α ↦ (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_⟩,
    fun ⟨n, hn⟩ ↦ ⟨StrongSemilattice.isCliffordSemigroup_of_group B, n, fun x hx ↦ ?_⟩⟩
  · have hidem : (⟨α, ⟨g⟩⟩ : StrongSemilattice B.toGroupInverse) ∈
        idempotents (StrongSemilattice B.toGroupInverse) :=
      hn ((StrongSemilattice.mem_lowerCentralSeries_iff B n ⟨α, ⟨g⟩⟩).mpr hg)
    rw [StrongSemilattice.mem_idempotents_iff] at hidem
    exact mul_left_cancel ((congrArg GroupAsInverseSemigroup.val hidem).trans (mul_one g).symm)
  · have hg : x.val.val = 1 := ((Subgroup.eq_bot_iff_forall _).mp (hn x.idx)) x.val.val
      ((StrongSemilattice.mem_lowerCentralSeries_iff B n x).mp hx)
    rw [StrongSemilattice.mem_idempotents_iff]
    exact GroupAsInverseSemigroup.ext <| by
      change x.val.val * x.val.val = x.val.val; rw [hg, mul_one]

/-- **Bounded nilpotency class characterization** for strong semilattices of groups. -/
theorem isNilpotentClifford_strongSemilattice_iff_nilpotencyClass_bdd :
    IsNilpotentClifford (StrongSemilattice B.toGroupInverse) ↔ (∀ α : Y, Group.IsNilpotent (G α)) ∧
      ∃ n : ℕ, ∀ α : Y, Group.nilpotencyClass (G α) ≤ n := by
  rw [isNilpotentClifford_strongSemilattice_iff]
  refine ⟨fun ⟨n, hn⟩ ↦
      have hN α := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n, hn α⟩
      ⟨hN, n, fun α ↦ let _ := hN α
        Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (hn α)⟩,
    fun ⟨hN, n, hn⟩ ↦ ⟨n, fun α ↦ let _ := hN α
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (hn α)⟩⟩

/-- Over a `[Finite Y]` semilattice, `StrongSemilattice B.toGroupInverse` is nilpotent Clifford
iff every fiber group `G α` is nilpotent. -/
theorem isNilpotentClifford_strongSemilattice_iff_forall_isNilpotent_of_finite [Finite Y] :
    IsNilpotentClifford (StrongSemilattice B.toGroupInverse) ↔
      ∀ α : Y, Group.IsNilpotent (G α) := by
  rw [isNilpotentClifford_strongSemilattice_iff_nilpotencyClass_bdd]
  refine ⟨And.left, fun hNilp ↦ ⟨hNilp, ?_⟩⟩
  obtain ⟨n, hn⟩ := (Set.finite_range fun α : Y ↦ Group.nilpotencyClass (G α)).bddAbove
  exact ⟨n, fun α ↦ hn ⟨α, rfl⟩⟩

end StrongSemilatticeNilpotent

end InverseSemigroup

namespace Semigroup

/-- **Meldrum's characterization for arbitrary Clifford semigroups**: a Clifford semigroup $S$ is
nilpotent iff its maximal subgroups $H_e$ ($e \in E(S)$) have uniformly bounded lower central
series termination length. -/
theorem IsCliffordSemigroup.isNilpotentClifford_iff_bounded_class {S : Type*}
    [InverseSemigroup S] (hC : IsCliffordSemigroup S) :
    InverseSemigroup.IsNilpotentClifford S ↔
      ∃ n : ℕ, ∀ e : IdempotentPoset S,
        (⊤ : Subgroup (IdempotentPoset.MaximalSubgroup e)).lowerCentralSeries n = ⊥ :=
  (InverseSemigroup.isNilpotentClifford_congr (hC.mulEquivStrongSemilattice.trans
    (StrongSemilattice.mulEquivToGroupInverse hC.strongBundle))).trans
    (InverseSemigroup.isNilpotentClifford_strongSemilattice_iff hC.strongBundle)

end Semigroup

/-! ### 4. Additive Counterparts on `AddInverseSemigroup` -/

namespace AddInverseSemigroup

section AddCommAndLCS

variable {S : Type*} [AddInverseSemigroup S]

/-- Additive inverse-semigroup commutator $[a, b]_+ = -a - b + a + b$. -/
@[expose] def addComm (a b : S) : S := -a - b + a + b

/-- Definitional unfolding of `AddInverseSemigroup.addComm`. -/
lemma addComm_def (a b : S) : addComm a b = -a - b + a + b := rfl

@[simp, grind =] lemma toAdd_comm (x y : Multiplicative S) :
    (InverseSemigroup.comm x y).toAdd = addComm x.toAdd y.toAdd := by
  simp only [InverseSemigroup.comm_def, addComm_def, AddInverseSemigroup.sub_eq_add_neg,
    toAdd_mul, Multiplicative.toAdd_star]

lemma ofAdd_addComm (a b : S) : Multiplicative.ofAdd (addComm a b) =
    InverseSemigroup.comm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) :=
  Multiplicative.ext (toAdd_comm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).symm

@[simp, grind =] lemma toMul_addComm {T : Type*} [InverseSemigroup T] (x y : Additive T) :
    (addComm x y).toMul = InverseSemigroup.comm x.toMul y.toMul := by
  simp only [addComm_def, InverseSemigroup.comm_def, AddInverseSemigroup.sub_eq_add_neg,
    toMul_add, Additive.toMul_neg_eq_star]

@[simp, grind =] theorem neg_addComm (a b : S) : -addComm a b = addComm b a := by
  have h := congrArg Multiplicative.toAdd
    (InverseSemigroup.star_comm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))
  simpa only [Multiplicative.toAdd_star, toAdd_comm, toAdd_ofAdd] using h

/-- Every additive homomorphism between additive inverse semigroups preserves `addComm`. -/
theorem map_addComm {T : Type*} [AddInverseSemigroup T] (f : AddHom S T) (a b : S) :
    f (addComm a b) = addComm (f a) (f b) := by
  simp only [addComm_def, AddInverseSemigroup.sub_eq_add_neg, map_add, map_neg]

/-- Predicate characterizing additive inverse subsemigroups of an `AddInverseSemigroup`. -/
@[expose] def IsAddInverseSubsemigroup (T : Set S) : Prop :=
  (∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a + b ∈ T) ∧ (∀ ⦃a : S⦄, a ∈ T → -a ∈ T)

/-- Definitional unfolding of `AddInverseSemigroup.IsAddInverseSubsemigroup`. -/
lemma isAddInverseSubsemigroup_def (T : Set S) : IsAddInverseSubsemigroup T =
    ((∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a + b ∈ T) ∧ (∀ ⦃a : S⦄, a ∈ T → -a ∈ T)) := rfl

@[simp, grind =] theorem isAddInverseSubsemigroup_iff {T : Set S} : IsAddInverseSubsemigroup T ↔
    (∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a + b ∈ T) ∧ (∀ ⦃a : S⦄, a ∈ T → -a ∈ T) := Iff.rfl

/-- Bridge between `IsAddInverseSubsemigroup T` and
`InverseSemigroup.IsInverseSubsemigroup (Multiplicative.toAdd ⁻¹' T)`. -/
theorem isAddInverseSubsemigroup_iff_multiplicative {T : Set S} :
    IsAddInverseSubsemigroup T ↔
      InverseSemigroup.IsInverseSubsemigroup (Multiplicative.toAdd ⁻¹' T) :=
  ⟨fun ⟨hadd, hneg⟩ ↦ ⟨fun _ _ ha hb ↦ hadd ha hb, fun _ ha ↦ hneg ha⟩,
   fun ⟨hmul, hstar⟩ ↦ ⟨fun a b ha hb ↦ hmul (a := Multiplicative.ofAdd a)
      (b := Multiplicative.ofAdd b) ha hb, fun a ha ↦ hstar (a := Multiplicative.ofAdd a) ha⟩⟩

/-- Additive inverse subsemigroup generated by a subset `s : Set S`. -/
@[expose] def addClosure (s : Set S) : Set S :=
  {x : S | ∀ T : Set S, IsAddInverseSubsemigroup T → s ⊆ T → x ∈ T}

/-- Definitional unfolding of `AddInverseSemigroup.addClosure`. -/
lemma addClosure_def (s : Set S) :
    addClosure s = {x : S | ∀ T : Set S, IsAddInverseSubsemigroup T → s ⊆ T → x ∈ T} := rfl

/-- `addClosure s` is an additive inverse subsemigroup. -/
theorem isAddInverseSubsemigroup_addClosure (s : Set S) :
    IsAddInverseSubsemigroup (addClosure s) :=
  ⟨fun _ _ ha hb T hT hs ↦ hT.1 (ha T hT hs) (hb T hT hs),
   fun _ ha T hT hs ↦ hT.2 (ha T hT hs)⟩

/-- Additive commutator closure
$\langle \{ [a, b]_+ \mid a \in A, b \in B \} \rangle_{\mathrm{inv}}$. -/
@[expose] def addCommClosure (A B : Set S) : Set S :=
  addClosure {x : S | ∃ a ∈ A, ∃ b ∈ B, addComm a b = x}

/-- Definitional unfolding of `AddInverseSemigroup.addCommClosure`. -/
lemma addCommClosure_def (A B : Set S) :
    addCommClosure A B = addClosure {x : S | ∃ a ∈ A, ∃ b ∈ B, addComm a b = x} := rfl

/-- Bridge equating `addCommClosure A B` with the preimage of `InverseSemigroup.commClosure`
in `Multiplicative S`. -/
theorem addCommClosure_eq_multiplicative (A B : Set S) :
    addCommClosure A B = Multiplicative.ofAdd ⁻¹'
      InverseSemigroup.commClosure (Multiplicative.toAdd ⁻¹' A) (Multiplicative.toAdd ⁻¹' B) := by
  ext x; constructor
  · intro hx
    let T' := InverseSemigroup.commSubsemigroup
      (Multiplicative.toAdd ⁻¹' A) (Multiplicative.toAdd ⁻¹' B)
    refine hx (Multiplicative.ofAdd ⁻¹' (T' : Set (Multiplicative S)))
      (isAddInverseSubsemigroup_iff_multiplicative.mpr T'.isInverseSubsemigroup_coe) ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩; change Multiplicative.ofAdd (addComm a b) ∈ T'; rw [ofAdd_addComm]
    exact InverseSemigroup.comm_mem_commClosure ha hb
  · intro hx
    let T : InverseSemigroup.InverseSubsemigroup (Multiplicative S) :=
      InverseSemigroup.InverseSubsemigroup.ofSet (isAddInverseSubsemigroup_iff_multiplicative.mp
        (isAddInverseSubsemigroup_addClosure {y : S | ∃ a ∈ A, ∃ b ∈ B, addComm a b = y}))
    refine (InverseSemigroup.commClosure_subset_iff (T := T)).mpr (fun a ha b hb ↦ ?_) hx
    change (InverseSemigroup.comm a b).toAdd ∈ addCommClosure A B; rw [toAdd_comm]
    exact fun U _ hU ↦ hU ⟨a.toAdd, ha, b.toAdd, hb, rfl⟩

end AddCommAndLCS

/-- **Additive Meldrum lower central series** on `S`: $\gamma_0^+(S) = S$ and
$\gamma_{n+1}^+(S) =
\langle \{ [a, b]_+ \mid a \in \gamma_n^+(S), b \in S \} \rangle_{\mathrm{inv}}$. -/
@[expose] def lowerCentralSeries (S : Type*) [AddInverseSemigroup S] : ℕ → Set S
  | 0 => Set.univ
  | n + 1 => addCommClosure (lowerCentralSeries S n) Set.univ

@[simp, grind =] theorem lowerCentralSeries_zero (S : Type*) [AddInverseSemigroup S] :
    lowerCentralSeries S 0 = Set.univ := rfl

@[simp, grind =] theorem lowerCentralSeries_succ (S : Type*) [AddInverseSemigroup S] (n : ℕ) :
    lowerCentralSeries S (n + 1) = addCommClosure (lowerCentralSeries S n) Set.univ := rfl

/-- Membership in `AddInverseSemigroup.lowerCentralSeries S n` corresponds to membership in
`InverseSemigroup.lowerCentralSeries (Multiplicative S) n`. -/
@[simp, grind =] theorem mem_lowerCentralSeries_iff_multiplicative {S : Type*}
    [AddInverseSemigroup S] (n : ℕ) (x : S) : x ∈ lowerCentralSeries S n ↔
      Multiplicative.ofAdd x ∈ InverseSemigroup.lowerCentralSeries (Multiplicative S) n := by
  induction n generalizing x with
  | zero =>
    simp only [lowerCentralSeries_zero, InverseSemigroup.lowerCentralSeries_zero, Set.mem_univ]
  | succ n ih =>
    rw [lowerCentralSeries_succ, addCommClosure_eq_multiplicative, Set.mem_preimage,
      InverseSemigroup.lowerCentralSeries_succ,
      show Multiplicative.toAdd ⁻¹' lowerCentralSeries S n =
        InverseSemigroup.lowerCentralSeries (Multiplicative S) n from Set.ext fun y ↦ ih y.toAdd,
      Set.preimage_univ]

/-- In an additive Clifford semigroup, every term `lowerCentralSeries S n` is normal. -/
theorem IsAddCliffordSemigroup.isNormalSubset_lowerCentralSeries {S : Type*}
    [AddInverseSemigroup S] (hC : IsAddCliffordSemigroup S) (n : ℕ) :
    IsNormalSubset (lowerCentralSeries S n) := by
  rw [isNormalSubset_iff_multiplicative, show Multiplicative.toAdd ⁻¹' lowerCentralSeries S n =
      InverseSemigroup.lowerCentralSeries (Multiplicative S) n from
    Set.ext fun x ↦ mem_lowerCentralSeries_iff_multiplicative n x.toAdd]
  exact (isAddCliffordSemigroup_iff_multiplicative.mp hC).isNormalSubset_lowerCentralSeries n

/-- In an additive Clifford semigroup, `lowerCentralSeries S` is antitone. -/
theorem IsAddCliffordSemigroup.lowerCentralSeries_antitone {S : Type*} [AddInverseSemigroup S]
    (hC : IsAddCliffordSemigroup S) : Antitone (lowerCentralSeries S) := by
  intro m n hmn x hx; rw [mem_lowerCentralSeries_iff_multiplicative] at hx ⊢
  exact (isAddCliffordSemigroup_iff_multiplicative.mp hC).lowerCentralSeries_antitone hmn hx

/-- An additive inverse semigroup `S` is *nilpotent Clifford* if it is additive Clifford and
$\gamma_n^+(S) \subseteq E_+(S)$ for some $n$. -/
@[expose] def IsNilpotentClifford (S : Type*) [AddInverseSemigroup S] : Prop :=
  IsAddCliffordSemigroup S ∧ ∃ n : ℕ, lowerCentralSeries S n ⊆ idempotents S

/-- Definitional unfolding of `AddInverseSemigroup.IsNilpotentClifford`. -/
lemma isNilpotentClifford_def (S : Type*) [AddInverseSemigroup S] : IsNilpotentClifford S =
    (IsAddCliffordSemigroup S ∧ ∃ n : ℕ, lowerCentralSeries S n ⊆ idempotents S) := rfl

@[simp, grind =] theorem isNilpotentClifford_iff (S : Type*) [AddInverseSemigroup S] :
    IsNilpotentClifford S ↔
      IsAddCliffordSemigroup S ∧ ∃ n : ℕ, lowerCentralSeries S n ⊆ idempotents S := Iff.rfl

/-- Bridge equating `AddInverseSemigroup.IsNilpotentClifford S` with
`InverseSemigroup.IsNilpotentClifford (Multiplicative S)`. -/
theorem isNilpotentClifford_iff_multiplicative (S : Type*) [AddInverseSemigroup S] :
    IsNilpotentClifford S ↔ InverseSemigroup.IsNilpotentClifford (Multiplicative S) := by
  rw [isNilpotentClifford_iff, InverseSemigroup.isNilpotentClifford_iff,
    isAddCliffordSemigroup_iff_multiplicative]
  refine and_congr_right fun _ ↦ exists_congr fun n ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · exact Multiplicative.ext (h ((mem_lowerCentralSeries_iff_multiplicative n x.toAdd).mpr hx))
  · exact congrArg Multiplicative.toAdd (h ((mem_lowerCentralSeries_iff_multiplicative n x).mp hx))

/-- Bridge equating `AddInverseSemigroup.IsNilpotentClifford (Additive T)` with
`InverseSemigroup.IsNilpotentClifford T`. -/
theorem isNilpotentClifford_additive_iff (T : Type*) [InverseSemigroup T] :
    IsNilpotentClifford (Additive T) ↔ InverseSemigroup.IsNilpotentClifford T :=
  (isNilpotentClifford_iff_multiplicative (Additive T)).trans <|
    InverseSemigroup.isNilpotentClifford_congr
      { toFun := fun x ↦ x.toAdd.toMul, invFun := fun t ↦ Multiplicative.ofAdd (Additive.ofMul t),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

/-- `AddInverseSemigroup.IsNilpotentClifford` is invariant under additive equivalence. -/
theorem isNilpotentClifford_congr {S T : Type*} [AddInverseSemigroup S] [AddInverseSemigroup T]
    (e : S ≃+ T) : IsNilpotentClifford S ↔ IsNilpotentClifford T := by
  rw [isNilpotentClifford_iff_multiplicative, isNilpotentClifford_iff_multiplicative]
  exact InverseSemigroup.isNilpotentClifford_congr (AddEquiv.toMultiplicative e)

/-- An additive group `G` is nilpotent Clifford iff `Multiplicative G` is nilpotent. -/
theorem isNilpotentClifford_of_addGroup_iff (G : Type*) [AddGroup G] :
    IsNilpotentClifford G ↔ Group.IsNilpotent (Multiplicative G) :=
  (isNilpotentClifford_iff_multiplicative G).trans
    ((InverseSemigroup.isNilpotentClifford_congr
      { toFun := fun x ↦ ⟨x⟩, invFun := fun x ↦ x.val, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }).trans
      (InverseSemigroup.isNilpotentClifford_groupAsInverseSemigroup_iff (Multiplicative G)))

private lemma toSubgroup_upperCentralSeries (G : Type*) [AddGroup G] (n : ℕ) :
    (AddSubgroup.upperCentralSeries G n).toSubgroup =
      Subgroup.upperCentralSeries (Multiplicative G) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    change x.toAdd ∈ AddSubgroup.upperCentralSeries G (n + 1) ↔
      x ∈ Subgroup.upperCentralSeries (Multiplicative G) (n + 1)
    rw [AddSubgroup.mem_upperCentralSeries_succ_iff, Subgroup.mem_upperCentralSeries_succ_iff]
    have hbr : ∀ a b : Multiplicative G, ⁅a, b⁆ = Multiplicative.ofAdd ⁅a.toAdd, b.toAdd⁆ :=
      fun a b ↦ by rw [commutatorElement_def, addCommutatorElement_def]; rfl
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · have hy : Multiplicative.ofAdd ⁅x.toAdd, y.toAdd⁆ ∈
          (AddSubgroup.upperCentralSeries G n).toSubgroup := h y.toAdd
      rw [ih, ← hbr] at hy; exact hy
    · have hy : ⁅x, Multiplicative.ofAdd y⁆ ∈ Subgroup.upperCentralSeries (Multiplicative G) n :=
        h (Multiplicative.ofAdd y)
      rw [hbr, ← ih] at hy; exact hy

/-- An additive group `G` is nilpotent Clifford iff `AddGroup.IsNilpotent G`. -/
theorem isNilpotentClifford_addGroup_iff (G : Type*) [AddGroup G] :
    IsNilpotentClifford G ↔ AddGroup.IsNilpotent G := by
  rw [isNilpotentClifford_of_addGroup_iff, Group.isNilpotent_iff, AddGroup.isNilpotent_iff]
  refine exists_congr fun n ↦ ?_; rw [← toSubgroup_upperCentralSeries G n]
  exact ⟨fun h ↦ AddSubgroup.ext fun x ↦ ⟨fun _ ↦ AddSubgroup.mem_top _, fun _ ↦
      show Multiplicative.ofAdd x ∈ (AddSubgroup.upperCentralSeries G n).toSubgroup from
        h ▸ Subgroup.mem_top _⟩,
    fun h ↦ Subgroup.ext fun x ↦ ⟨fun _ ↦ Subgroup.mem_top _,
      fun _ ↦ h ▸ AddSubgroup.mem_top x.toAdd⟩⟩

end AddInverseSemigroup

/-! ### 5. Nontrivial Witnesses -/

section NontrivialWitnesses

open _root_.Semigroup

private def dihedralFourParityHom : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun | .r _ => 1 | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · rfl
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · exact congrArg Multiplicative.ofAdd (by decide : (0 : ZMod 2) = 1 + 1)

private def twoFiberBundleFiber : Bool → Type
  | false => Multiplicative (ZMod 2) | true => DihedralGroup 4

private instance instGroupTwoFiberBundleFiber : ∀ α : Bool, Group (twoFiberBundleFiber α)
  | false => inferInstanceAs (Group (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (Group (DihedralGroup 4))

private def twoFiberBundleMap :
    ∀ ⦃α β : Bool⦄, β ≤ α → twoFiberBundleFiber α →ₙ* twoFiberBundleFiber β
  | false, false, _ => MulHom.id _ | true, true, _ => MulHom.id _
  | true, false, _ => dihedralFourParityHom.toMulHom
  | false, true, h => False.elim (by revert h; decide)

private def twoFiberNilpotentBundle : StrongSemilatticeBundle Bool twoFiberBundleFiber where
  map := twoFiberBundleMap; map_refl α x := by cases α <;> rfl
  map_comp α β γ h₁ h₂ x := by
    cases α <;> cases β <;> cases γ
    all_goals first
      | rfl | exact False.elim (by revert h₁; decide) | exact False.elim (by revert h₂; decide)

private lemma dihedralFour_isNilpotent : Group.IsNilpotent (DihedralGroup 4) := by
  have hp : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact hp.isNilpotent

private lemma permFinThree_not_isNilpotent : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro _
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let y : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hx2 : x ^ 2 = 1 := by ext i; fin_cases i <;> decide
  have hy3 : y ^ 3 = 1 := by ext i; fin_cases i <;> decide
  have hx1 : x ≠ 1 := fun h ↦ absurd (congrArg (· (0 : Fin 3)) h) (by decide)
  have hy1 : y ≠ 1 := fun h ↦ absurd (congrArg (· (0 : Fin 3)) h) (by decide)
  have hcomm : Commute x y := Group.IsNilpotent.commute_of_orderOf_coprime
    (by rw [orderOf_eq_prime hx2 hx1, orderOf_eq_prime hy3 hy1]; decide)
  exact absurd (congrArg (· (0 : Fin 3)) hcomm.eq) (by decide)

/-- Positive and negative `[Nontrivial]` witnesses for Meldrum nilpotency on group-type Clifford
semigroups: `DihedralGroup 4` is non-abelian and nilpotent Clifford, whereas `Equiv.Perm (Fin 3)`
is Clifford yet not nilpotent Clifford. -/
theorem InverseSemigroup.exists_nontrivial_nilpotent_and_nonnilpotent_clifford :
    (Nontrivial (GroupAsInverseSemigroup (DihedralGroup 4)) ∧ ¬ IsMulCommutative (DihedralGroup 4) ∧
      InverseSemigroup.IsNilpotentClifford (GroupAsInverseSemigroup (DihedralGroup 4))) ∧
    (Nontrivial (GroupAsInverseSemigroup (Equiv.Perm (Fin 3))) ∧
      IsCliffordSemigroup (GroupAsInverseSemigroup (Equiv.Perm (Fin 3))) ∧
      ¬ InverseSemigroup.IsNilpotentClifford (GroupAsInverseSemigroup (Equiv.Perm (Fin 3)))) :=
  ⟨⟨inferInstance, DihedralGroup.not_commutative (by decide) (by decide),
      (InverseSemigroup.isNilpotentClifford_groupAsInverseSemigroup_iff _).mpr
        dihedralFour_isNilpotent⟩,
    ⟨⟨⟨⟨1⟩, ⟨Equiv.swap 0 1⟩, fun h ↦ absurd
        (congrArg (fun p : GroupAsInverseSemigroup (Equiv.Perm (Fin 3)) ↦ p.val 0) h) (by decide)⟩⟩,
      GroupAsInverseSemigroup.isCliffordSemigroup _,
      fun h ↦ permFinThree_not_isNilpotent
        ((InverseSemigroup.isNilpotentClifford_groupAsInverseSemigroup_iff _).mp h)⟩⟩

/-- `[Nontrivial]` two-fiber strong semilattice witness over `Bool`: upper fiber `DihedralGroup 4`,
lower fiber `Multiplicative (ZMod 2)`, and reflection-parity map yield a non-group, non-abelian
nilpotent Clifford semigroup; constant `Equiv.Perm (Fin 3)` yields a non-nilpotent one. -/
theorem Semigroup.StrongSemilattice.exists_nontrivial_two_fiber_nilpotent_clifford_witness :
    (∃ (G : Bool → Type) (_ : ∀ α, Group (G α)) (B : StrongSemilatticeBundle Bool G),
      Nontrivial (StrongSemilattice B.toGroupInverse) ∧
      (∃ e₁ e₂ : StrongSemilattice B.toGroupInverse,
        e₁ ∈ InverseSemigroup.idempotents (StrongSemilattice B.toGroupInverse) ∧
        e₂ ∈ InverseSemigroup.idempotents (StrongSemilattice B.toGroupInverse) ∧ e₁ ≠ e₂) ∧
      (∃ a b : StrongSemilattice B.toGroupInverse, a * b ≠ b * a) ∧
      InverseSemigroup.IsNilpotentClifford (StrongSemilattice B.toGroupInverse)) ∧
    ¬ InverseSemigroup.IsNilpotentClifford (StrongSemilattice
        (StrongSemilatticeBundle.const Bool (Equiv.Perm (Fin 3))).toGroupInverse) := by
  refine ⟨⟨twoFiberBundleFiber, instGroupTwoFiberBundleFiber, twoFiberNilpotentBundle,
      ⟨⟨⟨false, ⟨1⟩⟩, ⟨true, ⟨1⟩⟩, fun h ↦
        Bool.false_ne_true (congrArg StrongSemilattice.idx h)⟩⟩,
      ⟨⟨false, ⟨1⟩⟩, ⟨true, ⟨1⟩⟩,
        StrongSemilattice.mem_idempotents_iff.mpr (GroupAsInverseSemigroup.ext (mul_one 1)),
        StrongSemilattice.mem_idempotents_iff.mpr (GroupAsInverseSemigroup.ext (mul_one 1)),
        fun h ↦ Bool.false_ne_true (congrArg StrongSemilattice.idx h)⟩,
      ⟨⟨true, ⟨DihedralGroup.r 1⟩⟩, ⟨true, ⟨DihedralGroup.sr 0⟩⟩, fun h ↦ by
        rw [StrongSemilattice.mk_mul_mk, StrongSemilattice.mk_mul_mk,
          StrongSemilattice.mk_inj_iff] at h
        have hcomm : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 =
            DihedralGroup.sr 0 * DihedralGroup.r 1 := congrArg GroupAsInverseSemigroup.val h
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hcomm
        exact absurd (DihedralGroup.sr.inj hcomm) (by decide)⟩,
      (InverseSemigroup.isNilpotentClifford_strongSemilattice_iff_forall_isNilpotent_of_finite
        twoFiberNilpotentBundle).mpr (by
          rintro (_ | _)
          · exact @CommGroup.isNilpotent (Multiplicative (ZMod 2)) _ inferInstance
          · exact dihedralFour_isNilpotent)⟩,
    fun hBad ↦ permFinThree_not_isNilpotent
      ((InverseSemigroup.isNilpotentClifford_strongSemilattice_iff_forall_isNilpotent_of_finite
        (StrongSemilatticeBundle.const Bool (Equiv.Perm (Fin 3)))).mp hBad true)⟩

/-- Positive and negative `[Nontrivial]` witnesses for `AddInverseSemigroup.IsNilpotentClifford`. -/
theorem AddInverseSemigroup.exists_nontrivial_nilpotent_clifford_witness :
    (Nontrivial (Additive (GroupAsInverseSemigroup (DihedralGroup 4))) ∧
      AddInverseSemigroup.IsNilpotentClifford
        (Additive (GroupAsInverseSemigroup (DihedralGroup 4)))) ∧
    ¬ AddInverseSemigroup.IsNilpotentClifford
        (Additive (GroupAsInverseSemigroup (Equiv.Perm (Fin 3)))) := by
  have h := InverseSemigroup.exists_nontrivial_nilpotent_and_nonnilpotent_clifford
  refine ⟨⟨inferInstance, (AddInverseSemigroup.isNilpotentClifford_additive_iff _).mpr h.1.2.2⟩,
    fun hbad ↦ h.2.2.2 ((AddInverseSemigroup.isNilpotentClifford_additive_iff _).mp hbad)⟩

end NontrivialWitnesses
