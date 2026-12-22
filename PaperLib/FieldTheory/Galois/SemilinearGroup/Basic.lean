/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Galois.SemilinearGroup.Defs

/-!
# Semilinear Group Transport, Fixed Subgroups, and Galois Stabilizers

Building on `PaperLib.SemilinearGroup.semilinearGroup`,
`PaperLib.SemilinearGroup.semilinearMulSubgroup`, and
`PaperLib.SemilinearGroup.semilinearGalSubgroup`, this module develops the transport of
$1$-dimensional semilinear groups along additive equivalences, fixed additive subgroups of
$\mathbb{Z}$-linear automorphism subgroups, inverse characterization lemmas for the semidirect
product isomorphism of $\Gamma(R)$, regularity and fixed-subgroup vanishing on multiplication and
transported multiplication subgroups, conjugacy between the Galois subgroup
$\Gamma_{\mathrm{Gal}}(R)$ and unit point stabilizers $\mathbf{C}_{\Gamma(R)}(v)$, $K$-linear
semilinear automorphisms on field extensions $E / K$ and the dimension dichotomy for fixed-point
subspaces of prime-order semilinear transformations, the coprime prime-order conjugacy intersection
bound, and the reducibility of Singer multiplication elements stabilizing $1$-dimensional subspaces
to base-field scalars. All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.SemilinearGroup.addEquivAutCongr`, `PaperLib.SemilinearGroup.addEquivAutCongr_apply`,
  `PaperLib.SemilinearGroup.addEquivAutCongr_symm_apply`,
  `PaperLib.SemilinearGroup.addEquivAutCongr_refl`,
  `PaperLib.SemilinearGroup.addEquivAutCongr_symm`,
  `PaperLib.SemilinearGroup.addEquivAutCongr_trans`: conjugation isomorphism
  $(V \simeq_{\mathbb{Z}} V) \simeq* (W \simeq_{\mathbb{Z}} W)$ induced by an additive
  equivalence $e : V \simeq_+ W$ and its functoriality laws.
- `PaperLib.SemilinearGroup.fixedAddSubgroup`,
  `PaperLib.SemilinearGroup.fixedAddSubgroup_antitone`,
  `PaperLib.SemilinearGroup.fixedAddSubgroup_map_conj`,
  `PaperLib.SemilinearGroup.fixedAddSubgroup_map_addEquivAutCongr`,
  `PaperLib.SemilinearGroup.card_nonzero_fixedAddSubgroup_eq`: fixed-point additive subgroup
  $\mathbf{C}_V(D) \le V$, antitonicity, equivariance under conjugation and additive transport, and
  cardinality of nonzero fixed elements.
- `PaperLib.SemilinearGroup.semilinearGroupOfEquiv`,
  `PaperLib.SemilinearGroup.instFiniteSemilinearGroupOfEquiv`,
  `PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquiv`,
  `PaperLib.SemilinearGroup.instFiniteSemilinearMulSubgroupOfEquiv`,
  `PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquiv_le_semilinearGroupOfEquiv`,
  `PaperLib.SemilinearGroup.semilinearGroupOfEquivMulEquiv`,
  `PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquivMulEquiv`: transported semilinear and Singer
  multiplication subgroups along an additive equivalence $e : V \simeq_+ R$, their finiteness for
  finite $V$, and their canonical group isomorphisms with $\Gamma(R)$ and $\Gamma_0(R)$.
- `PaperLib.SemilinearGroup.semilinearMulHom_mem_semilinearGroup`,
  `PaperLib.SemilinearGroup.semilinearGalHom_mem_semilinearGalSubgroup`,
  `PaperLib.SemilinearGroup.semilinearGalHom_mem_semilinearGroup`,
  `PaperLib.SemilinearGroup.semilinearMulHom_inv_apply`,
  `PaperLib.SemilinearGroup.semilinearEquivSemidirect_symm_semilinearAddAut`,
  `PaperLib.SemilinearGroup.coe_left_semilinearEquivSemidirect_symm_apply`,
  `PaperLib.SemilinearGroup.right_semilinearEquivSemidirect_symm_apply`: membership helpers and
  inverse evaluation formulas for `PaperLib.SemilinearGroup.semilinearEquivSemidirect` over any
  ring $R$.
- `PaperLib.SemilinearGroup.fixedAddSubgroup_eq_bot_iff_of_le_semilinearMulSubgroup`,
  `PaperLib.SemilinearGroup.apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroupOfEquiv`,
  `PaperLib.SemilinearGroup.fixedAddSubgroup_eq_bot_iff_of_le_semilinearMulSubgroupOfEquiv`,
  `PaperLib.SemilinearGroup.map_conj_semilinearGalSubgroup_eq_stabilizerSubgroup`: regularity and
  vanishing of fixed additive subgroups of nontrivial multiplication subgroups, and conjugacy of
  $\Gamma_{\mathrm{Gal}}(R)$ to unit point stabilizers $\mathbf{C}_{\Gamma(R)}(v)$.
- `PaperLib.SemilinearGroup.semilinearAlgLinearEquiv`, `PaperLib.SemilinearGroup.fixedSubmodule`,
  `PaperLib.SemilinearGroup.fixedFieldLinearEquivFixedSubmodule`,
  `PaperLib.SemilinearGroup.finrank_fixedSubmodule_eq_div_orderOf`,
  `PaperLib.SemilinearGroup.finrank_fixedSubmodule_eq_zero_or_div`: $K$-linear semilinear
  automorphisms on $E / K$, fixed-point $K$-subspaces, isomorphism with the fixed subfield
  $E^{\langle \sigma \rangle}$, and prime-order dimension dichotomy.
- `PaperLib.SemilinearGroup.mem_ker_of_coprime_orderOf`,
  `PaperLib.SemilinearGroup.mem_semilinearMulSubgroup_of_coprime_orderOf`,
  `PaperLib.SemilinearGroup.mem_of_isConj_of_coprime_orderOf`,
  `PaperLib.SemilinearGroup.isConj_inter_subgroup_eq_conj_orbit`,
  `PaperLib.SemilinearGroup.natCard_conj_orbit_le_of_comm_ker`,
  `PaperLib.SemilinearGroup.natCard_isConj_inter_le_of_coprime_orderOf`: coprime-order kernel
  membership, fusion to subgroup conjugacy orbits, and the cardinality bound $|y^G \cap H| \le |C|$.
- `PaperLib.SemilinearGroup.mulLeft_sub_smul_id`,
  `PaperLib.SemilinearGroup.mulLeft_bijective_of_ne_zero`,
  `PaperLib.SemilinearGroup.exists_ne_zero_mul_eq_smul_iff`,
  `PaperLib.SemilinearGroup.not_injective_mulLeft_sub_smul_iff`,
  `PaperLib.SemilinearGroup.exists_smul_eq_of_mem_semilinearMulSubgroup_of_mem_span`: bijectivity
  of shifted left multiplication on field extensions $E / F$ and reducibility of elements of
  $\Gamma_0(E)$ stabilizing a $1$-dimensional $F$-subspace to $F$-scalar multiplications.

## References

* [B. Huppert, *Endliche Gruppen I*][huppert_1967_endliche_gruppen_i] (1967), Springer,
  doi:10.1007/978-3-642-64981-3.
* [J. D. Dixon and B. Mortimer, *Permutation Groups*][dixon_mortimer_1996_permutation_groups]
  (1996), Graduate Texts in Mathematics, Springer, doi:10.1007/978-1-4612-0731-3.

## Tags

semilinear group, additive equivalence, fixed subgroup, point stabilizer, Galois theory
-/

public section

namespace PaperLib.SemilinearGroup

section AdditiveEquivalenceTransportAndFixedSubgroups

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The canonical conjugation isomorphism $(V \simeq_{\mathbb{Z}} V) \simeq*
(W \simeq_{\mathbb{Z}} W)$ induced by an additive equivalence $e : V \simeq_+ W$. -/
def addEquivAutCongr (e : V ≃+ W) : (V ≃ₗ[ℤ] V) ≃* (W ≃ₗ[ℤ] W) where
  toFun g := e.toIntLinearEquiv.symm.trans (g.trans e.toIntLinearEquiv)
  invFun h := e.toIntLinearEquiv.trans (h.trans e.toIntLinearEquiv.symm)
  left_inv g := by
    ext v
    simp
  right_inv h := by
    ext w
    simp
  map_mul' g₁ g₂ := by
    ext w
    simp

/-- Definitional unfolding of `PaperLib.SemilinearGroup.addEquivAutCongr`. -/
lemma addEquivAutCongr_def (e : V ≃+ W) (g : V ≃ₗ[ℤ] V) :
    addEquivAutCongr e g = e.toIntLinearEquiv.symm.trans (g.trans e.toIntLinearEquiv) := by
  rfl

/-- Applying `PaperLib.SemilinearGroup.addEquivAutCongr` at $e$ and $g$ to $w \in W$ evaluates
$e(g(e^{-1}(w)))$. -/
@[simp, grind =] theorem addEquivAutCongr_apply (e : V ≃+ W) (g : V ≃ₗ[ℤ] V) (w : W) :
    addEquivAutCongr e g w = e (g (e.symm w)) := by
  rfl

/-- Applying the inverse of `PaperLib.SemilinearGroup.addEquivAutCongr` at $e$ and $h$ to $v \in V$
evaluates $e^{-1}(h(e(v)))$. -/
@[simp, grind =] theorem addEquivAutCongr_symm_apply (e : V ≃+ W) (h : W ≃ₗ[ℤ] W) (v : V) :
    (addEquivAutCongr e).symm h v = e.symm (h (e v)) := by
  rfl

/-- Conjugation along the identity additive equivalence `AddEquiv.refl` is the identity group
isomorphism on $V \simeq_{\mathbb{Z}} V$. -/
@[simp, grind =] theorem addEquivAutCongr_refl :
    addEquivAutCongr (AddEquiv.refl V) = MulEquiv.refl (V ≃ₗ[ℤ] V) := by
  ext g v
  rfl

/-- Conjugation along the inverse additive equivalence $e^{-1}$ is the inverse of
`PaperLib.SemilinearGroup.addEquivAutCongr` at $e$. -/
@[simp, grind =] theorem addEquivAutCongr_symm (e : V ≃+ W) :
    addEquivAutCongr e.symm = (addEquivAutCongr e).symm := by
  ext h v
  rfl

/-- Conjugation along a composite additive equivalence $e_1.\mathrm{trans}\;e_2$ equals the
composite of `PaperLib.SemilinearGroup.addEquivAutCongr` at $e_1$ and $e_2$. -/
theorem addEquivAutCongr_trans {U : Type*} [AddCommGroup U] (e₁ : V ≃+ W) (e₂ : W ≃+ U) :
    addEquivAutCongr (e₁.trans e₂) = (addEquivAutCongr e₁).trans (addEquivAutCongr e₂) := by
  ext g u
  rfl

/-- For a subgroup $D \le (V \simeq_{\mathbb{Z}} V)$, the fixed-point additive subgroup
$\mathbf{C}_V(D) := \{x \in V \mid \forall g \in D,\; g(x) = x\}$ of $(V, +)$. -/
def fixedAddSubgroup (D : Subgroup (V ≃ₗ[ℤ] V)) : AddSubgroup V where
  carrier := {x : V | ∀ g ∈ D, g x = x}
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  zero_mem' g _ := map_zero g
  neg_mem' hx g hg := by rw [map_neg, hx g hg]

/-- Definitional carrier of `PaperLib.SemilinearGroup.fixedAddSubgroup`. -/
lemma fixedAddSubgroup_def (D : Subgroup (V ≃ₗ[ℤ] V)) :
    (fixedAddSubgroup D : Set V) = {x : V | ∀ g ∈ D, g x = x} := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.fixedAddSubgroup` $D$ holds if and only if every
$g \in D$ fixes $x$. -/
@[grind =] theorem mem_fixedAddSubgroup_iff {D : Subgroup (V ≃ₗ[ℤ] V)} {x : V} :
    x ∈ fixedAddSubgroup D ↔ ∀ g ∈ D, g x = x := by
  exact Iff.rfl

/-- The fixed additive subgroup of the trivial subgroup $\bot \le (V \simeq_{\mathbb{Z}} V)$ is all
of $V$. -/
@[simp, grind =] theorem fixedAddSubgroup_bot :
    fixedAddSubgroup (⊥ : Subgroup (V ≃ₗ[ℤ] V)) = ⊤ := by
  ext x
  simp [mem_fixedAddSubgroup_iff]

/-- The fixed additive subgroup `PaperLib.SemilinearGroup.fixedAddSubgroup` is antitone in the
subgroup $D \le (V \simeq_{\mathbb{Z}} V)$. -/
theorem fixedAddSubgroup_antitone : Antitone (fixedAddSubgroup (V := V)) :=
  fun _ _ hle _ hx g hg ↦ hx g (hle hg)

/-- For $g \in (V \simeq_{\mathbb{Z}} V)$ and $D \le (V \simeq_{\mathbb{Z}} V)$, conjugating $D$ by
$g$ maps the fixed additive subgroup $\mathbf{C}_V(D)$ by $g$. -/
theorem fixedAddSubgroup_map_conj (g : V ≃ₗ[ℤ] V) (D : Subgroup (V ≃ₗ[ℤ] V)) :
    fixedAddSubgroup (D.map (MulAut.conj g).toMonoidHom) =
      (fixedAddSubgroup D).map g.toAddEquiv.toAddMonoidHom := by
  ext x
  simp only [mem_fixedAddSubgroup_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, LinearEquiv.coe_toAddEquiv]
  constructor
  · intro hx
    refine ⟨g.symm x, fun d hd ↦ ?_, g.apply_symm_apply x⟩
    have hgd := hx (g * d * g⁻¹) ⟨d, hd, rfl⟩
    have h1 : g (d (g.symm x)) = x := by
      simpa using hgd
    simpa using congrArg g.symm h1
  · rintro ⟨y, hy, rfl⟩ _ ⟨d, hd, rfl⟩
    simp [hy d hd]

/-- Transporting a subgroup $D \le (V \simeq_{\mathbb{Z}} V)$ along an additive equivalence
$e : V \simeq_+ W$ maps its fixed additive subgroup by $e$. -/
theorem fixedAddSubgroup_map_addEquivAutCongr (e : V ≃+ W) (D : Subgroup (V ≃ₗ[ℤ] V)) :
    fixedAddSubgroup (D.map (addEquivAutCongr e).toMonoidHom) =
      (fixedAddSubgroup D).map e.toAddMonoidHom := by
  ext w
  simp only [mem_fixedAddSubgroup_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro hw
    refine ⟨e.symm w, fun g hg ↦ ?_, e.apply_symm_apply w⟩
    have hgw := hw (addEquivAutCongr e g) ⟨g, hg, rfl⟩
    simpa [addEquivAutCongr_apply] using congrArg e.symm hgw
  · rintro ⟨v, hv, rfl⟩ _ ⟨g, hg, rfl⟩
    simp [addEquivAutCongr_apply, hv g hg]

/-- For a finite additive group $V$ and $D \le (V \simeq_{\mathbb{Z}} V)$, the number of nonzero
fixed vectors equals $|\mathbf{C}_V(D)| - 1$. -/
theorem card_nonzero_fixedAddSubgroup_eq [Finite V] {D : Subgroup (V ≃ₗ[ℤ] V)} :
    Nat.card {v : {v : V // v ≠ 0} // v.val ∈ fixedAddSubgroup D} =
      Nat.card (fixedAddSubgroup D) - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (fixedAddSubgroup D) := Fintype.ofFinite (fixedAddSubgroup D)
  let e : {v : {v : V // v ≠ 0} // v.val ∈ fixedAddSubgroup D} ≃
      {x : fixedAddSubgroup D // x ≠ 0} :=
    { toFun := fun v ↦ ⟨⟨v.val.val, v.property⟩, fun h ↦ v.val.property (congrArg Subtype.val h)⟩
      invFun := fun x ↦ ⟨⟨x.val.val, fun h ↦ x.property (Subtype.ext h)⟩, x.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end AdditiveEquivalenceTransportAndFixedSubgroups

section RingSemilinearTransport

variable {V R : Type*} [AddCommGroup V] [Ring R]

/-- For an additive group $V$ and an additive equivalence $e : V \simeq_+ R$ with a ring $R$, the
transported semilinear group $\Gamma(V, e) \le (V \simeq_{\mathbb{Z}} V)$ is the preimage of
$\Gamma(R)$ under `PaperLib.SemilinearGroup.addEquivAutCongr` at $e$. -/
def semilinearGroupOfEquiv (e : V ≃+ R) : Subgroup (V ≃ₗ[ℤ] V) :=
  (semilinearGroup R).comap (addEquivAutCongr e).toMonoidHom

/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearGroupOfEquiv`. -/
lemma semilinearGroupOfEquiv_def (e : V ≃+ R) :
    semilinearGroupOfEquiv e =
      (semilinearGroup R).comap (addEquivAutCongr e).toMonoidHom := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.semilinearGroupOfEquiv` $e$ holds if and only if
transporting $g$ along $e$ lies in `PaperLib.SemilinearGroup.semilinearGroup` $R$. -/
@[simp, grind =] theorem mem_semilinearGroupOfEquiv_iff (e : V ≃+ R) {g : V ≃ₗ[ℤ] V} :
    g ∈ semilinearGroupOfEquiv e ↔ addEquivAutCongr e g ∈ semilinearGroup R := by
  exact Iff.rfl

/-- When $V$ is finite, the transported semilinear group
`PaperLib.SemilinearGroup.semilinearGroupOfEquiv` at $e : V \simeq_+ R$ is finite. -/
instance instFiniteSemilinearGroupOfEquiv [Finite V] (e : V ≃+ R) :
    Finite (semilinearGroupOfEquiv e) :=
  have : Finite (V ≃ₗ[ℤ] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Subtype.finite

/-- For an additive group $V$ and an additive equivalence $e : V \simeq_+ R$ with a ring $R$, the
transported multiplication subgroup $\Gamma_0(V, e) \le (V \simeq_{\mathbb{Z}} V)$ is the preimage
of $\Gamma_0(R)$ under `PaperLib.SemilinearGroup.addEquivAutCongr` at $e$. -/
def semilinearMulSubgroupOfEquiv (e : V ≃+ R) : Subgroup (V ≃ₗ[ℤ] V) :=
  (semilinearMulSubgroup R).comap (addEquivAutCongr e).toMonoidHom

/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquiv`. -/
lemma semilinearMulSubgroupOfEquiv_def (e : V ≃+ R) :
    semilinearMulSubgroupOfEquiv e =
      (semilinearMulSubgroup R).comap (addEquivAutCongr e).toMonoidHom := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquiv` $e$ holds if and only if
transporting $g$ along $e$ lies in `PaperLib.SemilinearGroup.semilinearMulSubgroup` $R$. -/
@[simp, grind =] theorem mem_semilinearMulSubgroupOfEquiv_iff (e : V ≃+ R) {g : V ≃ₗ[ℤ] V} :
    g ∈ semilinearMulSubgroupOfEquiv e ↔ addEquivAutCongr e g ∈ semilinearMulSubgroup R := by
  exact Iff.rfl

/-- When $V$ is finite, the transported multiplication subgroup
`PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquiv` at $e : V \simeq_+ R$ is finite. -/
instance instFiniteSemilinearMulSubgroupOfEquiv [Finite V] (e : V ≃+ R) :
    Finite (semilinearMulSubgroupOfEquiv e) :=
  have : Finite (V ≃ₗ[ℤ] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Subtype.finite

/-- For any additive equivalence $e : V \simeq_+ R$, the transported multiplication subgroup
$\Gamma_0(V, e)$ is contained in $\Gamma(V, e)$. -/
theorem semilinearMulSubgroupOfEquiv_le_semilinearGroupOfEquiv (e : V ≃+ R) :
    semilinearMulSubgroupOfEquiv e ≤ semilinearGroupOfEquiv e :=
  Subgroup.comap_mono semilinearMulSubgroup_le_semilinearGroup

/-- The canonical group isomorphism $\Gamma(V, e) \simeq* \Gamma(R)$ induced by an additive
equivalence $e : V \simeq_+ R$. -/
def semilinearGroupOfEquivMulEquiv (e : V ≃+ R) :
    semilinearGroupOfEquiv e ≃* semilinearGroup R :=
  ((addEquivAutCongr e).subgroupMap (semilinearGroupOfEquiv e)).trans
    (MulEquiv.subgroupCongr (by
      rw [semilinearGroupOfEquiv_def]
      exact Subgroup.map_comap_eq_self_of_surjective (addEquivAutCongr e).surjective _))

/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearGroupOfEquivMulEquiv`. -/
lemma semilinearGroupOfEquivMulEquiv_def (e : V ≃+ R) :
    semilinearGroupOfEquivMulEquiv e =
      ((addEquivAutCongr e).subgroupMap (semilinearGroupOfEquiv e)).trans
        (MulEquiv.subgroupCongr (by
          rw [semilinearGroupOfEquiv_def]
          exact Subgroup.map_comap_eq_self_of_surjective
            (addEquivAutCongr e).surjective _)) := by
  rfl

/-- Coercing `PaperLib.SemilinearGroup.semilinearGroupOfEquivMulEquiv` at $e$ and $g$ to
$R \simeq_{\mathbb{Z}} R$ applies `PaperLib.SemilinearGroup.addEquivAutCongr` at $e$ to $g$. -/
@[simp, grind =] theorem coe_semilinearGroupOfEquivMulEquiv_apply (e : V ≃+ R)
    (g : semilinearGroupOfEquiv e) :
    (semilinearGroupOfEquivMulEquiv e g : R ≃ₗ[ℤ] R) = addEquivAutCongr e g := by
  rfl

/-- Coercing the inverse of `PaperLib.SemilinearGroup.semilinearGroupOfEquivMulEquiv` at $e$ and $h$
to $V \simeq_{\mathbb{Z}} V$ applies the inverse of `PaperLib.SemilinearGroup.addEquivAutCongr` at
$e$ to $h$. -/
@[simp, grind =] theorem coe_semilinearGroupOfEquivMulEquiv_symm_apply (e : V ≃+ R)
    (h : semilinearGroup R) :
    ((semilinearGroupOfEquivMulEquiv e).symm h : V ≃ₗ[ℤ] V) = (addEquivAutCongr e).symm h := by
  rfl

/-- The canonical group isomorphism $\Gamma_0(V, e) \simeq* \Gamma_0(R)$ induced by an additive
equivalence $e : V \simeq_+ R$. -/
def semilinearMulSubgroupOfEquivMulEquiv (e : V ≃+ R) :
    semilinearMulSubgroupOfEquiv e ≃* semilinearMulSubgroup R :=
  ((addEquivAutCongr e).subgroupMap (semilinearMulSubgroupOfEquiv e)).trans
    (MulEquiv.subgroupCongr (by
      rw [semilinearMulSubgroupOfEquiv_def]
      exact Subgroup.map_comap_eq_self_of_surjective (addEquivAutCongr e).surjective _))

/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquivMulEquiv`. -/
lemma semilinearMulSubgroupOfEquivMulEquiv_def (e : V ≃+ R) :
    semilinearMulSubgroupOfEquivMulEquiv e =
      ((addEquivAutCongr e).subgroupMap (semilinearMulSubgroupOfEquiv e)).trans
        (MulEquiv.subgroupCongr (by
          rw [semilinearMulSubgroupOfEquiv_def]
          exact Subgroup.map_comap_eq_self_of_surjective
            (addEquivAutCongr e).surjective _)) := by
  rfl

/-- Coercing `PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquivMulEquiv` at $e$ and $g$ to
$R \simeq_{\mathbb{Z}} R$ applies `PaperLib.SemilinearGroup.addEquivAutCongr` at $e$ to $g$. -/
@[simp, grind =] theorem coe_semilinearMulSubgroupOfEquivMulEquiv_apply (e : V ≃+ R)
    (g : semilinearMulSubgroupOfEquiv e) :
    (semilinearMulSubgroupOfEquivMulEquiv e g : R ≃ₗ[ℤ] R) = addEquivAutCongr e g := by
  rfl

/-- Coercing the inverse of `PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquivMulEquiv` at $e$
and $h$ to $V \simeq_{\mathbb{Z}} V$ applies the inverse of
`PaperLib.SemilinearGroup.addEquivAutCongr` at $e$ to $h$. -/
@[simp, grind =] theorem coe_semilinearMulSubgroupOfEquivMulEquiv_symm_apply (e : V ≃+ R)
    (h : semilinearMulSubgroup R) :
    ((semilinearMulSubgroupOfEquivMulEquiv e).symm h : V ≃ₗ[ℤ] V) =
      (addEquivAutCongr e).symm h := by
  rfl

end RingSemilinearTransport

section RingSemilinearInverseAndStabilizerConjugacy

variable {R : Type*} [Ring R]

/-- Every left-multiplication automorphism `PaperLib.SemilinearGroup.semilinearMulHom` $R\ a$
belongs to `PaperLib.SemilinearGroup.semilinearGroup` $R$. -/
theorem semilinearMulHom_mem_semilinearGroup (a : Rˣ) :
    semilinearMulHom R a ∈ semilinearGroup R :=
  semilinearMulSubgroup_le_semilinearGroup (semilinearMulHom_mem_semilinearMulSubgroup a)

/-- Every ring-automorphism map `PaperLib.SemilinearGroup.semilinearGalHom` $R\ \sigma$ belongs to
`PaperLib.SemilinearGroup.semilinearGalSubgroup` $R$. -/
theorem semilinearGalHom_mem_semilinearGalSubgroup (σ : RingAut R) :
    semilinearGalHom R σ ∈ semilinearGalSubgroup R := by
  rw [mem_semilinearGalSubgroup_iff]
  exact ⟨σ, rfl⟩

/-- Every ring-automorphism map `PaperLib.SemilinearGroup.semilinearGalHom` $R\ \sigma$ belongs to
`PaperLib.SemilinearGroup.semilinearGroup` $R$. -/
theorem semilinearGalHom_mem_semilinearGroup (σ : RingAut R) :
    semilinearGalHom R σ ∈ semilinearGroup R :=
  semilinearGalSubgroup_le_semilinearGroup (semilinearGalHom_mem_semilinearGalSubgroup σ)

/-- Evaluating the inverse of `PaperLib.SemilinearGroup.semilinearMulHom` $R\ a$ on $y \in R$
multiplies $y$ on the left by $a^{-1}$. -/
@[simp, grind =] theorem semilinearMulHom_inv_apply (a : Rˣ) (y : R) :
    (semilinearMulHom R a)⁻¹ y = (a⁻¹ : Rˣ) * y := by
  rw [← map_inv, semilinearMulHom_apply]

/-- Applying the inverse of `PaperLib.SemilinearGroup.semilinearEquivSemidirect` over any ring $R$
to `PaperLib.SemilinearGroup.semilinearAddAut` at $(a, \sigma)$ recovers $(a, \sigma)$. -/
@[simp, grind =] theorem semilinearEquivSemidirect_symm_semilinearAddAut
    (a : Rˣ) (σ : RingAut R) :
    (semilinearEquivSemidirect R).symm
      ⟨semilinearAddAut a σ, semilinearAddAut_mem_semilinearGroup a σ⟩ = ⟨a, σ⟩ := by
  refine (semilinearEquivSemidirect R).symm_apply_eq.mpr (Subtype.ext ?_)
  rw [coe_semilinearEquivSemidirect_apply, semilinearHom_def]

/-- For any ring $R$ and $g \in \Gamma(R)$, the unit component under the inverse of
`PaperLib.SemilinearGroup.semilinearEquivSemidirect` evaluates in $R$ to $g(1)$. -/
@[simp, grind =] theorem coe_left_semilinearEquivSemidirect_symm_apply (g : semilinearGroup R) :
    (((semilinearEquivSemidirect R).symm g).left : R) = (g : R ≃ₗ[ℤ] R) 1 := by
  obtain ⟨⟨a, σ⟩, hg⟩ := mem_semilinearGroup_iff.mp g.property
  have hsub : g = ⟨semilinearAddAut a σ, semilinearAddAut_mem_semilinearGroup a σ⟩ :=
    Subtype.ext (hg.symm.trans (semilinearHom_def R ⟨a, σ⟩))
  rw [hsub, semilinearEquivSemidirect_symm_semilinearAddAut]
  simp

/-- For any ring $R$ and $g \in \Gamma(R)$, the automorphism component under the inverse of
`PaperLib.SemilinearGroup.semilinearEquivSemidirect` is
`PaperLib.SemilinearGroup.semilinearProjRingAut` at $g$. -/
@[simp, grind =] theorem right_semilinearEquivSemidirect_symm_apply (g : semilinearGroup R) :
    ((semilinearEquivSemidirect R).symm g).right = semilinearProjRingAut R g := by
  rw [semilinearProjRingAut_def]
  rfl

/-- Over any ring $R$, for any unit $v \in R^\times$, conjugating the Galois subgroup
$\Gamma_{\mathrm{Gal}}(R)$ by the left-multiplication automorphism
`PaperLib.SemilinearGroup.semilinearMulHom` at $v$ yields the point stabilizer
$\mathbf{C}_{\Gamma(R)}(v)$. -/
theorem map_conj_semilinearGalSubgroup_eq_stabilizerSubgroup (v : Rˣ) :
    (semilinearGalSubgroup R).map (MulAut.conj (semilinearMulHom R v)).toMonoidHom =
      stabilizerSubgroup (semilinearGroup R) (v : R) := by
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    mem_stabilizerSubgroup_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨σ, rfl⟩ := mem_semilinearGalSubgroup_iff.mp hh
    refine ⟨(semilinearGroup R).mul_mem
      ((semilinearGroup R).mul_mem (semilinearMulHom_mem_semilinearGroup v)
        (semilinearGalHom_mem_semilinearGroup σ))
      ((semilinearGroup R).inv_mem (semilinearMulHom_mem_semilinearGroup v)), ?_⟩
    simp
  · rintro ⟨hg, hgv⟩
    obtain ⟨⟨a, σ⟩, rfl⟩ := mem_semilinearGroup_iff.mp hg
    simp only [semilinearHom_apply] at hgv
    refine ⟨semilinearGalHom R σ, semilinearGalHom_mem_semilinearGalSubgroup σ, ?_⟩
    ext x
    simp only [mul_apply_eq_comp, semilinearMulHom_apply,
      semilinearMulHom_inv_apply, semilinearGalHom_apply, semilinearHom_apply, map_mul, ← mul_assoc]
    congr 1
    have hinv_σ : (σ (v : R) : R) * σ (v⁻¹ : Rˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc (v : R) * σ (v⁻¹ : Rˣ)
        = ((a : R) * σ (v : R)) * σ (v⁻¹ : Rˣ) := by rw [hgv]
      _ = (a : R) * (σ (v : R) * σ (v⁻¹ : Rˣ)) := by rw [mul_assoc]
      _ = (a : R) := by rw [hinv_σ, mul_one]

end RingSemilinearInverseAndStabilizerConjugacy

section TransportedSemilinearRegularity

/-- Over a ring $R$ with no zero divisors, given an additive equivalence $e : V \simeq_+ R$, the
transported multiplication subgroup $\Gamma_0(V, e)$ acts regularly on $V \setminus \{0\}$: for
every $g \in \Gamma_0(V, e)$ and $v \in V \setminus \{0\}$, $g(v) = v \iff g = 1$. -/
theorem apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroupOfEquiv
    {V R : Type*} [AddCommGroup V] [Ring R] [NoZeroDivisors R] (e : V ≃+ R)
    {g : V ≃ₗ[ℤ] V} (hg : g ∈ semilinearMulSubgroupOfEquiv e) {v : V} (hv : v ≠ 0) :
    g v = v ↔ g = 1 := by
  have hev : e v ≠ 0 := AddEquivClass.map_ne_zero_iff.mpr hv
  have hg' : addEquivAutCongr e g ∈ semilinearMulSubgroup R := hg
  have hfix : g v = v ↔ addEquivAutCongr e g (e v) = e v := by
    rw [addEquivAutCongr_apply, e.symm_apply_apply, e.apply_eq_iff_eq]
  rw [hfix, apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroup hg' hev,
    map_eq_one_iff _ (addEquivAutCongr e).injective]

/-- Over a nontrivial ring $R$ with no zero divisors, for any subgroup $D \le \Gamma_0(R)$, the
fixed additive subgroup $\mathbf{C}_R(D)$ is trivial if and only if $D$ is nontrivial. -/
theorem fixedAddSubgroup_eq_bot_iff_of_le_semilinearMulSubgroup
    {R : Type*} [Ring R] [NoZeroDivisors R] [Nontrivial R]
    {D : Subgroup (R ≃ₗ[ℤ] R)} (hD : D ≤ semilinearMulSubgroup R) :
    fixedAddSubgroup D = ⊥ ↔ D ≠ ⊥ := by
  constructor
  · rintro hbot rfl
    rw [fixedAddSubgroup_bot] at hbot
    exact bot_ne_top hbot.symm
  · intro hne
    rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_bot]
    by_contra hx0
    refine hne (eq_bot_iff.mpr fun g hgD ↦ Subgroup.mem_bot.mpr ?_)
    exact (apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroup (hD hgD) hx0).mp (hx g hgD)

/-- Over a nontrivial ring $R$ with no zero divisors, given an additive equivalence
$e : V \simeq_+ R$, for any subgroup $D \le \Gamma_0(V, e)$, the fixed additive subgroup
$\mathbf{C}_V(D)$ is trivial if and only if $D$ is nontrivial. -/
theorem fixedAddSubgroup_eq_bot_iff_of_le_semilinearMulSubgroupOfEquiv
    {V R : Type*} [AddCommGroup V] [Ring R] [NoZeroDivisors R] [Nontrivial R] (e : V ≃+ R)
    {D : Subgroup (V ≃ₗ[ℤ] V)} (hD : D ≤ semilinearMulSubgroupOfEquiv e) :
    fixedAddSubgroup D = ⊥ ↔ D ≠ ⊥ := by
  constructor
  · rintro hbot rfl
    have : Nontrivial V := ⟨⟨e.symm 0, e.symm 1, fun h ↦ zero_ne_one (e.symm.injective h)⟩⟩
    rw [fixedAddSubgroup_bot] at hbot
    exact bot_ne_top hbot.symm
  · intro hne
    rw [eq_bot_iff]
    intro v hv
    rw [AddSubgroup.mem_bot]
    by_contra hv0
    refine hne (eq_bot_iff.mpr fun g hgD ↦ Subgroup.mem_bot.mpr ?_)
    exact
      (apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroupOfEquiv e (hD hgD) hv0).mp (hv g hgD)

end TransportedSemilinearRegularity

section SemilinearAlgLinearEquivAndFixedSubmodule

variable (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E]

/-- For a field extension $E / K$, $a \in E^\times$, and $\sigma \in \mathrm{Gal}(E / K)$, the
$K$-linear semilinear automorphism $x \mapsto a \cdot \sigma(x)$ of $E$. -/
def semilinearAlgLinearEquiv (a : Eˣ) (σ : Gal(E/K)) : E ≃ₗ[K] E where
  toFun x := (a : E) * σ x
  invFun y := σ.symm ((a⁻¹ : Eˣ) * y)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp [mul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, map_smul, mul_smul_comm]

/-- Definitional underlying function of `PaperLib.SemilinearGroup.semilinearAlgLinearEquiv`. -/
lemma semilinearAlgLinearEquiv_def (a : Eˣ) (σ : Gal(E/K)) :
    (semilinearAlgLinearEquiv K a σ : E → E) = fun x ↦ (a : E) * σ x := by
  rfl

/-- Applying `PaperLib.SemilinearGroup.semilinearAlgLinearEquiv` at $(a, \sigma)$ to $x \in E$
evaluates $a \cdot \sigma(x)$. -/
@[simp, grind =] theorem semilinearAlgLinearEquiv_apply (a : Eˣ) (σ : Gal(E/K)) (x : E) :
    semilinearAlgLinearEquiv K a σ x = (a : E) * σ x := by
  rfl

/-- Applying the inverse of `PaperLib.SemilinearGroup.semilinearAlgLinearEquiv` at $(a, \sigma)$ to
$y \in E$ evaluates $\sigma^{-1}(a^{-1} \cdot y)$. -/
@[simp, grind =] theorem semilinearAlgLinearEquiv_symm_apply (a : Eˣ) (σ : Gal(E/K)) (y : E) :
    (semilinearAlgLinearEquiv K a σ).symm y = σ.symm ((a⁻¹ : Eˣ) * y) := by
  rfl

/-- Restricting `PaperLib.SemilinearGroup.semilinearAlgLinearEquiv` at $(a, \sigma)$ to
$\mathbb{Z}$-linear equivalences recovers `PaperLib.SemilinearGroup.semilinearAddAut`. -/
@[simp, grind =] theorem toIntLinearEquiv_semilinearAlgLinearEquiv (a : Eˣ) (σ : Gal(E/K)) :
    (semilinearAlgLinearEquiv K a σ).toIntLinearEquiv = semilinearAddAut a σ.toRingEquiv := by
  ext x
  simp

/-- The fixed-point $K$-subspace $\{x \in E \mid a \cdot \sigma(x) = x\}$ of a semilinear
transformation $(a, \sigma)$ on $E / K$. -/
def fixedSubmodule (a : Eˣ) (σ : Gal(E/K)) : Submodule K E where
  carrier := {x : E | (a : E) * σ x = x}
  add_mem' {x y} hx hy := by
    change (a : E) * σ (x + y) = x + y
    rw [map_add, mul_add, hx, hy]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change (a : E) * σ (c • x) = c • x
    rw [map_smul, mul_smul_comm, hx]

/-- Definitional carrier of `PaperLib.SemilinearGroup.fixedSubmodule`. -/
lemma fixedSubmodule_def (a : Eˣ) (σ : Gal(E/K)) :
    (fixedSubmodule K a σ : Set E) = {x : E | (a : E) * σ x = x} := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.fixedSubmodule` $K\ a\ \sigma$ holds if and only if
$a \cdot \sigma(x) = x$. -/
@[simp, grind =] theorem mem_fixedSubmodule_iff {a : Eˣ} {σ : Gal(E/K)} {x : E} :
    x ∈ fixedSubmodule K a σ ↔ (a : E) * σ x = x := by
  exact Iff.rfl

/-- Given a nonzero fixed vector $v_0 \in \mathrm{fixedSubmodule}\ K\ a\ \sigma$, left
multiplication by $v_0$ defines a $K$-linear isomorphism from the fixed subfield
$E^{\langle \sigma \rangle}$ onto `PaperLib.SemilinearGroup.fixedSubmodule` $K\ a\ \sigma$. -/
noncomputable def fixedFieldLinearEquivFixedSubmodule {a : Eˣ} {σ : Gal(E/K)} {v₀ : E}
    (hv₀ : v₀ ≠ 0) (hfix : v₀ ∈ fixedSubmodule K a σ) :
    IntermediateField.fixedField (Subgroup.zpowers σ) ≃ₗ[K] fixedSubmodule K a σ where
  toFun x := ⟨v₀ * x.val, by
    rw [mem_fixedSubmodule_iff, map_mul]
    have hx : σ x.val = x.val :=
      (IntermediateField.mem_fixedField_iff (Subgroup.zpowers σ) x.val).mp x.property σ
        (Subgroup.mem_zpowers σ)
    have hv : (a : E) * σ v₀ = v₀ := hfix
    rw [hx, ← mul_assoc, hv]⟩
  invFun y := ⟨v₀⁻¹ * y.val, by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have hσ : σ ∈ MulAction.stabilizer Gal(E/K) (v₀⁻¹ * y.val) := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, map_mul, map_inv₀]
      have hy : (a : E) * σ y.val = y.val := y.property
      have hv : (a : E) * σ v₀ = v₀ := hfix
      have hσv₀ : σ v₀ ≠ 0 := (map_ne_zero σ).mpr hv₀
      have ha : (a : E) = v₀ * (σ v₀)⁻¹ := (eq_mul_inv_iff_mul_eq₀ hσv₀).mpr hv
      calc (σ v₀)⁻¹ * σ y.val = v₀⁻¹ * (v₀ * (σ v₀)⁻¹ * σ y.val) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hv₀, one_mul]
        _ = v₀⁻¹ * y.val := by rw [← ha, hy]
    exact Subgroup.zpowers_le.mpr hσ hτ⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left₀ hv₀ x.val)
  right_inv y := Subtype.ext (mul_inv_cancel_left₀ hv₀ y.val)
  map_add' x y := Subtype.ext (mul_add v₀ x.val y.val)
  map_smul' c x := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm])

/-- Definitional underlying function of
`PaperLib.SemilinearGroup.fixedFieldLinearEquivFixedSubmodule`. -/
lemma fixedFieldLinearEquivFixedSubmodule_def {a : Eˣ} {σ : Gal(E/K)} {v₀ : E}
    (hv₀ : v₀ ≠ 0) (hfix : v₀ ∈ fixedSubmodule K a σ) :
    (fun x : IntermediateField.fixedField (Subgroup.zpowers σ) ↦
      (fixedFieldLinearEquivFixedSubmodule K hv₀ hfix x : E)) = fun x ↦ v₀ * x.val := by
  rfl

/-- Coercing `PaperLib.SemilinearGroup.fixedFieldLinearEquivFixedSubmodule` applied to $x$ into $E$
yields $v_0 \cdot x$. -/
@[simp, grind =] theorem coe_fixedFieldLinearEquivFixedSubmodule_apply {a : Eˣ} {σ : Gal(E/K)}
    {v₀ : E} (hv₀ : v₀ ≠ 0) (hfix : v₀ ∈ fixedSubmodule K a σ)
    (x : IntermediateField.fixedField (Subgroup.zpowers σ)) :
    (fixedFieldLinearEquivFixedSubmodule K hv₀ hfix x : E) = v₀ * x.val := by
  rfl

/-- Coercing the inverse of `PaperLib.SemilinearGroup.fixedFieldLinearEquivFixedSubmodule` applied
to $y$ into $E$ yields $v_0^{-1} \cdot y$. -/
@[simp, grind =] theorem coe_fixedFieldLinearEquivFixedSubmodule_symm_apply {a : Eˣ} {σ : Gal(E/K)}
    {v₀ : E} (hv₀ : v₀ ≠ 0) (hfix : v₀ ∈ fixedSubmodule K a σ)
    (y : fixedSubmodule K a σ) :
    ((fixedFieldLinearEquivFixedSubmodule K hv₀ hfix).symm y : E) = v₀⁻¹ * y.val := by
  rfl

end SemilinearAlgLinearEquivAndFixedSubmodule

section FixedSubmoduleFinrankDichotomy

variable (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]

/-- If `PaperLib.SemilinearGroup.fixedSubmodule` $K\ a\ \sigma$ is nonzero on a finite-dimensional
field extension $E / K$, then the multiplicative order of $\sigma$ divides $[E : K]$ and the
$K$-dimension of the fixed subspace equals $[E : K] / \mathrm{orderOf}(\sigma)$. -/
theorem finrank_fixedSubmodule_eq_div_orderOf {a : Eˣ} {σ : Gal(E/K)}
    (hne : fixedSubmodule K a σ ≠ ⊥) :
    orderOf σ ∣ Module.finrank K E ∧
      Module.finrank K (fixedSubmodule K a σ) = Module.finrank K E / orderOf σ := by
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let L := IntermediateField.fixedField (Subgroup.zpowers σ)
  have heq := LinearEquiv.finrank_eq (fixedFieldLinearEquivFixedSubmodule K hv₀_ne hv₀_mem)
  have hcard : Module.finrank L E = orderOf σ := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
  have hmul := Module.finrank_mul_finrank K L E
  rw [hcard, heq] at hmul
  have hord_pos : 0 < orderOf σ := by
    rw [← hcard]
    exact Module.finrank_pos
  exact ⟨⟨Module.finrank K (fixedSubmodule K a σ), by rw [mul_comm, hmul]⟩,
    (Nat.div_eq_of_eq_mul_left hord_pos hmul.symm).symm⟩

private lemma toRingEquiv_pow_apply {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : Gal(L/F)) (m : ℕ) (x : L) : (σ.toRingEquiv ^ m) x = (σ ^ m) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply]
    exact congrArg σ (ih x)

/-- Fixed-point subspace dimension dichotomy for prime-order semilinear transformations: for any
finite-dimensional field extension $E / K$ and $(a, \sigma) \in E^\times \times \mathrm{Gal}(E / K)$
whose induced semilinear transformation has prime order $r$, the $K$-dimension of its fixed-point
subspace is either $0$ or $[E : K] / r$ (with $r \mid [E : K]$ in the latter case). -/
theorem finrank_fixedSubmodule_eq_zero_or_div {a : Eˣ} {σ : Gal(E/K)} {r : ℕ} (hr : r.Prime)
    (hy : orderOf (semilinearAddAut a σ.toRingEquiv) = r) :
    Module.finrank K (fixedSubmodule K a σ) = 0 ∨
      (r ∣ Module.finrank K E ∧
        Module.finrank K (fixedSubmodule K a σ) = Module.finrank K E / r) := by
  by_cases hbot : fixedSubmodule K a σ = ⊥
  · left
    rw [hbot, finrank_bot]
  · right
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hσ1 : σ ≠ 1 := by
      rintro rfl
      have hmem : semilinearAddAut a (1 : Gal(E/K)).toRingEquiv ∈ semilinearMulSubgroup E :=
        mem_semilinearMulSubgroup_iff.mpr ⟨a, semilinearMulHom_def E a⟩
      have hfix : semilinearAddAut a (1 : Gal(E/K)).toRingEquiv v₀ = v₀ := by
        rw [semilinearAddAut_apply]
        exact hv₀_mem
      have hone := (apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroup hmem hv₀_ne).mp hfix
      rw [hone, orderOf_one] at hy
      exact hr.ne_one hy.symm
    have hσr : σ ^ r = 1 := by
      have hyr : semilinearAddAut a σ.toRingEquiv ^ r = 1 := hy ▸ pow_orderOf_eq_one _
      have hproj : semilinearProjRingAut E
          (⟨semilinearAddAut a σ.toRingEquiv,
            semilinearAddAut_mem_semilinearGroup a σ.toRingEquiv⟩ ^ r) = 1 := by
        have h1 : (⟨semilinearAddAut a σ.toRingEquiv,
            semilinearAddAut_mem_semilinearGroup a σ.toRingEquiv⟩ ^ r : semilinearGroup E) = 1 :=
          Subtype.ext hyr
        rw [h1, map_one]
      rw [map_pow, semilinearProjRingAut_semilinearAddAut] at hproj
      ext x
      rw [← toRingEquiv_pow_apply]
      exact RingEquiv.congr_fun hproj x
    have hord_σ : orderOf σ = r := by
      rcases (Nat.dvd_prime hr).mp (orderOf_dvd_iff_pow_eq_one.mpr hσr) with h1 | hr'
      · exact False.elim (hσ1 (orderOf_eq_one_iff.mp h1))
      · exact hr'
    have hdiv := finrank_fixedSubmodule_eq_div_orderOf K hbot
    rwa [hord_σ] at hdiv

end FixedSubmoduleFinrankDichotomy

section CoprimePrimeOrderConjugacyBound

/-- For any homomorphism $\pi : H \to* C$ into a group $C$, an element $h \in H$ whose
multiplicative order is coprime to $|C|$ lies in $\ker \pi$. -/
theorem mem_ker_of_coprime_orderOf {H C : Type*} [Group H] [Group C] (π : H →* C)
    {h : H} (hcop : Nat.Coprime (orderOf h) (Nat.card C)) :
    h ∈ π.ker := by
  have hdvd1 : orderOf (π h) ∣ orderOf h := orderOf_map_dvd π h
  have hdvd2 : orderOf (π h) ∣ Nat.card C := orderOf_dvd_natCard (π h)
  have hdvd_gcd : orderOf (π h) ∣ Nat.gcd (orderOf h) (Nat.card C) := Nat.dvd_gcd hdvd1 hdvd2
  rw [hcop.gcd_eq_one] at hdvd_gcd
  exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd_gcd))

/-- Over any ring $R$, any element $g \in \Gamma(R)$ whose multiplicative order is coprime to
$|\mathrm{RingAut}(R)|$ lies in the multiplication subgroup $\Gamma_0(R)$. -/
theorem mem_semilinearMulSubgroup_of_coprime_orderOf {R : Type*} [Ring R]
    {g : semilinearGroup R} (hcop : Nat.Coprime (orderOf g) (Nat.card (RingAut R))) :
    (g : R ≃ₗ[ℤ] R) ∈ semilinearMulSubgroup R := by
  have hker := mem_ker_of_coprime_orderOf (semilinearProjRingAut R) hcop
  rwa [ker_semilinearProjRingAut, mem_mulSubgroupInSemilinear_iff] at hker

private lemma orderOf_eq_of_isConj {G : Type*} [Group G] {y x : G} (hconj : IsConj y x) :
    orderOf x = orderOf y := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
  rw [← MulAut.conj_apply]
  exact (MulAut.conj c).orderOf_eq y

/-- If $\pi : H \to* C$ maps into a group $C$ with $\ker \pi \le S$ and $y \in G$ has
multiplicative order coprime to $|C|$, then every $G$-conjugate of $y$ lying in $H$ lies in $S$. -/
theorem mem_of_isConj_of_coprime_orderOf {G C : Type*} [Group G] [Group C]
    {S H : Subgroup G} (π : H →* C) (hker : ∀ h : H, h ∈ π.ker → (h : G) ∈ S)
    {y x : G} (hxH : x ∈ H) (hconj : IsConj y x)
    (hcop : Nat.Coprime (orderOf y) (Nat.card C)) :
    x ∈ S := by
  have hord_x : orderOf (⟨x, hxH⟩ : H) = orderOf y := by
    rw [Subgroup.orderOf_mk, orderOf_eq_of_isConj hconj]
  have hcop_x : Nat.Coprime (orderOf (⟨x, hxH⟩ : H)) (Nat.card C) := hord_x ▸ hcop
  exact hker ⟨x, hxH⟩ (mem_ker_of_coprime_orderOf π hcop_x)

/-- If $\pi : H \to* C$ has $\ker \pi \le S$, $y \in H$ has order coprime to $|C|$, and any
$G$-conjugate of $y$ in $S$ is $H$-conjugate to $y$, then $y^G \cap H$ equals the $H$-conjugacy
class of $y$. -/
theorem isConj_inter_subgroup_eq_conj_orbit {G C : Type*} [Group G] [Group C]
    {S H : Subgroup G} (π : H →* C) (hker : ∀ h : H, h ∈ π.ker → (h : G) ∈ S)
    {y : G} (hyH : y ∈ H) (hcop : Nat.Coprime (orderOf y) (Nat.card C))
    (hfus : ∀ x ∈ S, IsConj y x → ∃ h ∈ H, h * y * h⁻¹ = x) :
    {x : G | x ∈ (H : Set G) ∧ IsConj y x} = {x : G | ∃ h ∈ H, h * y * h⁻¹ = x} := by
  ext x
  constructor
  · rintro ⟨hxH, hconj⟩
    exact hfus x (mem_of_isConj_of_coprime_orderOf π hker hxH hconj hcop) hconj
  · rintro ⟨h, hhH, rfl⟩
    exact ⟨H.mul_mem (H.mul_mem hhH hyH) (H.inv_mem hhH), isConj_iff.mpr ⟨h, rfl⟩⟩

private lemma conj_eq_of_apply_eq_of_comm_ker {G C : Type*} [Group G] [Group C]
    {S H : Subgroup G} (π : H →* C) (hker : ∀ h : H, h ∈ π.ker → (h : G) ∈ S)
    {y : G} (hcomm : ∀ s ∈ S, s * y = y * s) {h₁ h₂ : H} (hπ : π h₁ = π h₂) :
    (h₁ : G) * y * (h₁ : G)⁻¹ = (h₂ : G) * y * (h₂ : G)⁻¹ := by
  have hmem_ker : h₂⁻¹ * h₁ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hπ, inv_mul_cancel]
  have hs : (h₂ : G)⁻¹ * (h₁ : G) ∈ S := hker (h₂⁻¹ * h₁) hmem_ker
  have hc := hcomm ((h₂ : G)⁻¹ * (h₁ : G)) hs
  calc (h₁ : G) * y * (h₁ : G)⁻¹
      = (h₂ : G) * (((h₂ : G)⁻¹ * (h₁ : G)) * y) * (h₁ : G)⁻¹ := by
        rw [← mul_assoc (h₂ : G), ← mul_assoc (h₂ : G) (h₂ : G)⁻¹, mul_inv_cancel, one_mul]
    _ = (h₂ : G) * (y * ((h₂ : G)⁻¹ * (h₁ : G))) * (h₁ : G)⁻¹ := by rw [hc]
    _ = (h₂ : G) * y * (h₂ : G)⁻¹ := by
        rw [← mul_assoc (h₂ : G) y, mul_assoc ((h₂ : G) * y), mul_assoc (h₂ : G)⁻¹,
          mul_inv_cancel, mul_one]

/-- If $\pi : H \to* C$ maps into a finite group $C$ with $\ker \pi \le S$ and $y \in G$ commutes
with every element of $S$, then the $H$-conjugacy class of $y$ has size at most $|C|$. -/
theorem natCard_conj_orbit_le_of_comm_ker {G C : Type*} [Group G] [Group C] [Finite C]
    {S H : Subgroup G} (π : H →* C) (hker : ∀ h : H, h ∈ π.ker → (h : G) ∈ S)
    {y : G} (hcomm : ∀ s ∈ S, s * y = y * s) :
    Nat.card {x : G | ∃ h ∈ H, h * y * h⁻¹ = x} ≤ Nat.card C := by
  refine Nat.card_le_card_of_injective
    (fun z : {x : G | ∃ h ∈ H, h * y * h⁻¹ = x} ↦ π ⟨z.property.choose, z.property.choose_spec.1⟩)
    (fun z₁ z₂ hπ ↦ Subtype.ext ?_)
  have h1 := z₁.property.choose_spec.2
  have h2 := z₂.property.choose_spec.2
  rw [← h1, ← h2]
  exact conj_eq_of_apply_eq_of_comm_ker π hker hcomm hπ

/-- Coprime prime-order conjugacy intersection bound: if $\pi : H \to* C$ maps into a finite
group $C$ with $\ker \pi \le S$, $y \in H$ commutes with $S$, $\gcd(\mathrm{orderOf}(y), |C|) = 1$,
and any $G$-conjugate of $y$ in $S$ is $H$-conjugate to $y$, then $|y^G \cap H| \le |C|$. -/
theorem natCard_isConj_inter_le_of_coprime_orderOf {G C : Type*} [Group G] [Group C] [Finite C]
    {S H : Subgroup G} (π : H →* C) (hker : ∀ h : H, h ∈ π.ker → (h : G) ∈ S)
    {y : G} (hyH : y ∈ H) (hcomm : ∀ s ∈ S, s * y = y * s)
    (hcop : Nat.Coprime (orderOf y) (Nat.card C))
    (hfus : ∀ x ∈ S, IsConj y x → ∃ h ∈ H, h * y * h⁻¹ = x) :
    Nat.card {x : G | x ∈ (H : Set G) ∧ IsConj y x} ≤ Nat.card C := by
  rw [isConj_inter_subgroup_eq_conj_orbit π hker hyH hcop hfus]
  exact natCard_conj_orbit_le_of_comm_ker π hker hcomm

end CoprimePrimeOrderConjugacyBound

section SingerScalarReduction

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- In a field extension $E / F$, subtracting the scalar operator $\alpha \cdot \mathrm{id}_E$
($\alpha \in F$) from left multiplication by $a \in E$ equals left multiplication by
$a - \mathrm{algebraMap}\ F\ E\ \alpha$. -/
theorem mulLeft_sub_smul_id (a : E) (α : F) :
    LinearMap.mulLeft F a - α • LinearMap.id = LinearMap.mulLeft F (a - algebraMap F E α) := by
  ext x
  simp [Algebra.smul_def, sub_mul]

variable (F) in
/-- In a field extension $E / F$, left multiplication by a nonzero element $a \in E \setminus \{0\}$
is bijective (non-singular). -/
theorem mulLeft_bijective_of_ne_zero {a : E} (ha : a ≠ 0) :
    Function.Bijective (LinearMap.mulLeft F a) :=
  ⟨mul_right_injective₀ ha, fun y ↦ ⟨a⁻¹ * y, mul_inv_cancel_left₀ ha y⟩⟩

variable (F) in
/-- In a field extension $E / F$, an element $a \in E$ admits a nonzero eigenvector $v \in E^\times$
with eigenvalue $\alpha \in F$ ($a \cdot v = \alpha \cdot v$) if and only if
$a = \mathrm{algebraMap}\ F\ E\ \alpha$. -/
theorem exists_ne_zero_mul_eq_smul_iff (a : E) (α : F) :
    (∃ v : E, v ≠ 0 ∧ a * v = α • v) ↔ a = algebraMap F E α := by
  constructor
  · rintro ⟨v, hv, hav⟩
    have hsub : (a - algebraMap F E α) * v = 0 := by
      rw [sub_mul, hav, Algebra.smul_def, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hv)
  · rintro rfl
    exact ⟨1, one_ne_zero, by simp [Algebra.smul_def]⟩

variable (F) in
/-- In a field extension $E / F$, $\mathrm{mulLeft}_F(a) - \alpha \cdot \mathrm{id}_E$ is not
injective if and only if $\mathrm{mulLeft}_F(a) = \alpha \cdot \mathrm{id}_E$. -/
theorem not_injective_mulLeft_sub_smul_iff (a : E) (α : F) :
    ¬ Function.Injective ⇑(LinearMap.mulLeft F a - α • (LinearMap.id : E →ₗ[F] E)) ↔
      LinearMap.mulLeft F a = α • (LinearMap.id : E →ₗ[F] E) := by
  constructor
  · intro hnot
    rw [← sub_eq_zero]
    by_contra hne
    have ha : a - algebraMap F E α ≠ 0 := fun h0 ↦ by
      apply hne
      rw [mulLeft_sub_smul_id, h0]
      ext
      simp
    rw [mulLeft_sub_smul_id] at hnot
    exact hnot (mulLeft_bijective_of_ne_zero F ha).1
  · intro h0 hinj
    have hsub : LinearMap.mulLeft F a - α • (LinearMap.id : E →ₗ[F] E) = 0 :=
      sub_eq_zero.mpr h0
    have h10 : (1 : E) = 0 :=
      hinj (by rw [hsub, LinearMap.zero_apply, LinearMap.zero_apply])
    exact one_ne_zero h10

/-- Singer cycle reducibility-to-scalar lemma: if an element $g \in \Gamma_0(E)$ of the Singer
multiplication subgroup stabilizes a $1$-dimensional $F$-subspace $F \cdot v$ ($v \ne 0$) of a
field extension $E / F$, then $g$ is an $F$-scalar transformation on all of $E$. -/
theorem exists_smul_eq_of_mem_semilinearMulSubgroup_of_mem_span
    {g : E ≃ₗ[ℤ] E} (hg : g ∈ semilinearMulSubgroup E) {v : E} (hv : v ≠ 0)
    (hspan : g v ∈ Submodule.span F ({v} : Set E)) :
    ∃ α : F, ∀ x : E, g x = α • x := by
  rw [mem_semilinearMulSubgroup_iff] at hg
  obtain ⟨u, rfl⟩ := hg
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hspan
  rw [semilinearMulHom_apply] at hα
  have hu : (u : E) = algebraMap F E α :=
    (exists_ne_zero_mul_eq_smul_iff F (u : E) α).mp ⟨v, hv, hα.symm⟩
  refine ⟨α, fun x ↦ ?_⟩
  rw [semilinearMulHom_apply, hu, Algebra.smul_def]

end SingerScalarReduction

end PaperLib.SemilinearGroup
