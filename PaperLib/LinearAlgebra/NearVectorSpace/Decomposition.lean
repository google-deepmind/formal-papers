module

public import PaperLib.LinearAlgebra.NearVectorSpace.Basic
public import PaperLib.LinearAlgebra.NearVectorSpace.CoordinateSpace
public import PaperLib.LinearAlgebra.NearVectorSpace.Homomorphism
public import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Regularity, Compatibility Classes, and André's Decomposition Theorem

Structure theory of left near-vector spaces via quasi-kernel addition fibers, compatibility,
regularity, and André's Regular Decomposition Theorem under standard Lean axioms:

1. **Quasi-kernel addition fibers (`NearVectorSpace.quasiKernelAt`)**: the additive subgroup
   $Q_u(V) = \{0\} \cup \{v \in Q(V) \setminus \{0\} \mid +_v = +_u\}$, left-coset criterion
   $+_ {\lambda u} = +_{\gamma u} \iff \gamma^{-1} \lambda \in (F_u)_{\mathfrak{d}}$, conjugation
   $(F_{\lambda u})_{\mathfrak{d}} \simeq+* (F_u)_{\mathfrak{d}}$, left
   $(F_u)_{\mathfrak{d}}$-module structure on $Q_u(V)$, and subspace/morphism transport.
2. **Compatibility and regularity (`NearVectorSpace.Compatible`, `NearVectorSpace.IsRegular`)**:
   compatibility on $Q(V) \setminus \{0\}$ characterized by $+_u = +_{\mu v}$, the quotient
   `NearVectorSpace.CompatClass F V`, and regularity with coordinate-space and equivalence
   results.
3. **André's Regular Decomposition Theorem (`NearVectorSpace.IsMaximalRegular`,
   `NearVectorSpace.IsRegularDecompFamily`)**: existence and uniqueness of the canonical
   internal direct sum decomposition into maximal regular near-subspaces indexed by
   `NearVectorSpace.CompatClass F V`.
4. **Concrete non-regular witness (`NearVectorSpace.CubicTwistZMod5`)**: the cubic-twisted action
   $\alpha \cdot (x, y) = (\alpha x, \alpha^3 y)$ on $\mathbb{Z}/5\mathbb{Z} \times
   \mathbb{Z}/5\mathbb{Z}$ over $\mathbb{Z}/5\mathbb{Z}$, failing regularity and admitting a
   two-component regular decomposition family.

## Main declarations

* `NearVectorSpace.quasiKernelAt`, `NearVectorSpace.mem_quasiKernelAt_iff_forall_addAt`,
  `NearVectorSpace.addAt_smul_eq_addAt_smul_iff`,
  `NearVectorSpace.addAt_smul_eq_iff_isDistributiveElem`,
  `NearVectorSpace.inducedNearFieldDistributiveRingEquiv`,
  `NearVectorSpace.instModuleDistributiveSubringQuasiKernelAt`,
  `NearVectorSpace.quasiKernelAtSmulEquiv`, `NearSubspace.coe_quasiKernelAt`,
  `NearVectorSpaceEquiv.map_mem_quasiKernelAt_iff`
* `NearVectorSpace.Compatible`, `NearVectorSpace.compatible_iff_exists_addAt_eq`,
  `NearVectorSpace.QuasiKernelNZ`, `NearVectorSpace.compatibleSetoid`,
  `NearVectorSpace.CompatClass`, `NearVectorSpace.IsRegular`,
  `NearVectorSpace.isRegular_iff_forall_exists_addAt_eq`, `NearVectorSpace.isRegular_finsupp`,
  `NearVectorSpace.isRegular_iff_quasiKernel_eq_smul_quasiKernelAt`
* `NearVectorSpace.IsMaximalRegular`, `NearVectorSpace.IsRegularDecompFamily`,
  `NearVectorSpace.compatClassSubspace`,
  `NearVectorSpace.directSum_isInternal_compatClassSubspace`,
  `NearVectorSpace.quasiKernel_compatClassSubspace`,
  `NearVectorSpace.isMaximalRegular_compatClassSubspace`,
  `NearVectorSpace.exists_isRegularDecompFamily`,
  `NearVectorSpace.eq_compatClassSubspace_of_isMaximalRegular`,
  `NearVectorSpace.isRegularDecompFamily_equiv_compatClass`
* `NearVectorSpace.CubicTwistZMod5`, `NearVectorSpace.not_isRegular_cubicTwistZMod5`,
  `NearVectorSpace.cubicTwistZMod5Subspace`,
  `NearVectorSpace.isRegularDecompFamily_cubicTwistZMod5`,
  `NearVectorSpace.exists_nonRegular_nearVectorSpace`

## References

* Leandro Boonzaaier, Sophie Marques, Daniella Moore, *Distributive decomposition of near-vector
  spaces*, arXiv:2407.17134 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NearVectorSpace

/-! ### 1. Quasi-kernel addition fibers -/

section QuasiKernelAt

variable (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

private theorem forall_addAt_of_mem_quasiKernelAt_carrier {u v : V}
    (hv : v = 0 ∨ ∃ (_ : v ∈ quasiKernel F V), v ≠ 0 ∧ addAt F v = addAt F u) (α β : F) :
    α • v + β • v = addAt F u α β • v :=
  hv.elim (fun h ↦ by simp [h, NearVectorSpace.smul_zero])
    fun ⟨hvQ, hv0, hadd⟩ ↦ by rw [← hadd, addAt_spec hvQ hv0]

private theorem mem_quasiKernelAt_carrier_of_forall_addAt {u v : V}
    (h : ∀ α β : F, α • v + β • v = addAt F u α β • v) :
    v = 0 ∨ ∃ (_ : v ∈ quasiKernel F V), v ≠ 0 ∧ addAt F v = addAt F u := by
  by_cases hv0 : v = 0
  · exact Or.inl hv0
  · have hvQ : v ∈ quasiKernel F V := mem_quasiKernel_iff.mpr fun α β ↦ ⟨addAt F u α β, h α β⟩
    exact Or.inr ⟨hvQ, hv0, funext fun α ↦ funext fun β ↦ (addAt_eq_iff hvQ hv0).mpr (h α β)⟩

/-- The quasi-kernel addition fiber `Q_u(V)` at a nonzero quasi-kernel vector `u`, consisting of
`0` together with all nonzero quasi-kernel vectors `v` sharing the same induced addition
`addAt F v = addAt F u`. -/
def quasiKernelAt (u : V) (_hu : u ∈ quasiKernel F V) (_hu0 : u ≠ 0) : AddSubgroup V where
  carrier := {v : V | v = 0 ∨ ∃ (_ : v ∈ quasiKernel F V), v ≠ 0 ∧ addAt F v = addAt F u}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := mem_quasiKernelAt_carrier_of_forall_addAt F fun α β ↦ by
    rw [NearVectorSpace.smul_add, NearVectorSpace.smul_add, NearVectorSpace.smul_add,
      add_add_add_comm, forall_addAt_of_mem_quasiKernelAt_carrier F ha α β,
      forall_addAt_of_mem_quasiKernelAt_carrier F hb α β]
  neg_mem' {a} ha := mem_quasiKernelAt_carrier_of_forall_addAt F fun α β ↦ by
    rw [NearVectorSpace.smul_neg, NearVectorSpace.smul_neg, NearVectorSpace.smul_neg, ← neg_add,
      forall_addAt_of_mem_quasiKernelAt_carrier F ha α β]

variable {F}

/-- Definitional carrier expansion of `NearVectorSpace.quasiKernelAt`. -/
theorem quasiKernelAt_def (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    (quasiKernelAt F u hu hu0 : Set V) =
      {v : V | v = 0 ∨ ∃ (_ : v ∈ quasiKernel F V), v ≠ 0 ∧ addAt F v = addAt F u} := by rfl

/-- Elementwise characterization of `NearVectorSpace.quasiKernelAt`. -/
theorem mem_quasiKernelAt_iff {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) {v : V} :
    v ∈ quasiKernelAt F u hu hu0 ↔
      v = 0 ∨ ∃ (_ : v ∈ quasiKernel F V), v ≠ 0 ∧ addAt F v = addAt F u := Iff.rfl

/-- Characterization of `quasiKernelAt F u hu hu0` in terms of `addAt F u`-linearity on all pairs
of scalars. -/
theorem mem_quasiKernelAt_iff_forall_addAt {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {v : V} : v ∈ quasiKernelAt F u hu hu0 ↔ ∀ α β : F, α • v + β • v = addAt F u α β • v :=
  ⟨fun hv α β ↦ forall_addAt_of_mem_quasiKernelAt_carrier F hv α β,
    fun h ↦ mem_quasiKernelAt_carrier_of_forall_addAt F h⟩

/-- Every quasi-kernel addition fiber `quasiKernelAt F u hu hu0` is contained in
`quasiKernel F V`. -/
theorem quasiKernelAt_subset_quasiKernel {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    (quasiKernelAt F u hu hu0 : Set V) ⊆ quasiKernel F V := by
  rintro v (rfl | ⟨hvQ, _, _⟩); exacts [zero_mem_quasiKernel, hvQ]

/-- Every nonzero quasi-kernel vector belongs to its own addition fiber `quasiKernelAt`. -/
theorem self_mem_quasiKernelAt {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    u ∈ quasiKernelAt F u hu hu0 :=
  Or.inr ⟨hu, hu0, rfl⟩

/-- Two nonzero quasi-kernel vectors with the same induced addition determine the same fiber. -/
theorem quasiKernelAt_eq_of_addAt_eq {u v : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (hv : v ∈ quasiKernel F V) (hv0 : v ≠ 0) (h : addAt F u = addAt F v) :
    quasiKernelAt F u hu hu0 = quasiKernelAt F v hv hv0 := by
  ext x; simp only [mem_quasiKernelAt_iff_forall_addAt, h]

/-- Scaling any vector in `quasiKernelAt F u hu hu0` by a distributive element of the induced
near-field `InducedNearField F u hu hu0` stays in `quasiKernelAt F u hu hu0`. -/
theorem smul_mem_quasiKernelAt_of_isDistributiveElem {u : V} (hu : u ∈ quasiKernel F V)
    (hu0 : u ≠ 0)
    {d : F} (hd : LeftNearField.IsDistributiveElem (InducedNearField F u hu hu0) ⟨d⟩)
    {v : V} (hv : v ∈ quasiKernelAt F u hu hu0) :
    d • v ∈ quasiKernelAt F u hu hu0 := by
  rw [mem_quasiKernelAt_iff_forall_addAt] at hv ⊢
  intro α β
  have hdist : addAt F u (α * d) (β * d) = addAt F u α β * d := by
    simpa [InducedNearField.add_val, InducedNearField.mul_val] using
      (congrArg InducedNearField.val (hd ⟨α⟩ ⟨β⟩)).symm
  rw [← NearVectorSpace.mul_smul, ← NearVectorSpace.mul_smul, hv (α * d) (β * d), hdist,
    NearVectorSpace.mul_smul]

/-- Any nonzero element of `quasiKernelAt F u hu hu0` has induced addition equal to
`addAt F u`. -/
theorem addAt_eq_of_mem_quasiKernelAt_ne {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {v : V} (hv : v ∈ quasiKernelAt F u hu hu0) (hv0 : v ≠ 0) : addAt F v = addAt F u :=
  ((mem_quasiKernelAt_iff hu hu0).mp hv).elim (fun h ↦ absurd h hv0) fun ⟨_, _, hadd⟩ ↦ hadd

end QuasiKernelAt

section CosetCriterionAndConjugation

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- **Left-coset criterion for induced addition**: for `u ∈ Q(V) \ {0}` and nonzero `lam, γ : F`,
`addAt F (lam • u) = addAt F (γ • u)` holds if and only if `⟨γ⁻¹ * lam⟩` is a distributive
element of `InducedNearField F u hu hu0`. -/
theorem addAt_smul_eq_addAt_smul_iff {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam γ : F} (hlam : lam ≠ 0) (hγ : γ ≠ 0) :
    addAt F (lam • u) = addAt F (γ • u) ↔
      LeftNearField.IsDistributiveElem (InducedNearField F u hu hu0) ⟨γ⁻¹ * lam⟩ := by
  have hmul_d : γ * (γ⁻¹ * lam) = lam := by rw [← mul_assoc, mul_inv_cancel₀ hγ, one_mul]
  rw [LeftNearField.isDistributiveElem_iff]
  constructor
  · intro h a b; ext
    have hval := congrArg (fun f ↦ f (a.val * γ⁻¹) (b.val * γ⁻¹)) h
    rw [addAt_smul hu hu0 hlam, addAt_smul hu hu0 hγ, mul_assoc, mul_assoc,
      inv_mul_cancel_right₀ hγ, inv_mul_cancel_right₀ hγ] at hval
    have hmul_lam := congrArg (· * lam) hval
    simp only [inv_mul_cancel_right₀ hlam, mul_assoc] at hmul_lam
    simpa [InducedNearField.add_val, InducedNearField.mul_val] using hmul_lam.symm
  · intro h; funext α β; rw [addAt_smul hu hu0 hlam, addAt_smul hu hu0 hγ]
    have hdist : addAt F u ((α * γ) * (γ⁻¹ * lam)) ((β * γ) * (γ⁻¹ * lam)) =
        addAt F u (α * γ) (β * γ) * (γ⁻¹ * lam) := by
      simpa [InducedNearField.add_val, InducedNearField.mul_val] using
        (congrArg InducedNearField.val (h ⟨α * γ⟩ ⟨β * γ⟩)).symm
    rw [show α * lam = (α * γ) * (γ⁻¹ * lam) by rw [mul_assoc, hmul_d],
      show β * lam = (β * γ) * (γ⁻¹ * lam) by rw [mul_assoc, hmul_d], hdist, mul_assoc,
      mul_inv_cancel_right₀ hlam]

/-- Symmetric left-coset criterion: `addAt F (lam • u) = addAt F (γ • u)` holds if and only if
`⟨lam⁻¹ * γ⟩` is a distributive element of `InducedNearField F u hu hu0`. -/
theorem addAt_smul_eq_addAt_smul_iff' {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam γ : F} (hlam : lam ≠ 0) (hγ : γ ≠ 0) :
    addAt F (lam • u) = addAt F (γ • u) ↔
      LeftNearField.IsDistributiveElem (InducedNearField F u hu hu0) ⟨lam⁻¹ * γ⟩ := by
  rw [eq_comm, addAt_smul_eq_addAt_smul_iff hu hu0 hγ hlam]

/-- Specialization of the left-coset criterion at `γ = 1`: `addAt F (lam • u) = addAt F u` if
and only if `⟨lam⟩` is a distributive element of `InducedNearField F u hu hu0`. -/
theorem addAt_smul_eq_iff_isDistributiveElem {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    addAt F (lam • u) = addAt F u ↔
      LeftNearField.IsDistributiveElem (InducedNearField F u hu hu0) ⟨lam⟩ := by
  simpa [NearVectorSpace.one_smul] using addAt_smul_eq_addAt_smul_iff hu hu0 hlam one_ne_zero

/-- Conjugation by `lam ≠ 0` preserves distributive elements between `InducedNearField F u` and
`InducedNearField F (lam • u)`. -/
theorem isDistributiveElem_smul_iff {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (d : F) :
    LeftNearField.IsDistributiveElem
        (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0))
        ⟨lam * d * lam⁻¹⟩ ↔
      LeftNearField.IsDistributiveElem (InducedNearField F u hu hu0) ⟨d⟩ := by
  rw [LeftNearField.isDistributiveElem_iff, LeftNearField.isDistributiveElem_iff]
  constructor
  · intro h a b; ext
    have hval := congrArg InducedNearField.val (h ⟨a.val * lam⁻¹⟩ ⟨b.val * lam⁻¹⟩)
    simp only [InducedNearField.add_val, InducedNearField.mul_val, addAt_smul hu hu0 hlam,
      mul_assoc, inv_mul_cancel_left₀ hlam, inv_mul_cancel₀ hlam, mul_one] at hval
    have hmul := congrArg (· * lam) hval
    simp only [mul_assoc, inv_mul_cancel₀ hlam, mul_one] at hmul
    simpa [InducedNearField.add_val, InducedNearField.mul_val] using hmul
  · intro h a b; ext
    have hdist : addAt F u ((a.val * lam) * d) ((b.val * lam) * d) =
        addAt F u (a.val * lam) (b.val * lam) * d := by
      simpa [InducedNearField.add_val, InducedNearField.mul_val] using
        (congrArg InducedNearField.val (h ⟨a.val * lam⟩ ⟨b.val * lam⟩)).symm
    simp only [InducedNearField.add_val, InducedNearField.mul_val, addAt_smul hu hu0 hlam,
      mul_assoc, inv_mul_cancel_left₀ hlam, inv_mul_cancel₀ hlam, mul_one]
    rw [← mul_assoc a.val lam d, ← mul_assoc b.val lam d, hdist, mul_assoc]

private noncomputable def conjDistributiveElem {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0)
    (d : LeftNearField.DistributiveSubring (InducedNearField F u hu hu0)) :
    LeftNearField.DistributiveSubring
      (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0)) :=
  ⟨⟨lam * (d : InducedNearField F u hu hu0).val * lam⁻¹⟩,
    (isDistributiveElem_smul_iff hu hu0 hlam _).mpr d.property⟩

/-- Conjugation isomorphism between the distributive division subrings of `InducedNearField F u`
and `InducedNearField F (lam • u)` sending `d ↦ ⟨lam * d * lam⁻¹⟩`. -/
noncomputable def inducedNearFieldDistributiveRingEquiv {u : V} (hu : u ∈ quasiKernel F V)
    (hu0 : u ≠ 0) {lam : F} (hlam : lam ≠ 0) :
    LeftNearField.DistributiveSubring (InducedNearField F u hu hu0) ≃+*
      LeftNearField.DistributiveSubring (InducedNearField F (lam • u)
        (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0)) where
  toFun := conjDistributiveElem hu hu0 hlam
  invFun e := ⟨⟨lam⁻¹ * (e : InducedNearField F (lam • u) _ _).val * lam⟩, by
    rw [← isDistributiveElem_smul_iff hu hu0 hlam]
    simpa [mul_assoc, mul_inv_cancel_left₀ hlam, mul_inv_cancel₀ hlam] using e.property⟩
  left_inv d := LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <| by
    simp [conjDistributiveElem, mul_assoc, hlam]
  right_inv e := LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <| by
    simp [conjDistributiveElem, mul_assoc, hlam]
  map_mul' d₁ d₂ := LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <| by
    rw [LeftNearField.DistributiveSubring.coe_mul]; dsimp only [conjDistributiveElem]
    rw [LeftNearField.DistributiveSubring.coe_mul]
    simp only [InducedNearField.mul_val, mul_assoc, inv_mul_cancel_left₀ hlam]
  map_add' d₁ d₂ := LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <| by
    rw [LeftNearField.DistributiveSubring.coe_add]; dsimp only [conjDistributiveElem]
    rw [LeftNearField.DistributiveSubring.coe_add, InducedNearField.add_val,
      InducedNearField.add_val, addAt_smul hu hu0 hlam]
    simp only [mul_assoc, inv_mul_cancel₀ hlam, mul_one, ← mul_addAt hu hu0]

/-- Evaluation of `inducedNearFieldDistributiveRingEquiv`. -/
@[simp]
theorem inducedNearFieldDistributiveRingEquiv_apply {u : V} (hu : u ∈ quasiKernel F V)
    (hu0 : u ≠ 0) {lam : F} (hlam : lam ≠ 0)
    (d : LeftNearField.DistributiveSubring (InducedNearField F u hu hu0)) :
    ((inducedNearFieldDistributiveRingEquiv hu hu0 hlam d :
        InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0))) =
      ⟨lam * (d : InducedNearField F u hu hu0).val * lam⁻¹⟩ := by rfl

/-- Evaluation of the inverse of `inducedNearFieldDistributiveRingEquiv`. -/
@[simp]
theorem inducedNearFieldDistributiveRingEquiv_symm_apply {u : V} (hu : u ∈ quasiKernel F V)
    (hu0 : u ≠ 0) {lam : F} (hlam : lam ≠ 0)
    (e : LeftNearField.DistributiveSubring
      (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0))) :
    (((inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm e :
        InducedNearField F u hu hu0)) =
      ⟨lam⁻¹ * (e : InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
        (smul_ne_zero hlam hu0)).val * lam⟩ := by rfl

end CosetCriterionAndConjugation

section QuasiKernelAtModule

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- Scoped left module structure on `quasiKernelAt F u hu hu0` over the distributive division
subring `LeftNearField.DistributiveSubring (InducedNearField F u hu hu0)`. -/
@[instance_reducible]
noncomputable def instModuleDistributiveSubringQuasiKernelAt {u : V} (hu : u ∈ quasiKernel F V)
    (hu0 : u ≠ 0) :
    Module (LeftNearField.DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0) where
  smul d v := ⟨(d : InducedNearField F u hu hu0).val • (v : V),
    smul_mem_quasiKernelAt_of_isDistributiveElem hu hu0 d.property v.property⟩
  one_smul v := Subtype.ext (NearVectorSpace.one_smul (v : V))
  mul_smul _ _ v := Subtype.ext (NearVectorSpace.mul_smul _ _ (v : V))
  smul_zero _ := Subtype.ext (NearVectorSpace.smul_zero _)
  smul_add _ v₁ v₂ := Subtype.ext (NearVectorSpace.smul_add _ (v₁ : V) (v₂ : V))
  add_smul d₁ d₂ v := Subtype.ext <| ((mem_quasiKernelAt_iff_forall_addAt hu hu0).mp v.property
    (d₁ : InducedNearField F u hu hu0).val (d₂ : InducedNearField F u hu hu0).val).symm
  zero_smul v := Subtype.ext (NearVectorSpace.zero_smul (v : V))

scoped[NearVectorSpace.Decomposition]
attribute [instance] NearVectorSpace.instModuleDistributiveSubringQuasiKernelAt

/-- Scoped `RingHomInvPair` instance for `inducedNearFieldDistributiveRingEquiv`. -/
theorem instRingHomInvPairInducedNearField {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    RingHomInvPair (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).toRingHom
      (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (inducedNearFieldDistributiveRingEquiv hu hu0 hlam)

/-- Scoped inverse `RingHomInvPair` instance for `inducedNearFieldDistributiveRingEquiv`. -/
theorem instRingHomInvPairSymmInducedNearField {u : V} (hu : u ∈ quasiKernel F V)
    (hu0 : u ≠ 0) {lam : F} (hlam : lam ≠ 0) :
    RingHomInvPair (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm.toRingHom
      (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (inducedNearFieldDistributiveRingEquiv hu hu0 hlam)

scoped[NearVectorSpace.Decomposition]
attribute [instance] NearVectorSpace.instRingHomInvPairInducedNearField

scoped[NearVectorSpace.Decomposition]
attribute [instance] NearVectorSpace.instRingHomInvPairSymmInducedNearField

section WithQuasiKernelAtModule

open scoped NearVectorSpace.Decomposition

/-- Coercion from `quasiKernelAt F u hu hu0` commutes with scalar multiplication by
`LeftNearField.DistributiveSubring (InducedNearField F u hu hu0)`. -/
@[simp]
theorem quasiKernelAt_coe_smul {u : V} {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}
    (d : LeftNearField.DistributiveSubring (InducedNearField F u hu hu0))
    (v : quasiKernelAt F u hu hu0) :
    ((d • v : quasiKernelAt F u hu hu0) : V) =
      (d : InducedNearField F u hu hu0).val • (v : V) := by rfl

/-- Explicit constructor formula for scalar multiplication on `quasiKernelAt F u hu hu0`. -/
theorem quasiKernelAt_smul_def {u : V} {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}
    (d : LeftNearField.DistributiveSubring (InducedNearField F u hu hu0))
    (v : quasiKernelAt F u hu hu0) :
    d • v = ⟨(d : InducedNearField F u hu hu0).val • (v : V),
      smul_mem_quasiKernelAt_of_isDistributiveElem hu hu0 d.property v.property⟩ := by rfl

/-- Scaling by `lam ≠ 0` maps `quasiKernelAt F u hu hu0` into
`quasiKernelAt F (lam • u) ...`. -/
theorem smul_mem_quasiKernelAt_smul {u : V} {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}
    {lam : F} (hlam : lam ≠ 0) {v : V} (hv : v ∈ quasiKernelAt F u hu hu0) :
    lam • v ∈
      quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0) := by
  rw [mem_quasiKernelAt_iff_forall_addAt] at hv ⊢
  intro α β
  rw [← NearVectorSpace.mul_smul, ← NearVectorSpace.mul_smul, hv (α * lam) (β * lam),
    addAt_smul hu hu0 hlam, NearVectorSpace.mul_smul, inv_smul_smul hlam]

private theorem inv_smul_mem_quasiKernelAt_of_mem_smul {u : V} {hu : u ∈ quasiKernel F V}
    {hu0 : u ≠ 0} {lam : F} (hlam : lam ≠ 0) {w : V}
    (hw : w ∈ quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0)) :
    lam⁻¹ • w ∈ quasiKernelAt F u hu hu0 := by
  have hmem := smul_mem_quasiKernelAt_smul (inv_ne_zero hlam) hw
  rwa [quasiKernelAt_eq_of_addAt_eq _ _ hu hu0 (by rw [inv_smul_smul hlam])] at hmem

/-- Scaling by a nonzero scalar `lam : F` defines a semilinear equivalence from
`quasiKernelAt F u hu hu0` to `quasiKernelAt F (lam • u) ...` over
`inducedNearFieldDistributiveRingEquiv hu hu0 hlam`. -/
noncomputable def quasiKernelAtSmulEquiv {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    quasiKernelAt F u hu hu0 ≃ₛₗ[(inducedNearFieldDistributiveRingEquiv hu hu0 hlam).toRingHom]
      quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0) where
  toFun v := ⟨lam • (v : V), smul_mem_quasiKernelAt_smul hlam v.property⟩
  invFun w := ⟨lam⁻¹ • (w : V), inv_smul_mem_quasiKernelAt_of_mem_smul hlam w.property⟩
  left_inv v := Subtype.ext (inv_smul_smul hlam (v : V))
  right_inv w := Subtype.ext (smul_inv_smul hlam (w : V))
  map_add' v₁ v₂ := Subtype.ext (NearVectorSpace.smul_add lam (v₁ : V) (v₂ : V))
  map_smul' d v := Subtype.ext <| by
    change lam • ((d : InducedNearField F u hu hu0).val • (v : V)) =
      (lam * (d : InducedNearField F u hu hu0).val * lam⁻¹) • (lam • (v : V))
    rw [← NearVectorSpace.mul_smul, ← NearVectorSpace.mul_smul, mul_assoc, mul_assoc,
      inv_mul_cancel₀ hlam, mul_one]

/-- Evaluation of `quasiKernelAtSmulEquiv`. -/
@[simp]
theorem quasiKernelAtSmulEquiv_apply {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (v : quasiKernelAt F u hu hu0) :
    ((quasiKernelAtSmulEquiv hu hu0 hlam v :
        quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam)
          (smul_ne_zero hlam hu0)) : V) = lam • (v : V) := by rfl

/-- Evaluation of the inverse of `quasiKernelAtSmulEquiv`. -/
@[simp]
theorem quasiKernelAtSmulEquiv_symm_apply {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0)
    (w : quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0)) :
    (((quasiKernelAtSmulEquiv hu hu0 hlam).symm w : quasiKernelAt F u hu hu0) : V) =
      lam⁻¹ • (w : V) := by rfl

end WithQuasiKernelAtModule

end QuasiKernelAtModule

end NearVectorSpace

namespace NearSubspace

open NearVectorSpace

/-- The image of a subspace fiber `quasiKernelAt F w hw hw0` inside `V` equals the intersection of
`quasiKernelAt F (w : V) ...` with `W`. -/
theorem coe_quasiKernelAt {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] (W : NearSubspace F V) {w : W} (hw : w ∈ quasiKernel F W)
    (hw0 : w ≠ 0) :
    Subtype.val '' (quasiKernelAt F w hw hw0 : Set W) =
      (quasiKernelAt F (w : V) ((mem_quasiKernel_coe_iff W).mp hw)
        (Subtype.coe_ne_coe.mpr hw0) : Set V) ∩ W := by
  ext x; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(mem_quasiKernelAt_iff_forall_addAt _ _).mpr fun α β ↦ ?_, y.property⟩
    rw [← addAt_coe W hw hw0 α β]
    exact congrArg Subtype.val ((mem_quasiKernelAt_iff_forall_addAt hw hw0).mp hy α β)
  · rintro ⟨hx, hxW⟩
    refine ⟨⟨x, hxW⟩, (mem_quasiKernelAt_iff_forall_addAt hw hw0).mpr fun α β ↦ Subtype.ext ?_,
      rfl⟩
    rw [addAt_coe W hw hw0 α β]; exact (mem_quasiKernelAt_iff_forall_addAt _ _).mp hx α β

end NearSubspace

namespace NearVectorSpaceEquiv

open NearVectorSpace

/-- Every near-vector space isomorphism transports quasi-kernel addition fibers faithfully. -/
theorem map_mem_quasiKernelAt_iff {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂]
    {η : F₁ ≃* F₂} {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁]
    [SMul F₂ V₂] [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂]
    (θ : NearVectorSpaceEquiv η V₁ V₂) {u : V₁} (hu : u ∈ quasiKernel F₁ V₁) (hu0 : u ≠ 0)
    {v : V₁} :
    v ∈ quasiKernelAt F₁ u hu hu0 ↔
      θ v ∈ quasiKernelAt F₂ (θ u) (θ.mem_quasiKernel_iff.mp hu)
        (fun h ↦ hu0 (θ.injective (h.trans (_root_.map_zero θ).symm))) := by
  rw [mem_quasiKernelAt_iff_forall_addAt, mem_quasiKernelAt_iff_forall_addAt]
  refine ⟨fun hv α₂ β₂ ↦ ?_, fun hθv α₁ β₁ ↦ θ.injective ?_⟩
  · have h1 := congrArg θ (hv (η.symm α₂) (η.symm β₂))
    rwa [_root_.map_add, θ.map_smul, θ.map_smul, θ.map_smul, η.apply_symm_apply,
      η.apply_symm_apply, ← θ.addAt_map hu hu0, η.apply_symm_apply, η.apply_symm_apply] at h1
  · have h1 := hθv (η α₁) (η β₁)
    rwa [θ.addAt_map hu hu0, ← θ.map_smul, ← θ.map_smul, ← _root_.map_add, ← θ.map_smul] at h1

end NearVectorSpaceEquiv

namespace NearVectorSpace

/-! ### 2. Compatibility and regularity -/

section CompatibilityAndRegularity

/-- Two vectors `u, v : V` are compatible (`u ~ v`) if `u + lam • v ∈ quasiKernel F V` for some
nonzero scalar `lam : F`. -/
def Compatible (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] (u v : V) :
    Prop :=
  ∃ lam : F, lam ≠ 0 ∧ u + lam • v ∈ quasiKernel F V

/-- Definitional expansion of `NearVectorSpace.Compatible`. -/
theorem compatible_def (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    (u v : V) : Compatible F u v = ∃ lam : F, lam ≠ 0 ∧ u + lam • v ∈ quasiKernel F V := by rfl

/-- Elementwise characterization of `NearVectorSpace.Compatible`. -/
theorem compatible_iff (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    (u v : V) : Compatible F u v ↔ ∃ lam : F, lam ≠ 0 ∧ u + lam • v ∈ quasiKernel F V :=
  Iff.rfl

/-- Subtype of nonzero quasi-kernel vectors in `V`. -/
abbrev QuasiKernelNZ (F V : Type*) [Add V] [Zero V] [SMul F V] : Type _ :=
  {u : V // u ∈ quasiKernel F V ∧ u ≠ 0}

section CompatibilityProps

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- **Compatibility characterization**: nonzero quasi-kernel vectors `u, v` are compatible if and
only if `addAt F u = addAt F (μ • v)` for some nonzero scalar `μ : F`. -/
theorem compatible_iff_exists_addAt_eq {u v : V}
    (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (hv : v ∈ quasiKernel F V) (hv0 : v ≠ 0) :
    Compatible F u v ↔ ∃ μ : F, μ ≠ 0 ∧ addAt F u = addAt F (μ • v) := by
  constructor
  · rintro ⟨lam, hlam, huvQ⟩
    by_cases hlin : ∃ c : F, u = c • (lam • v)
    · rcases hlin with ⟨c, rfl⟩
      exact ⟨c * lam, mul_ne_zero (fun hc0 ↦ hu0 (by simp [hc0])) hlam,
        by rw [NearVectorSpace.mul_smul]⟩
    · have hv'Q := smul_mem_quasiKernel hv lam; have hv'0 := smul_ne_zero hlam hv0
      have huv0 : u + lam • v ≠ 0 := fun h0 ↦ hlin ⟨ScalarGroup.signElem, by
        rw [signElem_smul]; exact eq_neg_of_add_eq_zero_left h0⟩
      refine ⟨lam, hlam, funext fun α ↦ funext fun β ↦ ?_⟩
      let γ := addAt F (u + lam • v) α β; let a := addAt F u α β; let b := addAt F (lam • v) α β
      have hsub : addAt F u γ (ScalarGroup.signConj a) • u =
          addAt F (lam • v) b (ScalarGroup.signConj γ) • (lam • v) := by
        have hadd := addAt_spec huvQ huv0 α β
        rw [NearVectorSpace.smul_add, NearVectorSpace.smul_add, NearVectorSpace.smul_add,
          add_add_add_comm, ← addAt_spec hu hu0 α β, ← addAt_spec hv'Q hv'0 α β] at hadd
        have h1 : γ • u - a • u = b • (lam • v) - γ • (lam • v) := by
          rw [sub_eq_sub_iff_add_eq_add, add_comm (b • (lam • v))]; exact hadd
        rwa [sub_eq_add_neg, ← signConj_smul, ← addAt_spec hu hu0,
          sub_eq_add_neg, ← signConj_smul, ← addAt_spec hv'Q hv'0] at h1
      have hγ₁ : addAt F u γ (ScalarGroup.signConj a) = 0 := by
        by_contra hne
        exact hlin ⟨(addAt F u γ (ScalarGroup.signConj a))⁻¹ *
          addAt F (lam • v) b (ScalarGroup.signConj γ),
          by rw [NearVectorSpace.mul_smul, ← hsub, inv_smul_smul hne]⟩
      have hγ₂ : addAt F (lam • v) b (ScalarGroup.signConj γ) = 0 :=
        (smul_eq_zero_iff.mp (by rw [← hsub, hγ₁, NearVectorSpace.zero_smul])).resolve_right hv'0
      have h1 : γ • u = a • u := eq_of_sub_eq_zero <| by
        simpa [hγ₁, NearVectorSpace.zero_smul, signConj_smul, sub_eq_add_neg] using
          (addAt_spec hu hu0 γ (ScalarGroup.signConj a)).symm
      have h2 : b • (lam • v) = γ • (lam • v) := eq_of_sub_eq_zero <| by
        simpa [hγ₂, NearVectorSpace.zero_smul, signConj_smul, sub_eq_add_neg] using
          (addAt_spec hv'Q hv'0 b (ScalarGroup.signConj γ)).symm
      exact (smul_left_cancel hu0 h1).symm.trans (smul_left_cancel hv'0 h2).symm
  · rintro ⟨μ, hμ, hadd⟩
    have hμvQ := smul_mem_quasiKernel hv μ; have hμv0 := smul_ne_zero hμ hv0
    exact ⟨μ, hμ, quasiKernelAt_subset_quasiKernel hμvQ hμv0
      ((quasiKernelAt F (μ • v) hμvQ hμv0).add_mem (Or.inr ⟨hu, hu0, hadd⟩)
        (self_mem_quasiKernelAt hμvQ hμv0))⟩

/-- Every quasi-kernel vector is compatible with itself. -/
theorem compatible_refl {u : V} (hu : u ∈ quasiKernel F V) : Compatible F u u := by
  obtain ⟨γ, hγ⟩ := (mem_quasiKernel_iff.mp hu) 1 1
  refine ⟨1, one_ne_zero, ?_⟩
  rw [NearVectorSpace.one_smul, show u + u = γ • u by simpa [NearVectorSpace.one_smul] using hγ]
  exact smul_mem_quasiKernel hu γ

/-- Compatibility is symmetric. -/
theorem compatible_symm {u v : V} (h : Compatible F u v) : Compatible F v u := by
  rcases h with ⟨lam, hlam, huv⟩
  exact ⟨lam⁻¹, inv_ne_zero hlam, (show v + lam⁻¹ • u = lam⁻¹ • (u + lam • v) by
    rw [NearVectorSpace.smul_add, inv_smul_smul hlam, add_comm]) ▸ smul_mem_quasiKernel huv lam⁻¹⟩

/-- Compatibility is transitive on quasi-kernel vectors when the middle vector is nonzero. -/
theorem compatible_trans {u v w : V}
    (hu : u ∈ quasiKernel F V) (hv : v ∈ quasiKernel F V) (hv0 : v ≠ 0)
    (hw : w ∈ quasiKernel F V) (huv : Compatible F u v) (hvw : Compatible F v w) :
    Compatible F u w := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact ⟨1, one_ne_zero, by simpa [NearVectorSpace.one_smul] using hw⟩
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨1, one_ne_zero, by simpa [NearVectorSpace.smul_zero] using hu⟩
    · rcases (compatible_iff_exists_addAt_eq hu hu0 hv hv0).mp huv with ⟨μ₁, hμ₁, hadd₁⟩
      rcases (compatible_iff_exists_addAt_eq hv hv0 hw hw0).mp hvw with ⟨μ₂, hμ₂, hadd₂⟩
      refine (compatible_iff_exists_addAt_eq hu hu0 hw hw0).mpr ⟨μ₁ * μ₂, mul_ne_zero hμ₁ hμ₂, ?_⟩
      funext α β
      rw [hadd₁, addAt_smul hv hv0 hμ₁, hadd₂, NearVectorSpace.mul_smul,
        addAt_smul (smul_mem_quasiKernel hw μ₂) (smul_ne_zero hμ₂ hw0) hμ₁]

end CompatibilityProps

/-- Equivalence relation `compatibleSetoid F V` on nonzero quasi-kernel vectors. -/
def compatibleSetoid (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] : Setoid (QuasiKernelNZ F V) where
  r u v := Compatible F u.val v.val
  iseqv := ⟨fun u ↦ compatible_refl u.property.1, fun h ↦ compatible_symm h,
    fun {u v w} h₁ h₂ ↦ compatible_trans u.property.1 v.property.1 v.property.2 w.property.1 h₁ h₂⟩

/-- The quotient set of compatibility classes of nonzero quasi-kernel vectors in `V`. -/
abbrev CompatClass (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] : Type _ :=
  Quotient (compatibleSetoid F V)

/-- A left near-vector space `V` over `F` is *regular* if any two nonzero vectors in its
quasi-kernel are compatible. -/
def IsRegular (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V] : Prop :=
  ∀ u ∈ quasiKernel F V, u ≠ 0 → ∀ v ∈ quasiKernel F V, v ≠ 0 → Compatible F u v

/-- Definitional expansion of `NearVectorSpace.IsRegular`. -/
theorem isRegular_def (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V] :
    IsRegular F V = (∀ u ∈ quasiKernel F V, u ≠ 0 → ∀ v ∈ quasiKernel F V, v ≠ 0 →
      Compatible F u v) := by rfl

/-- Any trivial (`Subsingleton`) space is vacuously regular. -/
theorem isRegular_of_subsingleton (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [Subsingleton V] : IsRegular F V :=
  fun u _ hu0 ↦ absurd (Subsingleton.elim u 0) hu0

/-- Every left near-field `F` regarded as a one-dimensional near-vector space over itself is
regular. -/
theorem isRegular_self (F : Type*) [LeftNearField F] : IsRegular F F :=
  fun _ _ _ _ _ _ ↦ ⟨1, one_ne_zero, by rw [quasiKernel_self]; trivial⟩

/-- Every finitely-supported coordinate space `ι →₀ F` over a left near-field `F` is regular. -/
theorem isRegular_finsupp (F ι : Type*) [LeftNearField F] : IsRegular F (ι →₀ F) := by
  intro u hu hu0 v hv hv0
  obtain ⟨lam₁, k₁, hk₁, rfl⟩ := mem_quasiKernel_finsupp_iff.mp hu
  obtain ⟨lam₂, k₂, hk₂, rfl⟩ := mem_quasiKernel_finsupp_iff.mp hv
  have hlam₁ : lam₁ ≠ 0 := fun h ↦ hu0 (by simp [h])
  have hlam₂ : lam₂ ≠ 0 := fun h ↦ hv0 (by simp [h])
  refine ⟨lam₁ * lam₂⁻¹, mul_ne_zero hlam₁ (inv_ne_zero hlam₂), ?_⟩
  rw [show lam₁ • k₁ + (lam₁ * lam₂⁻¹) • (lam₂ • k₂) = lam₁ • (k₁ + k₂) by
    rw [finsupp_smul_add, ← finsupp_mul_smul, mul_assoc, inv_mul_cancel₀ hlam₂, mul_one]]
  exact smul_mem_quasiKernel_of_mem_distributiveFinsupp lam₁ (add_mem hk₁ hk₂)

private theorem isRegular_of_nearVectorSpaceEquiv {F₁ F₂ : Type*} [ScalarGroup F₁]
    [ScalarGroup F₂] {η : F₁ ≃* F₂} {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    [SMul F₁ V₁] [SMul F₂ V₂] (θ : NearVectorSpaceEquiv η V₁ V₂) (hreg : IsRegular F₁ V₁) :
    IsRegular F₂ V₂ := by
  intro u₂ hu₂ hu₂0 v₂ hv₂ hv₂0
  obtain ⟨lam, hlam, hcompat⟩ := hreg (θ.symm u₂)
    (θ.mem_quasiKernel_iff.mpr (by rw [θ.apply_symm_apply]; exact hu₂))
    (fun h ↦ hu₂0 (by rw [← θ.apply_symm_apply u₂, h, map_zero])) (θ.symm v₂)
    (θ.mem_quasiKernel_iff.mpr (by rw [θ.apply_symm_apply]; exact hv₂))
    (fun h ↦ hv₂0 (by rw [← θ.apply_symm_apply v₂, h, map_zero]))
  exact ⟨η lam, fun h0 ↦ hlam (η.injective (h0.trans (map_zero η).symm)),
    by simpa [map_add, θ.map_smul] using θ.toNearVectorSpaceHom.map_mem_quasiKernel hcompat⟩

/-- Regularity is invariant under near-vector space isomorphisms. -/
theorem isRegular_iff_of_nearVectorSpaceEquiv {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂]
    {η : F₁ ≃* F₂} {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁]
    [SMul F₂ V₂] (θ : NearVectorSpaceEquiv η V₁ V₂) : IsRegular F₁ V₁ ↔ IsRegular F₂ V₂ :=
  ⟨isRegular_of_nearVectorSpaceEquiv θ, isRegular_of_nearVectorSpaceEquiv θ.symm⟩

section RegularityProps

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]

/-- Any space with `quasiKernel F V = Set.univ` is regular. -/
theorem isRegular_of_quasiKernel_eq_univ (hQ : quasiKernel F V = Set.univ) : IsRegular F V :=
  fun _ _ _ _ _ _ ↦ ⟨1, one_ne_zero, by rw [hQ]; trivial⟩

/-- A left near-vector space `V` is regular if and only if for every pair of nonzero quasi-kernel
vectors `u, v`, there exists `μ ≠ 0` with `addAt F u = addAt F (μ • v)`. -/
theorem isRegular_iff_forall_exists_addAt_eq [NearVectorSpace F V] :
    IsRegular F V ↔ ∀ u ∈ quasiKernel F V, u ≠ 0 → ∀ v ∈ quasiKernel F V, v ≠ 0 →
      ∃ μ : F, μ ≠ 0 ∧ addAt F u = addAt F (μ • v) :=
  ⟨fun h u hu hu0 v hv hv0 ↦
    (compatible_iff_exists_addAt_eq hu hu0 hv hv0).mp (h u hu hu0 v hv hv0),
   fun h u hu hu0 v hv hv0 ↦
    (compatible_iff_exists_addAt_eq hu hu0 hv hv0).mpr (h u hu hu0 v hv hv0)⟩

/-- **Fiber characterization of regularity**: given a nonzero quasi-kernel vector
`u ∈ quasiKernel F V`, the space `V` is regular if and only if every vector in `quasiKernel F V`
is a scalar multiple of a vector in `quasiKernelAt F u hu hu0`. -/
theorem isRegular_iff_quasiKernel_eq_smul_quasiKernelAt [NearVectorSpace F V] {u : V}
    (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    IsRegular F V ↔ quasiKernel F V =
      {x : V | ∃ (lam : F) (w : V), w ∈ quasiKernelAt F u hu hu0 ∧ x = lam • w} := by
  constructor
  · intro hreg; ext v
    refine ⟨fun hv ↦ ?_, fun ⟨lam, w, hw, h⟩ ↦
      h ▸ smul_mem_quasiKernel (quasiKernelAt_subset_quasiKernel hu hu0 hw) lam⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · exact ⟨0, u, self_mem_quasiKernelAt hu hu0, (NearVectorSpace.zero_smul u).symm⟩
    · obtain ⟨μ, hμ, hadd⟩ := isRegular_iff_forall_exists_addAt_eq.mp hreg v hv hv0 u hu hu0
      refine ⟨μ, μ⁻¹ • v, Or.inr ⟨smul_mem_quasiKernel hv μ⁻¹,
        smul_ne_zero (inv_ne_zero hμ) hv0, funext fun α ↦ funext fun β ↦ ?_⟩,
        (smul_inv_smul hμ v).symm⟩
      rw [addAt_smul hv hv0 (inv_ne_zero hμ), hadd, addAt_smul hu hu0 hμ]; simp [hμ]
  · intro hq v₁ hv₁ hv₁0 v₂ hv₂ hv₂0
    rw [hq] at hv₁ hv₂
    rcases hv₁ with ⟨lam₁, w₁, hw₁, rfl⟩; rcases hv₂ with ⟨lam₂, w₂, hw₂, rfl⟩
    have hlam₁ : lam₁ ≠ 0 := fun h ↦ hv₁0 (by simp [h, NearVectorSpace.zero_smul])
    have hlam₂ : lam₂ ≠ 0 := fun h ↦ hv₂0 (by simp [h, NearVectorSpace.zero_smul])
    exact ⟨lam₁ * lam₂⁻¹, mul_ne_zero hlam₁ (inv_ne_zero hlam₂), by
      rw [show lam₁ • w₁ + (lam₁ * lam₂⁻¹) • (lam₂ • w₂) = lam₁ • (w₁ + w₂) by
        rw [NearVectorSpace.smul_add, ← NearVectorSpace.mul_smul, mul_assoc,
          inv_mul_cancel₀ hlam₂, mul_one]]
      exact smul_mem_quasiKernel (quasiKernelAt_subset_quasiKernel hu hu0
        ((quasiKernelAt F u hu hu0).add_mem hw₁ hw₂)) lam₁⟩

end RegularityProps

end CompatibilityAndRegularity

/-! ### 3. André's Regular Decomposition Theorem -/

section RegularDecomposition

section RegularDecompDefs

variable (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- A near-subspace `W : NearSubspace F V` is *maximal regular* if it is nontrivial (`W ≠ ⊥`),
regular (`IsRegular F W`), and contained in no strictly larger regular near-subspace of `V`. -/
def IsMaximalRegular (W : NearSubspace F V) : Prop :=
  W ≠ ⊥ ∧ IsRegular F W ∧ ∀ W' : NearSubspace F V, W ≤ W' → IsRegular F W' → W' = W

/-- Definitional expansion of `NearVectorSpace.IsMaximalRegular`. -/
theorem isMaximalRegular_def (W : NearSubspace F V) :
    IsMaximalRegular F W = (W ≠ ⊥ ∧ IsRegular F W ∧
      ∀ W' : NearSubspace F V, W ≤ W' → IsRegular F W' → W' = W) := by rfl

/-- An indexed family `W : ι → NearSubspace F V` is a *regular decomposition family* if each
component `W i` is maximal regular and `V` decomposes internally as `⨁ i, W i`. -/
def IsRegularDecompFamily {ι : Type*} [DecidableEq ι] (W : ι → NearSubspace F V) : Prop :=
  (∀ i, IsMaximalRegular F (W i)) ∧ DirectSum.IsInternal W

/-- Definitional expansion of `NearVectorSpace.IsRegularDecompFamily`. -/
theorem isRegularDecompFamily_def {ι : Type*} [DecidableEq ι] (W : ι → NearSubspace F V) :
    IsRegularDecompFamily F W = ((∀ i, IsMaximalRegular F (W i)) ∧ DirectSum.IsInternal W) := by
  rfl

/-- The canonical compatibility-class near-subspace `V_C` spanned by all nonzero quasi-kernel
vectors belonging to the compatibility class `C : CompatClass F V`. -/
def compatClassSubspace (C : CompatClass F V) : NearSubspace F V :=
  NearSubspace.span F
    {u : V | ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
      Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C}

end RegularDecompDefs

section RegularDecompProofs

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- Definitional expansion of `NearVectorSpace.compatClassSubspace`. -/
theorem compatClassSubspace_def (C : CompatClass F V) :
    compatClassSubspace F C = NearSubspace.span F
      {u : V | ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
        Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C} := by rfl

/-- Every nonzero quasi-kernel vector in class `C` belongs to `compatClassSubspace F C`. -/
theorem mem_compatClassSubspace_of_mk_eq {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {C : CompatClass F V} (hC : Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C) :
    u ∈ compatClassSubspace F C :=
  NearSubspace.subset_span ⟨hu, hu0, hC⟩

private theorem mk_smul_eq {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    Quotient.mk (compatibleSetoid F V)
        ⟨lam • u, smul_mem_quasiKernel hu lam, smul_ne_zero hlam hu0⟩ =
      Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ := by
  obtain ⟨γ, hγ⟩ := (mem_quasiKernel_iff.mp hu) 1 1
  exact Quotient.sound ⟨lam, hlam, (show lam • u + lam • u = (lam * γ) • u by
    rw [← NearVectorSpace.smul_add, show u + u = γ • u by
      simpa [NearVectorSpace.one_smul] using hγ, NearVectorSpace.mul_smul]) ▸
    smul_mem_quasiKernel hu (lam * γ)⟩

private theorem sum_map_signElem (l : List V) :
    (l.map (fun u ↦ (ScalarGroup.signElem : F) • u)).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons u t ih => rw [List.map_cons, List.sum_cons, ih, signElem_smul, List.sum_cons, neg_add]

private theorem exists_list_sum_compatClass {C : CompatClass F V} {x : V}
    (hx : x ∈ compatClassSubspace F C) :
    ∃ l : List V, (∀ u ∈ l, ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
      Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C) ∧ l.sum = x := by
  rw [← NearSubspace.mem_toAddSubgroup, compatClassSubspace_def,
    NearSubspace.toAddSubgroup_span] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨α, u, ⟨hu, hu0, hC⟩, rfl⟩
    by_cases hα : α = 0
    · exact ⟨[], fun _ h ↦ absurd h List.not_mem_nil, by simp [hα, NearVectorSpace.zero_smul]⟩
    · refine ⟨[α • u], fun v hv ↦ ?_, by simp⟩
      rw [List.mem_singleton] at hv; subst hv
      exact ⟨smul_mem_quasiKernel hu α, smul_ne_zero hα hu0, (mk_smul_eq hu hu0 hα).trans hC⟩
  | zero => exact ⟨[], fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
  | add _ _ _ _ iha ihb =>
    rcases iha with ⟨la, hla, rfl⟩; rcases ihb with ⟨lb, hlb, rfl⟩
    exact ⟨la ++ lb, fun v hv ↦ (List.mem_append.mp hv).elim (hla v) (hlb v), List.sum_append⟩
  | neg _ _ iha =>
    rcases iha with ⟨l, hl, rfl⟩
    refine ⟨l.map (fun u ↦ (ScalarGroup.signElem : F) • u), fun v hv ↦ ?_, sum_map_signElem l⟩
    obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hv; obtain ⟨huQ, hu0, hC⟩ := hl u hu_mem
    exact ⟨smul_mem_quasiKernel huQ _, smul_ne_zero ScalarGroup.signElem_ne_zero hu0,
      (mk_smul_eq huQ hu0 ScalarGroup.signElem_ne_zero).trans hC⟩

private theorem exists_list_smul_sub_compatClass (α β γ : F) {C : CompatClass F V} :
    ∀ l : List V,
      (∀ u ∈ l, ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
        Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C) →
      ∃ l' : List V, l'.length ≤ l.length ∧
        (∀ u ∈ l', ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
          Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C) ∧
        l'.sum = α • l.sum + β • l.sum - γ • l.sum
  | [], _ =>
    ⟨[], le_rfl, fun _ h ↦ absurd h List.not_mem_nil, by simp [NearVectorSpace.smul_zero]⟩
  | u :: t, hl => by
    obtain ⟨huQ, hu0, hC⟩ := hl u List.mem_cons_self
    obtain ⟨l', hlen, hl', hsum⟩ :=
      exists_list_smul_sub_compatClass α β γ t fun x hx ↦ hl x (List.mem_cons_of_mem u hx)
    obtain ⟨γ₀, hγ₀⟩ := (mem_quasiKernel_iff.mp huQ) α β
    obtain ⟨δ, hδ⟩ := (mem_quasiKernel_iff.mp huQ) γ₀ (ScalarGroup.signConj γ)
    have hsplit : α • (u :: t).sum + β • (u :: t).sum - γ • (u :: t).sum =
        δ • u + (α • t.sum + β • t.sum - γ • t.sum) := by
      simp only [List.sum_cons, NearVectorSpace.smul_add,
        show δ • u = α • u + β • u - γ • u by rw [← hδ, hγ₀, signConj_smul, ← sub_eq_add_neg]]
      abel
    by_cases hδ0 : δ = 0
    · exact ⟨l', Nat.le_succ_of_le hlen, hl',
        by rw [hsplit, hδ0, NearVectorSpace.zero_smul, zero_add, hsum]⟩
    · refine ⟨δ • u :: l', Nat.succ_le_succ hlen, fun x hx ↦ ?_,
        by rw [List.sum_cons, hsum, ← hsplit]⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨smul_mem_quasiKernel huQ δ, smul_ne_zero hδ0 hu0,
          (mk_smul_eq huQ hu0 hδ0).trans hC⟩
      · exact hl' x hx

private theorem no_nonempty_compatClass_sum_zero :
    ∀ (n : ℕ) (s : Finset (CompatClass F V)) (l : CompatClass F V → List V),
      s.Nonempty → (∑ C ∈ s, (l C).length) ≤ n →
      (∀ C ∈ s, ∀ u ∈ l C, ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
        Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C) →
      (∀ C ∈ s, (l C).sum ≠ 0) → ∑ C ∈ s, (l C).sum = 0 → False
  | 0, _, l, ⟨C₁, hC₁⟩, hlen, _, hne, _ => hne C₁ hC₁ <| by
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hC₁).trans hlen)), List.sum_nil]
  | n + 1, s, l, ⟨C₁, hC₁⟩, hlen, hl, hne, hsum => by
    classical
    have hs2 : (s.erase C₁).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hempty ↦
      hne C₁ hC₁ <| (Finset.sum_eq_single C₁ (fun C hC hne' ↦ absurd (Finset.mem_erase.mpr
        ⟨hne', hC⟩) (hempty ▸ Finset.notMem_empty C)) (fun h ↦ absurd hC₁ h)).symm.trans hsum
    rcases hs2 with ⟨C₂, hC₂_erase⟩
    obtain ⟨hC₁₂, hC₂⟩ := Finset.mem_erase.mp hC₂_erase
    cases hL₁ : l C₁ with
    | nil => exact hne C₁ hC₁ (by rw [hL₁, List.sum_nil])
    | cons q₁ t₁ =>
      cases hL₂ : l C₂ with
      | nil => exact hne C₂ hC₂ (by rw [hL₂, List.sum_nil])
      | cons q₂ t₂ =>
        obtain ⟨hq₁Q, hq₁0, hq₁C⟩ := hl C₁ hC₁ q₁ (hL₁ ▸ List.mem_cons_self)
        obtain ⟨hq₂Q, hq₂0, hq₂C⟩ := hl C₂ hC₂ q₂ (hL₂ ▸ List.mem_cons_self)
        have hadd_ne : addAt F q₁ ≠ addAt F q₂ := fun heq ↦ hC₁₂ <| hq₂C.symm.trans
          ((Quotient.sound ((compatible_iff_exists_addAt_eq hq₁Q hq₁0 hq₂Q hq₂0).mpr
            ⟨1, one_ne_zero, by simpa [NearVectorSpace.one_smul] using heq⟩)).symm.trans hq₁C)
        have hex : ∃ α β : F, addAt F q₁ α β ≠ addAt F q₂ α β := by
          by_contra h; push Not at h; exact hadd_ne (funext fun α ↦ funext fun β ↦ h α β)
        rcases hex with ⟨α, β, hαβ⟩
        have hvanish : ∀ (C₀ : CompatClass F V) (q₀ : V) (t₀ : List V),
            C₀ ∈ s → l C₀ = q₀ :: t₀ → ∀ (hq₀Q : q₀ ∈ quasiKernel F V) (hq₀0 : q₀ ≠ 0),
            ∀ C ∈ s, α • (l C).sum + β • (l C).sum - addAt F q₀ α β • (l C).sum = 0 := by
          intro C₀ q₀ t₀ hC₀ hL₀ hq₀Q hq₀0
          let γ : F := addAt F q₀ α β
          by_contra hnz; push Not at hnz; obtain ⟨C_ex, hC_ex, hCnz⟩ := hnz
          let s' := s.filter (fun C ↦ α • (l C).sum + β • (l C).sum - γ • (l C).sum ≠ 0)
          obtain ⟨l₀', hlen₀', hl₀', hsum₀'⟩ := exists_list_smul_sub_compatClass α β γ t₀
            fun u hu ↦ hl C₀ hC₀ u (hL₀ ▸ List.mem_cons_of_mem q₀ hu)
          have hsum₀ : l₀'.sum = α • (l C₀).sum + β • (l C₀).sum - γ • (l C₀).sum := by
            have hq₀_id : α • q₀ + β • q₀ - γ • q₀ = 0 := by
              rw [addAt_spec hq₀Q hq₀0 α β, sub_self]
            rw [hsum₀', hL₀, List.sum_cons, NearVectorSpace.smul_add, NearVectorSpace.smul_add,
              NearVectorSpace.smul_add, ← zero_add (α • t₀.sum + β • t₀.sum - γ • t₀.sum),
              ← hq₀_id]; abel
          let hother (C : CompatClass F V) (hC : C ∈ s) :=
            exists_list_smul_sub_compatClass α β γ (l C) (hl C hC)
          let l' : CompatClass F V → List V := fun C ↦
            if hC : C ∈ s then if C = C₀ then l₀' else (hother C hC).choose else []
          have hl'_spec : ∀ C ∈ s, (l' C).length ≤ (l C).length ∧
              (∀ u ∈ l' C, ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
                Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C) ∧
              (l' C).sum = α • (l C).sum + β • (l C).sum - γ • (l C).sum := by
            intro C hC; by_cases hCC₀ : C = C₀
            · subst hCC₀; simp only [l', hC, ↓reduceDIte, ↓reduceIte]
              exact ⟨by rw [hL₀, List.length_cons]; exact Nat.le_succ_of_le hlen₀', hl₀', hsum₀⟩
            · simp only [l', hC, ↓reduceDIte, ite_eq_right_iff.mpr fun h ↦ absurd h hCC₀]
              exact (hother C hC).choose_spec
          have hC₀_lt : (l' C₀).length < (l C₀).length := by
            simp only [l', hC₀, ↓reduceDIte, ↓reduceIte]; rw [hL₀, List.length_cons]
            exact Nat.lt_succ_of_le hlen₀'
          have hsum_all : ∑ C ∈ s', (l' C).sum = 0 := by
            rw [Finset.sum_congr rfl fun C hC ↦ (hl'_spec C (Finset.mem_filter.mp hC).1).2.2,
              Finset.sum_filter_of_ne fun _ _ h ↦ h, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, ← NearVectorSpace.smul_finset_sum,
              ← NearVectorSpace.smul_finset_sum, ← NearVectorSpace.smul_finset_sum, hsum]
            simp [NearVectorSpace.smul_zero]
          have hlen_lt : ∑ C ∈ s', (l' C).length < ∑ C ∈ s, (l C).length :=
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ s)).trans_lt
              (Finset.sum_lt_sum (fun C hC ↦ (hl'_spec C hC).1) ⟨C₀, hC₀, hC₀_lt⟩)
          exact no_nonempty_compatClass_sum_zero n s' l'
            ⟨C_ex, Finset.mem_filter.mpr ⟨hC_ex, hCnz⟩⟩
            (Nat.lt_succ_iff.mp (hlen_lt.trans_le hlen))
            (fun C hC ↦ (hl'_spec C (Finset.mem_filter.mp hC).1).2.1)
            (fun C hC ↦
              (hl'_spec C (Finset.mem_filter.mp hC).1).2.2 ▸ (Finset.mem_filter.mp hC).2)
            hsum_all
        exact hαβ (smul_left_cancel (hne C₂ hC₂)
          ((sub_eq_zero.mp (hvanish C₁ q₁ t₁ hC₁ hL₁ hq₁Q hq₁0 C₂ hC₂)).symm.trans
            (sub_eq_zero.mp (hvanish C₂ q₂ t₂ hC₂ hL₂ hq₂Q hq₂0 C₂ hC₂))))

/-- **Direct-sum decomposition into compatibility-class subspaces**: the family
`compatClassSubspace F` indexed by `CompatClass F V` is an internal direct sum of `V`. -/
theorem directSum_isInternal_compatClassSubspace [DecidableEq (CompatClass F V)] :
    DirectSum.IsInternal (compatClassSubspace F (V := V)) := by
  classical
  refine ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
  · rw [← sub_eq_zero]; by_contra hne
    have hmap : DirectSum.coeAddMonoidHom (compatClassSubspace F (V := V)) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hmap
    let z := x - y
    let l : CompatClass F V → List V := fun C ↦ (exists_list_sum_compatClass (z C).property).choose
    have hl_spec : ∀ C, (∀ u ∈ l C, ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
        Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = C) ∧ (l C).sum = (z C : V) :=
      fun C ↦ (exists_list_sum_compatClass (z C).property).choose_spec
    exact no_nonempty_compatClass_sum_zero (∑ C ∈ z.support, (l C).length) z.support l
      (Finset.ne_empty_iff_nonempty.mp (mt DFinsupp.support_eq_empty.mp hne)) le_rfl
      (fun C _ ↦ (hl_spec C).1) (fun C hC h0 ↦ (DFinsupp.mem_support_toFun z C).mp hC
        (Subtype.ext ((hl_spec C).2.symm.trans h0)))
      ((Finset.sum_congr rfl fun C _ ↦ (hl_spec C).2).trans hmap)
  · obtain ⟨l, hlQ, rfl⟩ := exists_list_sum_quasiKernel (F := F) v
    induction l with
    | nil => exact ⟨0, map_zero _⟩
    | cons u t ih =>
      obtain ⟨zt, hzt⟩ := ih fun x hx ↦ hlQ x (List.mem_cons_of_mem u hx)
      rcases eq_or_ne u 0 with rfl | hu0
      · exact ⟨zt, by rw [List.sum_cons, zero_add, hzt]⟩
      · have huQ := hlQ u List.mem_cons_self
        refine ⟨DirectSum.of (fun C ↦ ↥(compatClassSubspace F C))
            (Quotient.mk (compatibleSetoid F V) ⟨u, huQ, hu0⟩)
            ⟨u, mem_compatClassSubspace_of_mk_eq huQ hu0 rfl⟩ + zt, ?_⟩
        rw [map_add, DirectSum.coeAddMonoidHom_of, hzt, List.sum_cons]

/-- Every nonzero quasi-kernel vector of `compatClassSubspace F C` belongs to compatibility class
`C`. -/
theorem quasiKernel_compatClassSubspace (C : CompatClass F V) {q : compatClassSubspace F C}
    (hq : q ∈ quasiKernel F (compatClassSubspace F C)) (hq0 : q ≠ 0) :
    Quotient.mk (compatibleSetoid F V)
        ⟨(q : V), (NearSubspace.mem_quasiKernel_coe_iff _).mp hq, Subtype.coe_ne_coe.mpr hq0⟩ =
      C := by
  classical
  by_contra hne
  have hqQ : (q : V) ∈ quasiKernel F V := (NearSubspace.mem_quasiKernel_coe_iff _).mp hq
  have hq0' : (q : V) ≠ 0 := Subtype.coe_ne_coe.mpr hq0
  let C' : CompatClass F V := Quotient.mk (compatibleSetoid F V) ⟨(q : V), hqQ, hq0'⟩
  obtain ⟨l₀, hl₀, hsum₀⟩ := exists_list_sum_compatClass q.property
  let l : CompatClass F V → List V := fun D ↦ if D = C then l₀ else [-(q : V)]
  refine no_nonempty_compatClass_sum_zero (∑ D ∈ ({C, C'} : Finset _), (l D).length) {C, C'} l
    ⟨C, Finset.mem_insert_self C _⟩ le_rfl (fun D hD u hu ↦ ?_) (fun D hD ↦ ?_)
    (by rw [Finset.sum_pair (Ne.symm hne)]; simp [l, hne, hsum₀])
  · rcases Finset.mem_insert.mp hD with rfl | hDC'
    · simp only [l, ↓reduceIte] at hu; exact hl₀ u hu
    · rw [Finset.mem_singleton] at hDC'; subst hDC'
      simp only [l, C', ite_eq_right_iff.mpr fun h ↦ absurd h hne, List.mem_singleton] at hu
      subst hu; exact ⟨neg_mem_quasiKernel hqQ, neg_ne_zero.mpr hq0',
        Quotient.sound ⟨1, one_ne_zero, by simp [NearVectorSpace.one_smul]⟩⟩
  · rcases Finset.mem_insert.mp hD with rfl | hDC'
    · simp [l, hsum₀, hq0']
    · rw [Finset.mem_singleton] at hDC'; subst hDC'
      simp only [l, C', ite_eq_right_iff.mpr fun h ↦ absurd h hne, List.sum_cons, List.sum_nil,
        add_zero, neg_ne_zero]; exact hq0'

/-- Every compatibility-class subspace `compatClassSubspace F C` is maximal regular. -/
theorem isMaximalRegular_compatClassSubspace (C : CompatClass F V) :
    IsMaximalRegular F (compatClassSubspace F C) := by
  refine ⟨?_, ?_, ?_⟩
  · let r := Quotient.out C
    have hmem : r.val ∈ compatClassSubspace F C :=
      mem_compatClassSubspace_of_mk_eq r.property.1 r.property.2 (Quotient.out_eq C)
    intro hbot; rw [hbot, NearSubspace.mem_bot] at hmem; exact r.property.2 hmem
  · intro u hu hu0 v hv hv0
    obtain ⟨lam, hlam, huvQ⟩ := Quotient.exact
      ((quasiKernel_compatClassSubspace C hu hu0).trans
        (quasiKernel_compatClassSubspace C hv hv0).symm)
    exact ⟨lam, hlam, (NearSubspace.mem_quasiKernel_coe_iff _).mpr huvQ⟩
  · intro W' hle hreg'; apply le_antisymm _ hle
    change W'.toAddSubgroup ≤ (compatClassSubspace F C).toAddSubgroup
    rw [← NearSubspace.closure_inter_quasiKernel W', AddSubgroup.closure_le]
    rintro q ⟨hqW', hqQ⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · exact zero_mem _
    · let r := Quotient.out C
      have hr : Quotient.mk (compatibleSetoid F V) r = C := Quotient.out_eq C
      obtain ⟨lam, hlam, hsumQ⟩ := hreg' ⟨q, hqW'⟩
        ((NearSubspace.mem_quasiKernel_coe_iff W').mpr hqQ) (Subtype.coe_ne_coe.mp hq0)
        ⟨r.val, hle (mem_compatClassSubspace_of_mk_eq r.property.1 r.property.2 hr)⟩
        ((NearSubspace.mem_quasiKernel_coe_iff W').mpr r.property.1)
            (Subtype.coe_ne_coe.mp r.property.2)
      exact mem_compatClassSubspace_of_mk_eq hqQ hq0 ((Quotient.sound
        (show Compatible F q r.val from
          ⟨lam, hlam, (NearSubspace.mem_quasiKernel_coe_iff W').mp hsumQ⟩)).trans hr)

/-- The family `compatClassSubspace F` is a regular decomposition family of `V`. -/
theorem isRegularDecompFamily_compatClassSubspace [DecidableEq (CompatClass F V)] :
    IsRegularDecompFamily F (compatClassSubspace F (V := V)) :=
  ⟨isMaximalRegular_compatClassSubspace, directSum_isInternal_compatClassSubspace⟩

end RegularDecompProofs

universe u v in
/-- **Existence of Regular Decomposition (André)**: every left near-vector space `V` admits a
regular decomposition family. -/
theorem exists_isRegularDecompFamily (F : Type u) (V : Type v) [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] :
    ∃ (ι : Type v) (_ : DecidableEq ι) (W : ι → NearSubspace F V), IsRegularDecompFamily F W := by
  let _ : DecidableEq (CompatClass F V) := Classical.decEq _
  exact ⟨CompatClass F V, inferInstance, compatClassSubspace F,
    isRegularDecompFamily_compatClassSubspace⟩

section RegularDecompUniqueness

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- Distinct compatibility classes yield distinct maximal regular subspaces. -/
theorem compatClassSubspace_injective :
    Function.Injective (compatClassSubspace F (V := V)) := by
  intro C₁ C₂ heq; let r := Quotient.out C₁
  have hr₁ : Quotient.mk (compatibleSetoid F V) r = C₁ := Quotient.out_eq C₁
  let r' : compatClassSubspace F C₂ :=
    ⟨r.val, heq ▸ mem_compatClassSubspace_of_mk_eq r.property.1 r.property.2 hr₁⟩
  exact hr₁.symm.trans (quasiKernel_compatClassSubspace C₂ (q := r')
    ((NearSubspace.mem_quasiKernel_coe_iff _).mpr r.property.1)
        (Subtype.coe_ne_coe.mp r.property.2))

/-- **Characterization of maximal regular subspaces**: every maximal regular near-subspace of `V`
equals `compatClassSubspace F C` for a unique compatibility class `C : CompatClass F V`. -/
theorem eq_compatClassSubspace_of_isMaximalRegular {W : NearSubspace F V}
    (hW : IsMaximalRegular F W) :
    ∃ C : CompatClass F V, W = compatClassSubspace F C := by
  have hex : ∃ u ∈ (W : Set V) ∩ quasiKernel F V, u ≠ 0 := by
    by_contra h; push Not at h
    exact hW.1 (le_bot_iff.mp (show W ≤ ⊥ from show W.toAddSubgroup ≤ ⊥ by
      rw [← NearSubspace.closure_inter_quasiKernel W, AddSubgroup.closure_le]; exact h))
  rcases hex with ⟨u, ⟨huW, huQ⟩, hu0⟩
  let C : CompatClass F V := Quotient.mk (compatibleSetoid F V) ⟨u, huQ, hu0⟩
  refine ⟨C, (hW.2.2 (compatClassSubspace F C) ?_
    (isMaximalRegular_compatClassSubspace C).2.1).symm⟩
  change W.toAddSubgroup ≤ (compatClassSubspace F C).toAddSubgroup
  rw [← NearSubspace.closure_inter_quasiKernel W, AddSubgroup.closure_le]
  rintro q ⟨hqW, hqQ⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · exact zero_mem _
  · obtain ⟨lam, hlam, hsumQ⟩ := hW.2.1 ⟨q, hqW⟩
      ((NearSubspace.mem_quasiKernel_coe_iff W).mpr hqQ) (Subtype.coe_ne_coe.mp hq0)
      ⟨u, huW⟩ ((NearSubspace.mem_quasiKernel_coe_iff W).mpr huQ) (Subtype.coe_ne_coe.mp hu0)
    exact mem_compatClassSubspace_of_mk_eq hqQ hq0 (Quotient.sound
      (show Compatible F q u from ⟨lam, hlam, (NearSubspace.mem_quasiKernel_coe_iff W).mp hsumQ⟩))

/-- **Uniqueness of Regular Decomposition (André)**: any regular decomposition family
`W : ι → NearSubspace F V` is canonically in bijection with `CompatClass F V` via an equivalence
`e : ι ≃ CompatClass F V` (unique by `compatClassSubspace_injective`) satisfying
`W i = compatClassSubspace F (e i)` for every `i : ι`. -/
theorem isRegularDecompFamily_equiv_compatClass {ι : Type*} [DecidableEq ι]
    {W : ι → NearSubspace F V} (hW : IsRegularDecompFamily F W) :
    ∃ e : ι ≃ CompatClass F V, ∀ i : ι, W i = compatClassSubspace F (e i) := by
  classical
  let f : ι → CompatClass F V :=
    fun i ↦ (eq_compatClassSubspace_of_isMaximalRegular (hW.1 i)).choose
  have hf_eq : ∀ i, W i = compatClassSubspace F (f i) :=
    fun i ↦ (eq_compatClassSubspace_of_isMaximalRegular (hW.1 i)).choose_spec
  have hW_inj : ∀ {i j : ι}, W i = W j → i = j := by
    intro i j hij; by_contra hne
    have hex : ∃ x : V, x ∈ W i ∧ x ≠ 0 := by
      by_contra h0; push Not at h0; exact (hW.1 i).1 (le_bot_iff.mp fun x hx ↦ h0 x hx)
    rcases hex with ⟨x, hxi, hx0⟩
    let z := DirectSum.of (fun k ↦ ↥(W k)) i ⟨x, hxi⟩ -
      DirectSum.of (fun k ↦ ↥(W k)) j ⟨x, hij ▸ hxi⟩
    have hz : z = 0 := hW.2.1 (by
      rw [map_sub, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of,
        sub_self, map_zero])
    have hzi_eq : z i = ⟨x, hxi⟩ := by
      rw [DFinsupp.sub_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne (β := fun k ↦ ↥(W k)) j i ⟨x, hij ▸ hxi⟩ hne, sub_zero]
    exact hx0 ((congrArg Subtype.val hzi_eq).symm.trans
      (congrArg Subtype.val (congrArg (fun d : DirectSum ι (fun k ↦ ↥(W k)) ↦ d i) hz)))
  have hf_inj : Function.Injective f := fun i j hij ↦
    hW_inj ((hf_eq i).trans ((congrArg (compatClassSubspace F) hij).trans (hf_eq j).symm))
  have hf_surj : Function.Surjective f := by
    intro C; by_contra hnot; push Not at hnot; let r := Quotient.out C
    obtain ⟨z, hz⟩ := hW.2.2 r.val
    have hsum_z : ∑ i ∈ z.support, (z i : V) = r.val :=
      (DirectSum.coeAddMonoidHom_eq_dfinsuppSum W z).symm.trans hz
    let s : Finset (CompatClass F V) := insert C (z.support.image f)
    have hlists : ∀ D ∈ s, ∃ lD : List V, lD.sum ≠ 0 ∧
        (∀ u ∈ lD, ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
          Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = D) ∧
        (D = C → lD.sum = -r.val) ∧ (∀ i ∈ z.support, f i = D → lD.sum = (z i : V)) := by
      intro D hD; by_cases hDC : D = C
      · refine ⟨[-r.val], by simp [r.property.2], fun u hu ↦ ?_, fun _ ↦ by simp,
          fun i _ hfi ↦ absurd (hfi.trans hDC) (hnot i)⟩
        rw [List.mem_singleton] at hu; subst hu
        exact ⟨neg_mem_quasiKernel r.property.1, neg_ne_zero.mpr r.property.2, (Quotient.sound
          (show Compatible F (-r.val) r.val from
            ⟨1, one_ne_zero, by simp [NearVectorSpace.one_smul]⟩)).trans
          ((Quotient.out_eq C).trans hDC.symm)⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hD).resolve_left hDC)
        obtain ⟨lD, hlD, hsumD⟩ :=
            exists_list_sum_compatClass (by rw [← hf_eq i]; exact (z i).property)
        exact ⟨lD, hsumD ▸ fun h0 ↦ (DFinsupp.mem_support_toFun z i).mp hi (Subtype.ext h0), hlD,
          fun h ↦ absurd h hDC, fun j _ hfj ↦ by rw [hf_inj hfj, hsumD]⟩
    let l : CompatClass F V → List V := fun D ↦ if hD : D ∈ s then (hlists D hD).choose else []
    have hl_spec : ∀ D (hD : D ∈ s), (l D).sum ≠ 0 ∧
        (∀ u ∈ l D, ∃ (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
          Quotient.mk (compatibleSetoid F V) ⟨u, hu, hu0⟩ = D) ∧
        (D = C → (l D).sum = -r.val) ∧ (∀ i ∈ z.support, f i = D → (l D).sum = (z i : V)) :=
      fun D hD ↦ by simpa [l, hD] using (hlists D hD).choose_spec
    have hC_nmem : C ∉ z.support.image f :=
      fun hmem ↦ let ⟨i, _, hfi⟩ := Finset.mem_image.mp hmem; hnot i hfi
    have hsum_s : ∑ D ∈ s, (l D).sum = 0 := by
      rw [Finset.sum_insert hC_nmem, (hl_spec C (Finset.mem_insert_self C _)).2.2.1 rfl,
        Finset.sum_image (fun i _ j _ hij ↦ hf_inj hij),
        Finset.sum_congr rfl fun i hi ↦ (hl_spec (f i)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hi))).2.2.2 i hi rfl,
        hsum_z, neg_add_cancel]
    exact no_nonempty_compatClass_sum_zero (∑ D ∈ s, (l D).length) s l
      ⟨C, Finset.mem_insert_self C _⟩ le_rfl
      (fun D hD ↦ (hl_spec D hD).2.1) (fun D hD ↦ (hl_spec D hD).1) hsum_s
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_eq⟩

end RegularDecompUniqueness

end RegularDecomposition

/-! ### 4. Concrete non-regular witness on `ZMod 5 × ZMod 5` -/

section CubicTwistZMod5Witness

/-- Two-dimensional additive group `(ZMod 5) × (ZMod 5)` carrying the cubic-twisted scalar action
`α • (x, y) = (α * x, α ^ 3 * y)` over `ZMod 5`. -/
@[ext]
structure CubicTwistZMod5 where
  /-- First coordinate in `ZMod 5`. -/
  fst : ZMod 5
  /-- Second coordinate in `ZMod 5`. -/
  snd : ZMod 5
  deriving DecidableEq

namespace CubicTwistZMod5

instance : Zero CubicTwistZMod5 := ⟨⟨0, 0⟩⟩

instance : Add CubicTwistZMod5 := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

instance : Neg CubicTwistZMod5 := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

instance : Sub CubicTwistZMod5 := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

instance : SMul (ZMod 5) CubicTwistZMod5 := ⟨fun α u ↦ ⟨α * u.fst, α ^ 3 * u.snd⟩⟩

@[simp] theorem zero_fst : (0 : CubicTwistZMod5).fst = 0 := by rfl

@[simp] theorem zero_snd : (0 : CubicTwistZMod5).snd = 0 := by rfl

@[simp] theorem add_fst (u v : CubicTwistZMod5) : (u + v).fst = u.fst + v.fst := by rfl

@[simp] theorem add_snd (u v : CubicTwistZMod5) : (u + v).snd = u.snd + v.snd := by rfl

@[simp] theorem neg_fst (u : CubicTwistZMod5) : (-u).fst = -u.fst := by rfl

@[simp] theorem neg_snd (u : CubicTwistZMod5) : (-u).snd = -u.snd := by rfl

@[simp] theorem sub_fst (u v : CubicTwistZMod5) : (u - v).fst = u.fst - v.fst := by rfl

@[simp] theorem sub_snd (u v : CubicTwistZMod5) : (u - v).snd = u.snd - v.snd := by rfl

@[simp] theorem smul_fst (α : ZMod 5) (u : CubicTwistZMod5) : (α • u).fst = α * u.fst := by rfl

@[simp] theorem smul_snd (α : ZMod 5) (u : CubicTwistZMod5) :
    (α • u).snd = α ^ 3 * u.snd := by rfl

instance : AddCommGroup CubicTwistZMod5 where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

end CubicTwistZMod5

private theorem zmod5_pow_three_pow_three : ∀ α : ZMod 5, (α ^ 3) ^ 3 = α := by decide

private theorem zmod5_pow_three_inj {α β : ZMod 5} (h : α ^ 3 = β ^ 3) : α = β :=
  (by decide : ∀ a b : ZMod 5, a ^ 3 = b ^ 3 → a = b) α β h

local instance instFactPrimeFiveCubicTwist : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Elementwise characterization of the quasi-kernel of `CubicTwistZMod5`: a vector lies in the
quasi-kernel if and only if at least one of its two coordinates vanishes. -/
theorem mem_quasiKernel_cubicTwistZMod5_iff {v : CubicTwistZMod5} :
    v ∈ quasiKernel (ZMod 5) CubicTwistZMod5 ↔ v.fst = 0 ∨ v.snd = 0 := by
  rw [mem_quasiKernel_iff]
  refine ⟨fun hv ↦ by_contra fun h ↦ ?_, fun h α β ↦ h.elim
    (fun hfst ↦ ⟨(α ^ 3 + β ^ 3) ^ 3, by ext <;> simp [hfst, zmod5_pow_three_pow_three, add_mul]⟩)
    (fun hsnd ↦ ⟨α + β, by ext <;> simp [hsnd, add_mul]⟩)⟩
  push Not at h; obtain ⟨γ, hγ⟩ := hv 1 1
  have h1 := congrArg CubicTwistZMod5.fst hγ; have h2 := congrArg CubicTwistZMod5.snd hγ
  simp only [CubicTwistZMod5.add_fst, CubicTwistZMod5.add_snd, CubicTwistZMod5.smul_fst,
    CubicTwistZMod5.smul_snd, one_mul, one_pow, ← two_mul] at h1 h2
  exact (by decide : (2 : ZMod 5) ^ 3 ≠ 2)
    ((mul_right_cancel₀ h.1 h1).symm ▸ (mul_right_cancel₀ h.2 h2).symm)

/-- `CubicTwistZMod5` with its cubic-twisted scaling is a left near-vector space over `ZMod 5`. -/
instance instNearVectorSpaceCubicTwistZMod5 : NearVectorSpace (ZMod 5) CubicTwistZMod5 where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_pow, mul_assoc]
  smul_add _ _ _ := by ext <;> simp [mul_add]
  zero_smul _ := by ext <;> simp
  signElem_smul _ := by
    ext <;> simp [LeftNearField.signElem_eq_neg_one, (by decide : (-1 : ZMod 5) ^ 3 = -1)]
  smul_free {u} hu {α β} h := by
    have hfst := congrArg CubicTwistZMod5.fst h; have hsnd := congrArg CubicTwistZMod5.snd h
    simp only [CubicTwistZMod5.smul_fst, CubicTwistZMod5.smul_snd] at hfst hsnd
    by_cases h1 : u.fst = 0
    · exact zmod5_pow_three_inj (mul_right_cancel₀ (fun h2 ↦ hu (by ext <;> assumption)) hsnd)
    · exact mul_right_cancel₀ h1 hfst
  closure_quasiKernel := by
    rw [AddSubgroup.eq_top_iff']; intro u
    rw [show u = (⟨u.fst, 0⟩ : CubicTwistZMod5) + ⟨0, u.snd⟩ by ext <;> simp]
    exact add_mem
      (AddSubgroup.subset_closure (mem_quasiKernel_cubicTwistZMod5_iff.mpr (Or.inr rfl)))
      (AddSubgroup.subset_closure (mem_quasiKernel_cubicTwistZMod5_iff.mpr (Or.inl rfl)))

/-- `CubicTwistZMod5` is not a regular left near-vector space over `ZMod 5`. -/
theorem not_isRegular_cubicTwistZMod5 : ¬ IsRegular (ZMod 5) CubicTwistZMod5 := by
  intro hreg
  obtain ⟨lam, hlam, hcompat⟩ := hreg ⟨1, 0⟩
    (mem_quasiKernel_cubicTwistZMod5_iff.mpr (Or.inr rfl)) (by decide)
    ⟨0, 1⟩ (mem_quasiKernel_cubicTwistZMod5_iff.mpr (Or.inl rfl)) (by decide)
  rcases mem_quasiKernel_cubicTwistZMod5_iff.mp hcompat with hfst | hsnd
  · simp at hfst
  · exact hlam (zmod5_pow_three_inj (by simpa using hsnd : lam ^ 3 = (0 : ZMod 5) ^ 3))

/-- The two canonical coordinate near-subspaces `V₀ = {v | v.snd = 0}` and
`V₁ = {v | v.fst = 0}` of `CubicTwistZMod5`. -/
def cubicTwistZMod5Subspace : Fin 2 → NearSubspace (ZMod 5) CubicTwistZMod5
  | 0 => { carrier := {v : CubicTwistZMod5 | v.snd = 0}, zero_mem' := rfl
           add_mem' := fun ha hb ↦ by change _ + _ = 0; rw [ha, hb, add_zero]
           neg_mem' := fun ha ↦ by change -_ = 0; rw [ha, neg_zero]
           smul_mem' := fun α _ ha ↦ by change α ^ 3 * _ = 0; rw [ha, mul_zero] }
  | 1 => { carrier := {v : CubicTwistZMod5 | v.fst = 0}, zero_mem' := rfl
           add_mem' := fun ha hb ↦ by change _ + _ = 0; rw [ha, hb, add_zero]
           neg_mem' := fun ha ↦ by change -_ = 0; rw [ha, neg_zero]
           smul_mem' := fun α _ ha ↦ by change α * _ = 0; rw [ha, mul_zero] }

/-- `cubicTwistZMod5Subspace` is a two-component regular decomposition family of
`CubicTwistZMod5`. -/
theorem isRegularDecompFamily_cubicTwistZMod5 :
    IsRegularDecompFamily (ZMod 5) cubicTwistZMod5Subspace := by
  have h10Q : (⟨1, 0⟩ : CubicTwistZMod5) ∈ quasiKernel (ZMod 5) CubicTwistZMod5 :=
    mem_quasiKernel_cubicTwistZMod5_iff.mpr (Or.inr rfl)
  have h01Q : (⟨0, 1⟩ : CubicTwistZMod5) ∈ quasiKernel (ZMod 5) CubicTwistZMod5 :=
    mem_quasiKernel_cubicTwistZMod5_iff.mpr (Or.inl rfl)
  let C₀ : CompatClass (ZMod 5) CubicTwistZMod5 :=
    Quotient.mk (compatibleSetoid (ZMod 5) CubicTwistZMod5) ⟨⟨1, 0⟩, h10Q, by decide⟩
  let C₁ : CompatClass (ZMod 5) CubicTwistZMod5 :=
    Quotient.mk (compatibleSetoid (ZMod 5) CubicTwistZMod5) ⟨⟨0, 1⟩, h01Q, by decide⟩
  have hV₀ : cubicTwistZMod5Subspace 0 = compatClassSubspace (ZMod 5) C₀ := by
    refine le_antisymm (fun v hv ↦ ?_) ?_
    · rw [show v = v.fst • (⟨1, 0⟩ : CubicTwistZMod5) by ext <;> simp [show v.snd = 0 from hv]]
      exact (compatClassSubspace (ZMod 5) C₀).smul_mem v.fst
        (mem_compatClassSubspace_of_mk_eq h10Q (by decide) rfl)
    · rw [compatClassSubspace_def, NearSubspace.span_le]; rintro u ⟨huQ, _, huC⟩
      rcases Quotient.exact huC with ⟨lam, hlam, hsum⟩
      rcases mem_quasiKernel_cubicTwistZMod5_iff.mp huQ with h | h
      · rcases mem_quasiKernel_cubicTwistZMod5_iff.mp hsum with h1 | h2
        · exact absurd (by simpa [h] using h1) hlam
        · change u.snd = 0; simpa using h2
      · exact h
  have hV₁ : cubicTwistZMod5Subspace 1 = compatClassSubspace (ZMod 5) C₁ := by
    refine le_antisymm (fun v hv ↦ ?_) ?_
    · rw [show v = (v.snd ^ 3) • (⟨0, 1⟩ : CubicTwistZMod5) by
        ext <;> simp [show v.fst = 0 from hv, zmod5_pow_three_pow_three]]
      exact (compatClassSubspace (ZMod 5) C₁).smul_mem (v.snd ^ 3)
        (mem_compatClassSubspace_of_mk_eq h01Q (by decide) rfl)
    · rw [compatClassSubspace_def, NearSubspace.span_le]; rintro u ⟨huQ, _, huC⟩
      rcases Quotient.exact huC with ⟨lam, hlam, hsum⟩
      rcases mem_quasiKernel_cubicTwistZMod5_iff.mp huQ with h | h
      · exact h
      · rcases mem_quasiKernel_cubicTwistZMod5_iff.mp hsum with h1 | h2
        · change u.fst = 0; simpa using h1
        · exact absurd (by simpa [h] using h2) hlam
  refine ⟨fun i ↦ ?_, ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩⟩
  · fin_cases i <;> dsimp
    · exact hV₀ ▸ isMaximalRegular_compatClassSubspace C₀
    · exact hV₁ ▸ isMaximalRegular_compatClassSubspace C₁
  · rw [← sub_eq_zero] at hxy ⊢; let z := x - y
    have hz : z = DirectSum.of (fun i ↦ ↥(cubicTwistZMod5Subspace i)) 0 (z 0) +
        DirectSum.of (fun i ↦ ↥(cubicTwistZMod5Subspace i)) 1 (z 1) := by
      simpa [Fin.sum_univ_two] using (DirectSum.sum_univ_of z).symm
    have hmap : (z 0 : CubicTwistZMod5) + (z 1 : CubicTwistZMod5) = 0 := by
      have h0 := congrArg (DirectSum.coeAddMonoidHom cubicTwistZMod5Subspace) hz
      rw [(map_sub (DirectSum.coeAddMonoidHom cubicTwistZMod5Subspace) x y).trans hxy,
        map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of] at h0
      exact h0.symm
    have hz0 : z 0 = 0 := Subtype.ext (CubicTwistZMod5.ext
      (by simpa [show (z 1 : CubicTwistZMod5).fst = 0 from (z 1).property] using
        congrArg CubicTwistZMod5.fst hmap) (z 0).property)
    have hz1 : z 1 = 0 := Subtype.ext (CubicTwistZMod5.ext (z 1).property
      (by simpa [show (z 0 : CubicTwistZMod5).snd = 0 from (z 0).property] using
        congrArg CubicTwistZMod5.snd hmap))
    change z = 0; rw [hz, hz0, hz1, map_zero, map_zero, add_zero]
  · exact ⟨DirectSum.of (fun i ↦ ↥(cubicTwistZMod5Subspace i)) 0 ⟨⟨v.fst, 0⟩, rfl⟩ +
      DirectSum.of (fun i ↦ ↥(cubicTwistZMod5Subspace i)) 1 ⟨⟨0, v.snd⟩, rfl⟩,
      by rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; ext <;> simp⟩

/-- Existence of a finite non-regular left near-vector space over `ZMod 5` admitting a canonical
two-component regular decomposition family. -/
theorem exists_nonRegular_nearVectorSpace :
    ∃ (F V : Type) (_ : ScalarGroup F) (_ : AddCommGroup V) (_ : SMul F V)
      (_ : NearVectorSpace F V) (W : Fin 2 → NearSubspace F V),
      ¬ IsRegular F V ∧ IsRegularDecompFamily F W :=
  ⟨ZMod 5, CubicTwistZMod5, inferInstance, inferInstance, inferInstance, inferInstance,
    cubicTwistZMod5Subspace, not_isRegular_cubicTwistZMod5, isRegularDecompFamily_cubicTwistZMod5⟩

end CubicTwistZMod5Witness

end NearVectorSpace
