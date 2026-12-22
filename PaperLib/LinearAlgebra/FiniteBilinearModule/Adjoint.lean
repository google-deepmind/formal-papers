module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum

import Mathlib.Algebra.Group.Graph

/-!
# Orthogonal-complement lattice, adjoint homomorphisms, indexed sums, and integer twists

Given a finite bilinear module `A`, we establish the subgroup lattice and Pontryagin quotient laws
of orthogonal complements `A.orthogonalComplement`, construct the adjoint homomorphism
`FiniteBilinearModule.adjoint` between nondegenerate finite bilinear modules together with its
functoriality and kernel-image duality, introduce finite indexed orthogonal sums
`FiniteBilinearModule.pi`, and develop integer scalar twists `FiniteBilinearModule.twist` and
`FiniteQuadraticModule.twist` together with their radical, nondegeneracy, unit-square scaling
isometry, and scaled Gauss-sum properties.

## Main declarations

* `TauCeti.FiniteBilinearModule.orthogonalComplement_sup`,
  `TauCeti.FiniteBilinearModule.orthogonalComplement_iSup`,
  `TauCeti.FiniteBilinearModule.sup_orthogonalComplement_le`,
  `TauCeti.FiniteBilinearModule.orthogonalComplement_radical`,
  `TauCeti.FiniteBilinearModule.orthogonalComplement_sup_radical`,
  `TauCeti.FiniteBilinearModule.orthogonalComplement_sup_radical_inf_sup_radical`,
  `TauCeti.FiniteBilinearModule.orthogonalComplement_inf_of_radical_le_left`,
  `TauCeti.FiniteBilinearModule.orthogonalComplement_inf_of_radical_le_right`,
  `TauCeti.FiniteBilinearModule.IsNondegenerate.orthogonalComplement_inf`: orthogonal complements
  of subgroup sums, indexed suprema, and intersections under sharp radical criteria.
* `TauCeti.FiniteBilinearModule.orthogonalComplementOrderIso`,
  `TauCeti.FiniteBilinearModule.orthogonalComplementOrderIso_eq_toDual_iff`,
  `TauCeti.FiniteBilinearModule.IsNondegenerate.orthogonalComplement_eq_bot_iff`,
  `TauCeti.FiniteBilinearModule.IsNondegenerate.orthogonalComplement_eq_top_iff`,
  `TauCeti.FiniteBilinearModule.IsNondegenerate.orthogonalComplement_le_iff_isIsotropic`:
  order-reversing involution on the subgroup lattice of a nondegenerate module.
* `TauCeti.FiniteBilinearModule.quotientOrthogonalComplementEquiv`,
  `TauCeti.FiniteBilinearModule.orthogonalComplementEquivCharacterQuotient`: canonical Pontryagin
  isomorphisms `A ⧸ H⊥ ≃+ CharacterModule H` and `H⊥ ≃+ CharacterModule (A ⧸ H)`.
* `TauCeti.FiniteBilinearModule.exists_nontrivial_orthogonalComplement_inf_ne_sup`: nontrivial
  boundary witness showing that `(H ⊓ K)⊥ = H⊥ ⊔ K⊥` fails without the radical hypothesis.
* `TauCeti.FiniteBilinearModule.adjoint`, `TauCeti.FiniteBilinearModule.pairing_adjoint_left`,
  `TauCeti.FiniteBilinearModule.pairing_adjoint_right`,
  `TauCeti.FiniteBilinearModule.eq_adjoint_iff`, `TauCeti.FiniteBilinearModule.adjointAddEquiv`,
  `TauCeti.FiniteBilinearModule.adjointEndRingEquiv`: adjoint of an additive homomorphism between
  nondegenerate finite bilinear modules, its additive equivalence, and its involutive
  anti-automorphism on `AddMonoid.End A`.
* `TauCeti.FiniteBilinearModule.comap_orthogonalComplement_eq_orthogonalComplement_map_adjoint`,
  `TauCeti.FiniteBilinearModule.comap_adjoint_orthogonalComplement_eq_orthogonalComplement_map`,
  `TauCeti.FiniteBilinearModule.ker_adjoint`, `TauCeti.FiniteBilinearModule.range_adjoint`,
  `TauCeti.FiniteBilinearModule.injective_adjoint_iff_surjective`,
  `TauCeti.FiniteBilinearModule.surjective_adjoint_iff_injective`,
  `TauCeti.FiniteBilinearModule.map_pairing_iff_adjoint_comp_eq_id`,
  `TauCeti.FiniteBilinearModule.map_pairing_addEquiv_iff_adjoint_eq_symm`,
  `TauCeti.FiniteBilinearModule.Isometry.adjoint_toAddMonoidHom`: preimage-image and kernel-image
  duality, injectivity-surjectivity duality, and pairing-preservation criteria.
* `TauCeti.FiniteBilinearModule.pi`, `TauCeti.FiniteBilinearModule.pi_pairing`,
  `TauCeti.FiniteBilinearModule.orthogonalComplement_pi`,
  `TauCeti.FiniteBilinearModule.radical_pi`, `TauCeti.FiniteBilinearModule.isNondegenerate_pi_iff`,
  `TauCeti.FiniteBilinearModule.isIsotropic_pi_iff`,
  `TauCeti.FiniteBilinearModule.isLagrangian_pi_iff`, `TauCeti.FiniteBilinearModule.Isometry.pi`,
  `TauCeti.FiniteQuadraticModule.pi_toFiniteBilinearModule`: finite indexed orthogonal sums of
  finite bilinear modules and compatibility with `FiniteQuadraticModule.pi`.
* `TauCeti.FiniteBilinearModule.twist`, `TauCeti.FiniteQuadraticModule.twist`,
  `TauCeti.FiniteBilinearModule.IsNondegenerate.radical_twist`,
  `TauCeti.FiniteBilinearModule.IsNondegenerate.isNondegenerate_twist_iff`,
  `TauCeti.FiniteBilinearModule.IsNondegenerate.isNondegenerate_twist_of_isCoprime`,
  `TauCeti.FiniteQuadraticModule.twistSqIsometry`,
  `TauCeti.FiniteQuadraticModule.gaussSum_twist_natCast`,
  `TauCeti.FiniteBilinearModule.isNondegenerate_zmodStandard_three_twist_two`,
  `TauCeti.FiniteBilinearModule.not_isNondegenerate_zmodStandard_three_twist_three`: integer scalar
  twists, radical and nondegeneracy criteria, unit-square scaling isometries, scaled Gauss sums,
  and non-vacuity witnesses on `ZMod 3`.
-/

@[expose] public section

universe u v w

namespace TauCeti

private theorem eq_finiteBilinearModule_of_pairing_eq {C : Type u} [AddCommGroup C] [Finite C]
    {p₁ p₂ : C →+ CharacterModule C} {h₁ : ∀ x y, p₁ x y = p₁ y x}
    {h₂ : ∀ x y, p₂ x y = p₂ y x} (hp : p₁ = p₂) :
    ({ carrier := C, pairing := p₁, pairing_comm := h₁ } : FiniteBilinearModule) =
      { carrier := C, pairing := p₂, pairing_comm := h₂ } := by
  subst hp; rfl

private theorem eq_zero_of_zsmul_eq_zero_of_isCoprime {G : Type u} [AddCommGroup G]
    {k : ℤ} (hk : IsCoprime k (Nat.card G : ℤ)) {x : G} (hx : k • x = 0) :
    x = 0 := by
  obtain ⟨a, b, hab⟩ := hk
  calc
    x = (1 : ℤ) • x := (one_smul ℤ x).symm
    _ = (a * k + b * (Nat.card G : ℤ)) • x := by rw [hab]
    _ = a • (k • x) + b • (Nat.card G • x) := by rw [add_smul, mul_smul, mul_smul, natCast_zsmul]
    _ = 0 := by rw [hx, card_nsmul_eq_zero', smul_zero, smul_zero, add_zero]

namespace FiniteBilinearModule

/-! ## Subgroup orthogonal-complement lattice and Pontryagin quotient dualities -/

section ComplementLattice

variable (A : FiniteBilinearModule.{u})

/-- The orthogonal complement of a sum of two subgroups is the intersection of their orthogonal
complements, without any nondegeneracy assumption. -/
@[simp]
theorem orthogonalComplement_sup (H K : AddSubgroup A) :
    A.orthogonalComplement (H ⊔ K) = A.orthogonalComplement H ⊓ A.orthogonalComplement K := by
  ext x
  rw [AddSubgroup.mem_inf, A.mem_orthogonalComplement_iff, A.mem_orthogonalComplement_iff,
    A.mem_orthogonalComplement_iff]
  refine ⟨fun hx ↦ ⟨fun y hy ↦ hx y (AddSubgroup.mem_sup_left hy),
    fun y hy ↦ hx y (AddSubgroup.mem_sup_right hy)⟩, fun ⟨hH, hK⟩ y hy ↦ ?_⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := AddSubgroup.mem_sup.mp hy
  rw [A.pairing_add_right, hH h hh, hK k hk, add_zero]

/-- The orthogonal complement of an indexed supremum of subgroups is the indexed infimum of their
orthogonal complements, without any nondegeneracy assumption. -/
@[simp]
theorem orthogonalComplement_iSup {ι : Sort*} (H : ι → AddSubgroup A) :
    A.orthogonalComplement (⨆ i, H i) = ⨅ i, A.orthogonalComplement (H i) := by
  ext x
  rw [AddSubgroup.mem_iInf, A.mem_orthogonalComplement_iff]
  simp_rw [A.mem_orthogonalComplement_iff]
  refine ⟨fun hx i y hy ↦ hx y (AddSubgroup.mem_iSup_of_mem i hy), fun hx y hy ↦ ?_⟩
  have hle : ⨆ i, H i ≤ (A.pairing x).ker :=
    iSup_le fun i z hz ↦ AddMonoidHom.mem_ker.mpr (hx i z hz)
  exact AddMonoidHom.mem_ker.mp (hle hy)

/-- The sum of the orthogonal complements of two subgroups is contained in the orthogonal
complement of their intersection. -/
theorem sup_orthogonalComplement_le (H K : AddSubgroup A) :
    A.orthogonalComplement H ⊔ A.orthogonalComplement K ≤ A.orthogonalComplement (H ⊓ K) :=
  sup_le (A.orthogonalComplement_anti inf_le_left) (A.orthogonalComplement_anti inf_le_right)

/-- The radical of a finite bilinear module is contained in every orthogonal complement. -/
theorem radical_le_orthogonalComplement (H : AddSubgroup A) :
    A.radical ≤ A.orthogonalComplement H := by
  rw [← A.orthogonalComplement_top]
  exact A.orthogonalComplement_anti le_top

/-- The orthogonal complement of the radical is the whole module. -/
@[simp]
theorem orthogonalComplement_radical :
    A.orthogonalComplement A.radical = ⊤ := by
  rw [← A.orthogonalComplement_top, A.orthogonalComplement_orthogonalComplement, top_sup_eq]

/-- Enlarging a subgroup by the radical does not change its orthogonal complement. -/
theorem orthogonalComplement_sup_radical (H : AddSubgroup A) :
    A.orthogonalComplement (H ⊔ A.radical) = A.orthogonalComplement H := by
  rw [A.orthogonalComplement_sup, A.orthogonalComplement_radical, inf_top_eq]

/-- Radical-corrected intersection law: the orthogonal complement of
`(H ⊔ rad(A)) ⊓ (K ⊔ rad(A))` equals `H⊥ ⊔ K⊥` for arbitrary subgroups `H, K ≤ A`. -/
theorem orthogonalComplement_sup_radical_inf_sup_radical (H K : AddSubgroup A) :
    A.orthogonalComplement ((H ⊔ A.radical) ⊓ (K ⊔ A.radical)) =
      A.orthogonalComplement H ⊔ A.orthogonalComplement K := by
  rw [← A.orthogonalComplement_orthogonalComplement H,
    ← A.orthogonalComplement_orthogonalComplement K, ← A.orthogonalComplement_sup,
    A.orthogonalComplement_orthogonalComplement, sup_eq_left.mpr]
  exact le_sup_of_le_left (A.radical_le_orthogonalComplement H)

variable {A} in
/-- If `H` contains the radical of `A`, then `(H ⊓ K)⊥ = H⊥ ⊔ K⊥` for every subgroup `K ≤ A`. -/
theorem orthogonalComplement_inf_of_radical_le_left {H : AddSubgroup A} (hH : A.radical ≤ H)
    (K : AddSubgroup A) :
    A.orthogonalComplement (H ⊓ K) = A.orthogonalComplement H ⊔ A.orthogonalComplement K := by
  rw [← A.orthogonalComplement_sup_radical_inf_sup_radical H K, sup_eq_left.mpr hH,
    ← inf_sup_assoc_of_le K hH, A.orthogonalComplement_sup_radical]

variable {A} in
/-- If `K` contains the radical of `A`, then `(H ⊓ K)⊥ = H⊥ ⊔ K⊥` for every subgroup `H ≤ A`. -/
theorem orthogonalComplement_inf_of_radical_le_right (H : AddSubgroup A) {K : AddSubgroup A}
    (hK : A.radical ≤ K) :
    A.orthogonalComplement (H ⊓ K) = A.orthogonalComplement H ⊔ A.orthogonalComplement K := by
  rw [inf_comm, orthogonalComplement_inf_of_radical_le_left hK H, sup_comm]

variable {A} in
/-- In a nondegenerate finite bilinear module, `(H ⊓ K)⊥ = H⊥ ⊔ K⊥` for all subgroups `H, K`. -/
theorem IsNondegenerate.orthogonalComplement_inf (hA : A.IsNondegenerate) (H K : AddSubgroup A) :
    A.orthogonalComplement (H ⊓ K) = A.orthogonalComplement H ⊔ A.orthogonalComplement K :=
  orthogonalComplement_inf_of_radical_le_left (hA.radical_eq_bot ▸ bot_le) K

end ComplementLattice

section OrderIsoAndPontryagin

variable {A : FiniteBilinearModule.{u}}

/-- In a nondegenerate finite bilinear module, orthogonal complementation is an involutive
order-reversing isomorphism from the subgroup lattice `AddSubgroup A` onto `(AddSubgroup A)ᵒᵈ`. -/
def orthogonalComplementOrderIso (hA : A.IsNondegenerate) :
    AddSubgroup A ≃o (AddSubgroup A)ᵒᵈ where
  toFun H := OrderDual.toDual (A.orthogonalComplement H)
  invFun H := A.orthogonalComplement (OrderDual.ofDual H)
  left_inv H := hA.orthogonalComplement_orthogonalComplement H
  right_inv H := OrderDual.toDual_inj.mpr
    (hA.orthogonalComplement_orthogonalComplement (OrderDual.ofDual H))
  map_rel_iff' {H K} := by
    change A.orthogonalComplement K ≤ A.orthogonalComplement H ↔ H ≤ K
    refine ⟨fun h ↦ ?_, fun h ↦ A.orthogonalComplement_anti h⟩
    rw [← hA.orthogonalComplement_orthogonalComplement H,
      ← hA.orthogonalComplement_orthogonalComplement K]
    exact A.orthogonalComplement_anti h

/-- Explicit action of `orthogonalComplementOrderIso` into the dual subgroup lattice. -/
theorem orthogonalComplementOrderIso_def (hA : A.IsNondegenerate) (H : AddSubgroup A) :
    orthogonalComplementOrderIso hA H = OrderDual.toDual (A.orthogonalComplement H) := rfl

/-- Unwrapping the dual value of `orthogonalComplementOrderIso` gives `A.orthogonalComplement H`. -/
@[simp]
theorem orthogonalComplementOrderIso_apply (hA : A.IsNondegenerate) (H : AddSubgroup A) :
    OrderDual.ofDual (orthogonalComplementOrderIso hA H) = A.orthogonalComplement H := rfl

/-- The inverse of `orthogonalComplementOrderIso` takes a dual subgroup to its orthogonal
complement. -/
@[simp]
theorem orthogonalComplementOrderIso_symm_apply (hA : A.IsNondegenerate)
    (H : (AddSubgroup A)ᵒᵈ) :
    (orthogonalComplementOrderIso hA).symm H = A.orthogonalComplement (OrderDual.ofDual H) := rfl

/-- Fixed points of the orthogonal-complement lattice anti-involution are precisely the Lagrangian
subgroups. -/
@[simp]
theorem orthogonalComplementOrderIso_eq_toDual_iff (hA : A.IsNondegenerate) (H : AddSubgroup A) :
    orthogonalComplementOrderIso hA H = OrderDual.toDual H ↔ A.IsLagrangian H := by
  rw [orthogonalComplementOrderIso_def, OrderDual.toDual_inj, A.isLagrangian_def, eq_comm]

/-- In a nondegenerate finite bilinear module, `H⊥ = ⊥` if and only if `H = ⊤`. -/
theorem IsNondegenerate.orthogonalComplement_eq_bot_iff (hA : A.IsNondegenerate)
    (H : AddSubgroup A) :
    A.orthogonalComplement H = ⊥ ↔ H = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hA.orthogonalComplement_top_eq_bot⟩
  rw [← hA.orthogonalComplement_orthogonalComplement H, h, A.orthogonalComplement_bot]

/-- In a nondegenerate finite bilinear module, `H⊥ = ⊤` if and only if `H = ⊥`. -/
theorem IsNondegenerate.orthogonalComplement_eq_top_iff (hA : A.IsNondegenerate)
    (H : AddSubgroup A) :
    A.orthogonalComplement H = ⊤ ↔ H = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ A.orthogonalComplement_bot⟩
  rw [← hA.orthogonalComplement_orthogonalComplement H, h, hA.orthogonalComplement_top_eq_bot]

/-- In a nondegenerate finite bilinear module, `H` is coisotropic (`H⊥ ≤ H`) if and only if `H⊥`
is isotropic (`H⊥ ≤ H⊥⊥`). -/
theorem IsNondegenerate.orthogonalComplement_le_iff_isIsotropic (hA : A.IsNondegenerate)
    (H : AddSubgroup A) :
    A.orthogonalComplement H ≤ H ↔ A.IsIsotropic (A.orthogonalComplement H) := by
  rw [A.isIsotropic_iff_le_orthogonalComplement, hA.orthogonalComplement_orthogonalComplement H]

/-- Canonical Pontryagin group isomorphism `A ⧸ H⊥ ≃+ CharacterModule H` for a subgroup `H` of a
nondegenerate finite bilinear module `A`, descending `A.pairingRestrict H`. -/
noncomputable def quotientOrthogonalComplementEquiv (hA : A.IsNondegenerate) (H : AddSubgroup A) :
    (A ⧸ A.orthogonalComplement H) ≃+ CharacterModule H :=
  (QuotientAddGroup.quotientAddEquivOfEq (A.pairingRestrict_ker H).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (A.pairingRestrict H)
      (hA.pairingRestrict_surjective H))

/-- Explicit quotient-kernel factorization defining `quotientOrthogonalComplementEquiv`. -/
theorem quotientOrthogonalComplementEquiv_def (hA : A.IsNondegenerate) (H : AddSubgroup A) :
    quotientOrthogonalComplementEquiv hA H =
      (QuotientAddGroup.quotientAddEquivOfEq (A.pairingRestrict_ker H).symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (A.pairingRestrict H)
          (hA.pairingRestrict_surjective H)) := rfl

/-- Action of `quotientOrthogonalComplementEquiv` on a coset `x + H⊥` as the restricted pairing
character `A.pairingRestrict H x`. -/
@[simp]
theorem quotientOrthogonalComplementEquiv_mk (hA : A.IsNondegenerate) (H : AddSubgroup A)
    (x : A) :
    quotientOrthogonalComplementEquiv hA H (QuotientAddGroup.mk x) = A.pairingRestrict H x := rfl

/-- Pointwise evaluation of `quotientOrthogonalComplementEquiv` on `x + H⊥` and `y ∈ H`. -/
theorem quotientOrthogonalComplementEquiv_mk_apply (hA : A.IsNondegenerate) (H : AddSubgroup A)
    (x : A) (y : H) :
    quotientOrthogonalComplementEquiv hA H (QuotientAddGroup.mk x) y = A.pairing x y := by
  rw [quotientOrthogonalComplementEquiv_mk, A.pairingRestrict_apply]

/-- Canonical Pontryagin group isomorphism `H⊥ ≃+ CharacterModule (A ⧸ H)` for a subgroup `H` of a
nondegenerate finite bilinear module `A`, sending `x ∈ H⊥` to the character `z + H ↦ b(x, z)`. -/
noncomputable def orthogonalComplementEquivCharacterQuotient (hA : A.IsNondegenerate)
    (H : AddSubgroup A) :
    A.orthogonalComplement H ≃+ CharacterModule (A ⧸ H) :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ QuotientAddGroup.lift H (A.pairing x.val) fun y hy ↦
        AddMonoidHom.mem_ker.mpr ((A.mem_orthogonalComplement_iff H x.val).mp x.property y hy)
       map_zero' := by
         ext q
         obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
         exact A.pairing_zero_left z
       map_add' := fun x y ↦ by
         ext q
         obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
         exact A.pairing_add_left x.val y.val z } :
      A.orthogonalComplement H →+ CharacterModule (A ⧸ H))
    ⟨fun x y hxy ↦ Subtype.ext <| hA.injective <| CharacterModule.ext A fun z ↦
      DFunLike.congr_fun hxy (QuotientAddGroup.mk z), fun ψ ↦ by
      let χ : CharacterModule A :=
        { toFun := fun z ↦ ψ (QuotientAddGroup.mk z)
          map_zero' := by rw [QuotientAddGroup.mk_zero, map_zero]
          map_add' := fun u v ↦ by rw [QuotientAddGroup.mk_add, map_add] }
      obtain ⟨x, hx⟩ := hA.surjective χ
      have hxH : x ∈ A.orthogonalComplement H := by
        rw [A.mem_orthogonalComplement_iff]
        intro y hy
        have hxy : A.pairing x y = ψ (QuotientAddGroup.mk y) := DFunLike.congr_fun hx y
        rw [hxy, (QuotientAddGroup.eq_zero_iff y).mpr hy, map_zero]
      refine ⟨⟨x, hxH⟩, CharacterModule.ext (A ⧸ H) fun q ↦ ?_⟩
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact DFunLike.congr_fun hx z⟩

/-- Explicit quotient-lift formula for `orthogonalComplementEquivCharacterQuotient`. -/
theorem orthogonalComplementEquivCharacterQuotient_def (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (x : A.orthogonalComplement H) :
    orthogonalComplementEquivCharacterQuotient hA H x =
      QuotientAddGroup.lift H (A.pairing x.val) fun y hy ↦
        AddMonoidHom.mem_ker.mpr ((A.mem_orthogonalComplement_iff H x.val).mp x.property y hy) :=
          rfl

/-- Evaluation of the character `orthogonalComplementEquivCharacterQuotient hA H x` on `z + H`. -/
@[simp]
theorem orthogonalComplementEquivCharacterQuotient_apply_mk (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (x : A.orthogonalComplement H) (z : A) :
    orthogonalComplementEquivCharacterQuotient hA H x (QuotientAddGroup.mk z) =
      A.pairing x.val z := rfl

/-- Nontrivial boundary witness showing that `(H ⊓ K)⊥ = H⊥ ⊔ K⊥` fails without the radical
containment hypothesis: on `(zmodStandard 2).prod B₀` where `B₀` is `ZMod 2` with the zero pairing
(`rad = ⊥ × ⊤`), the subgroups `H = ⊤ × ⊥` and the diagonal `K = {(0, 0), (1, 1)}` satisfy
`H ⊓ K = ⊥` so `(H ⊓ K)⊥ = ⊤`, whereas `H⊥ = ⊥ × ⊤ = K⊥`. -/
theorem exists_nontrivial_orthogonalComplement_inf_ne_sup :
    ∃ (B : FiniteBilinearModule.{0}) (_ : Nontrivial B) (H K : AddSubgroup B),
      B.orthogonalComplement (H ⊓ K) ≠ B.orthogonalComplement H ⊔ B.orthogonalComplement K := by
  let B₀ : FiniteBilinearModule :=
    { carrier := ZMod 2, pairing := 0, pairing_comm := fun _ _ ↦ rfl }
  let B := (zmodStandard 2).prod B₀
  let H : AddSubgroup B := (⊤ : AddSubgroup (ZMod 2)).prod ⊥
  let K : AddSubgroup B := (AddMonoidHom.id (ZMod 2)).graph
  refine ⟨B, inferInstanceAs (Nontrivial (ZMod 2 × ZMod 2)), H, K, fun hEq ↦ ?_⟩
  have hinf : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    obtain ⟨hH, hK⟩ := AddSubgroup.mem_inf.mp hxy
    have hy0 : y = 0 := AddSubgroup.mem_bot.mp (AddSubgroup.mem_prod.mp hH).2
    have hxy' : x = y := AddMonoidHom.mem_graph.mp hK
    exact AddSubgroup.mem_bot.mpr (Prod.mk_eq_zero.mpr ⟨hxy'.trans hy0, hy0⟩)
  have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ B.orthogonalComplement (H ⊓ K) := by
    rw [hinf, B.orthogonalComplement_bot]
    trivial
  rw [hEq] at h10
  let L : AddSubgroup B := (⊥ : AddSubgroup (ZMod 2)).prod ⊤
  have hle : ∀ {y₀ : ZMod 2} {S : AddSubgroup B},
      ((1 : ZMod 2), y₀) ∈ S → B.orthogonalComplement S ≤ L := by
    intro y₀ S hS ⟨x, y⟩ hxy
    have h1 := (B.mem_orthogonalComplement_iff S (x, y)).mp hxy (1, y₀) hS
    change (zmodStandard 2).pairing x 1 + 0 = 0 at h1
    rw [add_zero, zmodStandard_pairing_eq_zero_iff, mul_one] at h1
    exact AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_bot.mpr h1, trivial⟩
  have hmem : ((1 : ZMod 2), (0 : ZMod 2)) ∈ L := sup_le
    (hle (y₀ := 0) (AddSubgroup.mem_prod.mpr ⟨trivial, AddSubgroup.zero_mem _⟩))
    (hle (y₀ := 1) (AddMonoidHom.mem_graph.mpr rfl)) h10
  exact one_ne_zero (AddSubgroup.mem_bot.mp (AddSubgroup.mem_prod.mp hmem).1)

end OrderIsoAndPontryagin

/-! ## Adjoint homomorphisms and kernel-image duality -/

section Adjoint

variable {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
  {C : FiniteBilinearModule.{w}}

/-- The adjoint `f* : B →+ A` of an additive homomorphism `f : A →+ B` between nondegenerate finite
bilinear modules, defined as `b̂_A⁻¹ ∘ f^∨ ∘ b̂_B` and uniquely characterized by
`A.pairing (adjoint hA hB f y) x = B.pairing y (f x)`. -/
noncomputable def adjoint (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) :
    B →+ A :=
  (A.adjointEquiv hA).symm.toAddMonoidHom.comp
    ((CharacterModule.dual f.toIntLinearMap).toAddMonoidHom.comp
      (B.adjointEquiv hB).toAddMonoidHom)

/-- Explicit definition of `adjoint` via `adjointEquiv` and `CharacterModule.dual`. -/
theorem adjoint_def (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) :
    adjoint hA hB f =
      (A.adjointEquiv hA).symm.toAddMonoidHom.comp
        ((CharacterModule.dual f.toIntLinearMap).toAddMonoidHom.comp
          (B.adjointEquiv hB).toAddMonoidHom) := rfl

/-- Left adjointness identity `b_A(f*(y), x) = b_B(y, f(x))`. -/
@[simp]
theorem pairing_adjoint_left (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B)
    (y : B) (x : A) :
    A.pairing (adjoint hA hB f y) x = B.pairing y (f x) := by
  rw [← A.adjointEquiv_apply hA, adjoint_def, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, LinearMap.toAddMonoidHom_coe,
    AddEquiv.coe_toAddMonoidHom, B.adjointEquiv_apply hB]
  exact AddMonoidHom.comp_apply (B.pairing y) f x

/-- Right adjointness identity `b_A(x, f*(y)) = b_B(f(x), y)` by symmetry of the pairings. -/
@[simp]
theorem pairing_adjoint_right (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B)
    (x : A) (y : B) :
    A.pairing x (adjoint hA hB f y) = B.pairing (f x) y := by
  rw [A.pairing_comm, pairing_adjoint_left, B.pairing_comm]

/-- Uniqueness characterization of the adjoint homomorphism by its pairing identity. -/
theorem eq_adjoint_iff (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B)
    (g : B →+ A) :
    g = adjoint hA hB f ↔ ∀ x y, A.pairing (g y) x = B.pairing y (f x) := by
  refine ⟨fun h x y ↦ h ▸ pairing_adjoint_left hA hB f y x, fun h ↦ ?_⟩
  ext y; apply hA.injective; ext x
  rw [h x y, pairing_adjoint_left]

/-- The adjoint of the identity homomorphism on a nondegenerate module `A` is the identity. -/
@[simp]
theorem adjoint_id (hA : A.IsNondegenerate) :
    adjoint hA hA (AddMonoidHom.id A) = AddMonoidHom.id A :=
  ((eq_adjoint_iff hA hA _ _).mpr fun _ _ ↦ rfl).symm

/-- Contravariant functoriality `(g ∘ f)* = f* ∘ g*` of `adjoint` on nondegenerate modules. -/
@[simp]
theorem adjoint_comp (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (hC : C.IsNondegenerate)
    (g : B →+ C) (f : A →+ B) :
    adjoint hA hC (g.comp f) = (adjoint hA hB f).comp (adjoint hB hC g) := by
  refine ((eq_adjoint_iff hA hC _ _).mpr fun x z ↦ ?_).symm
  rw [AddMonoidHom.comp_apply, pairing_adjoint_left, pairing_adjoint_left, AddMonoidHom.comp_apply]

/-- Taking the adjoint twice on nondegenerate modules recovers the original homomorphism. -/
@[simp]
theorem adjoint_adjoint (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) :
    adjoint hB hA (adjoint hA hB f) = f := by
  refine ((eq_adjoint_iff hB hA _ _).mpr fun y x ↦ ?_).symm
  rw [B.pairing_comm, ← pairing_adjoint_left hA hB f y x, A.pairing_comm]

/-- The adjoint of the zero homomorphism between nondegenerate modules is zero. -/
@[simp]
theorem adjoint_zero (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) :
    adjoint hA hB (0 : A →+ B) = 0 := by
  refine ((eq_adjoint_iff hA hB _ _).mpr fun x y ↦ ?_).symm
  rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, A.pairing_zero_left, B.pairing_zero_right]

/-- Additivity `(f + g)* = f* + g*` of `adjoint` between nondegenerate modules. -/
@[simp]
theorem adjoint_add (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f g : A →+ B) :
    adjoint hA hB (f + g) = adjoint hA hB f + adjoint hA hB g := by
  refine ((eq_adjoint_iff hA hB _ _).mpr fun x y ↦ ?_).symm
  rw [AddMonoidHom.add_apply, A.pairing_add_left, pairing_adjoint_left, pairing_adjoint_left,
    AddMonoidHom.add_apply, B.pairing_add_right]

/-- Compatibility `(-f)* = -f*` of `adjoint` with negation between nondegenerate modules. -/
@[simp]
theorem adjoint_neg (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) :
    adjoint hA hB (-f) = -adjoint hA hB f := by
  refine ((eq_adjoint_iff hA hB _ _).mpr fun x y ↦ ?_).symm
  rw [AddMonoidHom.neg_apply, A.pairing_neg_left, pairing_adjoint_left,
    AddMonoidHom.neg_apply, B.pairing_neg_right]

/-- Compatibility `(f - g)* = f* - g*` of `adjoint` with subtraction on nondegenerate modules. -/
@[simp]
theorem adjoint_sub (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f g : A →+ B) :
    adjoint hA hB (f - g) = adjoint hA hB f - adjoint hA hB g := by
  rw [sub_eq_add_neg, adjoint_add, adjoint_neg, ← sub_eq_add_neg]

/-- Compatibility of `adjoint` with `ℕ`-scalar multiplication. -/
theorem adjoint_nsmul (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (n : ℕ) (f : A →+ B) :
    adjoint hA hB (n • f) = n • adjoint hA hB f := by
  refine ((eq_adjoint_iff hA hB _ _).mpr fun x y ↦ ?_).symm
  rw [AddMonoidHom.nsmul_apply, A.pairing_nsmul_left, pairing_adjoint_left,
    AddMonoidHom.nsmul_apply, map_nsmul]

/-- Compatibility of `adjoint` with `ℤ`-scalar multiplication. -/
theorem adjoint_zsmul (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (n : ℤ) (f : A →+ B) :
    adjoint hA hB (n • f) = n • adjoint hA hB f := by
  refine ((eq_adjoint_iff hA hB _ _).mpr fun x y ↦ ?_).symm
  rw [AddMonoidHom.zsmul_apply, A.pairing_comm, map_zsmul, A.pairing_comm,
    pairing_adjoint_left, AddMonoidHom.zsmul_apply, map_zsmul]

/-- Taking adjoints is an additive equivalence `(A →+ B) ≃+ (B →+ A)` between homomorphism groups
of nondegenerate finite bilinear modules. -/
noncomputable def adjointAddEquiv (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) :
    (A →+ B) ≃+ (B →+ A) where
  toFun := adjoint hA hB
  invFun := adjoint hB hA
  left_inv := adjoint_adjoint hA hB
  right_inv := adjoint_adjoint hB hA
  map_add' := adjoint_add hA hB

/-- Forward evaluation of `adjointAddEquiv` is `adjoint hA hB`. -/
@[simp]
theorem adjointAddEquiv_apply (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) :
    adjointAddEquiv hA hB f = adjoint hA hB f := rfl

/-- Inverse evaluation of `adjointAddEquiv` is `adjoint hB hA`. -/
@[simp]
theorem adjointAddEquiv_symm_apply (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (g : B →+ A) :
    (adjointAddEquiv hA hB).symm g = adjoint hB hA g := rfl

/-- Taking adjoints defines an involutive ring anti-isomorphism `AddMonoid.End A ≃+*
(AddMonoid.End A)ᵐᵒᵖ` on the endomorphism ring of a nondegenerate finite bilinear module. -/
noncomputable def adjointEndRingEquiv (hA : A.IsNondegenerate) :
    AddMonoid.End A ≃+* (AddMonoid.End A)ᵐᵒᵖ where
  toFun f := MulOpposite.op (adjoint hA hA f)
  invFun f := adjoint hA hA (MulOpposite.unop f)
  left_inv f := adjoint_adjoint hA hA f
  right_inv f := MulOpposite.unop_injective (adjoint_adjoint hA hA (MulOpposite.unop f))
  map_mul' f g := MulOpposite.unop_injective (adjoint_comp hA hA hA f g)
  map_add' f g := MulOpposite.unop_injective (adjoint_add hA hA f g)

/-- Forward evaluation of `adjointEndRingEquiv` sends `f` to `MulOpposite.op (adjoint hA hA f)`. -/
@[simp]
theorem adjointEndRingEquiv_apply (hA : A.IsNondegenerate) (f : AddMonoid.End A) :
    adjointEndRingEquiv hA f = MulOpposite.op (adjoint hA hA f) := rfl

/-- Inverse evaluation of `adjointEndRingEquiv` at `f` is `adjoint hA hA (MulOpposite.unop f)`. -/
@[simp]
theorem adjointEndRingEquiv_symm_apply (hA : A.IsNondegenerate) (f : (AddMonoid.End A)ᵐᵒᵖ) :
    (adjointEndRingEquiv hA).symm f = adjoint hA hA (MulOpposite.unop f) := rfl

/-- Preimage-image duality: `f⁻¹(K⊥) = (f*(K))⊥` for any `K ≤ B`. -/
theorem comap_orthogonalComplement_eq_orthogonalComplement_map_adjoint
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) (K : AddSubgroup B) :
    (B.orthogonalComplement K).comap f = A.orthogonalComplement (K.map (adjoint hA hB f)) := by
  ext x
  rw [AddSubgroup.mem_comap, B.mem_orthogonalComplement_iff, A.mem_orthogonalComplement_iff]
  refine ⟨?_, fun hx y hy ↦ ?_⟩
  · rintro hx _ ⟨y, hy, rfl⟩; rw [pairing_adjoint_right]; exact hx y hy
  · rw [← pairing_adjoint_right hA hB f]; exact hx _ ⟨y, hy, rfl⟩

/-- Dual preimage-image identity: `(f*)⁻¹(H⊥) = (f(H))⊥` for any `H ≤ A`. -/
theorem comap_adjoint_orthogonalComplement_eq_orthogonalComplement_map
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) (H : AddSubgroup A) :
    (A.orthogonalComplement H).comap (adjoint hA hB f) = B.orthogonalComplement (H.map f) := by
  rw [comap_orthogonalComplement_eq_orthogonalComplement_map_adjoint hB hA (adjoint hA hB f) H,
    adjoint_adjoint]

/-- Kernel-image duality: `ker(f*) = (range f)⊥`. -/
@[simp]
theorem ker_adjoint (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) :
    (adjoint hA hB f).ker = B.orthogonalComplement f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, B.mem_orthogonalComplement_iff]
  refine ⟨?_, fun hy ↦ hA.eq_zero_of_forall_pairing_eq_zero fun x ↦ ?_⟩
  · rintro hy _ ⟨x, rfl⟩; rw [← pairing_adjoint_left hA hB f, hy, A.pairing_zero_left]
  · rw [pairing_adjoint_left]; exact hy (f x) ⟨x, rfl⟩

/-- Image-kernel duality: `range(f*) = (ker f)⊥`. -/
@[simp]
theorem range_adjoint (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (f : A →+ B) :
    (adjoint hA hB f).range = A.orthogonalComplement f.ker := by
  rw [← hA.orthogonalComplement_orthogonalComplement (adjoint hA hB f).range,
    ← ker_adjoint hB hA (adjoint hA hB f), adjoint_adjoint]

/-- The adjoint `f*` is injective if and only if `f` is surjective. -/
theorem injective_adjoint_iff_surjective (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (f : A →+ B) :
    Function.Injective (adjoint hA hB f) ↔ Function.Surjective f := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ker_adjoint, hB.orthogonalComplement_eq_bot_iff,
    AddMonoidHom.range_eq_top]

/-- The adjoint `f*` is surjective if and only if `f` is injective. -/
theorem surjective_adjoint_iff_injective (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (f : A →+ B) :
    Function.Surjective (adjoint hA hB f) ↔ Function.Injective f := by
  rw [← injective_adjoint_iff_surjective hB hA (adjoint hA hB f), adjoint_adjoint]

/-- An additive homomorphism `f : A →+ B` between nondegenerate finite bilinear modules preserves
the pairing if and only if `f* ∘ f = id_A`. -/
theorem map_pairing_iff_adjoint_comp_eq_id (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (f : A →+ B) :
    (∀ x x', B.pairing (f x) (f x') = A.pairing x x') ↔
      (adjoint hA hB f).comp f = AddMonoidHom.id A := by
  refine ⟨fun hf ↦ ?_, fun hf x x' ↦ ?_⟩
  · ext x; apply hA.injective; ext x'
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, pairing_adjoint_left, hf]
  · have hfx : adjoint hA hB f (f x) = x := DFunLike.congr_fun hf x
    rw [← pairing_adjoint_left hA hB f, hfx]

/-- An additive equivalence `e : A ≃+ B` between nondegenerate finite bilinear modules preserves
the pairing if and only if `e* = e⁻¹`. -/
theorem map_pairing_addEquiv_iff_adjoint_eq_symm (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (e : A ≃+ B) :
    (∀ x x', B.pairing (e x) (e x') = A.pairing x x') ↔
      adjoint hA hB e.toAddMonoidHom = e.symm.toAddMonoidHom := by
  rw [show (∀ x x', B.pairing (e x) (e x') = A.pairing x x') ↔
      (∀ x x', B.pairing (e.toAddMonoidHom x) (e.toAddMonoidHom x') = A.pairing x x') from Iff.rfl,
    map_pairing_iff_adjoint_comp_eq_id hA hB]
  refine ⟨fun h ↦ AddMonoidHom.ext fun y ↦ by simpa using DFunLike.congr_fun h (e.symm y),
    fun h ↦ AddMonoidHom.ext fun x ↦ ?_⟩
  rw [AddMonoidHom.comp_apply, h]; exact e.symm_apply_apply x

/-- The adjoint of the underlying additive homomorphism of an isometry is the inverse isometry. -/
@[simp]
theorem Isometry.adjoint_toAddMonoidHom (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (e : Isometry A B) :
    adjoint hA hB (e.toAddEquiv : A →+ B) = (e.symm.toAddEquiv : B →+ A) := by
  rw [e.symm_toAddEquiv]
  exact (map_pairing_addEquiv_iff_adjoint_eq_symm hA hB e.toAddEquiv).mp e.map_pairing

end Adjoint

/-! ## Finite indexed orthogonal sums -/

section Pi

variable {ι : Type v} [Fintype ι] (B : ι → FiniteBilinearModule.{u})

/-- The orthogonal sum `⨁ i, B i` of a finite indexed family of finite bilinear modules, with
carrier `∀ i, B i` and pairing given by summing the coordinate pairings. -/
abbrev pi : FiniteBilinearModule.{max u v} where
  carrier := ∀ i, B i
  pairing :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ i, (B i).pairing (x i) (y i)
          map_zero' := by simp
          map_add' := fun y z ↦ by
            simp only [Pi.add_apply, pairing_add_right, Finset.sum_add_distrib] }
      map_zero' := by
        ext y
        simp only [Pi.zero_apply, pairing_zero_left, Finset.sum_const_zero]
        rfl
      map_add' := fun x y ↦ by
        ext z
        simp only [Pi.add_apply, pairing_add_left, Finset.sum_add_distrib]
        rfl }
  pairing_comm x y := Finset.sum_congr rfl fun i _ ↦ (B i).pairing_comm (x i) (y i)

/-- The pairing of an indexed orthogonal sum is the sum of the coordinate pairings. -/
theorem pi_pairing (x y : pi B) :
    (pi B).pairing x y = ∑ i, (B i).pairing (x i) (y i) := rfl

/-- The orthogonal complement of a product subgroup `AddSubgroup.pi Set.univ H` in an indexed
orthogonal sum is the product of the coordinate orthogonal complements. -/
@[simp]
theorem orthogonalComplement_pi (H : ∀ i, AddSubgroup (B i)) :
    (pi B).orthogonalComplement (AddSubgroup.pi Set.univ H) =
      AddSubgroup.pi Set.univ fun i ↦ (B i).orthogonalComplement (H i) := by
  classical
  ext x
  rw [(pi B).mem_orthogonalComplement_iff, AddSubgroup.mem_pi]
  simp_rw [Set.mem_univ, forall_true_left, mem_orthogonalComplement_iff]
  constructor
  · intro hx i z hz
    have hxz := hx (Pi.single i z)
      ((AddSubgroup.single_mem_pi (I := Set.univ) (H := H) i z).mpr fun _ ↦ hz)
    rwa [pi_pairing, Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, pairing_zero_right]) (by simp),
      Pi.single_eq_same] at hxz
  · intro hx y hy
    rw [AddSubgroup.mem_pi] at hy
    rw [pi_pairing]
    exact Finset.sum_eq_zero fun i _ ↦ hx i (y i) (hy i (Set.mem_univ i))

/-- The radical of an indexed orthogonal sum is the product of the coordinate radicals. -/
@[simp]
theorem radical_pi :
    (pi B).radical = AddSubgroup.pi Set.univ fun i ↦ (B i).radical := by
  rw [← (pi B).orthogonalComplement_top, ← AddSubgroup.pi_top Set.univ, orthogonalComplement_pi]
  simp_rw [orthogonalComplement_top]

/-- An indexed orthogonal sum of finite bilinear modules is nondegenerate if and only if every
summand is nondegenerate. -/
@[simp]
theorem isNondegenerate_pi_iff :
    (pi B).IsNondegenerate ↔ ∀ i, (B i).IsNondegenerate := by
  simp_rw [isNondegenerate_iff_radical_eq_bot]
  rw [radical_pi, AddSubgroup.pi_eq_bot_iff]

/-- A product subgroup in an indexed orthogonal sum is bilinearly isotropic if and only if each
coordinate subgroup is isotropic. -/
@[simp]
theorem isIsotropic_pi_iff (H : ∀ i, AddSubgroup (B i)) :
    (pi B).IsIsotropic (AddSubgroup.pi Set.univ H) ↔ ∀ i, (B i).IsIsotropic (H i) := by
  simp_rw [isIsotropic_iff_le_orthogonalComplement]
  rw [orthogonalComplement_pi]
  constructor
  · intro h i z hz
    classical
    have hp := h ((AddSubgroup.single_mem_pi (I := Set.univ) (H := H) i z).mpr fun _ ↦ hz)
    rw [AddSubgroup.single_mem_pi] at hp
    exact hp (Set.mem_univ i)
  · intro h x hx
    rw [AddSubgroup.mem_pi] at hx ⊢
    exact fun i hi ↦ h i (hx i hi)

/-- A product subgroup in an indexed orthogonal sum is Lagrangian if and only if each coordinate
subgroup is Lagrangian. -/
@[simp]
theorem isLagrangian_pi_iff (H : ∀ i, AddSubgroup (B i)) :
    (pi B).IsLagrangian (AddSubgroup.pi Set.univ H) ↔ ∀ i, (B i).IsLagrangian (H i) := by
  simp_rw [isLagrangian_def]; rw [orthogonalComplement_pi]
  refine ⟨fun h i ↦ ?_, fun h ↦ congrArg (AddSubgroup.pi Set.univ) (funext h)⟩
  classical
  ext z
  have hsingle : Pi.single i z ∈ AddSubgroup.pi Set.univ H ↔
      Pi.single i z ∈ AddSubgroup.pi Set.univ fun j ↦ (B j).orthogonalComplement (H j) := by rw [h]
  simpa only [AddSubgroup.single_mem_pi, Set.mem_univ, forall_true_left] using hsingle

variable {B} in
/-- Coordinatewise family of isometries packaged as an isometry between indexed orthogonal sums. -/
def Isometry.pi {B' : ι → FiniteBilinearModule.{w}} (e : ∀ i, Isometry (B i) (B' i)) :
    Isometry (pi B) (pi B') where
  toAddEquiv := AddEquiv.piCongrRight fun i ↦ (e i).toAddEquiv
  map_pairing' x y := by
    rw [pi_pairing, pi_pairing]
    exact Finset.sum_congr rfl fun i _ ↦ (e i).map_pairing (x i) (y i)

/-- Coordinatewise evaluation of `Isometry.pi e`. -/
@[simp]
theorem Isometry.pi_apply {B : ι → FiniteBilinearModule.{u}} {B' : ι → FiniteBilinearModule.{w}}
    (e : ∀ i, Isometry (B i) (B' i)) (x : FiniteBilinearModule.pi B) (i : ι) :
    Isometry.pi e x i = e i (x i) := rfl

end Pi

/-! ## Integer scalar twists of finite bilinear modules -/

section Twist

/-- For `k : ℤ` and a finite bilinear module `A`, the `k`-twisted finite bilinear module
`A.twist k` has carrier `A` and scaled pairing `(x, y) ↦ k • A.pairing x y`. -/
@[reducible]
def twist (A : FiniteBilinearModule.{u}) (k : ℤ) : FiniteBilinearModule.{u} where
  carrier := A
  pairing := k • A.pairing
  pairing_comm x y := by
    change k • A.pairing x y = k • A.pairing y x
    rw [A.pairing_comm]

/-- Explicit pairing formula for `FiniteBilinearModule.twist`. -/
theorem twist_pairing (A : FiniteBilinearModule.{u}) (k : ℤ) (x y : A) :
    (A.twist k).pairing x y = k • A.pairing x y := rfl

/-- Twisting a finite bilinear module by `1` recovers the original module. -/
@[simp]
theorem twist_one (A : FiniteBilinearModule.{u}) :
    A.twist 1 = A := by
  cases A; exact eq_finiteBilinearModule_of_pairing_eq (one_smul ℤ _)

/-- Twisting a finite bilinear module by `-1` recovers the negated module `A.neg`. -/
@[simp]
theorem twist_neg_one (A : FiniteBilinearModule.{u}) :
    A.twist (-1) = A.neg := by
  cases A; exact eq_finiteBilinearModule_of_pairing_eq (neg_one_zsmul _)

/-- Twisting by a product `j * k` agrees with twisting successively by `k` and `j`. -/
@[simp]
theorem twist_mul (A : FiniteBilinearModule.{u}) (j k : ℤ) :
    A.twist (j * k) = (A.twist k).twist j := by
  cases A; exact eq_finiteBilinearModule_of_pairing_eq (mul_smul j k _)

/-- In a nondegenerate finite bilinear module `A`, the radical of the `k`-twisted module
`A.twist k` is the `k`-torsion subgroup `ker (k • ·)`. -/
theorem IsNondegenerate.radical_twist {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate)
    (k : ℤ) :
    (A.twist k).radical = (zsmulAddGroupHom (α := A) k).ker := by
  ext x
  rw [(A.twist k).mem_radical_iff, AddMonoidHom.mem_ker, zsmulAddGroupHom_apply]
  refine ⟨fun hx ↦ hA.eq_zero_of_forall_pairing_eq_zero fun y ↦ ?_,
    fun hx y ↦ ?_⟩
  · rw [A.pairing_comm, map_zsmul, A.pairing_comm]
    exact hx y
  · rw [twist_pairing, ← A.pairing_comm y x, ← map_zsmul, A.pairing_comm y (k • x), hx,
      A.pairing_zero_left]

/-- For a nondegenerate finite bilinear module `A`, the `k`-twist `A.twist k` is nondegenerate if
and only if scalar multiplication by `k` is bijective on `A`. -/
theorem IsNondegenerate.isNondegenerate_twist_iff {A : FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) (k : ℤ) :
    (A.twist k).IsNondegenerate ↔ Function.Bijective (zsmulAddGroupHom (α := A) k) := by
  rw [(A.twist k).isNondegenerate_iff_radical_eq_bot, hA.radical_twist k,
    AddMonoidHom.ker_eq_bot_iff, Finite.injective_iff_bijective]

/-- If `A` is nondegenerate and `k` is coprime to `|A|`, then `A.twist k` is nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_twist_of_isCoprime {A : FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) {k : ℤ} (hk : IsCoprime k (Nat.card A : ℤ)) :
    (A.twist k).IsNondegenerate := by
  rw [hA.isNondegenerate_twist_iff k, ← Finite.injective_iff_bijective,
    ← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  exact AddSubgroup.mem_bot.mpr <|
    eq_zero_of_zsmul_eq_zero_of_isCoprime hk (AddMonoidHom.mem_ker.mp hx)

/-- Positive non-vacuity witness on `zmodStandard 3`: twisting by `2` preserves nondegeneracy. -/
theorem isNondegenerate_zmodStandard_three_twist_two :
    ((zmodStandard 3).twist 2).IsNondegenerate := by
  refine (isNondegenerate_zmodStandard 3).isNondegenerate_twist_of_isCoprime ?_
  rw [Nat.card_zmod]; decide

/-- Negative non-vacuity witness on `zmodStandard 3`: twisting by `3` produces a degenerate
module. -/
theorem not_isNondegenerate_zmodStandard_three_twist_three :
    ¬ ((zmodStandard 3).twist 3).IsNondegenerate := by
  rw [(isNondegenerate_zmodStandard 3).isNondegenerate_twist_iff 3]
  intro hbij
  have h10 : zsmulAddGroupHom (α := ZMod 3) 3 (1 : ZMod 3) =
      zsmulAddGroupHom (α := ZMod 3) 3 (0 : ZMod 3) := by decide
  exact one_ne_zero (hbij.1 h10)

end Twist

end FiniteBilinearModule

namespace FiniteQuadraticModule

/-! ## Compatibility of indexed orthogonal sums and integer twists of finite quadratic modules -/

section PiAndTwist

private theorem eq_of_pairing_and_quadratic_eq {C : Type u} [AddCommGroup C] [Finite C]
    {p₁ p₂ : C →+ CharacterModule C} {hc₁ : ∀ x y, p₁ x y = p₁ y x}
    {hc₂ : ∀ x y, p₂ x y = p₂ y x}
    {q₁ q₂ : QuadraticMap ℤ C (AddCircle (1 : ℚ))}
    {hp₁ : ∀ x y, QuadraticMap.polar q₁ x y = p₁ x y}
    {hp₂ : ∀ x y, QuadraticMap.polar q₂ x y = p₂ x y}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    ({ toFiniteBilinearModule := { carrier := C, pairing := p₁, pairing_comm := hc₁ }
       quadratic := q₁
       polar_eq_pairing' := hp₁ } : FiniteQuadraticModule) =
      { toFiniteBilinearModule := { carrier := C, pairing := p₂, pairing_comm := hc₂ }
        quadratic := q₂
        polar_eq_pairing' := hp₂ } := by
  subst hp; subst hq; rfl

/-- Taking the polar bilinear module commutes with finite indexed orthogonal sums `pi`. -/
theorem pi_toFiniteBilinearModule {ι : Type v} [Fintype ι] (A : ι → FiniteQuadraticModule.{u}) :
    (pi A).toFiniteBilinearModule =
      FiniteBilinearModule.pi fun i ↦ (A i).toFiniteBilinearModule := by
  refine eq_finiteBilinearModule_of_pairing_eq ?_
  ext x y
  exact pi_pairing A x y

/-- For `k : ℤ` and a finite quadratic module `A`, the `k`-twisted finite quadratic module
`A.twist k` has carrier `A`, polar bilinear module `A.toFiniteBilinearModule.twist k`, and scaled
quadratic map `k • A.quadratic`. -/
def twist (A : FiniteQuadraticModule.{u}) (k : ℤ) : FiniteQuadraticModule.{u} where
  toFiniteBilinearModule := A.toFiniteBilinearModule.twist k
  quadratic := k • A.quadratic
  polar_eq_pairing' x y := by
    rw [FiniteBilinearModule.twist_pairing, ← A.polar_eq_pairing]
    exact QuadraticMap.polar_smul A.quadratic k x y

/-- Pointwise quadratic value of the `k`-twisted module `A.twist k`. -/
@[simp]
theorem twist_quadratic (A : FiniteQuadraticModule.{u}) (k : ℤ) (x : A) :
    (A.twist k).quadratic x = k • A.quadratic x := rfl

/-- Pointwise polar pairing of the `k`-twisted module `A.twist k`. -/
@[simp]
theorem twist_pairing (A : FiniteQuadraticModule.{u}) (k : ℤ) (x y : A) :
    (A.twist k).toFiniteBilinearModule.pairing x y = k • A.toFiniteBilinearModule.pairing x y := rfl

/-- Taking the polar bilinear module commutes with integer twisting. -/
theorem twist_toFiniteBilinearModule (A : FiniteQuadraticModule.{u}) (k : ℤ) :
    (A.twist k).toFiniteBilinearModule = A.toFiniteBilinearModule.twist k := rfl

/-- Twisting a finite quadratic module by `1` recovers the original module. -/
@[simp]
theorem twist_one (A : FiniteQuadraticModule.{u}) :
    A.twist 1 = A := by
  rcases A with ⟨⟨C, p, hc⟩, q, hp⟩
  exact eq_of_pairing_and_quadratic_eq (one_smul ℤ p) (one_smul ℤ q)

/-- Twisting a finite quadratic module by `-1` recovers the negated module `A.neg`. -/
@[simp]
theorem twist_neg_one (A : FiniteQuadraticModule.{u}) :
    A.twist (-1) = A.neg := by
  rcases A with ⟨⟨C, p, hc⟩, q, hp⟩
  exact eq_of_pairing_and_quadratic_eq (neg_one_zsmul p) (neg_one_zsmul q)

/-- Twisting a finite quadratic module by `j * k` agrees with twisting successively by `k` and
`j`. -/
@[simp]
theorem twist_mul (A : FiniteQuadraticModule.{u}) (j k : ℤ) :
    A.twist (j * k) = (A.twist k).twist j := by
  rcases A with ⟨⟨C, p, hc⟩, q, hp⟩
  exact eq_of_pairing_and_quadratic_eq (mul_smul j k p) (mul_smul j k q)

/-- When `u : ℤ` is coprime to `|A|`, scalar multiplication `x ↦ u • x` defines a quadratic
isometry `Isometry (A.twist (u ^ 2)) A`. -/
noncomputable def twistSqIsometry (A : FiniteQuadraticModule.{u}) {u : ℤ}
    (hu : IsCoprime u (Nat.card A : ℤ)) :
    Isometry (A.twist (u ^ 2)) A where
  toLinearEquiv := LinearEquiv.ofBijective (u • LinearMap.id : A →ₗ[ℤ] A) <| by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    have hsub : u • (x - y) = 0 := by
      simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_sub, sub_eq_zero] using hxy
    exact sub_eq_zero.mp (eq_zero_of_zsmul_eq_zero_of_isCoprime hu hsub)
  map_app' (x : A) := by
    change A.quadratic (u • x) = (u ^ 2) • A.quadratic x
    rw [QuadraticMap.map_smul, pow_two, mul_smul]

/-- Forward action of `twistSqIsometry A hu` on `x : A` is `u • x`. -/
@[simp]
theorem twistSqIsometry_apply (A : FiniteQuadraticModule.{u}) {u : ℤ}
    (hu : IsCoprime u (Nat.card A : ℤ)) (x : A) :
    twistSqIsometry A hu x = u • x := rfl

/-- For any `n : ℕ`, the Gauss sum of the `(n : ℤ)`-twisted finite quadratic module `A.twist n`
equals the `n`-scaled Gauss sum `A.scaledGaussSum n`. -/
@[simp]
theorem gaussSum_twist_natCast (A : FiniteQuadraticModule.{u}) (n : ℕ) :
    (A.twist (n : ℤ)).gaussSum = A.scaledGaussSum n := by
  obtain ⟨_⟩ := nonempty_fintype A
  let : Fintype (A.twist (n : ℤ)) := ‹Fintype A›
  rw [gaussSum_eq_sum, scaledGaussSum_eq_sum]
  refine Finset.sum_congr rfl fun (a : A) _ ↦ ?_
  rw [twist_quadratic, natCast_zsmul]

end PiAndTwist

end FiniteQuadraticModule

end TauCeti
