module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.Group.Conj
public import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import TauCeti.RepresentationTheory.CharacterTable.Automorphism

/-!
# Automorphism-Group Supercharacter Theories and Superclass Arithmetic

Let `G` be a finite group and let `H : Subgroup (MulAut G)` be a subgroup of the automorphism group
of `G`. Every automorphism `φ : MulAut G` acts on the conjugacy classes `ConjClasses G` via
`φ • ConjClasses.mk g = ConjClasses.mk (φ g)` (`TauCeti.instMulActionMulAutConjClasses`), and
simultaneously acts on the irreducible complex characters `TauCeti.irreducibleCharacters ℂ G` via
`(φ • χ)(g) = χ(φ⁻¹ g)` (`TauCeti.instMulActionMulAutIrreducibleCharacters`), transported to the
index set `Fin (Nat.card (ConjClasses G))` via `TauCeti.finEquivIrreducibleCharacters ℂ G`
(`mulAutIrrEquiv`, packaged as `mulAutIrrPerm`).

By upstream Brauer's permutation lemma and orbit equality
(`TauCeti.natCard_orbits_irreducibleCharacters_eq_natCard_orbits_conjClasses`), `H` has equally
many orbits on irreducible complex characters and on conjugacy classes, so taking the `H`-orbits on
irreducible characters (`autSupercharBlocks H`) and the unions of `H`-orbits of conjugacy classes
in `G` (`autSuperclasses H`) produces a supercharacter theory `SupercharacterTheory.ofSubgroupAut H`
of `G`.

For any supercharacter theory `𝒯` of `G`, each superclass `K ∈ 𝒯.superclasses` determines a
central superclass sum `𝒯.superclassSum k K = ∑ g ∈ K, g` in the group algebra `k[G]`
(`SupercharacterTheory.superclassSum_mem_center`). When `𝒯 = ofSubgroupAut H`, the factorization
count `superclassFactorCount I J z = |{(x, y) ∈ I × J | x * y = z}|` is independent of `z ∈ K`,
defining the superclass structure constants `autSuperclassConst` that govern multiplication in the
superclass algebra (`superclassSum_mul_ofSubgroupAut`). Every irreducible character in a block `X`
evaluates identically on each superclass sum, with central character value
$$w_{J, X} = \frac{|J|\,\sigma_X(J)}{\|X\|_2^2}$$
(`centralCharacter_superclassSum_ofSubgroupAut`). Consequently, the superclass multiplication
matrices `M_I = (a_{I, J, K})_{J, K}` (`autSuperclassMatrix`) are simultaneously diagonalized by
the invertible matrix `W = (w_{J, X})_{J, X}` (`autEigenMatrix`): `M_I * W = W * D_I`
(`autSuperclassMatrix_mul_autEigenMatrix`) and hence commute pairwise
(`autSuperclassMatrix_commute`).

A concrete witness on `Equiv.Perm (Fin 3)` verifies that for non-abelian groups with a
2-dimensional irreducible character, the denominator `‖X‖₂² = 4` strictly differs from the degree
sum `d(X) = 2` (`exists_supercharNormSq_ne_supercharDegreeSum_permThree`).

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `mulAutIrrEquiv`, `mulAutIrrPerm`: the contragredient precomposition action of `MulAut G` on
  `Fin (Nat.card (ConjClasses G))`, preserving character degrees and equivariant with the
  `MulAut G`-action on `ConjClasses G`.
* `autSupercharBlocks`, `autSuperclasses`, `SupercharacterTheory.ofSubgroupAut`: the
  automorphism-group supercharacter theory associated to any `H : Subgroup (MulAut G)`, with
  membership characterizations and the commutative-group specialization
  `same_autSuperclass_iff_of_comm`.
* `SupercharacterTheory.superclassSum`, `SupercharacterTheory.superclassSum_mem_center`,
  `superclassFactorCount`: central superclass sums in `MonoidAlgebra k G` and factorization counts.
* `superclassFactorCount_eq_of_mem`, `autSuperclassConst`, `superclassSum_mul_ofSubgroupAut`:
  representative independence of factorization counts and superclass algebra multiplication for
  `ofSubgroupAut H`.
* `autSuperclassMatrix`, `autEigenMatrix`, `autDiagMatrix`, `autEigenMatrix_eq_of_all_degree_one`,
  `centralCharacter_superclassSum_ofSubgroupAut`, `exists_mul_autEigenMatrix_eq_one`,
  `exists_autEigenMatrix_mul_eq_one`, `autSuperclassMatrix_mul_autEigenMatrix`,
  `autSuperclassMatrix_commute`: simultaneous diagonalization and commutativity of superclass
  multiplication matrices.
* `SupercharacterTheory.ofSubgroupAut_bot`,
  `exists_supercharNormSq_ne_supercharDegreeSum_permThree`, `autEigenMatrixDegSum`,
  `autDiagMatrixDegSum`, `autSuperclassMatrix_mul_autEigenMatrixDegSum_ne_permThree`:
  identification of the trivial subgroup theory with `minimal G` and non-abelian degree-squared
  sharpness counterexamples on `S₃`.

## References

* P. Diaconis and I. M. Isaacs, *Supercharacters and superclasses for algebra groups*, Trans. Amer.
  Math. Soc. **360** (2008), 2359--2392.
* A. O. F. Hendrickson, *Supercharacter theory constructions corresponding to Schur ring products*,
  Comm. Algebra **40** (2012), 4420--4438.
* I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976.
-/

public section

open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

open scoped Matrix

section IrreducibleAction

variable {G : Type*} [Group G] [Finite G]

/-- The bijection on irreducible complex character indices induced by `φ : MulAut G`, sending `i`
to the unique index `j` with `χ_j(g) = χ_i(φ⁻¹ g)`, obtained by transporting the upstream
`TauCeti.instMulActionMulAutIrreducibleCharacters` action along
`TauCeti.finEquivIrreducibleCharacters ℂ G`. -/
noncomputable def mulAutIrrEquiv (φ : MulAut G) :
    Fin (Nat.card (ConjClasses G)) ≃ Fin (Nat.card (ConjClasses G)) :=
  ((finEquivIrreducibleCharacters ℂ G).trans
    (MulAction.toPermHom (MulAut G) ↑(irreducibleCharacters ℂ G) φ)).trans
    (finEquivIrreducibleCharacters ℂ G).symm

/-- The irreducible character `mulAutIrrEquiv φ i` evaluates at `g` as `χ_i(φ⁻¹ g)`. -/
@[simp]
theorem irreducibleCharacter_mulAutIrrEquiv (φ : MulAut G)
    (i : Fin (Nat.card (ConjClasses G))) (g : G) :
    irreducibleCharacter ℂ (mulAutIrrEquiv φ i) g = irreducibleCharacter ℂ i (φ⁻¹ g) := by
  have h := congrFun (congrArg Subtype.val
    ((finEquivIrreducibleCharacters ℂ G).apply_symm_apply
      (φ • finEquivIrreducibleCharacters ℂ G i))) g
  rw [coe_finEquivIrreducibleCharacters_apply, MulAut.smul_irreducibleCharacters_apply,
    coe_finEquivIrreducibleCharacters_apply] at h
  exact h

/-- The inverse bijection `(mulAutIrrEquiv φ).symm i` evaluates at `g` as `χ_i(φ g)`. -/
@[simp]
theorem irreducibleCharacter_mulAutIrrEquiv_symm (φ : MulAut G)
    (i : Fin (Nat.card (ConjClasses G))) (g : G) :
    irreducibleCharacter ℂ ((mulAutIrrEquiv φ).symm i) g = irreducibleCharacter ℂ i (φ g) := by
  have h := congrFun (congrArg Subtype.val
    ((finEquivIrreducibleCharacters ℂ G).apply_symm_apply
      (φ⁻¹ • finEquivIrreducibleCharacters ℂ G i))) g
  rw [coe_finEquivIrreducibleCharacters_apply, MulAut.smul_irreducibleCharacters_apply,
    coe_finEquivIrreducibleCharacters_apply, inv_inv] at h
  exact h

/-- Twisting an irreducible character by an automorphism preserves its degree. -/
@[simp]
theorem characterDegree_mulAutIrrEquiv (φ : MulAut G) (i : Fin (Nat.card (ConjClasses G))) :
    characterDegree ℂ (mulAutIrrEquiv φ i) = characterDegree ℂ i := by
  have h1 : (characterDegree ℂ (mulAutIrrEquiv φ i) : ℂ) = (characterDegree ℂ i : ℂ) := by
    rw [← irreducibleCharacter_one ℂ (mulAutIrrEquiv φ i), irreducibleCharacter_mulAutIrrEquiv,
      map_one, irreducibleCharacter_one]
  exact Nat.cast_injective h1

/-- Character-table equivariance under `MulAut G`:
`characterTable ℂ G (mulAutIrrEquiv φ i) (φ • C) = characterTable ℂ G i C`. -/
@[simp]
theorem characterTable_mulAutIrrEquiv_smul (φ : MulAut G)
    (i : Fin (Nat.card (ConjClasses G))) (C : ConjClasses G) :
    characterTable ℂ G (mulAutIrrEquiv φ i) (φ • C) =
      characterTable ℂ G i C := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [MulAut.smul_conjClasses_mk, characterTable_apply, characterTable_apply,
    irreducibleCharacter_mulAutIrrEquiv, show φ⁻¹ (φ g) = g from φ.symm_apply_apply g]

/-- The identity automorphism acts as the identity bijection on irreducible character indices. -/
@[simp]
theorem mulAutIrrEquiv_one :
    mulAutIrrEquiv (G := G) (1 : MulAut G) = Equiv.refl _ := by
  ext i
  simp [mulAutIrrEquiv]

/-- Composition law for `mulAutIrrEquiv`. -/
@[simp]
theorem mulAutIrrEquiv_mul (φ ψ : MulAut G) :
    mulAutIrrEquiv (φ * ψ) = (mulAutIrrEquiv ψ).trans (mulAutIrrEquiv φ) := by
  ext i
  simp [mulAutIrrEquiv, mul_smul]

/-- Inversion law for `mulAutIrrEquiv`. -/
@[simp]
theorem mulAutIrrEquiv_inv (φ : MulAut G) :
    mulAutIrrEquiv φ⁻¹ = (mulAutIrrEquiv φ).symm := by
  ext i
  simp [mulAutIrrEquiv]

/-- The group homomorphism `MulAut G →* Equiv.Perm (Fin (Nat.card (ConjClasses G)))` giving the
left action of automorphisms on irreducible complex characters. -/
noncomputable def mulAutIrrPerm :
    MulAut G →* Equiv.Perm (Fin (Nat.card (ConjClasses G))) where
  toFun := mulAutIrrEquiv
  map_one' := mulAutIrrEquiv_one
  map_mul' φ ψ := by
    ext i
    simp [Equiv.Perm.mul_apply, mulAutIrrEquiv, mul_smul]

/-- `mulAutIrrPerm φ` evaluates as `mulAutIrrEquiv φ`. -/
@[simp]
theorem mulAutIrrPerm_apply (φ : MulAut G) (i : Fin (Nat.card (ConjClasses G))) :
    mulAutIrrPerm φ i = mulAutIrrEquiv φ i :=
  (rfl)

end IrreducibleAction

section AutomorphismSupercharacterTheory

variable {G : Type*} [Group G] [Finite G]

/-- The set of `H`-orbits on irreducible complex character indices
`Fin (Nat.card (ConjClasses G))`. -/
def autSupercharBlocks (H : Subgroup (MulAut G)) :
    Set (Set (Fin (Nat.card (ConjClasses G)))) :=
  Set.range fun i : Fin (Nat.card (ConjClasses G)) ↦
    {j | ∃ φ ∈ H, mulAutIrrPerm φ i = j}

/-- The set of `H`-superclasses of `G`: equivalence classes of `g ~ g' ↔ ∃ φ ∈ H, IsConj (φ g) g'`,
equivalently unions of `H`-orbits of conjugacy classes in `G`. -/
def autSuperclasses (H : Subgroup (MulAut G)) : Set (Set G) :=
  Set.range fun g : G ↦ {g' | ∃ φ ∈ H, IsConj (φ g) g'}

private def autBlockSetoid (H : Subgroup (MulAut G)) :
    Setoid (Fin (Nat.card (ConjClasses G))) where
  r i j := ∃ φ ∈ H, mulAutIrrPerm φ i = j
  iseqv :=
    { refl := fun i ↦ ⟨1, H.one_mem, by simp⟩
      symm := fun {i j} ⟨φ, hφ, h⟩ ↦ ⟨φ⁻¹, H.inv_mem hφ, by
        rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]⟩
      trans := fun {i j k} ⟨φ, hφ, h1⟩ ⟨ψ, hψ, h2⟩ ↦ ⟨ψ * φ, H.mul_mem hψ hφ, by
        rw [map_mul, Equiv.Perm.mul_apply, h1, h2]⟩ }

private def autClassSetoid (H : Subgroup (MulAut G)) : Setoid G where
  r g g' := ∃ φ ∈ H, IsConj (φ g) g'
  iseqv :=
    { refl := fun g ↦ ⟨1, H.one_mem, IsConj.refl g⟩
      symm := fun {g g'} ⟨φ, hφ, hconj⟩ ↦ ⟨φ⁻¹, H.inv_mem hφ, by
        have h := φ⁻¹.toMonoidHom.map_isConj hconj.symm
        simpa [MulAut.inv_apply_self] using h⟩
      trans := fun {g₁ g₂ g₃} ⟨φ, hφ, h1⟩ ⟨ψ, hψ, h2⟩ ↦ ⟨ψ * φ, H.mul_mem hψ hφ,
        (ψ.toMonoidHom.map_isConj h1).trans h2⟩ }

/-- Membership characterization for `autSupercharBlocks`. -/
theorem mem_autSupercharBlocks_iff (H : Subgroup (MulAut G))
    {X : Set (Fin (Nat.card (ConjClasses G)))} :
    X ∈ autSupercharBlocks H ↔ ∃ i, X = {j | ∃ φ ∈ H, mulAutIrrPerm φ i = j} :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

omit [Finite G] in
/-- Membership characterization for `autSuperclasses`. -/
theorem mem_autSuperclasses_iff (H : Subgroup (MulAut G)) {K : Set G} :
    K ∈ autSuperclasses H ↔ ∃ g, K = {g' | ∃ φ ∈ H, IsConj (φ g) g'} :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩

/-- Two irreducible character indices lie in the same block of `autSupercharBlocks H` if and only
if some `φ ∈ H` sends one to the other. -/
theorem same_autSupercharBlock_iff (H : Subgroup (MulAut G))
    {i j : Fin (Nat.card (ConjClasses G))} :
    (∃ X ∈ autSupercharBlocks H, i ∈ X ∧ j ∈ X) ↔ ∃ φ ∈ H, mulAutIrrPerm φ i = j := by
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩⟩
    exact ⟨ψ * φ⁻¹, H.mul_mem hψ (H.inv_mem hφ), by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨{k | ∃ ψ ∈ H, mulAutIrrPerm ψ i = k}, ⟨i, rfl⟩, ⟨1, H.one_mem, by simp⟩, ⟨φ, hφ, rfl⟩⟩

omit [Finite G] in
/-- Two group elements lie in the same superclass of `autSuperclasses H` if and only if some
`φ ∈ H` maps one to a conjugate of the other. -/
theorem same_autSuperclass_iff (H : Subgroup (MulAut G)) {g g' : G} :
    (∃ K ∈ autSuperclasses H, g ∈ K ∧ g' ∈ K) ↔ ∃ φ ∈ H, IsConj (φ g) g' := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hg, hg'⟩
    exact (autClassSetoid H).trans ((autClassSetoid H).symm hg) hg'
  · intro h
    exact ⟨{y | ∃ φ ∈ H, IsConj (φ g) y}, ⟨g, rfl⟩, (autClassSetoid H).refl g, h⟩

/-- In a commutative finite group, two elements lie in the same `H`-superclass if and only if
some `φ ∈ H` maps one directly to the other. -/
theorem same_autSuperclass_iff_of_comm {A : Type*} [CommGroup A]
    (H : Subgroup (MulAut A)) {g g' : A} :
    (∃ K ∈ autSuperclasses H, g ∈ K ∧ g' ∈ K) ↔ ∃ φ ∈ H, φ g = g' := by
  rw [same_autSuperclass_iff]
  simp [isConj_iff_eq]

private theorem isPartition_autSupercharBlocks (H : Subgroup (MulAut G)) :
    Setoid.IsPartition (autSupercharBlocks H) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rintro ⟨i, hi⟩
    dsimp only at hi
    have hmem : i ∈ {j | ∃ φ ∈ H, mulAutIrrPerm φ i = j} := ⟨1, H.one_mem, by simp⟩
    rw [hi] at hmem
    exact hmem
  · refine ⟨{j | ∃ φ ∈ H, mulAutIrrPerm φ i = j}, ⟨⟨i, rfl⟩, ⟨1, H.one_mem, by simp⟩⟩, ?_⟩
    rintro _ ⟨⟨k, rfl⟩, hik⟩
    ext j
    exact ⟨fun hkj ↦ (autBlockSetoid H).trans ((autBlockSetoid H).symm hik) hkj,
      fun hij ↦ (autBlockSetoid H).trans hik hij⟩

omit [Finite G] in
private theorem isPartition_autSuperclasses (H : Subgroup (MulAut G)) :
    Setoid.IsPartition (autSuperclasses H) := by
  refine ⟨?_, fun g ↦ ?_⟩
  · rintro ⟨g, hg⟩
    dsimp only at hg
    have hmem : g ∈ {g' | ∃ φ ∈ H, IsConj (φ g) g'} := ⟨1, H.one_mem, IsConj.refl g⟩
    rw [hg] at hmem
    exact hmem
  · refine ⟨{g' | ∃ φ ∈ H, IsConj (φ g) g'}, ⟨⟨g, rfl⟩, ⟨1, H.one_mem, IsConj.refl g⟩⟩, ?_⟩
    rintro _ ⟨⟨x, rfl⟩, hgx⟩
    ext y
    exact ⟨fun hxy ↦ (autClassSetoid H).trans ((autClassSetoid H).symm hgx) hxy,
      fun hgy ↦ (autClassSetoid H).trans hgx hgy⟩

/-- **The automorphism-group supercharacter theory** `SupercharacterTheory.ofSubgroupAut H`
associated to any subgroup `H : Subgroup (MulAut G)`: its supercharacter blocks are the `H`-orbits
on irreducible characters and its superclasses are the unions of `H`-orbits of conjugacy classes. -/
noncomputable def SupercharacterTheory.ofSubgroupAut (H : Subgroup (MulAut G)) :
    SupercharacterTheory G where
  supercharBlocks := autSupercharBlocks H
  superclasses := autSuperclasses H
  isPartition_supercharBlocks := isPartition_autSupercharBlocks H
  isPartition_superclasses := isPartition_autSuperclasses H
  singleton_one_mem_superclasses := by
    refine ⟨1, ?_⟩
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, map_one]
    exact ⟨fun ⟨_, _, h⟩ ↦ isConj_one_right.mp h,
      fun h ↦ ⟨1, H.one_mem, h.symm ▸ IsConj.refl (1 : G)⟩⟩
  card_supercharBlocks_eq_card_superclasses := by
    let e := finEquivIrreducibleCharacters ℂ G
    have hsmul : ∀ (φ : MulAut G) (χ : ↑(irreducibleCharacters ℂ G)),
        mulAutIrrPerm φ (e.symm χ) = e.symm (φ • χ) := fun φ χ ↦ by
      simp [e, mulAutIrrPerm_apply, mulAutIrrEquiv]
    have he1 : MulAction.orbitRel.Quotient H ↑(irreducibleCharacters ℂ G) ≃
        autSupercharBlocks H :=
      Equiv.ofBijective
        (Quotient.lift
          (fun χ ↦ ⟨{j | ∃ φ ∈ H, mulAutIrrPerm φ (e.symm χ) = j}, ⟨e.symm χ, rfl⟩⟩)
          fun χ₁ χ₂ hχ ↦ by
            obtain ⟨⟨φ, hφ⟩, hφχ⟩ := hχ
            have hji : mulAutIrrPerm φ (e.symm χ₂) = e.symm χ₁ := by
              rw [hsmul]
              exact congrArg e.symm hφχ
            apply Subtype.ext
            ext k
            constructor
            · rintro ⟨ψ, hψ, rfl⟩
              exact ⟨ψ * φ, H.mul_mem hψ hφ, by rw [map_mul, Equiv.Perm.mul_apply, hji]⟩
            · rintro ⟨ψ, hψ, rfl⟩
              exact ⟨ψ * φ⁻¹, H.mul_mem hψ (H.inv_mem hφ), by
                rw [← hji, ← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel,
                  mul_one]⟩)
        ⟨by
          intro q₁ q₂ hq
          obtain ⟨χ₁, rfl⟩ := Quotient.exists_rep q₁
          obtain ⟨χ₂, rfl⟩ := Quotient.exists_rep q₂
          have hmem : e.symm χ₁ ∈ {j | ∃ φ ∈ H, mulAutIrrPerm φ (e.symm χ₂) = j} := by
            have hval : {j | ∃ φ ∈ H, mulAutIrrPerm φ (e.symm χ₁) = j} =
                {j | ∃ φ ∈ H, mulAutIrrPerm φ (e.symm χ₂) = j} := congrArg Subtype.val hq
            have hi₁ : e.symm χ₁ ∈ {j | ∃ φ ∈ H, mulAutIrrPerm φ (e.symm χ₁) = j} :=
              ⟨1, H.one_mem, by simp⟩
            rwa [hval] at hi₁
          obtain ⟨φ, hφ, hφeq⟩ := hmem
          rw [hsmul] at hφeq
          exact Quotient.sound ⟨⟨φ, hφ⟩, e.symm.injective hφeq⟩,
        by
          rintro ⟨_, ⟨i, rfl⟩⟩
          exact ⟨Quotient.mk _ (e i), by simp [e]⟩⟩
    have he2 : MulAction.orbitRel.Quotient H (ConjClasses G) ≃ autSuperclasses H :=
      Equiv.ofBijective
        (Quotient.lift
          (Quotient.lift (fun g ↦ ⟨{g' | ∃ φ ∈ H, IsConj (φ g) g'}, ⟨g, rfl⟩⟩) fun g₁ g₂ h12 ↦ by
            apply Subtype.ext
            ext y
            exact ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, (φ.toMonoidHom.map_isConj h12.symm).trans h⟩,
              fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, (φ.toMonoidHom.map_isConj h12).trans h⟩⟩)
          fun C₁ C₂ hC ↦ by
            obtain ⟨g₁, rfl⟩ := ConjClasses.exists_rep C₁
            obtain ⟨g₂, rfl⟩ := ConjClasses.exists_rep C₂
            obtain ⟨⟨φ, hφ⟩, hφeq⟩ := hC
            have hmk : ConjClasses.mk (φ g₂) = ConjClasses.mk g₁ := by
              have h' : φ • ConjClasses.mk g₂ = ConjClasses.mk g₁ := hφeq
              rwa [MulAut.smul_conjClasses_mk] at h'
            have hconj : IsConj (φ g₂) g₁ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            apply Subtype.ext
            ext y
            exact ⟨fun h1y ↦ (autClassSetoid H).trans ⟨φ, hφ, hconj⟩ h1y,
              fun h2y ↦ (autClassSetoid H).trans ((autClassSetoid H).symm ⟨φ, hφ, hconj⟩) h2y⟩)
        ⟨by
          intro q₁ q₂ hq
          obtain ⟨C₁, rfl⟩ := Quotient.exists_rep q₁
          obtain ⟨C₂, rfl⟩ := Quotient.exists_rep q₂
          obtain ⟨g₁, rfl⟩ := ConjClasses.exists_rep C₁
          obtain ⟨g₂, rfl⟩ := ConjClasses.exists_rep C₂
          have hmem : g₁ ∈ {g' | ∃ φ ∈ H, IsConj (φ g₂) g'} := by
            have hval : {g' | ∃ φ ∈ H, IsConj (φ g₁) g'} =
                {g' | ∃ φ ∈ H, IsConj (φ g₂) g'} := congrArg Subtype.val hq
            have hg₁ : g₁ ∈ {g' | ∃ φ ∈ H, IsConj (φ g₁) g'} := ⟨1, H.one_mem, IsConj.refl g₁⟩
            rwa [hval] at hg₁
          obtain ⟨φ, hφ, hconj⟩ := hmem
          refine Quotient.sound ⟨⟨φ, hφ⟩, ?_⟩
          change φ • ConjClasses.mk g₂ = ConjClasses.mk g₁
          rw [MulAut.smul_conjClasses_mk, ConjClasses.mk_eq_mk_iff_isConj]
          exact hconj,
        by
          rintro ⟨_, ⟨g, rfl⟩⟩
          exact ⟨Quotient.mk _ (ConjClasses.mk g), rfl⟩⟩
    rw [← Nat.card_congr he1, ← Nat.card_congr he2]
    exact natCard_orbits_irreducibleCharacters_eq_natCard_orbits_conjClasses (k := ℂ) H
  constant_on_superclasses := by
    classical
    rintro X hX K hK g hg h hh
    obtain ⟨φ, hφ, hconj⟩ := (same_autSuperclass_iff H).mp ⟨K, hK, hg, hh⟩
    rw [← supercharacter_eq_of_isConj X hconj]
    obtain ⟨i₀, rfl⟩ := hX
    rw [supercharacter_def, supercharacter_def]
    refine Finset.sum_bij (fun i _ ↦ mulAutIrrPerm φ i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨ψ, hψ, rfl⟩ := Set.mem_toFinset.mp hi
      refine Set.mem_toFinset.mpr ⟨φ * ψ, H.mul_mem hφ hψ, ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply]
    · intro i₁ _ i₂ _ h12
      exact (mulAutIrrPerm φ).injective h12
    · intro j hj
      obtain ⟨ψ, hψ, rfl⟩ := Set.mem_toFinset.mp hj
      refine ⟨mulAutIrrPerm (φ⁻¹ * ψ) i₀,
        Set.mem_toFinset.mpr ⟨φ⁻¹ * ψ, H.mul_mem (H.inv_mem hφ) hψ, rfl⟩, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    · intro i _
      rw [mulAutIrrPerm_apply, characterDegree_mulAutIrrEquiv,
        irreducibleCharacter_mulAutIrrEquiv, show φ⁻¹ (φ g) = g from φ.symm_apply_apply g]

/-- The supercharacter blocks of `ofSubgroupAut H` are `autSupercharBlocks H`. -/
@[simp]
theorem SupercharacterTheory.ofSubgroupAut_supercharBlocks (H : Subgroup (MulAut G)) :
    (SupercharacterTheory.ofSubgroupAut H).supercharBlocks = autSupercharBlocks H :=
  (rfl)

/-- The superclasses of `ofSubgroupAut H` are `autSuperclasses H`. -/
@[simp]
theorem SupercharacterTheory.ofSubgroupAut_superclasses (H : Subgroup (MulAut G)) :
    (SupercharacterTheory.ofSubgroupAut H).superclasses = autSuperclasses H :=
  (rfl)

omit [Finite G] in
/-- Every `H`-superclass is invariant under every automorphism `φ ∈ H`. -/
theorem mem_autSuperclass_of_mem_subgroup {H : Subgroup (MulAut G)}
    {K : Set G} (hK : K ∈ autSuperclasses H) {φ : MulAut G} (hφ : φ ∈ H)
    {g : G} (hg : g ∈ K) :
    φ g ∈ K := by
  obtain ⟨x, rfl⟩ := hK
  obtain ⟨ψ, hψ, hconj⟩ := hg
  exact ⟨φ * ψ, H.mul_mem hφ hψ, φ.toMonoidHom.map_isConj hconj⟩

/-- Every `H`-supercharacter block is invariant under every automorphism `φ ∈ H`. -/
theorem mem_autSupercharBlock_of_mem_subgroup {H : Subgroup (MulAut G)}
    {X : Set (Fin (Nat.card (ConjClasses G)))} (hX : X ∈ autSupercharBlocks H)
    {φ : MulAut G} (hφ : φ ∈ H) {i : Fin (Nat.card (ConjClasses G))} (hi : i ∈ X) :
    mulAutIrrPerm φ i ∈ X := by
  obtain ⟨i₀, rfl⟩ := hX
  obtain ⟨ψ, hψ, rfl⟩ := hi
  exact ⟨φ * ψ, H.mul_mem hφ hψ, by rw [map_mul, Equiv.Perm.mul_apply]⟩

/-- The automorphism supercharacter theory of the trivial subgroup `⊥ ≤ MulAut G` is the minimal
supercharacter theory `SupercharacterTheory.minimal G`. -/
theorem SupercharacterTheory.ofSubgroupAut_bot :
    SupercharacterTheory.ofSubgroupAut (⊥ : Subgroup (MulAut G)) =
      SupercharacterTheory.minimal G := by
  apply SupercharacterTheory.ext
  · ext X
    rw [ofSubgroupAut_supercharBlocks, mem_autSupercharBlocks_iff, minimal_supercharBlocks,
      Set.mem_range]
    refine exists_congr fun i ↦ ?_
    have hbot : {j | ∃ φ ∈ (⊥ : Subgroup (MulAut G)), mulAutIrrPerm φ i = j} = {i} := by
      ext j
      simp [Subgroup.mem_bot, eq_comm]
    rw [hbot, eq_comm]
  · ext K
    rw [ofSubgroupAut_superclasses, mem_autSuperclasses_iff, minimal_superclasses, Set.mem_range]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨ConjClasses.mk g, ?_⟩
      ext h
      simp only [Set.mem_ofPred_eq, Subgroup.mem_bot, exists_eq_left, MulAut.one_apply,
        ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
      exact ⟨IsConj.symm, IsConj.symm⟩
    · rintro ⟨C, rfl⟩
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
      refine ⟨g, ?_⟩
      ext h
      simp only [Set.mem_ofPred_eq, Subgroup.mem_bot, exists_eq_left, MulAut.one_apply,
        ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
      exact ⟨IsConj.symm, IsConj.symm⟩

end AutomorphismSupercharacterTheory

section SuperclassSums

variable {G : Type*} [Group G] [Finite G]

/-- The **superclass sum** `∑ g ∈ K, g` of a superclass `K` in the group algebra
`MonoidAlgebra k G`. -/
noncomputable def SupercharacterTheory.superclassSum (𝒯 : SupercharacterTheory G)
    (k : Type*) [Semiring k] (K : 𝒯.superclasses) : MonoidAlgebra k G :=
  ∑ g ∈ (Set.toFinite K.val).toFinset, MonoidAlgebra.of k G g

/-- Definitional formula for `SupercharacterTheory.superclassSum` with an arbitrary
`Fintype K.1`. -/
theorem SupercharacterTheory.superclassSum_def (𝒯 : SupercharacterTheory G)
    (k : Type*) [Semiring k] (K : 𝒯.superclasses) [Fintype K.val] :
    𝒯.superclassSum k K = ∑ g ∈ K.val.toFinset, MonoidAlgebra.of k G g := by
  unfold SupercharacterTheory.superclassSum
  exact Finset.sum_congr (by ext g; simp) fun _ _ ↦ rfl

/-- The coefficient of `g` in `𝒯.superclassSum k K` is `1` if `g ∈ K.1` and `0` otherwise. -/
theorem SupercharacterTheory.coeff_superclassSum (𝒯 : SupercharacterTheory G)
    (k : Type*) [Semiring k] (K : 𝒯.superclasses) (g : G) [Decidable (g ∈ K.val)] :
    (𝒯.superclassSum k K).coeff g = if g ∈ K.val then 1 else 0 := by
  classical
  let _ : Fintype K.val := Fintype.ofFinite K.val
  rw [𝒯.superclassSum_def, MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : g ∈ K.val
  · rw [ite_eq_left hg, Finset.sum_eq_single g]
    · simp
    · intro x _ hxg
      exact ite_eq_right hxg.symm
    · intro h
      exact absurd (Set.mem_toFinset.mpr hg) h
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun h ↦ hg ?_
    exact h ▸ Set.mem_toFinset.mp hx

/-- Every superclass sum commutes with every group basis element `MonoidAlgebra.of k G x`. -/
theorem SupercharacterTheory.superclassSum_commutes (𝒯 : SupercharacterTheory G)
    (k : Type*) [Semiring k] (K : 𝒯.superclasses) (x : G) :
    𝒯.superclassSum k K * MonoidAlgebra.of k G x =
      MonoidAlgebra.of k G x * 𝒯.superclassSum k K := by
  classical
  let _ : Fintype K.val := Fintype.ofFinite K.val
  rw [𝒯.superclassSum_def, Finset.sum_mul, Finset.mul_sum]
  simp_rw [← (MonoidAlgebra.of k G).map_mul]
  refine Finset.sum_bij (fun g _ ↦ x⁻¹ * g * x) ?_ ?_ ?_ ?_
  · intro g hg
    refine Set.mem_toFinset.mpr (𝒯.isConj_mem_superclass K.property (Set.mem_toFinset.mp hg) ?_)
    exact isConj_iff.mpr ⟨x⁻¹, by simp [mul_assoc]⟩
  · intro g₁ _ g₂ _ h
    have h' := congrArg (fun u ↦ x * u * x⁻¹) h
    simpa [mul_assoc] using h'
  · intro h hh
    refine ⟨x * h * x⁻¹, ?_, by simp [mul_assoc]⟩
    refine Set.mem_toFinset.mpr (𝒯.isConj_mem_superclass K.property (Set.mem_toFinset.mp hh) ?_)
    exact isConj_iff.mpr ⟨x, rfl⟩
  · intro g _
    simp [mul_assoc]

/-- Every superclass sum lies in the center `Subalgebra.center k (MonoidAlgebra k G)` of the group
algebra. -/
theorem SupercharacterTheory.superclassSum_mem_center (𝒯 : SupercharacterTheory G)
    (k : Type*) [CommSemiring k] (K : 𝒯.superclasses) :
    𝒯.superclassSum k K ∈ Subalgebra.center k (MonoidAlgebra k G) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of g => exact (𝒯.superclassSum_commutes k K g).symm
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul r x hx => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

/-- The central element corresponding to a superclass sum `𝒯.superclassSum k K`. -/
noncomputable def SupercharacterTheory.superclassSumCenter (𝒯 : SupercharacterTheory G)
    (k : Type*) [CommSemiring k] (K : 𝒯.superclasses) :
    Subalgebra.center k (MonoidAlgebra k G) :=
  ⟨𝒯.superclassSum k K, 𝒯.superclassSum_mem_center k K⟩

/-- Coercion of `𝒯.superclassSumCenter k K` to `MonoidAlgebra k G` recovers
`𝒯.superclassSum k K`. -/
@[simp]
theorem SupercharacterTheory.coe_superclassSumCenter (𝒯 : SupercharacterTheory G)
    (k : Type*) [CommSemiring k] (K : 𝒯.superclasses) :
    ((𝒯.superclassSumCenter k K : Subalgebra.center k (MonoidAlgebra k G)) : MonoidAlgebra k G) =
      𝒯.superclassSum k K :=
  (rfl)

/-- The **superclass factorization count** `|{(x, y) ∈ I × J | x * y = z}|` for subsets
`I, J ⊆ G` and an element `z : G`. -/
noncomputable def superclassFactorCount (I J : Set G) (z : G) : ℕ :=
  (@Finset.filter (G × G) (fun p ↦ p.1 * p.2 = z) (Classical.decPred _)
    ((Set.toFinite I).toFinset ×ˢ (Set.toFinite J).toFinset)).card

/-- Definitional formula for `superclassFactorCount` with arbitrary decidable/fintype
instances. -/
theorem superclassFactorCount_def (I J : Set G) (z : G)
    [Fintype I] [Fintype J] [DecidableEq G] :
    superclassFactorCount I J z =
      ((I.toFinset ×ˢ J.toFinset).filter fun p : G × G ↦ p.1 * p.2 = z).card := by
  unfold superclassFactorCount
  refine congrArg Finset.card ?_
  ext p
  simp

/-- The coefficient of `z` in the product of two superclass sums equals
`superclassFactorCount I.1 J.1 z`. -/
theorem coeff_superclassSum_mul (𝒯 : SupercharacterTheory G) (k : Type*) [Semiring k]
    (I J : 𝒯.superclasses) (z : G) :
    (𝒯.superclassSum k I * 𝒯.superclassSum k J).coeff z =
      (superclassFactorCount I.val J.val z : k) := by
  classical
  let _ : Fintype I.val := Fintype.ofFinite I.val
  let _ : Fintype J.val := Fintype.ofFinite J.val
  rw [𝒯.superclassSum_def, 𝒯.superclassSum_def, superclassFactorCount_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simpa only [Finset.sum_product, eq_comm (a := z)] using
    (Finset.sum_boole (R := k) (fun p : G × G ↦ p.1 * p.2 = z) (I.val.toFinset ×ˢ J.val.toFinset))

end SuperclassSums

section SuperclassAlgebra

variable {G : Type*} [Group G] [Finite G]

/-- **Representative independence of superclass factorization counts**: for any subgroup
`H ≤ MulAut G` and superclasses `I, J, K` of `ofSubgroupAut H`, `superclassFactorCount I.1 J.1 z`
is independent of the choice of representative `z ∈ K.1`. -/
theorem superclassFactorCount_eq_of_mem (H : Subgroup (MulAut G))
    (I J K : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    {z₁ z₂ : G} (hz₁ : z₁ ∈ K.val) (hz₂ : z₂ ∈ K.val) :
    superclassFactorCount I.val J.val z₁ = superclassFactorCount I.val J.val z₂ := by
  classical
  let _ : Fintype I.val := Fintype.ofFinite I.val
  let _ : Fintype J.val := Fintype.ofFinite J.val
  obtain ⟨φ, hφ, hconj⟩ := (same_autSuperclass_iff H).mp ⟨K.val, K.property, hz₁, hz₂⟩
  obtain ⟨s, hs⟩ := isConj_iff.mp hconj
  rw [superclassFactorCount_def, superclassFactorCount_def]
  refine Finset.card_bij (fun p _ ↦ (s * φ p.1 * s⁻¹, s * φ p.2 * s⁻¹)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (SupercharacterTheory.ofSubgroupAut H).isConj_mem_superclass I.property
        (mem_autSuperclass_of_mem_subgroup I.property hφ hp.1.1) (isConj_iff.mpr ⟨s, rfl⟩)
    · exact (SupercharacterTheory.ofSubgroupAut H).isConj_mem_superclass J.property
        (mem_autSuperclass_of_mem_subgroup J.property hφ hp.1.2) (isConj_iff.mpr ⟨s, rfl⟩)
    · calc
        s * φ x * s⁻¹ * (s * φ y * s⁻¹) = s * (φ x * φ y) * s⁻¹ := by group
        _ = s * φ (x * y) * s⁻¹ := by rw [map_mul]
        _ = s * φ z₁ * s⁻¹ := by rw [hp.2]
        _ = z₂ := hs
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    have hx : φ x₁ = φ x₂ := by
      have := congrArg (fun u ↦ s⁻¹ * u * s) h.1
      simpa [mul_assoc] using this
    have hy : φ y₁ = φ y₂ := by
      have := congrArg (fun u ↦ s⁻¹ * u * s) h.2
      simpa [mul_assoc] using this
    exact Prod.ext (φ.injective hx) (φ.injective hy)
  · rintro ⟨x', y'⟩ hp'
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset] at hp'
    let x := φ⁻¹ (s⁻¹ * x' * s)
    let y := φ⁻¹ (s⁻¹ * y' * s)
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact mem_autSuperclass_of_mem_subgroup I.property (H.inv_mem hφ)
          ((SupercharacterTheory.ofSubgroupAut H).isConj_mem_superclass I.property hp'.1.1
            (isConj_iff.mpr ⟨s⁻¹, by simp [mul_assoc]⟩))
      · exact mem_autSuperclass_of_mem_subgroup J.property (H.inv_mem hφ)
          ((SupercharacterTheory.ofSubgroupAut H).isConj_mem_superclass J.property hp'.1.2
            (isConj_iff.mpr ⟨s⁻¹, by simp [mul_assoc]⟩))
      · apply φ.injective
        rw [map_mul]
        simp only [x, y, show ∀ u : G, φ (φ⁻¹ u) = u from fun u ↦ φ.apply_symm_apply u]
        calc
          s⁻¹ * x' * s * (s⁻¹ * y' * s) = s⁻¹ * (x' * y') * s := by group
          _ = s⁻¹ * z₂ * s := by rw [hp'.2]
          _ = s⁻¹ * (s * φ z₁ * s⁻¹) * s := by rw [← hs]
          _ = φ z₁ := by group
    · simp [x, y, mul_assoc]

/-- The **superclass structure constant** `a_{I, J, K}` for `SupercharacterTheory.ofSubgroupAut H`,
counting factorizations `x * y = z` (`x ∈ I`, `y ∈ J`) for any representative `z ∈ K`. -/
noncomputable def autSuperclassConst (H : Subgroup (MulAut G))
    (I J K : (SupercharacterTheory.ofSubgroupAut H).superclasses) : ℕ :=
  superclassFactorCount I.val J.val
    ((SupercharacterTheory.ofSubgroupAut H).nonempty_of_mem_superclasses K.property).some

/-- `autSuperclassConst H I J K` equals `superclassFactorCount I.1 J.1 z` for every `z ∈ K.1`. -/
theorem autSuperclassConst_eq_of_mem (H : Subgroup (MulAut G))
    (I J K : (SupercharacterTheory.ofSubgroupAut H).superclasses) {z : G} (hz : z ∈ K.val) :
    autSuperclassConst H I J K = superclassFactorCount I.val J.val z :=
  superclassFactorCount_eq_of_mem H I J K
    ((SupercharacterTheory.ofSubgroupAut H).nonempty_of_mem_superclasses K.property).some_mem hz

/-- **Superclass algebra multiplication**: for any `H : Subgroup (MulAut G)`, the superclass sums
of `ofSubgroupAut H` multiply via the structure constants `autSuperclassConst H I J K`. -/
theorem superclassSum_mul_ofSubgroupAut (H : Subgroup (MulAut G))
    (k : Type*) [Semiring k] [Fintype (SupercharacterTheory.ofSubgroupAut H).superclasses]
    (I J : (SupercharacterTheory.ofSubgroupAut H).superclasses) :
    (SupercharacterTheory.ofSubgroupAut H).superclassSum k I *
        (SupercharacterTheory.ofSubgroupAut H).superclassSum k J =
      ∑ K : (SupercharacterTheory.ofSubgroupAut H).superclasses,
        (autSuperclassConst H I J K : k) •
          (SupercharacterTheory.ofSubgroupAut H).superclassSum k K := by
  classical
  ext z
  rw [coeff_superclassSum_mul, MonoidAlgebra.coeff_sum, sum_apply]
  obtain ⟨K₀, ⟨hK₀, hzK₀⟩, huniq⟩ :=
    (SupercharacterTheory.ofSubgroupAut H).isPartition_superclasses.2 z
  let K₀' : (SupercharacterTheory.ofSubgroupAut H).superclasses := ⟨K₀, hK₀⟩
  rw [Finset.sum_eq_single K₀']
  · rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      SupercharacterTheory.coeff_superclassSum, ite_eq_left hzK₀, mul_one,
      autSuperclassConst_eq_of_mem H I J K₀' hzK₀]
  · intro K _ hKK₀
    have hznot : z ∉ K.val := fun hzK ↦ hKK₀ (Subtype.ext (huniq K.val ⟨K.property, hzK⟩))
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      SupercharacterTheory.coeff_superclassSum, ite_eq_right hznot, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ K₀') h

/-- Center-valued form of `superclassSum_mul_ofSubgroupAut`. -/
theorem superclassSumCenter_mul_ofSubgroupAut (H : Subgroup (MulAut G))
    (k : Type*) [CommSemiring k] [Fintype (SupercharacterTheory.ofSubgroupAut H).superclasses]
    (I J : (SupercharacterTheory.ofSubgroupAut H).superclasses) :
    (SupercharacterTheory.ofSubgroupAut H).superclassSumCenter k I *
        (SupercharacterTheory.ofSubgroupAut H).superclassSumCenter k J =
      ∑ K : (SupercharacterTheory.ofSubgroupAut H).superclasses,
        (autSuperclassConst H I J K : k) •
          (SupercharacterTheory.ofSubgroupAut H).superclassSumCenter k K := by
  apply Subtype.ext
  push_cast [SupercharacterTheory.coe_superclassSumCenter]
  exact superclassSum_mul_ofSubgroupAut H k I J

end SuperclassAlgebra

section SimultaneousDiagonalization

variable {G : Type*} [Group G] [Finite G]

/-- The complex **superclass multiplication matrix** `M_I` with `(J, K)` entry
`autSuperclassConst H I J K`. -/
noncomputable def autSuperclassMatrix (H : Subgroup (MulAut G))
    (I : (SupercharacterTheory.ofSubgroupAut H).superclasses) :
    Matrix (SupercharacterTheory.ofSubgroupAut H).superclasses
      (SupercharacterTheory.ofSubgroupAut H).superclasses ℂ :=
  Matrix.of fun J K ↦ (autSuperclassConst H I J K : ℂ)

/-- Entrywise evaluation of `autSuperclassMatrix`. -/
@[simp]
theorem autSuperclassMatrix_apply (H : Subgroup (MulAut G))
    (I J K : (SupercharacterTheory.ofSubgroupAut H).superclasses) :
    autSuperclassMatrix H I J K = (autSuperclassConst H I J K : ℂ) :=
  (rfl)

/-- The **intertwining eigenmatrix** `W` of `ofSubgroupAut H`, with `(J, X)` entry
`|J| * σ_X(J) / ‖X‖₂²`. -/
noncomputable def autEigenMatrix (H : Subgroup (MulAut G)) :
    Matrix (SupercharacterTheory.ofSubgroupAut H).superclasses
      (SupercharacterTheory.ofSubgroupAut H).supercharBlocks ℂ :=
  Matrix.of fun J X ↦
    (Nat.card J.val : ℂ) * (SupercharacterTheory.ofSubgroupAut H).evalSupercharacter X J /
      (supercharNormSq X.val : ℂ)

/-- Entrywise evaluation of `autEigenMatrix`. -/
@[simp]
theorem autEigenMatrix_apply (H : Subgroup (MulAut G))
    (J : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    (X : (SupercharacterTheory.ofSubgroupAut H).supercharBlocks) :
    autEigenMatrix H J X =
      (Nat.card J.val : ℂ) * (SupercharacterTheory.ofSubgroupAut H).evalSupercharacter X J /
        (supercharNormSq X.val : ℂ) :=
  (rfl)

/-- When every irreducible character in a block `X` has degree `1` (for example when `G` is
abelian), the degree-squared norm `supercharNormSq X.1` coincides with both `supercharDegreeSum X.1`
and `Nat.card X.1`, so `autEigenMatrix H J X = |J| * σ_X(J) / |X|`. -/
theorem autEigenMatrix_eq_of_all_degree_one (H : Subgroup (MulAut G))
    (J : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    (X : (SupercharacterTheory.ofSubgroupAut H).supercharBlocks)
    (hdeg : ∀ i ∈ X.val, characterDegree ℂ i = 1) :
    supercharNormSq X.val = (supercharDegreeSum X.val : ℝ) ∧
      supercharNormSq X.val = (Nat.card X.val : ℝ) ∧
      autEigenMatrix H J X =
        (Nat.card J.val : ℂ) * (SupercharacterTheory.ofSubgroupAut H).evalSupercharacter X J /
          (Nat.card X.val : ℂ) := by
  classical
  have h1 : supercharNormSq X.val = (supercharDegreeSum X.val : ℝ) := by
    rw [supercharNormSq_def, supercharDegreeSum_def]
    push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hdeg i (Set.mem_toFinset.mp hi)]
    norm_num
  have h2 : supercharNormSq X.val = (Nat.card X.val : ℝ) := by
    rw [supercharNormSq_def]
    calc
      ∑ i ∈ X.val.toFinset, (characterDegree ℂ i : ℝ) ^ 2
        = ∑ _i ∈ X.val.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
            rw [hdeg i (Set.mem_toFinset.mp hi)]; norm_num
      _ = (X.val.toFinset.card : ℝ) := by simp
      _ = (Nat.card X.val : ℝ) := by
          rw [Set.toFinset_card]
          exact congrArg Nat.cast Nat.card_eq_fintype_card.symm
  refine ⟨h1, h2, ?_⟩
  rw [autEigenMatrix_apply, h2, Complex.ofReal_natCast]

/-- The diagonal **eigenvalue matrix** `D_I = diag(w_{I, X})_{X}` of `autSuperclassMatrix H I`. -/
noncomputable def autDiagMatrix (H : Subgroup (MulAut G))
    (I : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).supercharBlocks] :
    Matrix (SupercharacterTheory.ofSubgroupAut H).supercharBlocks
      (SupercharacterTheory.ofSubgroupAut H).supercharBlocks ℂ :=
  Matrix.diagonal fun X ↦ autEigenMatrix H I X

/-- Definitional formula for `autDiagMatrix`. -/
theorem autDiagMatrix_def (H : Subgroup (MulAut G))
    (I : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).supercharBlocks] :
    autDiagMatrix H I = Matrix.diagonal fun X ↦ autEigenMatrix H I X :=
  (rfl)

private theorem trace_asAlgebraHom_superclassSum (𝒯 : SupercharacterTheory G)
    (i : Fin (Nat.card (ConjClasses G))) (J : 𝒯.superclasses) [Fintype J.val] :
    LinearMap.trace ℂ (Fin (characterDegree ℂ i) → ℂ)
        ((irreducibleRepresentation ℂ i).asAlgebraHom (𝒯.superclassSum ℂ J)) =
      ∑ g ∈ J.val.toFinset, irreducibleCharacter ℂ i g := by
  rw [𝒯.superclassSum_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Representation.asAlgebraHom_of]
  exact congrFun (character_irreducibleRepresentation ℂ i) g

/-- **Central character evaluation on superclass sums**: for every `i ∈ X.1` in an `H`-block `X`,
the central character of `irreducibleRepresentation ℂ i` evaluates on the superclass sum of `J` to
`autEigenMatrix H J X = |J| * σ_X(J) / ‖X‖₂²`. -/
theorem centralCharacter_superclassSum_ofSubgroupAut (H : Subgroup (MulAut G))
    (J : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    (X : (SupercharacterTheory.ofSubgroupAut H).supercharBlocks)
    {i : Fin (Nat.card (ConjClasses G))} (hi : i ∈ X.val) :
    Representation.centralCharacter (irreducibleRepresentation ℂ i)
        ((SupercharacterTheory.ofSubgroupAut H).superclassSumCenter ℂ J) =
      autEigenMatrix H J X := by
  classical
  let _ : Fintype J.val := Fintype.ofFinite J.val
  let 𝒯 := SupercharacterTheory.ofSubgroupAut H
  let ω (l : Fin (Nat.card (ConjClasses G))) : ℂ :=
    Representation.centralCharacter (irreducibleRepresentation ℂ l)
      (𝒯.superclassSumCenter ℂ J)
  have htrace : ∀ l : Fin (Nat.card (ConjClasses G)),
      ω l * (characterDegree ℂ l : ℂ) = ∑ g ∈ J.val.toFinset, irreducibleCharacter ℂ l g := by
    intro l
    have h := Representation.trace_asAlgebraHom_center (irreducibleRepresentation ℂ l)
      (𝒯.superclassSumCenter ℂ J)
    rw [SupercharacterTheory.coe_superclassSumCenter, trace_asAlgebraHom_superclassSum,
      Module.finrank_fin_fun] at h
    exact h.symm
  have hconst : ∀ l ∈ X.val, ω l = ω i := by
    intro l hl
    obtain ⟨φ, hφ, hφeq⟩ := (same_autSupercharBlock_iff H).mp ⟨X.val, X.property, hi, hl⟩
    have hdeg : characterDegree ℂ l = characterDegree ℂ i := by
      rw [← hφeq, mulAutIrrPerm_apply, characterDegree_mulAutIrrEquiv]
    have hsum : ∑ g ∈ J.val.toFinset, irreducibleCharacter ℂ l g =
        ∑ g ∈ J.val.toFinset, irreducibleCharacter ℂ i g := by
      rw [← hφeq]
      refine Finset.sum_bij (fun g _ ↦ φ⁻¹ g) ?_ ?_ ?_ ?_
      · intro g hg
        exact Set.mem_toFinset.mpr
          (mem_autSuperclass_of_mem_subgroup J.property (H.inv_mem hφ) (Set.mem_toFinset.mp hg))
      · intro g₁ _ g₂ _ h
        exact φ⁻¹.injective h
      · intro h hh
        refine ⟨φ h, Set.mem_toFinset.mpr
          (mem_autSuperclass_of_mem_subgroup J.property hφ (Set.mem_toFinset.mp hh)),
          φ.symm_apply_apply h⟩
      · intro g _
        rw [mulAutIrrPerm_apply, irreducibleCharacter_mulAutIrrEquiv]
    have hmul : ω l * (characterDegree ℂ i : ℂ) = ω i * (characterDegree ℂ i : ℂ) := by
      calc
        ω l * (characterDegree ℂ i : ℂ) = ω l * (characterDegree ℂ l : ℂ) := by rw [hdeg]
        _ = ∑ g ∈ J.val.toFinset, irreducibleCharacter ℂ l g := htrace l
        _ = ∑ g ∈ J.val.toFinset, irreducibleCharacter ℂ i g := hsum
        _ = ω i * (characterDegree ℂ i : ℂ) := (htrace i).symm
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne') hmul
  have hweighted : ω i * (supercharNormSq X.val : ℂ) =
      (Nat.card J.val : ℂ) * 𝒯.evalSupercharacter X J := by
    calc
      ω i * (supercharNormSq X.val : ℂ)
        = ∑ l ∈ X.val.toFinset, (characterDegree ℂ l : ℂ) * (ω l * (characterDegree ℂ l : ℂ)) := by
          rw [supercharNormSq_def]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [hconst l (Set.mem_toFinset.mp hl)]
          ring
      _ = ∑ l ∈ X.val.toFinset,
            (characterDegree ℂ l : ℂ) * ∑ g ∈ J.val.toFinset, irreducibleCharacter ℂ l g := by
          refine Finset.sum_congr rfl fun l _ ↦ by rw [htrace l]
      _ = ∑ g ∈ J.val.toFinset, supercharacter X.val g := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [supercharacter_def]
      _ = ∑ _g ∈ J.val.toFinset, 𝒯.evalSupercharacter X J := by
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          exact (𝒯.evalSupercharacter_eq_of_mem X J (Set.mem_toFinset.mp hg)).symm
      _ = (Nat.card J.val : ℂ) * 𝒯.evalSupercharacter X J := by
          rw [Finset.sum_const, nsmul_eq_mul, Set.toFinset_card, Nat.card_eq_fintype_card]
  have hnorm_ne : (supercharNormSq X.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (𝒯.supercharNormSq_pos_of_mem X.property).ne'
  exact eq_div_of_mul_eq hnorm_ne hweighted

/-- Explicit inverse of `autEigenMatrix H`: its `(X, J)` entry is
`|G|⁻¹ * conj(σ_X(J))`. -/
noncomputable def autEigenMatrixInv (H : Subgroup (MulAut G)) :
    Matrix (SupercharacterTheory.ofSubgroupAut H).supercharBlocks
      (SupercharacterTheory.ofSubgroupAut H).superclasses ℂ :=
  Matrix.of fun X J ↦
    (Nat.card G : ℂ)⁻¹ *
      starRingEnd ℂ ((SupercharacterTheory.ofSubgroupAut H).evalSupercharacter X J)

/-- Entrywise evaluation of `autEigenMatrixInv`. -/
@[simp]
theorem autEigenMatrixInv_apply (H : Subgroup (MulAut G))
    (X : (SupercharacterTheory.ofSubgroupAut H).supercharBlocks)
    (J : (SupercharacterTheory.ofSubgroupAut H).superclasses) :
    autEigenMatrixInv H X J =
      (Nat.card G : ℂ)⁻¹ *
        starRingEnd ℂ ((SupercharacterTheory.ofSubgroupAut H).evalSupercharacter X J) :=
  (rfl)

/-- **Left invertibility of `W`**: `autEigenMatrixInv H * autEigenMatrix H = 1`. -/
theorem autEigenMatrixInv_mul_autEigenMatrix (H : Subgroup (MulAut G))
    [Fintype (SupercharacterTheory.ofSubgroupAut H).superclasses]
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).supercharBlocks] :
    autEigenMatrixInv H * autEigenMatrix H = 1 := by
  let 𝒯 := SupercharacterTheory.ofSubgroupAut H
  ext X Y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ J : 𝒯.superclasses,
      autEigenMatrixInv H X J * autEigenMatrix H J Y =
        (supercharNormSq Y.val : ℂ)⁻¹ *
          ((Nat.card G : ℂ)⁻¹ *
            ((Nat.card J.val : ℂ) * 𝒯.evalSupercharacter Y J *
              starRingEnd ℂ (𝒯.evalSupercharacter X J))) := fun J ↦ by
    simp only [autEigenMatrixInv_apply, autEigenMatrix_apply, div_eq_mul_inv]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [𝒯.row_orthogonality Y X]
  by_cases hXY : X = Y
  · subst hXY
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (𝒯.supercharNormSq_pos_of_mem X.property).ne')
  · rw [ite_eq_right (Ne.symm hXY), ite_eq_right hXY, mul_zero]

/-- **Right invertibility of `W`**: `autEigenMatrix H * autEigenMatrixInv H = 1`. -/
theorem autEigenMatrix_mul_autEigenMatrixInv (H : Subgroup (MulAut G))
    [Fintype (SupercharacterTheory.ofSubgroupAut H).supercharBlocks]
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).superclasses] :
    autEigenMatrix H * autEigenMatrixInv H = 1 := by
  classical
  let 𝒯 := SupercharacterTheory.ofSubgroupAut H
  let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
  exact (Matrix.mul_eq_one_comm_of_equiv
    𝒯.nonempty_equiv_supercharBlocks_superclasses.some).mp
    (autEigenMatrixInv_mul_autEigenMatrix H)

/-- `autEigenMatrix H` has a left inverse (`autEigenMatrixInv H`). -/
theorem exists_mul_autEigenMatrix_eq_one (H : Subgroup (MulAut G))
    [Fintype (SupercharacterTheory.ofSubgroupAut H).superclasses]
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).supercharBlocks] :
    ∃ Winv : Matrix (SupercharacterTheory.ofSubgroupAut H).supercharBlocks
        (SupercharacterTheory.ofSubgroupAut H).superclasses ℂ,
      Winv * autEigenMatrix H = 1 :=
  ⟨autEigenMatrixInv H, autEigenMatrixInv_mul_autEigenMatrix H⟩

/-- `autEigenMatrix H` has a right inverse (`autEigenMatrixInv H`). -/
theorem exists_autEigenMatrix_mul_eq_one (H : Subgroup (MulAut G))
    [Fintype (SupercharacterTheory.ofSubgroupAut H).supercharBlocks]
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).superclasses] :
    ∃ Winv : Matrix (SupercharacterTheory.ofSubgroupAut H).supercharBlocks
        (SupercharacterTheory.ofSubgroupAut H).superclasses ℂ,
      autEigenMatrix H * Winv = 1 :=
  ⟨autEigenMatrixInv H, autEigenMatrix_mul_autEigenMatrixInv H⟩

/-- **Simultaneous diagonalization of superclass multiplication matrices**:
`M_I * W = W * D_I` for every `I ∈ (ofSubgroupAut H).superclasses`. -/
theorem autSuperclassMatrix_mul_autEigenMatrix (H : Subgroup (MulAut G))
    [Fintype (SupercharacterTheory.ofSubgroupAut H).superclasses]
    [Fintype (SupercharacterTheory.ofSubgroupAut H).supercharBlocks]
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).supercharBlocks]
    (I : (SupercharacterTheory.ofSubgroupAut H).superclasses) :
    autSuperclassMatrix H I * autEigenMatrix H =
      autEigenMatrix H * autDiagMatrix H I := by
  let 𝒯 := SupercharacterTheory.ofSubgroupAut H
  ext J X
  rw [Matrix.mul_apply, autDiagMatrix_def, Matrix.mul_diagonal]
  obtain ⟨i, hi⟩ := 𝒯.nonempty_of_mem_supercharBlocks X.property
  let ω := Representation.centralCharacter (irreducibleRepresentation ℂ i)
  have hmul := congrArg ω (superclassSumCenter_mul_ofSubgroupAut H ℂ I J)
  rw [map_mul, map_sum] at hmul
  have hterm : ∀ K : 𝒯.superclasses,
      ω ((autSuperclassConst H I J K : ℂ) • 𝒯.superclassSumCenter ℂ K) =
        autSuperclassMatrix H I J K * autEigenMatrix H K X := fun K ↦ by
    rw [map_smul, smul_eq_mul, autSuperclassMatrix_apply,
      centralCharacter_superclassSum_ofSubgroupAut H K X hi]
  rw [Finset.sum_congr rfl fun K _ ↦ hterm K,
    centralCharacter_superclassSum_ofSubgroupAut H I X hi,
    centralCharacter_superclassSum_ofSubgroupAut H J X hi, mul_comm] at hmul
  exact hmul.symm

/-- **Pairwise commutativity of superclass multiplication matrices**:
`M_I * M_J = M_J * M_I` for all `I, J ∈ (ofSubgroupAut H).superclasses`. -/
theorem autSuperclassMatrix_commute (H : Subgroup (MulAut G))
    [Fintype (SupercharacterTheory.ofSubgroupAut H).superclasses]
    (I J : (SupercharacterTheory.ofSubgroupAut H).superclasses) :
    Commute (autSuperclassMatrix H I) (autSuperclassMatrix H J) := by
  classical
  let _ : Fintype (SupercharacterTheory.ofSubgroupAut H).supercharBlocks :=
    Fintype.ofFinite _
  have hdiag : ∀ K, autSuperclassMatrix H K =
      autEigenMatrix H * autDiagMatrix H K * autEigenMatrixInv H := fun K ↦ by
    calc
      autSuperclassMatrix H K
        = autSuperclassMatrix H K * (autEigenMatrix H * autEigenMatrixInv H) := by
          rw [autEigenMatrix_mul_autEigenMatrixInv, Matrix.mul_one]
      _ = (autSuperclassMatrix H K * autEigenMatrix H) * autEigenMatrixInv H := by
          rw [Matrix.mul_assoc]
      _ = autEigenMatrix H * autDiagMatrix H K * autEigenMatrixInv H := by
          rw [autSuperclassMatrix_mul_autEigenMatrix]
  rw [Commute, SemiconjBy, hdiag I, hdiag J]
  calc
    autEigenMatrix H * autDiagMatrix H I * autEigenMatrixInv H *
        (autEigenMatrix H * autDiagMatrix H J * autEigenMatrixInv H)
      = autEigenMatrix H * autDiagMatrix H I *
          (autEigenMatrixInv H * autEigenMatrix H) *
          autDiagMatrix H J * autEigenMatrixInv H := by
        simp only [Matrix.mul_assoc]
    _ = autEigenMatrix H * (autDiagMatrix H I * autDiagMatrix H J) *
          autEigenMatrixInv H := by
        rw [autEigenMatrixInv_mul_autEigenMatrix, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = autEigenMatrix H * (autDiagMatrix H J * autDiagMatrix H I) *
          autEigenMatrixInv H := by
        congr 2
        rw [autDiagMatrix_def, autDiagMatrix_def, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        congr 1
        ext X
        exact mul_comm _ _
    _ = autEigenMatrix H * autDiagMatrix H J *
          (autEigenMatrixInv H * autEigenMatrix H) *
          autDiagMatrix H I * autEigenMatrixInv H := by
        rw [autEigenMatrixInv_mul_autEigenMatrix, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = autEigenMatrix H * autDiagMatrix H J * autEigenMatrixInv H *
        (autEigenMatrix H * autDiagMatrix H I * autEigenMatrixInv H) := by
        simp only [Matrix.mul_assoc]

end SimultaneousDiagonalization

section NonAbelianWitness

/-- **Degree-squared sharpness witness on `S₃`**: on `Equiv.Perm (Fin 3)` with `H = ⊥`, there
exists a supercharacter block `X ∈ (ofSubgroupAut ⊥).supercharBlocks` (the singleton of the
2-dimensional irreducible character) with `supercharNormSq X = 4 ≠ 2 = supercharDegreeSum X`,
confirming that the denominator `‖X‖₂²` in `autEigenMatrix` cannot be replaced by the degree sum
`d(X)` on non-abelian groups. -/
theorem exists_supercharNormSq_ne_supercharDegreeSum_permThree :
    ∃ X ∈ (SupercharacterTheory.ofSubgroupAut
        (⊥ : Subgroup (MulAut (Equiv.Perm (Fin 3))))).supercharBlocks,
      supercharNormSq X = 4 ∧ supercharDegreeSum X = 2 ∧
        supercharNormSq X ≠ (supercharDegreeSum X : ℝ) := by
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hsum : ∑ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
      characterDegree ℂ (G := Equiv.Perm (Fin 3)) i ^ 2 = 6 := by
    rw [sum_characterDegree_sq_eq_card, hcardG]
  have hnot_all_one :
      ∃ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
        characterDegree ℂ (G := Equiv.Perm (Fin 3)) i ≠ 1 := by
    by_contra hall
    push Not at hall
    have hcardCl : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 6 := by
      have hsq := hsum
      simp only [hall, one_pow, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsq
      exact hsq
    have hab : ∀ g h : Equiv.Perm (Fin 3), g * h = h * g := by
      have hinj : Function.Injective (ConjClasses.mk : Equiv.Perm (Fin 3) → _) :=
        (Finite.injective_iff_surjective_of_equiv
          (Finite.card_eq.mp (hcardG.trans hcardCl.symm)).some).mpr ConjClasses.mk_surjective
      intro g h
      have hconj : ConjClasses.mk (h * g * h⁻¹) = ConjClasses.mk g :=
        ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩).symm
      have heq := hinj hconj
      calc
        g * h = (h * g * h⁻¹) * h := by rw [heq]
        _ = h * g := by group
    have hcontra : (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap (1 : Fin 3) 2) ≠
        (Equiv.swap (1 : Fin 3) 2) * (Equiv.swap (0 : Fin 3) 1) := by decide
    exact hcontra (hab _ _)
  obtain ⟨i, hi_ne⟩ := hnot_all_one
  have hi_pos : 0 < characterDegree ℂ (G := Equiv.Perm (Fin 3)) i := characterDegree_pos ℂ i
  have hi_sq_le : characterDegree ℂ (G := Equiv.Perm (Fin 3)) i ^ 2 ≤ 6 := by
    calc
      characterDegree ℂ (G := Equiv.Perm (Fin 3)) i ^ 2
        ≤ ∑ j : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
            characterDegree ℂ (G := Equiv.Perm (Fin 3)) j ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ characterDegree ℂ (G := Equiv.Perm (Fin 3)) j ^ 2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = 6 := hsum
  have hi_eq : characterDegree ℂ (G := Equiv.Perm (Fin 3)) i = 2 := by
    have hle2 : characterDegree ℂ (G := Equiv.Perm (Fin 3)) i ≤ 2 := by nlinarith
    omega
  refine ⟨{i}, ?_, ?_, ?_, ?_⟩
  · rw [SupercharacterTheory.ofSubgroupAut_supercharBlocks, mem_autSupercharBlocks_iff]
    refine ⟨i, Set.ext fun j ↦ ?_⟩
    simp [Subgroup.mem_bot, eq_comm]
  · rw [supercharNormSq_singleton, hi_eq]
    norm_num
  · classical
    rw [supercharDegreeSum_def]
    simp [hi_eq]
  · rw [supercharNormSq_singleton, hi_eq]
    classical
    rw [supercharDegreeSum_def]
    simp [hi_eq]
    norm_num

/-- Naive degree-sum matrix `w_{J, X}^{deg} = |J| * σ_X(J) / d(X)` using the linear degree sum
`supercharDegreeSum X` instead of `supercharNormSq X`. -/
noncomputable def autEigenMatrixDegSum {G : Type*} [Group G] [Finite G]
    (H : Subgroup (MulAut G)) :
    Matrix (SupercharacterTheory.ofSubgroupAut H).superclasses
      (SupercharacterTheory.ofSubgroupAut H).supercharBlocks ℂ :=
  Matrix.of fun J X ↦
    (Nat.card J.val : ℂ) * (SupercharacterTheory.ofSubgroupAut H).evalSupercharacter X J /
      (supercharDegreeSum X.val : ℂ)

/-- Naive degree-sum diagonal eigenvalue matrix `D_I^{deg} = diag(w_{I, X}^{deg})_X`. -/
noncomputable def autDiagMatrixDegSum {G : Type*} [Group G] [Finite G]
    (H : Subgroup (MulAut G))
    (I : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).supercharBlocks] :
    Matrix (SupercharacterTheory.ofSubgroupAut H).supercharBlocks
      (SupercharacterTheory.ofSubgroupAut H).supercharBlocks ℂ :=
  Matrix.diagonal fun X ↦ autEigenMatrixDegSum H I X

/-- Entry evaluation of `autEigenMatrixDegSum`. -/
@[simp]
theorem autEigenMatrixDegSum_apply {G : Type*} [Group G] [Finite G]
    (H : Subgroup (MulAut G))
    (J : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    (X : (SupercharacterTheory.ofSubgroupAut H).supercharBlocks) :
    autEigenMatrixDegSum H J X =
      (Nat.card J.val : ℂ) * (SupercharacterTheory.ofSubgroupAut H).evalSupercharacter X J /
        (supercharDegreeSum X.val : ℂ) := by
  rfl

/-- Defining formula for `autDiagMatrixDegSum`. -/
theorem autDiagMatrixDegSum_def {G : Type*} [Group G] [Finite G]
    (H : Subgroup (MulAut G))
    (I : (SupercharacterTheory.ofSubgroupAut H).superclasses)
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H).supercharBlocks] :
    autDiagMatrixDegSum H I = Matrix.diagonal fun X ↦ autEigenMatrixDegSum H I X := by
  rfl

/-- **Non-abelian counterexample to degree-sum normalization**: on `S₃` (`Equiv.Perm (Fin 3)`) with
`H = ⊥` and identity superclass `I₁ = {1}`, the superclass multiplication matrix `M_{I₁}`
satisfies `M_{I₁} * W_degSum ≠ W_degSum * D_{I₁, degSum}` (`2 ≠ 4` at entry `(I₁, X)` for the
2-dimensional irreducible character block `X`). -/
theorem autSuperclassMatrix_mul_autEigenMatrixDegSum_ne_permThree :
    let H : Subgroup (MulAut (Equiv.Perm (Fin 3))) := ⊥
    let 𝒯 := SupercharacterTheory.ofSubgroupAut H
    let I₁ : 𝒯.superclasses := ⟨{1}, 𝒯.singleton_one_mem_superclasses⟩
    let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
    let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
    let _ : DecidableEq 𝒯.supercharBlocks := Classical.decEq 𝒯.supercharBlocks
    autSuperclassMatrix H I₁ * autEigenMatrixDegSum H ≠
      autEigenMatrixDegSum H * autDiagMatrixDegSum H I₁ := by
  intro H 𝒯 I₁ _ _ _
  classical
  obtain ⟨Xset, hXmem, hnorm4, hdeg2, _⟩ := exists_supercharNormSq_ne_supercharDegreeSum_permThree
  let X : 𝒯.supercharBlocks := ⟨Xset, hXmem⟩
  have hM_diag : ∀ K : 𝒯.superclasses, autSuperclassMatrix H I₁ I₁ K = if K = I₁ then 1 else 0 :=
    fun K ↦ by
      rw [autSuperclassMatrix_apply]
      by_cases hKI : K = I₁
      · subst hKI
        rw [ite_eq_left rfl, autSuperclassConst_eq_of_mem H I₁ I₁ I₁ (Set.mem_singleton 1),
          superclassFactorCount_def]
        have hsing :
            ((I₁.val.toFinset ×ˢ I₁.val.toFinset).filter
              fun xy : Equiv.Perm (Fin 3) × _ ↦ xy.1 * xy.2 = 1) =
            {((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)))} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, I₁,
            Set.mem_singleton_iff, Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨⟨hx, hy⟩, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨⟨hx, hy⟩, by rw [hx, hy, mul_one]⟩⟩
        rw [hsing, Finset.card_singleton, Nat.cast_one]
      · rw [ite_eq_right hKI]
        obtain ⟨z, hz⟩ := 𝒯.nonempty_of_mem_superclasses K.property
        rw [autSuperclassConst_eq_of_mem H I₁ I₁ K hz, superclassFactorCount_def]
        have h1_not_mem : (1 : Equiv.Perm (Fin 3)) ∉ K.val := fun h1 ↦ hKI <| Subtype.ext <|
          (𝒯.isPartition_superclasses.2 1).unique ⟨K.property, h1⟩ ⟨I₁.property, Set.mem_singleton
              1⟩
        have hempty :
            ((I₁.val.toFinset ×ˢ I₁.val.toFinset).filter
              fun xy : Equiv.Perm (Fin 3) × _ ↦ xy.1 * xy.2 = z) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun ⟨x, y⟩ hxy hmul ↦ ?_
          have hx1 : x = 1 := by simpa [I₁] using (Finset.mem_product.mp hxy).1
          have hy1 : y = 1 := by simpa [I₁] using (Finset.mem_product.mp hxy).2
          have hz1 : (1 : Equiv.Perm (Fin 3)) = z := by simpa [hx1, hy1] using hmul
          exact h1_not_mem (hz1 ▸ hz)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
  have heval_I₁ : 𝒯.evalSupercharacter X I₁ = 4 := by
    rw [𝒯.evalSupercharacter_eq_of_mem X I₁ (Set.mem_singleton 1), supercharacter_one, hnorm4]
    norm_num
  have hcard_I₁ : Nat.card I₁.val = 1 := by
    change Nat.card ({(1 : Equiv.Perm (Fin 3))} : Set (Equiv.Perm (Fin 3))) = 1
    simp
  have hw_I₁ : autEigenMatrixDegSum H I₁ X = 2 := by
    rw [autEigenMatrixDegSum_apply, heval_I₁, hcard_I₁, hdeg2]
    norm_num
  intro heq
  have hentry := congrFun (congrFun heq I₁) X
  rw [Matrix.mul_apply, autDiagMatrixDegSum_def, Matrix.mul_diagonal] at hentry
  have hlhs : ∑ K : 𝒯.superclasses, autSuperclassMatrix H I₁ I₁ K * autEigenMatrixDegSum H K X =
      2 := by
    rw [Finset.sum_eq_single I₁]
    · rw [hM_diag I₁, ite_eq_left rfl, one_mul, hw_I₁]
    · intro K _ hKI
      rw [hM_diag K, ite_eq_right hKI, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ I₁) h
  rw [hlhs, hw_I₁] at hentry
  norm_num at hentry

end NonAbelianWitness

end PaperLib.RepresentationTheory.Rep.Supercharacter
