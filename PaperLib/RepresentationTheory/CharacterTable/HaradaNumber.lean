module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.RepresentationTheory.CharacterTable.Table

import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Harada's Number and the Harada–Chigira Conjectures

For a finite group $G$ with conjugacy classes $K_1, \dots, K_s$ and complex irreducible characters
$\chi_1, \dots, \chi_s$, **Harada's number** is the positive rational number
\[
  h(G) := \frac{\prod_{i=1}^s |K_i|}{\prod_{i=1}^s \chi_i(1)} \in \mathbb{Q}_{>0}.
\]
In 2018, K. Harada conjectured that $h(G)$ is always an integer (**Harada's conjecture II**), and
the stronger **Harada–Chigira conjecture** asserts that the derived-subgroup order $|[G, G]|$
divides $h(G)$, i.e., $h(G) / |[G, G]| \in \mathbb{Z}$.

This module defines `Group.haradaNumber` canonically on `ConjClasses G` and
`TauCeti.characterDegree ℂ`, establishes positivity, isomorphism invariance along any
`MulEquiv`, triviality $h(A) = 1$ for finite commutative groups, the universe-polymorphic open
conjecture predicates `Group.HaradaConjectureII` and `Group.HaradaChigiraConjecture` (together with
their universe invariance across all `Type u`), and a concrete non-abelian evaluation
$h(D_8) = 4$ on `DihedralGroup 4`.

## Main declarations

* `Group.haradaNumber`: Harada's rational invariant $h(G)$ for a finite group $G$, with
  `Group.haradaNumber_def`, `Group.haradaNumber_eq_div`, `Group.haradaNumber_pos`,
  `Group.haradaNumber_ne_zero`, `Group.haradaNumber_congr`,
  `Group.haradaNumber_eq_one_of_isMulCommutative`, and `Group.haradaNumber_eq_one_of_subsingleton`.
* `Group.HaradaConjectureII`: Harada's conjecture II ($h(G) \in \mathbb{Z}$ for every finite group
  $G$), with `Group.haradaConjectureII_def`, `Group.haradaConjectureII_iff`, and
  `Group.haradaConjectureII_iff_type0`.
* `Group.HaradaChigiraConjecture`: the Harada–Chigira conjecture ($|[G, G]| \mid h(G)$ for every
  finite group $G$), with `Group.haradaChigiraConjecture_def`, `Group.haradaChigiraConjecture_iff`,
  `Group.haradaChigiraConjecture_iff_type0`, and
  `Group.HaradaChigiraConjecture.haradaConjectureII`.
* `Group.haradaNumber_dihedralGroup_four`: concrete non-abelian evaluation
  $h(\mathrm{DihedralGroup}\; 4) = 4$.

## References

* K. Harada, *Revisiting Character Theory of Finite Groups*, Bull. Inst. Math. Acad. Sin. (N.S.)
  **13** (2018), 383–395.
* Toshiyuki Abe, *Harada's conjecture II and Gramian determinants*, arXiv:2408.16242 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Group

open scoped commutatorElement

universe u v

/-! ### Definition and basic properties of Harada's number -/

section Explicit

variable (G : Type u) [Group G] [Finite G]

/-- **Harada's number** of a finite group `G`: the rational ratio
`∏ C : ConjClasses G, |C| / ∏ i, χᵢ(1)` of the product of all conjugacy class sizes to the product
of all complex irreducible character degrees. -/
noncomputable def haradaNumber : ℚ :=
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  (∏ᶠ C : ConjClasses G, (Nat.card C.carrier : ℚ)) /
    (∏ i : Fin (Nat.card (ConjClasses G)), (TauCeti.characterDegree ℂ (G := G) i : ℚ))

/-- Definitional equation for `Group.haradaNumber` in terms of `finprod` over conjugacy classes
and the enumerated complex irreducible character degrees. -/
theorem haradaNumber_def :
    haradaNumber G =
      let _ : Invertible (Nat.card G : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
      (∏ᶠ C : ConjClasses G, (Nat.card C.carrier : ℚ)) /
        (∏ i : Fin (Nat.card (ConjClasses G)), (TauCeti.characterDegree ℂ (G := G) i : ℚ)) :=
  (rfl)

end Explicit

section Basic

variable {G : Type u} [Group G] [Finite G]

/-- Evaluates `Group.haradaNumber G` using any `Fintype (ConjClasses G)` and
`Invertible (Nat.card G : ℂ)` instances. -/
theorem haradaNumber_eq_div [Fintype (ConjClasses G)] [Invertible (Nat.card G : ℂ)] :
    haradaNumber G =
      (∏ C : ConjClasses G, (Nat.card C.carrier : ℚ)) /
        (∏ i : Fin (Nat.card (ConjClasses G)), (TauCeti.characterDegree ℂ (G := G) i : ℚ)) := by
  rw [haradaNumber_def]
  have hinv :
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne') =
        (inferInstance : Invertible (Nat.card G : ℂ)) :=
    Subsingleton.elim _ _
  rw [hinv, finprod_eq_prod_of_fintype]

end Basic

section ExplicitProps

variable (G : Type u) [Group G] [Finite G]

/-- Harada's number of a finite group is strictly positive. -/
theorem haradaNumber_pos : 0 < haradaNumber G := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [haradaNumber_eq_div]
  refine div_pos ?_ ?_
  · refine Finset.prod_pos fun C _ ↦ ?_
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    have : Nonempty (ConjClasses.mk g).carrier := ⟨⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  · exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (TauCeti.characterDegree_pos ℂ i)

/-- Harada's number of a finite group is nonzero. -/
theorem haradaNumber_ne_zero : haradaNumber G ≠ 0 :=
  (haradaNumber_pos G).ne'

end ExplicitProps

section Basic

variable {G : Type u} [Group G] [Finite G]

/-- Conjugacy-class equivalence induced by a group isomorphism `e : G ≃* H`. -/
private def conjClassesEquivOfMulEquiv {H : Type v} [Group H] (e : G ≃* H) :
    ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv C := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    simp [ConjClasses.map_mk]
  right_inv C := by
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C
    simp [ConjClasses.map_mk]

omit [Finite G] in
/-- A group isomorphism preserves the cardinalities of conjugacy-class carriers. -/
private theorem natCard_carrier_conjClassesEquivOfMulEquiv {H : Type v} [Group H]
    (e : G ≃* H) (C : ConjClasses G) :
    Nat.card (conjClassesEquivOfMulEquiv e C).carrier = Nat.card C.carrier := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  have heq : conjClassesEquivOfMulEquiv e (ConjClasses.mk g) = ConjClasses.mk (e g) := by
    change ConjClasses.map e.toMonoidHom (ConjClasses.mk g) = ConjClasses.mk (e g)
    exact ConjClasses.map_mk e.toMonoidHom g
  rw [heq]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e.symm x.val, by
        have hx := ConjClasses.mem_carrier_iff_mk_eq.mp x.property
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx)
        exact isConj_iff.mpr ⟨e.symm h, by
          have := congrArg e.symm hh
          simpa using this⟩⟩
      invFun := fun x ↦ ⟨e x.val, by
        have hx := ConjClasses.mem_carrier_iff_mk_eq.mp x.property
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx)
        exact isConj_iff.mpr ⟨e u, by
          have := congrArg e hu
          simpa using this⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.val)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val) }

omit [Finite G] in
/-- Pulling back a finite-dimensional irreducible complex representation along a group isomorphism
preserves irreducibility. -/
private theorem isIrreducible_comp_mulEquiv {H : Type v} [Group H] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (e : H ≃* G) :
    Representation.IsIrreducible (ρ.comp e.toMonoidHom : Representation ℂ H V) := by
  let σ : Representation ℂ H V := ρ.comp e.toMonoidHom
  have hsurj : Function.Surjective σ.asAlgebraHom := by
    have hcomp :
        σ.asAlgebraHom.comp (MonoidAlgebra.mapDomainAlgHom ℂ ℂ e.symm.toMonoidHom) =
          ρ.asAlgebraHom := by
      ext g
      simp [σ, Representation.asAlgebraHom_single]
    intro T
    obtain ⟨x, hx⟩ := Representation.asAlgebraHom_surjective_of_isIrreducible ρ ‹_› T
    exact ⟨MonoidAlgebra.mapDomainAlgHom ℂ ℂ e.symm.toMonoidHom x, by
      simpa [← hcomp] using hx⟩
  have : Nontrivial V := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  exact Representation.isIrreducible_of_asAlgebraHom_surjective σ hsurj

/-- **Isomorphism invariance of Harada's number**: isomorphic finite groups have the same Harada
number. -/
theorem haradaNumber_congr {H : Type v} [Group H] [Finite H] (e : G ≃* H) :
    haradaNumber G = haradaNumber H := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : Fintype (ConjClasses H) := Fintype.ofFinite (ConjClasses H)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  let _ : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  rw [haradaNumber_eq_div, haradaNumber_eq_div]
  congr 1
  · exact Fintype.prod_equiv (conjClassesEquivOfMulEquiv e) _ _ fun C ↦ by
      rw [natCard_carrier_conjClassesEquivOfMulEquiv]
  · let σ : (i : Fin (Nat.card (ConjClasses G))) →
        Representation ℂ H (Fin (TauCeti.characterDegree ℂ (G := G) i) → ℂ) :=
      fun i ↦ (TauCeti.irreducibleRepresentation ℂ (G := G) i).comp e.symm.toMonoidHom
    have hmem : ∀ i : Fin (Nat.card (ConjClasses G)),
        (σ i).character ∈ TauCeti.irreducibleCharacters ℂ H := by
      intro i
      have : (σ i).IsIrreducible :=
        isIrreducible_comp_mulEquiv (TauCeti.irreducibleRepresentation ℂ (G := G) i) e.symm
      exact TauCeti.character_mem_irreducibleCharacters (σ i)
    let f : Fin (Nat.card (ConjClasses G)) → Fin (Nat.card (ConjClasses H)) := fun i ↦
      (TauCeti.exists_irreducibleCharacter_eq ℂ (hmem i)).choose
    have hf_spec : ∀ i,
        TauCeti.irreducibleCharacter ℂ (G := H) (f i) = (σ i).character :=
      fun i ↦ (TauCeti.exists_irreducibleCharacter_eq ℂ (hmem i)).choose_spec
    have hdeg : ∀ i,
        TauCeti.characterDegree ℂ (G := H) (f i) = TauCeti.characterDegree ℂ (G := G) i := by
      intro i
      have h1 := congrFun (hf_spec i) (1 : H)
      rw [TauCeti.irreducibleCharacter_one] at h1
      have h2 : (σ i).character 1 = (TauCeti.characterDegree ℂ (G := G) i : ℂ) := by
        rw [Representation.char_one]
        simp
      rw [h2] at h1
      exact Nat.cast_injective h1
    have hinj : Function.Injective f := by
      intro i j hij
      apply TauCeti.irreducibleCharacter_injective ℂ
      funext g
      have h := congrFun (hf_spec i) (e g)
      rw [hij, hf_spec j] at h
      have hσ : ∀ k, (σ k).character (e g) = TauCeti.irreducibleCharacter ℂ (G := G) k g := by
        intro k
        rw [← TauCeti.character_irreducibleRepresentation ℂ k]
        simp [σ, Representation.character]
      rw [hσ i, hσ j] at h
      exact h.symm
    have hcard : Nat.card (ConjClasses G) = Nat.card (ConjClasses H) :=
      Nat.card_congr (conjClassesEquivOfMulEquiv e)
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin,
        Fintype.card_fin, hcard]⟩
    exact Fintype.prod_bijective f hbij _ _ fun i ↦ by rw [hdeg i]

/-- Every finite commutative group has Harada's number equal to `1`. -/
theorem haradaNumber_eq_one_of_isMulCommutative [IsMulCommutative G] : haradaNumber G = 1 := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [haradaNumber_eq_div]
  have hnum : (∏ C : ConjClasses G, (Nat.card C.carrier : ℚ)) = 1 := by
    refine Finset.prod_eq_one fun C _ ↦ ?_
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    have hcar : (ConjClasses.mk g).carrier = {g} := by
      ext x
      simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, hc⟩
        have hcx : c * x = x * c := IsMulCommutative.is_comm.comm c x
        rw [hcx, mul_inv_cancel_right] at hc
        exact hc
      · rintro rfl
        exact ⟨1, by simp⟩
    rw [hcar]
    simp
  have hden :
      (∏ i : Fin (Nat.card (ConjClasses G)), (TauCeti.characterDegree ℂ (G := G) i : ℚ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [TauCeti.characterDegree_eq_one_of_isMulCommutative (k := ℂ) i, Nat.cast_one]
  rw [hnum, hden, div_one]

/-- Every finite subsingleton group has Harada's number equal to `1`. -/
theorem haradaNumber_eq_one_of_subsingleton [Subsingleton G] : haradaNumber G = 1 :=
  haradaNumber_eq_one_of_isMulCommutative

end Basic

/-! ### Harada's conjecture II and the Harada–Chigira conjecture -/

section Conjectures

/-- Wrapper of `Fin n` in `Type 0` with no conflicting `Mul` instance, used to transport arbitrary
finite groups in `Type u` into `Type 0`. -/
private structure FinCarrier (n : ℕ) : Type 0 where
  val : Fin n

private def finCarrierEquiv (n : ℕ) : FinCarrier n ≃ Fin n where
  toFun := FinCarrier.val
  invFun := FinCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Harada's conjecture II** (K. Harada, 2018): for every finite group `G` in universe `u`,
Harada's number `Group.haradaNumber G` is an integer. -/
def HaradaConjectureII : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], ∃ n : ℤ, haradaNumber G = n

/-- Definitional unfolding of `Group.HaradaConjectureII`. -/
theorem haradaConjectureII_def :
    HaradaConjectureII.{u} =
      (∀ (G : Type u) [Group G] [Finite G], ∃ n : ℤ, haradaNumber G = n) :=
  (rfl)

/-- Characterization normal form for `Group.HaradaConjectureII`. -/
@[simp]
theorem haradaConjectureII_iff :
    HaradaConjectureII.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G], ∃ n : ℤ, haradaNumber G = n :=
  Iff.rfl

/-- **Universe invariance of Harada's conjecture II**: the conjecture in any universe `u` is
equivalent to the conjecture in `Type 0`, since every finite group is isomorphic to a group on
`Fin |G|`. -/
theorem haradaConjectureII_iff_type0 :
    HaradaConjectureII.{u} ↔ HaradaConjectureII.{0} := by
  constructor
  · intro h G _ _
    obtain ⟨n, hn⟩ := h (ULift.{u} G)
    exact ⟨n, (haradaNumber_congr MulEquiv.ulift.symm).trans hn⟩
  · intro h G _ _
    let e : G ≃ FinCarrier (Nat.card G) := (Finite.equivFin G).trans (finCarrierEquiv _).symm
    let _ : Group (FinCarrier (Nat.card G)) := e.symm.group
    let _ : Finite (FinCarrier (Nat.card G)) := Finite.of_equiv G e
    let em : G ≃* FinCarrier (Nat.card G) :=
      { e with
        map_mul' := fun a b ↦ by
          change e (a * b) = e (e.symm (e a) * e.symm (e b))
          simp }
    obtain ⟨n, hn⟩ := h (FinCarrier (Nat.card G))
    exact ⟨n, (haradaNumber_congr em).trans hn⟩

/-- **Harada–Chigira conjecture**: for every finite group `G` in universe `u`, the order of the
commutator subgroup `|[G, G]|` divides Harada's number `Group.haradaNumber G`, i.e.,
`h(G) / |[G, G]| ∈ ℤ`. -/
def HaradaChigiraConjecture : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], ∃ n : ℤ, haradaNumber G = (Nat.card (commutator G) : ℚ) * n

/-- Definitional unfolding of `Group.HaradaChigiraConjecture`. -/
theorem haradaChigiraConjecture_def :
    HaradaChigiraConjecture.{u} =
      (∀ (G : Type u) [Group G] [Finite G],
        ∃ n : ℤ, haradaNumber G = (Nat.card (commutator G) : ℚ) * n) :=
  (rfl)

/-- Characterization normal form for `Group.HaradaChigiraConjecture`. -/
@[simp]
theorem haradaChigiraConjecture_iff :
    HaradaChigiraConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G],
        ∃ n : ℤ, haradaNumber G = (Nat.card (commutator G) : ℚ) * n :=
  Iff.rfl

/-- A group isomorphism preserves the cardinality of the commutator subgroup. -/
private theorem natCard_commutator_congr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : Nat.card (commutator G) = Nat.card (commutator H) := by
  have hmap : (commutator G).map e.toMonoidHom = commutator H := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _
      e.surjective]
  rw [← hmap]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective (commutator G) e.toMonoidHom e.injective).toEquiv

/-- **Universe invariance of the Harada–Chigira conjecture**. -/
theorem haradaChigiraConjecture_iff_type0 :
    HaradaChigiraConjecture.{u} ↔ HaradaChigiraConjecture.{0} := by
  constructor
  · intro h G _ _
    obtain ⟨n, hn⟩ := h (ULift.{u} G)
    exact ⟨n, by
      rw [haradaNumber_congr MulEquiv.ulift.symm, natCard_commutator_congr MulEquiv.ulift.symm, hn]⟩
  · intro h G _ _
    let e : G ≃ FinCarrier (Nat.card G) := (Finite.equivFin G).trans (finCarrierEquiv _).symm
    let _ : Group (FinCarrier (Nat.card G)) := e.symm.group
    let _ : Finite (FinCarrier (Nat.card G)) := Finite.of_equiv G e
    let em : G ≃* FinCarrier (Nat.card G) :=
      { e with
        map_mul' := fun a b ↦ by
          change e (a * b) = e (e.symm (e a) * e.symm (e b))
          simp }
    obtain ⟨n, hn⟩ := h (FinCarrier (Nat.card G))
    exact ⟨n, by rw [haradaNumber_congr em, natCard_commutator_congr em, hn]⟩

/-- The Harada–Chigira conjecture implies Harada's conjecture II. -/
theorem HaradaChigiraConjecture.haradaConjectureII
    (hHC : HaradaChigiraConjecture.{u}) : HaradaConjectureII.{u} := by
  intro G _ _
  obtain ⟨n, hn⟩ := hHC G
  exact ⟨(Nat.card (commutator G) : ℤ) * n, by push_cast; exact hn⟩

end Conjectures

/-! ### Concrete non-abelian evaluation -/

section ConcreteWitness

/-- Concrete non-abelian evaluation: Harada's number of the dihedral group `DihedralGroup 4` of
order `8` is `4` (conjugacy class sizes `1, 1, 2, 2, 2` and character degrees `1, 1, 1, 1, 2`). -/
theorem haradaNumber_dihedralGroup_four : haradaNumber (DihedralGroup 4) = 4 := by
  classical
  let _ : Invertible (Nat.card (DihedralGroup 4) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := DihedralGroup 4)).ne')
  rw [haradaNumber_eq_div]
  have hcard_cc : Nat.card (ConjClasses (DihedralGroup 4)) = 5 :=
    TauCeti.card_conjClasses_dihedralGroup_four
  have hcard_lin : (TauCeti.linearDegreeRows ℂ (DihedralGroup 4)).card = 4 :=
    TauCeti.card_linearDegreeRows_dihedralGroup_four
  have hcomp_card : (TauCeti.linearDegreeRows ℂ (DihedralGroup 4))ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcomp_card
  have hsum_sq :
      ∑ i : Fin (Nat.card (ConjClasses (DihedralGroup 4))),
        TauCeti.characterDegree ℂ (G := DihedralGroup 4) i ^ 2 = 8 := by
    simpa [Nat.card_eq_fintype_card, DihedralGroup.card] using
      TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := DihedralGroup 4)
  have hsplit_sum :=
    (Finset.sum_add_sum_compl (TauCeti.linearDegreeRows ℂ (DihedralGroup 4))
      (fun i : Fin (Nat.card (ConjClasses (DihedralGroup 4))) ↦
        TauCeti.characterDegree ℂ (G := DihedralGroup 4) i ^ 2)).symm
  rw [hsum_sq, hj_eq, Finset.sum_singleton] at hsplit_sum
  have hlin_sum :
      ∑ i ∈ TauCeti.linearDegreeRows ℂ (DihedralGroup 4),
        TauCeti.characterDegree ℂ (G := DihedralGroup 4) i ^ 2 = 4 := by
    calc
      ∑ i ∈ TauCeti.linearDegreeRows ℂ (DihedralGroup 4),
          TauCeti.characterDegree ℂ (G := DihedralGroup 4) i ^ 2
        = ∑ _i ∈ TauCeti.linearDegreeRows ℂ (DihedralGroup 4), (1 : ℕ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [TauCeti.mem_linearDegreeRows_iff.mp hi]
            norm_num
      _ = 4 := by simp [hcard_lin]
  rw [hlin_sum] at hsplit_sum
  have hdeg_j : TauCeti.characterDegree ℂ (G := DihedralGroup 4) j = 2 := by
    have hsq : TauCeti.characterDegree ℂ (G := DihedralGroup 4) j ^ 2 = 4 := by omega
    nlinarith [TauCeti.characterDegree_pos ℂ (G := DihedralGroup 4) j]
  have hden :
      (∏ i : Fin (Nat.card (ConjClasses (DihedralGroup 4))),
        (TauCeti.characterDegree ℂ (G := DihedralGroup 4) i : ℚ)) = 2 := by
    rw [← Finset.prod_mul_prod_compl (TauCeti.linearDegreeRows ℂ (DihedralGroup 4)),
      hj_eq, Finset.prod_singleton, hdeg_j]
    have hlin_prod :
        ∏ i ∈ TauCeti.linearDegreeRows ℂ (DihedralGroup 4),
          (TauCeti.characterDegree ℂ (G := DihedralGroup 4) i : ℚ) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [TauCeti.mem_linearDegreeRows_iff.mp hi, Nat.cast_one]
    rw [hlin_prod, one_mul]
    norm_num
  let c0 : ConjClasses (DihedralGroup 4) := ConjClasses.mk (DihedralGroup.r 0)
  let c1 : ConjClasses (DihedralGroup 4) := ConjClasses.mk (DihedralGroup.r 2)
  let c2 : ConjClasses (DihedralGroup 4) := ConjClasses.mk (DihedralGroup.r 1)
  let c3 : ConjClasses (DihedralGroup 4) := ConjClasses.mk (DihedralGroup.sr 0)
  let c4 : ConjClasses (DihedralGroup 4) := ConjClasses.mk (DihedralGroup.sr 1)
  have hcard_eq : ∀ g : DihedralGroup 4,
      Nat.card (ConjClasses.mk g).carrier =
        (Finset.univ.filter fun x : DihedralGroup 4 ↦
          ∃ h : DihedralGroup 4, h * g * h⁻¹ = x).card := by
    intro g
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter fun x : DihedralGroup 4 ↦ ∃ h : DihedralGroup 4, h * g * h⁻¹ = x)]
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    constructor <;> rintro ⟨u, rfl⟩ <;> exact ⟨u⁻¹, by group⟩
  have h0 : Nat.card c0.carrier = 1 := by rw [hcard_eq]; decide
  have h1 : Nat.card c1.carrier = 1 := by rw [hcard_eq]; decide
  have h2 : Nat.card c2.carrier = 2 := by rw [hcard_eq]; decide
  have h3 : Nat.card c3.carrier = 2 := by rw [hcard_eq]; decide
  have h4 : Nat.card c4.carrier = 2 := by rw [hcard_eq]; decide
  have hmem_iff : ∀ g h : DihedralGroup 4,
      ConjClasses.mk g = ConjClasses.mk h ↔ ∃ u : DihedralGroup 4, u * g * u⁻¹ = h := by
    intro g h
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  have hne01 : c0 ≠ c1 := by rw [ne_eq, hmem_iff]; decide
  have hne02 : c0 ≠ c2 := by rw [ne_eq, hmem_iff]; decide
  have hne03 : c0 ≠ c3 := by rw [ne_eq, hmem_iff]; decide
  have hne04 : c0 ≠ c4 := by rw [ne_eq, hmem_iff]; decide
  have hne12 : c1 ≠ c2 := by rw [ne_eq, hmem_iff]; decide
  have hne13 : c1 ≠ c3 := by rw [ne_eq, hmem_iff]; decide
  have hne14 : c1 ≠ c4 := by rw [ne_eq, hmem_iff]; decide
  have hne23 : c2 ≠ c3 := by rw [ne_eq, hmem_iff]; decide
  have hne24 : c2 ≠ c4 := by rw [ne_eq, hmem_iff]; decide
  have hne34 : c3 ≠ c4 := by rw [ne_eq, hmem_iff]; decide
  have huniv : (Finset.univ : Finset (ConjClasses (DihedralGroup 4))) = {c0, c1, c2, c3, c4} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have hc : ({c0, c1, c2, c3, c4} : Finset (ConjClasses (DihedralGroup 4))).card = 5 := by
      simp [hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34]
    rw [Finset.card_univ, Fintype.card_eq_nat_card, hcard_cc, hc]
  have hnum : (∏ C : ConjClasses (DihedralGroup 4), (Nat.card C.carrier : ℚ)) = 8 := by
    rw [huniv]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34,
      not_false_eq_true, and_self, Finset.prod_singleton]
    rw [h0, h1, h2, h3, h4]
    norm_num
  rw [hnum, hden]
  norm_num

end ConcreteWitness

end Group
