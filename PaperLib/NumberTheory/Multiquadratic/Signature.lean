module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.NumberTheory.Multiquadratic.Galois.Exponent
public import TauCeti.NumberTheory.Multiquadratic.Subfield.Classification

import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Squarefree
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.ExponentPrime.Basic
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Embedding
import TauCeti.NumberTheory.Multiquadratic.Galois.Kummer
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Quadratic Subfields, Character Bijection, and Archimedean Signatures of Multiquadratic Fields

For a finite Galois extension $L / K$ in characteristic $\neq 2$ whose Galois group
$\mathrm{Gal}(L / K)$ has exponent dividing $2$, we define
`TauCeti.Multiquadratic.quadraticSubfields` (of cardinality $[L : K] - 1$), construct the
Pontryagin-duality bijection `TauCeti.Multiquadratic.nontrivialCharEquivQuadraticSubfields`
between nontrivial complex characters of $\mathrm{Gal}(L / K)$ and quadratic intermediate fields,
and establish the archimedean signature dichotomy, real/imaginary subfield sign counts, additive
Dirichlet unit-rank decomposition, and roots-of-unity classification ($w(K) \mid 24$, realized
sharply by $\mathbb{Q}(i, \sqrt{2}, \sqrt{-3}) = \mathbb{Q}(\zeta_{24})$) for multiquadratic number
fields $K / \mathbb{Q}$.

## Main declarations

- `TauCeti.Multiquadratic.isAbelianGalois_of_exponent_dvd_two`: a Galois extension whose Galois
  group has exponent dividing $2$ is abelian Galois.
- `TauCeti.Multiquadratic.quadraticSubfields`,
  `TauCeti.Multiquadratic.mem_quadraticSubfields_iff`,
  `TauCeti.Multiquadratic.quadraticSubfieldsEquivSubtype`,
  `TauCeti.Multiquadratic.card_quadraticSubfields`,
  `TauCeti.Multiquadratic.nonemptyFinsetEquivQuadraticSubfields`: the canonical `Finset` of
  quadratic intermediate fields of a finite Galois extension and its cardinality and subset-product
  equivalences.
- `TauCeti.Multiquadratic.sq_eq_one_of_exponent_dvd_two`,
  `TauCeti.Multiquadratic.exponent_monoidHom_dvd_two`,
  `TauCeti.Multiquadratic.card_monoidHom_eq_card_of_exponent_dvd_two`,
  `TauCeti.Multiquadratic.card_aut_monoidHom_eq_finrank`,
  `TauCeti.Multiquadratic.charOfIndexTwo`,
  `TauCeti.Multiquadratic.indexTwoSubgroupEquivNontrivialChar`,
  `TauCeti.Multiquadratic.card_subgroup_index_eq_two`,
  `TauCeti.Multiquadratic.card_subgroup_le_and_index_eq_two`,
  `TauCeti.Multiquadratic.nontrivialCharEquivQuadraticSubfields`,
  `TauCeti.Multiquadratic.nontrivialCharEquivQuadraticSubfieldsMem`: elementary abelian $2$-group
  character group structure, index-$2$ subgroup count $|G| - 1$, and explicit equivalences between
  nontrivial complex characters of $\mathrm{Gal}(L / K)$ and quadratic subfields of $L / K$.
- `TauCeti.Multiquadratic.isTotallyReal_or_isTotallyComplex`,
  `TauCeti.Multiquadratic.exists_complexConj_fixingSubgroup`,
  `TauCeti.Multiquadratic.isTotallyReal_iff_forall_quadraticSubfields`,
  `TauCeti.Multiquadratic.isTotallyReal_iff_forall_discr_pos`,
  `TauCeti.Multiquadratic.isTotallyComplex_iff_exists_quadraticSubfields`,
  `TauCeti.Multiquadratic.isTotallyComplex_iff_exists_discr_neg`,
  `TauCeti.Multiquadratic.two_mul_card_filter_discr_neg_eq_finrank`,
  `TauCeti.Multiquadratic.two_mul_card_filter_discr_pos_add_two_eq_finrank`,
  `TauCeti.Multiquadratic.discr_pos_of_four_le_finrank`,
  `TauCeti.Multiquadratic.units_rank_eq_sum_quadraticSubfields`,
  `TauCeti.Multiquadratic.torsionOrder_eq_two_of_isTotallyReal`,
  `TauCeti.Multiquadratic.torsionOrder_dvd_twenty_four`,
  `TauCeti.Multiquadratic.torsionOrder_mem_finset`,
  `TauCeti.Multiquadratic.adjoin_I_sqrt_two_sqrt_neg_three_eq_adjoin_exp_twenty_four`,
  `TauCeti.Multiquadratic.torsionOrder_adjoin_I_sqrt_two_sqrt_neg_three`: archimedean signature,
  subfield sign counts, discriminant positivity in degree $\ge 4$, additive unit-rank formula,
  torsion-order divisibility $w(K) \mid 24$, and maximal cyclotomic triquadratic realization
  $w(\mathbb{Q}(i, \sqrt{2}, \sqrt{-3})) = 24$.
-/

public section

open IntermediateField Module NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

/-! ### 1. Abelian Galois structure and the `Finset` of quadratic subfields -/

section QuadraticSubfields

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Every Galois extension whose Galois group has exponent dividing $2$ is abelian Galois, since
every element of the Galois group has order dividing $2$ and groups of exponent dividing $2$ are
commutative. -/
theorem isAbelianGalois_of_exponent_dvd_two [IsGalois K L]
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2) : IsAbelianGalois K L := by
  have : IsMulCommutative (L ≃ₐ[K] L) :=
    IsMulCommutative.of_comm <| Commute.of_orderOf_dvd_two fun σ ↦
      orderOf_dvd_of_pow_eq_one (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp σ)
  exact ⟨⟩

variable (K L) in
/-- The canonical finite set of quadratic intermediate fields ($[F : K] = 2$) of a finite Galois
extension $L / K$. -/
@[expose] noncomputable def quadraticSubfields
    [FiniteDimensional K L] [IsGalois K L] : Finset (IntermediateField K L) :=
  have : Finite (IntermediateField K L) :=
    Finite.of_equiv _ (IsGalois.intermediateFieldEquivSubgroup.toEquiv.trans OrderDual.ofDual).symm
  Set.Finite.toFinset (Set.toFinite {F : IntermediateField K L | finrank K F = 2})

variable (K L) in
/-- Definitional expansion of `quadraticSubfields`. -/
theorem quadraticSubfields_def
    [FiniteDimensional K L] [IsGalois K L] :
    quadraticSubfields K L =
      (have : Finite (IntermediateField K L) :=
        Finite.of_equiv _
          (IsGalois.intermediateFieldEquivSubgroup.toEquiv.trans OrderDual.ofDual).symm
       Set.Finite.toFinset (Set.toFinite {F : IntermediateField K L | finrank K F = 2})) :=
  rfl

/-- An intermediate field belongs to `quadraticSubfields K L` if and only if its degree over $K$
is $2$. -/
@[simp, grind =]
theorem mem_quadraticSubfields_iff [FiniteDimensional K L] [IsGalois K L]
    (F : IntermediateField K L) :
    F ∈ quadraticSubfields K L ↔ finrank K F = 2 := by
  simp [quadraticSubfields]

variable (K L) in
/-- Coercion of `quadraticSubfields K L` to `Set` recovers the set of degree-$2$ intermediate
fields. -/
@[simp]
theorem coe_quadraticSubfields
    [FiniteDimensional K L] [IsGalois K L] :
    (quadraticSubfields K L : Set (IntermediateField K L)) =
      {F : IntermediateField K L | finrank K F = 2} := by
  ext F
  simp

variable (K L) in
/-- Canonical equivalence between elements of `quadraticSubfields K L` and the subtype of
degree-$2$ intermediate fields `{F : IntermediateField K L // finrank K F = 2}`. -/
@[expose] def quadraticSubfieldsEquivSubtype
    [FiniteDimensional K L] [IsGalois K L] :
    {F // F ∈ quadraticSubfields K L} ≃ {F : IntermediateField K L // finrank K F = 2} :=
  Equiv.subtypeEquivRight fun F ↦ mem_quadraticSubfields_iff F

/-- Coercing `quadraticSubfieldsEquivSubtype K L F` to `IntermediateField K L` recovers `F.1`. -/
@[simp]
theorem quadraticSubfieldsEquivSubtype_apply [FiniteDimensional K L] [IsGalois K L]
    (F : {F // F ∈ quadraticSubfields K L}) :
    (quadraticSubfieldsEquivSubtype K L F : IntermediateField K L) = F.val :=
  rfl

/-- Coercing `(quadraticSubfieldsEquivSubtype K L).symm F` to `IntermediateField K L` recovers
`F.1`. -/
@[simp]
theorem quadraticSubfieldsEquivSubtype_symm_apply [FiniteDimensional K L] [IsGalois K L]
    (F : {F : IntermediateField K L // finrank K F = 2}) :
    ((quadraticSubfieldsEquivSubtype K L).symm F : IntermediateField K L) = F.val :=
  rfl

/-- Transport of quadratic intermediate fields along an algebra equivalence $E \simeq_K L$. -/
@[expose] def quadraticSubfieldsCongr {E : Type*} [Field E] [Algebra K E] (e : E ≃ₐ[K] L) :
    {F : IntermediateField K E // finrank K F = 2} ≃
      {F : IntermediateField K L // finrank K F = 2} where
  toFun F := ⟨F.val.map e.toAlgHom, by
    rw [← LinearEquiv.finrank_eq (IntermediateField.equivMap F.val e.toAlgHom).toLinearEquiv,
      F.property]⟩
  invFun F := ⟨F.val.comap e.toAlgHom, by
    have hmap : (F.val.comap e.toAlgHom).map e.toAlgHom = F.val :=
      IntermediateField.map_comap_eq_self_of_surjective e.surjective F.val
    rw [LinearEquiv.finrank_eq ((IntermediateField.equivMap _ e.toAlgHom).trans
      (IntermediateField.equivOfEq hmap)).toLinearEquiv, F.property]⟩
  left_inv F := Subtype.ext <| by
    ext x
    change e x ∈ F.val.map e.toAlgHom ↔ x ∈ F.val
    rw [IntermediateField.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv F := Subtype.ext <|
    IntermediateField.map_comap_eq_self_of_surjective e.surjective F.val

/-- Forward evaluation of `quadraticSubfieldsCongr e` maps $F$ to `F.1.map e.toAlgHom`. -/
@[simp]
theorem quadraticSubfieldsCongr_apply {E : Type*} [Field E] [Algebra K E] (e : E ≃ₐ[K] L)
    (F : {F : IntermediateField K E // finrank K F = 2}) :
    (quadraticSubfieldsCongr e F : IntermediateField K L) = F.val.map e.toAlgHom :=
  rfl

/-- Inverse evaluation of `quadraticSubfieldsCongr e` pulls $F$ back to `F.1.comap e.toAlgHom`. -/
@[simp]
theorem quadraticSubfieldsCongr_symm_apply {E : Type*} [Field E] [Algebra K E] (e : E ≃ₐ[K] L)
    (F : {F : IntermediateField K L // finrank K F = 2}) :
    ((quadraticSubfieldsCongr e).symm F : IntermediateField K E) = F.val.comap e.toAlgHom :=
  rfl

/-- Over a field $K$ with $2 \neq 0$, a finite Galois extension $L / K$ whose Galois group has
exponent dividing $2$ has exactly $[L : K] - 1$ quadratic subfields. -/
theorem card_quadraticSubfields [FiniteDimensional K L] [IsGalois K L] [NeZero (2 : K)]
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2) :
    (quadraticSubfields K L).card = finrank K L - 1 := by
  obtain ⟨n, d, root, hroot, hindep, hadjoin, hfin⟩ :=
    exists_root_adjoin_range_eq_top (K := K) (L := L) hexp
  let e : adjoin K (Set.range root) ≃ₐ[K] L :=
    (IntermediateField.equivOfEq hadjoin).trans IntermediateField.topEquiv
  have hcard : (quadraticSubfields K L).card =
      Nat.card {F : IntermediateField K L // finrank K F = 2} := by
    rw [← Fintype.card_coe (quadraticSubfields K L), ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (quadraticSubfieldsEquivSubtype K L)
  rw [hcard, ← Nat.card_congr (quadraticSubfieldsCongr e),
    card_quadratic_intermediateField_adjoin_range hroot hindep,
    Nat.card_eq_fintype_card, Fintype.card_fin, hfin]

/-- When `[L : K] = 1`, `quadraticSubfields K L` is empty. -/
theorem quadraticSubfields_eq_empty_of_finrank_eq_one [FiniteDimensional K L] [IsGalois K L]
    (hL : finrank K L = 1) : quadraticSubfields K L = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro F hF
  rw [mem_quadraticSubfields_iff] at hF
  have hdvd : finrank K F ∣ finrank K L := ⟨finrank F L, (finrank_mul_finrank K F L).symm⟩
  rw [hF, hL] at hdvd
  omega

/-- Under square-class independence over $K$ with $2 \neq 0$, the nonempty finite subsets of the
index type $\iota$ correspond bijectively to the elements of `quadraticSubfields K M` for
$M = K(\mathrm{root}_i : i \in \iota)$ via $S \mapsto K(\prod_{i \in S} \mathrm{root}_i)$. -/
@[expose] noncomputable def nonemptyFinsetEquivQuadraticSubfields {ι : Type*} [Finite ι]
    [NeZero (2 : K)] {d : ι → K} {root : ι → L}
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) :
    let _ : FiniteDimensional K (adjoin K (Set.range root)) := finiteDimensional_adjoin_range hroot
    let _ : IsGalois K (adjoin K (Set.range root)) := isGalois hroot
    {S : Finset ι // S.Nonempty} ≃ {F // F ∈ quadraticSubfields K (adjoin K (Set.range root))} :=
  let _ : FiniteDimensional K (adjoin K (Set.range root)) := finiteDimensional_adjoin_range hroot
  let _ : IsGalois K (adjoin K (Set.range root)) := isGalois hroot
  (nonemptyFinsetEquivQuadraticSubfield hroot hindep).trans
    (quadraticSubfieldsEquivSubtype K (adjoin K (Set.range root))).symm

/-- `nonemptyFinsetEquivQuadraticSubfields` sends a nonempty subset $S$ to
$K(\prod_{i \in S} \mathrm{root}_i)$. -/
theorem nonemptyFinsetEquivQuadraticSubfields_apply {ι : Type*} [Finite ι] [NeZero (2 : K)]
    {d : ι → K} {root : ι → L}
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (S : {S : Finset ι // S.Nonempty}) :
    let _ : FiniteDimensional K (adjoin K (Set.range root)) := finiteDimensional_adjoin_range hroot
    let _ : IsGalois K (adjoin K (Set.range root)) := isGalois hroot
    (nonemptyFinsetEquivQuadraticSubfields hroot hindep S :
        IntermediateField K (adjoin K (Set.range root))) =
      adjoin K {prodRootMem (K := K) root S.val} := by
  let _ : FiniteDimensional K (adjoin K (Set.range root)) := finiteDimensional_adjoin_range hroot
  let _ : IsGalois K (adjoin K (Set.range root)) := isGalois hroot
  change ((quadraticSubfieldsEquivSubtype K (adjoin K (Set.range root))).symm
    (nonemptyFinsetEquivQuadraticSubfield hroot hindep S) :
      IntermediateField K (adjoin K (Set.range root))) = _
  rw [quadraticSubfieldsEquivSubtype_symm_apply, nonemptyFinsetEquivQuadraticSubfield_apply,
    quadraticSubfieldOfFinset_val]

end QuadraticSubfields

/-! ### 2. Character–hyperplane bijection -/

section CharacterBijection

private lemma complex_units_neg_one_ne_one : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have h1 : (-1 : ℂ) = 1 := congrArg Units.val h
  norm_num at h1

/-- Every complex linear character of a group of exponent dividing $2$ takes values in
$\{1, -1\} \subseteq \mathbb{C}^\times$. -/
theorem apply_eq_one_or_neg_one_of_exponent_dvd_two {G : Type*} [Group G]
    (hexp : Monoid.exponent G ∣ 2) (χ : G →* ℂˣ) (g : G) :
    χ g = 1 ∨ χ g = -1 := by
  have h1 : χ g ^ 2 = 1 := by
    rw [← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g, map_one]
  have hsq : (χ g : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by simp [h]))

/-- Every complex character $\chi \in \mathrm{Hom}(G, \mathbb{C}^\times)$ of a group $G$ of exponent
dividing $2$ satisfies $\chi^2 = 1$. -/
theorem sq_eq_one_of_exponent_dvd_two {G : Type*} [Group G]
    (hexp : Monoid.exponent G ∣ 2) (χ : G →* ℂˣ) : χ ^ 2 = 1 := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow,
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g, map_one]

/-- When $G$ has exponent dividing $2$, the complex character group
$\mathrm{Hom}(G, \mathbb{C}^\times)$ is an elementary abelian $2$-group
(`Monoid.exponent (G →* ℂˣ) ∣ 2`). -/
theorem exponent_monoidHom_dvd_two {G : Type*} [Group G]
    (hexp : Monoid.exponent G ∣ 2) : Monoid.exponent (G →* ℂˣ) ∣ 2 :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (sq_eq_one_of_exponent_dvd_two hexp)

/-- For any finite group $G$ of exponent dividing $2$, the complex character group
$\widehat{G} = \mathrm{Hom}(G, \mathbb{C}^\times)$ has the same cardinality as $G$. -/
theorem card_monoidHom_eq_card_of_exponent_dvd_two {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G ∣ 2) :
    Nat.card (G →* ℂˣ) = Nat.card G := by
  have : IsMulCommutative G :=
    IsMulCommutative.of_comm <| Commute.of_orderOf_dvd_two fun g ↦
      orderOf_dvd_of_pow_eq_one (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g)
  have hexpAb : Monoid.exponent (Group.Abelianization G) ∣ 2 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    refine fun x ↦ QuotientGroup.induction_on x fun g ↦ ?_
    change Group.Abelianization.of g ^ 2 = 1
    rw [← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g, map_one]
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Group.Abelianization G)) := .of_dvd ℂ hexpAb
  open scoped IsMulCommutative in
  have hcomm_triv : commutator G = ⊥ := by
    rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
    rintro x ⟨a, b, rfl⟩; simp [commutatorElement_def, mul_comm a b]
  have habEquiv : G ≃* Group.Abelianization G := MulEquiv.ofBijective Group.Abelianization.of
    ⟨fun a b hab ↦ by
      have h1 : a * b⁻¹ ∈ commutator G := by
        rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
      rwa [hcomm_triv, Subgroup.mem_bot, mul_inv_eq_one] at h1,
      fun x ↦ QuotientGroup.induction_on x fun g ↦ ⟨g, rfl⟩⟩
  rw [TauCeti.card_monoidHom_eq_card_abelianization G ℂ, ← Nat.card_congr habEquiv.toEquiv]

/-- The unique quadratic character $\chi_H : G \to \mathbb{C}^\times$ with kernel equal to a given
index-$2$ subgroup $H \le G$, sending $H$ to $1$ and $G \setminus H$ to $-1$. -/
@[expose] noncomputable def charOfIndexTwo {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) : G →* ℂˣ where
  toFun g := by classical exact if g ∈ H then 1 else -1
  map_one' := by simp [one_mem]
  map_mul' a b := by
    classical
    simp only [Subgroup.mul_mem_iff_of_index_two hH]
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ha, hb]

/-- Definitional evaluation formula for `charOfIndexTwo` on elements of $H$. -/
@[simp]
theorem charOfIndexTwo_apply_of_mem {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) {g : G} (hg : g ∈ H) :
    charOfIndexTwo hH g = 1 := by
  classical
  simp [charOfIndexTwo, hg]

/-- Definitional evaluation formula for `charOfIndexTwo` outside $H$. -/
@[simp]
theorem charOfIndexTwo_apply_of_notMem {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) {g : G} (hg : g ∉ H) :
    charOfIndexTwo hH g = -1 := by
  classical
  simp [charOfIndexTwo, hg]

/-- The kernel of the quadratic character `charOfIndexTwo hH` is the index-$2$ subgroup $H$. -/
@[simp]
theorem ker_charOfIndexTwo {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2) :
    (charOfIndexTwo hH).ker = H := by
  ext g
  by_cases hg : g ∈ H
  · simp only [MonoidHom.mem_ker, charOfIndexTwo_apply_of_mem hH hg, hg]
  · simp only [MonoidHom.mem_ker, charOfIndexTwo_apply_of_notMem hH hg,
      complex_units_neg_one_ne_one, hg]

/-- The quadratic character `charOfIndexTwo hH` of an index-$2$ subgroup is nontrivial. -/
theorem charOfIndexTwo_ne_one {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2) :
    charOfIndexTwo hH ≠ 1 := by
  intro h
  have hker := congrArg MonoidHom.ker h
  rw [ker_charOfIndexTwo hH, MonoidHom.ker_one] at hker
  rw [hker, Subgroup.index_top] at hH
  omega

/-- For a group $G$ of exponent dividing $2$, a complex character $\chi : G \to \mathbb{C}^\times$
has kernel of index $2$ if and only if $\chi \neq 1$. -/
theorem ker_index_eq_two_iff_ne_one {G : Type*} [Group G] (hexp : Monoid.exponent G ∣ 2)
    (χ : G →* ℂˣ) : χ.ker.index = 2 ↔ χ ≠ 1 := by
  constructor
  · intro h h1
    rw [h1, MonoidHom.ker_one, Subgroup.index_top] at h
    omega
  · intro hχ
    have hex : ∃ a, χ a = -1 := by
      by_contra! hall
      apply hχ
      refine DFunLike.ext _ _ fun g ↦ ?_
      exact (apply_eq_one_or_neg_one_of_exponent_dvd_two hexp χ g).resolve_right (hall g)
    obtain ⟨a, ha⟩ := hex
    rw [Subgroup.index_eq_two_iff]
    refine ⟨a, fun b ↦ ?_⟩
    simp only [MonoidHom.mem_ker, map_mul, ha, xor_iff_iff_not]
    rcases apply_eq_one_or_neg_one_of_exponent_dvd_two hexp χ b with hb | hb
    · simp only [hb, one_mul, complex_units_neg_one_ne_one, not_true_eq_false]
    · simp only [hb, neg_mul_neg, one_mul, complex_units_neg_one_ne_one, not_false_eq_true]

/-- Every nontrivial complex character of a group of exponent dividing $2$ is uniquely determined
by its index-$2$ kernel via `charOfIndexTwo`. -/
theorem eq_charOfIndexTwo_of_ne_one {G : Type*} [Group G] (hexp : Monoid.exponent G ∣ 2)
    {χ : G →* ℂˣ} (hχ : χ ≠ 1) :
    χ = charOfIndexTwo ((ker_index_eq_two_iff_ne_one hexp χ).mpr hχ) := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  by_cases hg : g ∈ χ.ker
  · rw [charOfIndexTwo_apply_of_mem _ hg]
    exact hg
  · rw [charOfIndexTwo_apply_of_notMem _ hg]
    exact (apply_eq_one_or_neg_one_of_exponent_dvd_two hexp χ g).resolve_left hg

/-- Explicit equivalence between subgroups of index $2$ in a group $G$ of exponent dividing $2$ and
nontrivial complex characters of $G$. -/
@[expose] noncomputable def indexTwoSubgroupEquivNontrivialChar {G : Type*} [Group G]
    (hexp : Monoid.exponent G ∣ 2) :
    {H : Subgroup G // H.index = 2} ≃ {χ : G →* ℂˣ // χ ≠ 1} where
  toFun H := ⟨charOfIndexTwo H.property, charOfIndexTwo_ne_one H.property⟩
  invFun χ := ⟨χ.val.ker, (ker_index_eq_two_iff_ne_one hexp χ.val).mpr χ.property⟩
  left_inv H := Subtype.ext (ker_charOfIndexTwo H.property)
  right_inv χ := Subtype.ext (eq_charOfIndexTwo_of_ne_one hexp χ.property).symm

/-- Forward evaluation of `indexTwoSubgroupEquivNontrivialChar hexp` maps $H$ to
`charOfIndexTwo H.2`. -/
@[simp]
theorem indexTwoSubgroupEquivNontrivialChar_apply {G : Type*} [Group G]
    (hexp : Monoid.exponent G ∣ 2) (H : {H : Subgroup G // H.index = 2}) (g : G) :
    (indexTwoSubgroupEquivNontrivialChar hexp H).val g = charOfIndexTwo H.property g :=
  rfl

/-- Inverse evaluation of `indexTwoSubgroupEquivNontrivialChar hexp` maps $\chi$ to its kernel
`χ.1.ker`. -/
@[simp]
theorem indexTwoSubgroupEquivNontrivialChar_symm_apply {G : Type*} [Group G]
    (hexp : Monoid.exponent G ∣ 2) (χ : {χ : G →* ℂˣ // χ ≠ 1}) :
    ((indexTwoSubgroupEquivNontrivialChar hexp).symm χ : Subgroup G) = χ.val.ker :=
  rfl

/-- In a finite group of exponent dividing `2`, the subgroups of index `2` correspond to the
nontrivial complex characters, so there are `|G| - 1` of them. -/
theorem card_subgroup_index_eq_two {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G ∣ 2) :
    Nat.card {H : Subgroup G // H.index = 2} = Nat.card G - 1 := by
  classical
  have hfin : Finite (G →* ℂˣ) :=
    Nat.finite_of_card_ne_zero <| by
      rw [card_monoidHom_eq_card_of_exponent_dvd_two hexp]
      exact Nat.card_pos.ne'
  let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite (G →* ℂˣ)
  have hcompl : Fintype.card {χ : G →* ℂˣ // χ ≠ 1} = Fintype.card (G →* ℂˣ) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Nat.card_congr (indexTwoSubgroupEquivNontrivialChar hexp), Nat.card_eq_fintype_card,
    hcompl, ← Nat.card_eq_fintype_card, card_monoidHom_eq_card_of_exponent_dvd_two hexp]

/-- In a finite group `G` of exponent dividing `2`, the subgroups of index `2` containing a
given subgroup `N` correspond to the subgroups of index `2` in `G ⧸ N`, so there are `N.index - 1`
of them. -/
theorem card_subgroup_le_and_index_eq_two {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G ∣ 2) (N : Subgroup G) :
    Nat.card {H : Subgroup G // N ≤ H ∧ H.index = 2} = N.index - 1 := by
  have : IsMulCommutative G :=
    IsMulCommutative.of_comm <| Commute.of_orderOf_dvd_two fun g ↦
      orderOf_dvd_of_pow_eq_one (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g)
  let _ : N.Normal := Subgroup.normal_of_isMulCommutative N
  have hexpQ : Monoid.exponent (G ⧸ N) ∣ 2 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    rw [← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g, map_one]
  have hbij : {H : Subgroup G // N ≤ H ∧ H.index = 2} ≃
      {H' : Subgroup (G ⧸ N) // H'.index = 2} :=
    { toFun := fun ⟨H, hNH, hH⟩ ↦ ⟨H.map (QuotientGroup.mk' N), by
        have hcomap : (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H := by
          rw [QuotientGroup.comap_map_mk', sup_of_le_right hNH]
        rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), hcomap, hH]⟩
      invFun := fun ⟨H', hH'⟩ ↦ ⟨H'.comap (QuotientGroup.mk' N),
        QuotientGroup.le_comap_mk' N H',
        by rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), hH']⟩
      left_inv := fun ⟨H, hNH, _⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [QuotientGroup.comap_map_mk', sup_of_le_right hNH]
      right_inv := fun ⟨H', _⟩ ↦ Subtype.ext <| by
        dsimp only
        exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) H' }
  rw [Nat.card_congr hbij, card_subgroup_index_eq_two hexpQ, ← Subgroup.index_eq_card]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- For a finite Galois extension $L / K$ whose Galois group has exponent dividing $2$, the complex
character group $\mathrm{Hom}(\mathrm{Gal}(L / K), \mathbb{C}^\times)$ has cardinality $[L : K]$. -/
theorem card_aut_monoidHom_eq_finrank
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2) :
    Nat.card ((L ≃ₐ[K] L) →* ℂˣ) = finrank K L := by
  rw [card_monoidHom_eq_card_of_exponent_dvd_two hexp, IsGalois.card_aut_eq_finrank]

/-- In a finite Galois extension $L / K$ whose Galois group has exponent dividing $2$, the fixed
field $L^{\ker \chi}$ of a complex character $\chi : \mathrm{Gal}(L / K) \to \mathbb{C}^\times$ is
quadratic over $K$ if and only if $\chi \neq 1$. -/
theorem finrank_fixedField_ker_eq_two_iff_ne_one
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2) (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    finrank K (fixedField χ.ker) = 2 ↔ χ ≠ 1 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField, ker_index_eq_two_iff_ne_one hexp]

/-- Explicit equivalence between nontrivial complex characters
$\chi : \mathrm{Gal}(L / K) \to \mathbb{C}^\times$ and quadratic intermediate fields of $L / K$
when $\mathrm{Gal}(L / K)$ has exponent dividing $2$, sending $\chi$ to $L^{\ker \chi}$ and a
quadratic subfield $F$ to the unique quadratic character with kernel `F.fixingSubgroup`. -/
@[expose] noncomputable def nontrivialCharEquivQuadraticSubfields
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2) :
    {χ : (L ≃ₐ[K] L) →* ℂˣ // χ ≠ 1} ≃ {F : IntermediateField K L // finrank K F = 2} where
  toFun χ := ⟨fixedField χ.val.ker,
    (finrank_fixedField_ker_eq_two_iff_ne_one hexp χ.val).mpr χ.property⟩
  invFun F :=
    have hidx : F.val.fixingSubgroup.index = 2 := by
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index, F.property]
    ⟨charOfIndexTwo hidx, charOfIndexTwo_ne_one hidx⟩
  left_inv χ := Subtype.ext <| by
    dsimp only
    have hidx : (fixedField χ.val.ker).fixingSubgroup.index = 2 := by
      rw [IntermediateField.fixingSubgroup_fixedField]
      exact (ker_index_eq_two_iff_ne_one hexp χ.val).mpr χ.property
    refine DFunLike.ext _ _ fun σ ↦ ?_
    by_cases hσ : σ ∈ χ.val.ker
    · have hσ' : σ ∈ (fixedField χ.val.ker).fixingSubgroup := by
        rwa [IntermediateField.fixingSubgroup_fixedField]
      rw [charOfIndexTwo_apply_of_mem hidx hσ']
      exact hσ.symm
    · have hσ' : σ ∉ (fixedField χ.val.ker).fixingSubgroup := by
        rwa [IntermediateField.fixingSubgroup_fixedField]
      rw [charOfIndexTwo_apply_of_notMem hidx hσ']
      exact ((apply_eq_one_or_neg_one_of_exponent_dvd_two hexp χ.val σ).resolve_left hσ).symm
  right_inv F := Subtype.ext <| by
    dsimp only
    rw [ker_charOfIndexTwo, IsGalois.fixedField_fixingSubgroup]

/-- Forward evaluation of `nontrivialCharEquivQuadraticSubfields hexp` maps $\chi$ to the fixed
field `fixedField χ.1.ker`. -/
@[simp]
theorem nontrivialCharEquivQuadraticSubfields_apply
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2)
    (χ : {χ : (L ≃ₐ[K] L) →* ℂˣ // χ ≠ 1}) :
    (nontrivialCharEquivQuadraticSubfields hexp χ : IntermediateField K L) =
      fixedField χ.val.ker :=
  rfl

/-- Inverse evaluation of `nontrivialCharEquivQuadraticSubfields hexp` maps a quadratic subfield $F$
to the quadratic character `charOfIndexTwo` of its fixing subgroup. -/
@[simp]
theorem nontrivialCharEquivQuadraticSubfields_symm_apply
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2)
    (F : {F : IntermediateField K L // finrank K F = 2}) (σ : L ≃ₐ[K] L) :
    ((nontrivialCharEquivQuadraticSubfields hexp).symm F).val σ =
      charOfIndexTwo (H := F.val.fixingSubgroup)
        (by rw [← IntermediateField.finrank_eq_fixingSubgroup_index, F.property]) σ :=
  rfl

/-- Equivalence between nontrivial complex characters of $\mathrm{Gal}(L / K)$ and members of the
canonical `Finset` `quadraticSubfields K L`. -/
@[expose] noncomputable def nontrivialCharEquivQuadraticSubfieldsMem
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2) :
    {χ : (L ≃ₐ[K] L) →* ℂˣ // χ ≠ 1} ≃ {F // F ∈ quadraticSubfields K L} :=
  (nontrivialCharEquivQuadraticSubfields hexp).trans (quadraticSubfieldsEquivSubtype K L).symm

/-- Forward evaluation of `nontrivialCharEquivQuadraticSubfieldsMem hexp` maps $\chi$ to the fixed
field `fixedField χ.1.ker`. -/
@[simp]
theorem nontrivialCharEquivQuadraticSubfieldsMem_apply
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2)
    (χ : {χ : (L ≃ₐ[K] L) →* ℂˣ // χ ≠ 1}) :
    (nontrivialCharEquivQuadraticSubfieldsMem hexp χ : IntermediateField K L) =
      fixedField χ.val.ker :=
  rfl

/-- Inverse evaluation of `nontrivialCharEquivQuadraticSubfieldsMem hexp` maps a member $F$ of
`quadraticSubfields K L` to the quadratic character `charOfIndexTwo` of its fixing subgroup. -/
@[simp]
theorem nontrivialCharEquivQuadraticSubfieldsMem_symm_apply
    (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2)
    (F : {F // F ∈ quadraticSubfields K L}) (σ : L ≃ₐ[K] L) :
    ((nontrivialCharEquivQuadraticSubfieldsMem hexp).symm F).val σ =
      charOfIndexTwo (H := F.val.fixingSubgroup)
        (by rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
          (mem_quadraticSubfields_iff F.val).mp F.property]) σ :=
  rfl

end CharacterBijection

/-! ### 3. Archimedean signature, unit rank, and torsion order -/

section ArchimedeanSignature

/-- Every Galois number field over $\mathbb{Q}$ is either totally real or totally complex, because
$\mathrm{Gal}(K / \mathbb{Q})$ acts transitively on the infinite places of $K$ and preserves
reality. -/
theorem isTotallyReal_or_isTotallyComplex (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    IsTotallyReal K ∨ IsTotallyComplex K := by
  by_cases h : IsTotallyComplex K
  · exact Or.inr h
  · rw [isTotallyComplex_iff, not_forall] at h
    obtain ⟨w₀, hw₀⟩ := h
    rw [InfinitePlace.not_isComplex_iff_isReal] at hw₀
    refine Or.inl ⟨fun w ↦ ?_⟩
    rw [InfinitePlace.isReal_iff] at hw₀ ⊢
    obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
      w₀.embedding w.embedding (by ext; simp)
    rw [← hσ]
    exact hw₀.comp _

/-- A quadratic number field has positive discriminant if and only if it is totally real. -/
theorem discr_pos_iff_isTotallyReal_of_finrank_eq_two {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) : 0 < NumberField.discr F ↔ IsTotallyReal F := by
  constructor
  · exact fun hd ↦ IsTotallyReal.of_zero_lt_discr hd (by omega)
  · intro hreal
    let _ := hreal
    rw [← InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr,
      IsTotallyReal.nrComplexPlaces_eq_zero]
    exact Even.zero

/-- A quadratic number field has negative discriminant if and only if it is totally complex. -/
theorem discr_neg_iff_isTotallyComplex_of_finrank_eq_two {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) : NumberField.discr F < 0 ↔ IsTotallyComplex F := by
  constructor
  · intro hd
    have hc := InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hd (by omega)
    have hsum := InfinitePlace.card_add_two_mul_card_eq_rank F
    rw [← nrRealPlaces_eq_zero_iff]
    omega
  · intro hcomp
    have hnot : ¬ 0 < NumberField.discr F := by
      rw [discr_pos_iff_isTotallyReal_of_finrank_eq_two hF]
      exact @IsTotallyComplex.not_isTotallyReal F _ _ hcomp
    have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
    omega

/-- In a finite group $G$ of exponent dividing $2$, if $c \in G$ is a nontrivial involution, then
twice the number of index-$2$ subgroups avoiding $c$ equals $|G|$. -/
private lemma two_mul_card_index_two_notMem {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G ∣ 2) {c : G} (hc : c ≠ 1) :
    2 * Nat.card {H : Subgroup G // H.index = 2 ∧ c ∉ H} = Nat.card G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := fun a b ↦ (Commute.of_orderOf_dvd_two
    (fun g ↦ orderOf_dvd_of_pow_eq_one (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g))
    a b).eq }
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd ℂ hexp
  let e : {φ : G →* ℂˣ // ¬ Subgroup.zpowers c ≤ φ.ker} ≃
      {H : Subgroup G // H.index = 2 ∧ c ∉ H} :=
    { toFun := fun ⟨φ, hφ⟩ ↦
        have hne : φ ≠ 1 := fun h1 ↦ hφ (by rw [h1, MonoidHom.ker_one]; exact le_top)
        ⟨φ.ker, (ker_index_eq_two_iff_ne_one hexp φ).mpr hne,
          fun hc_mem ↦ hφ (Subgroup.zpowers_le.mpr hc_mem)⟩
      invFun := fun ⟨H, hH, hcH⟩ ↦
        ⟨charOfIndexTwo hH, fun hle ↦ hcH (ker_charOfIndexTwo hH ▸ hle (Subgroup.mem_zpowers c))⟩
      left_inv := fun ⟨φ, hφ⟩ ↦ Subtype.ext <| by
        have hne : φ ≠ 1 := fun h1 ↦ hφ (by rw [h1, MonoidHom.ker_one]; exact le_top)
        exact (eq_charOfIndexTwo_of_ne_one hexp hne).symm
      right_inv := fun ⟨H, hH, _⟩ ↦ Subtype.ext (ker_charOfIndexTwo hH) }
  have hcard := CommGroup.card_monoidHom_not_le_ker (G := G) ℂ (Subgroup.zpowers c)
  have hquot : Nat.card G = Nat.card (G ⧸ Subgroup.zpowers c) * 2 := by
    have hmul := Subgroup.index_mul_card (Subgroup.zpowers c)
    have hord : Nat.card (Subgroup.zpowers c) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp c) hc
    rw [Subgroup.index_eq_card, hord] at hmul
    exact hmul.symm
  rw [← Nat.card_congr e, hcard]
  omega

/-- In a totally complex Galois number field $K / \mathbb{Q}$ of exponent dividing $2$, there is a
nontrivial complex-conjugation automorphism $c \in \mathrm{Gal}(K / \mathbb{Q})$ that acts as
complex conjugation under every complex embedding $\psi : K \hookrightarrow \mathbb{C}$, and an
intermediate field $F$ is totally real if and only if $c$ fixes $F$ pointwise. -/
theorem exists_complexConj_fixingSubgroup {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    ∃ c : K ≃ₐ[ℚ] K, c ≠ 1 ∧ (∀ ψ : K →+* ℂ, ComplexEmbedding.IsConj ψ c) ∧
      ∀ F : IntermediateField ℚ K, IsTotallyReal F ↔ c ∈ F.fixingSubgroup := by
  let _ : IsAbelianGalois ℚ K := isAbelianGalois_of_exponent_dvd_two hexp
  open scoped IsMulCommutative in
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  obtain ⟨c, hc₁⟩ : ∃ c : K ≃ₐ[ℚ] K, ComplexEmbedding.IsConj φ c :=
    InfinitePlace.exists_isConj_of_isRamified <|
      InfinitePlace.isRamified_iff.mpr
        ⟨IsTotallyComplex.isComplex (InfinitePlace.mk φ), IsTotallyReal.isReal _⟩
  have hc_all : ∀ ψ : K →+* ℂ, ComplexEmbedding.IsConj ψ c := by
    intro ψ
    obtain ⟨ν, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
      φ ψ (by ext; simp)
    have hcomm : c = ν.symm⁻¹ * c * ν.symm := by
      have : IsMulCommutative (K ≃ₐ[ℚ] K) := inferInstance
      simp
    rw [hcomm]
    exact hc₁.comp _
  have hc_ne : c ≠ 1 :=
    (ComplexEmbedding.isConj_ne_one_iff hc₁).mpr (IsTotallyComplex.complexEmbedding_not_isReal φ)
  refine ⟨c, hc_ne, hc_all, fun F ↦ ?_⟩
  have hsub : IsTotallyReal F ↔ IsTotallyReal F.toSubfield :=
    isTotallyReal_iff_ofRingEquiv (RingEquiv.refl F)
  rw [hsub, isTotallyReal_iff_le_maximalRealSubfield]
  constructor
  · intro hle
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hx' : x ∈ maximalRealSubfield K := hle hx
    rw [mem_maximalRealSubfield_iff] at hx'
    apply φ.injective
    rw [(hc_all φ).eq x, hx' φ]
  · intro hcF x hx
    rw [mem_maximalRealSubfield_iff]
    intro ψ
    have hcx : c x = x := (IntermediateField.mem_fixingSubgroup_iff F c).mp hcF x hx
    rw [← (hc_all ψ).eq x, hcx]

/-- A multiquadratic number field $K / \mathbb{Q}$ is totally real if and only if every quadratic
subfield of $K$ is totally real. -/
theorem isTotallyReal_iff_forall_quadraticSubfields {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    IsTotallyReal K ↔ ∀ F ∈ quadraticSubfields ℚ K, IsTotallyReal F := by
  constructor
  · intro hK F _
    let _ := hK
    exact IsTotallyReal.of_algebra F K
  · intro hall
    rcases isTotallyReal_or_isTotallyComplex K with hreal | hcomp
    · exact hreal
    · exfalso
      let _ := hcomp
      obtain ⟨c, hc_ne, -, hc_fix⟩ := exists_complexConj_fixingSubgroup hexp
      obtain ⟨H, hH_idx, hcH⟩ :=
        TauCeti.exists_index_eq_two_notMem_of_exponent_dvd_two hexp hc_ne
      let F : IntermediateField ℚ K := fixedField H
      have hF_mem : F ∈ quadraticSubfields ℚ K := by
        rw [mem_quadraticSubfields_iff, IntermediateField.finrank_eq_fixingSubgroup_index,
          IntermediateField.fixingSubgroup_fixedField, hH_idx]
      have hcF : c ∈ F.fixingSubgroup := (hc_fix F).mp (hall F hF_mem)
      rw [IntermediateField.fixingSubgroup_fixedField] at hcF
      exact hcH hcF

/-- A multiquadratic number field $K / \mathbb{Q}$ is totally real if and only if every quadratic
subfield of $K$ has positive discriminant. -/
theorem isTotallyReal_iff_forall_discr_pos {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    IsTotallyReal K ↔ ∀ F ∈ quadraticSubfields ℚ K, 0 < NumberField.discr F := by
  rw [isTotallyReal_iff_forall_quadraticSubfields hexp]
  refine forall₂_congr fun F hF ↦ ?_
  exact (discr_pos_iff_isTotallyReal_of_finrank_eq_two
    ((mem_quadraticSubfields_iff F).mp hF)).symm

/-- A multiquadratic number field $K / \mathbb{Q}$ is totally complex if and only if it contains at
least one totally complex quadratic subfield. -/
theorem isTotallyComplex_iff_exists_quadraticSubfields {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    IsTotallyComplex K ↔ ∃ F ∈ quadraticSubfields ℚ K, IsTotallyComplex F := by
  constructor
  · intro hcomp
    have hnot : ¬ IsTotallyReal K := @IsTotallyComplex.not_isTotallyReal K _ _ hcomp
    rw [isTotallyReal_iff_forall_quadraticSubfields hexp] at hnot
    push Not at hnot
    obtain ⟨F, hF_mem, hF_not⟩ := hnot
    have hF_deg : finrank ℚ F = 2 := (mem_quadraticSubfields_iff F).mp hF_mem
    let _ : Algebra.IsQuadraticExtension ℚ F := ⟨hF_deg⟩
    rcases isTotallyReal_or_isTotallyComplex F with hF_real | hF_comp
    · exact absurd hF_real hF_not
    · exact ⟨F, hF_mem, hF_comp⟩
  · rintro ⟨F, _, hF_comp⟩
    let _ := hF_comp
    exact isTotallyComplex_of_algebra F K

/-- A multiquadratic number field $K / \mathbb{Q}$ is totally complex if and only if it contains at
least one quadratic subfield of negative discriminant. -/
theorem isTotallyComplex_iff_exists_discr_neg {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    IsTotallyComplex K ↔ ∃ F ∈ quadraticSubfields ℚ K, NumberField.discr F < 0 := by
  rw [isTotallyComplex_iff_exists_quadraticSubfields hexp]
  refine exists_congr fun F ↦ and_congr_right fun hF ↦ ?_
  exact (discr_neg_iff_isTotallyComplex_of_finrank_eq_two
    ((mem_quadraticSubfields_iff F).mp hF)).symm

/-- In a totally complex multiquadratic number field $K / \mathbb{Q}$, exactly half of the degree
$[K : \mathbb{Q}]$ is accounted for by imaginary quadratic subfields: twice the number of quadratic
subfields of negative discriminant equals $[K : \mathbb{Q}]$. -/
theorem two_mul_card_filter_discr_neg_eq_finrank {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    2 * ((quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0)).card = finrank ℚ K := by
  classical
  obtain ⟨c, hc_ne, -, hc_fix⟩ := exists_complexConj_fixingSubgroup hexp
  set S_neg := (quadraticSubfields ℚ K).filter
    (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0)
  have hbij : {F // F ∈ S_neg} ≃ {H : Subgroup (K ≃ₐ[ℚ] K) // H.index = 2 ∧ c ∉ H} :=
    { toFun := fun ⟨F, hF⟩ ↦
        have hmem := (Finset.mem_filter.mp hF).1
        have hneg := (Finset.mem_filter.mp hF).2
        have hdeg : finrank ℚ F = 2 := (mem_quadraticSubfields_iff F).mp hmem
        have hcomp : IsTotallyComplex F :=
          (discr_neg_iff_isTotallyComplex_of_finrank_eq_two hdeg).mp hneg
        ⟨F.fixingSubgroup,
          by rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hdeg],
          fun hcF ↦ @IsTotallyComplex.not_isTotallyReal F _ _ hcomp ((hc_fix F).mpr hcF)⟩
      invFun := fun ⟨H, hH, hcH⟩ ↦
        let F : IntermediateField ℚ K := fixedField H
        have hdeg : finrank ℚ F = 2 := by
          rw [IntermediateField.finrank_eq_fixingSubgroup_index,
            IntermediateField.fixingSubgroup_fixedField, hH]
        have hnot_real : ¬ IsTotallyReal F := fun hr ↦
          hcH (by
            have h := (hc_fix F).mp hr
            rwa [IntermediateField.fixingSubgroup_fixedField] at h)
        have hneg : NumberField.discr F < 0 := by
          have hnot_pos : ¬ 0 < NumberField.discr F := by
            rw [discr_pos_iff_isTotallyReal_of_finrank_eq_two hdeg]
            exact hnot_real
          have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
          omega
        ⟨F, Finset.mem_filter.mpr ⟨(mem_quadraticSubfields_iff F).mpr hdeg, hneg⟩⟩
      left_inv := fun ⟨F, _⟩ ↦ Subtype.ext (IsGalois.fixedField_fixingSubgroup F)
      right_inv := fun ⟨H, _, _⟩ ↦ Subtype.ext (IntermediateField.fixingSubgroup_fixedField H) }
  have hcard : S_neg.card = Nat.card {H : Subgroup (K ≃ₐ[ℚ] K) // H.index = 2 ∧ c ∉ H} := by
    rw [← Fintype.card_coe S_neg, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr hbij
  rw [hcard, two_mul_card_index_two_notMem hexp hc_ne, IsGalois.card_aut_eq_finrank]

/-- In a totally complex multiquadratic number field $K / \mathbb{Q}$, the number of real quadratic
subfields is $[K : \mathbb{Q}] / 2 - 1$, written subtraction-free as
$2 \cdot \#\{F \mid \mathrm{discr}(F) > 0\} + 2 = [K : \mathbb{Q}]$. -/
theorem two_mul_card_filter_discr_pos_add_two_eq_finrank {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    2 * ((quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)).card + 2 = finrank ℚ K := by
  classical
  have htot := card_quadraticSubfields (K := ℚ) (L := K) hexp
  have hneg := two_mul_card_filter_discr_neg_eq_finrank hexp
  have hcompl : (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0) =
      (quadraticSubfields ℚ K).filter
        (fun F : IntermediateField ℚ K ↦ ¬ 0 < NumberField.discr F) := by
    refine Finset.filter_congr fun F _ ↦ ?_
    have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
    omega
  have hpart := Finset.card_filter_add_card_filter_not (s := quadraticSubfields ℚ K)
    (p := fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)
  rw [← hcompl] at hpart
  have hpos_deg : 1 ≤ finrank ℚ K := Module.finrank_pos
  omega

/-- Every multiquadratic number field $K / \mathbb{Q}$ of degree $[K : \mathbb{Q}] \ge 4$ has
strictly positive discriminant $\mathrm{discr}(K) > 0$: if $K$ is totally real then $r_2(K) = 0$ is
even, and if $K$ is totally complex then $[K : \mathbb{Q}] = 2^n \ge 4$ is divisible by $4$, so
$r_2(K) = [K : \mathbb{Q}] / 2$ is also even. -/
theorem discr_pos_of_four_le_finrank {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : 4 ≤ finrank ℚ K) :
    0 < NumberField.discr K := by
  rw [← InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr]
  rcases isTotallyReal_or_isTotallyComplex K with hreal | hcomp
  · let _ := hreal
    rw [IsTotallyReal.nrComplexPlaces_eq_zero]
    exact Even.zero
  · let _ := hcomp
    obtain ⟨n, -, -, -, -, -, hfin⟩ :=
      exists_root_adjoin_range_eq_top (K := ℚ) (L := K) hexp
    have hn2 : 2 ≤ n := by
      by_contra! hlt
      interval_cases n <;> omega
    have h2r2 : finrank ℚ K = 2 * InfinitePlace.nrComplexPlaces K := IsTotallyComplex.finrank K
    have hdvd4 : 4 ∣ finrank ℚ K := by
      rw [hfin]
      exact (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_dvd_pow 2 hn2
    obtain ⟨k, hk⟩ := hdvd4
    exact ⟨k, by omega⟩

/-- Additive unit rank decomposition: for a multiquadratic number field $K / \mathbb{Q}$,
Dirichlet's unit rank $\mathrm{rank}(\mathcal{O}_K^\times)$ equals the sum of the unit ranks of its
quadratic subfields. -/
theorem units_rank_eq_sum_quadraticSubfields {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    NumberField.Units.rank K =
      ∑ F ∈ quadraticSubfields ℚ K, NumberField.Units.rank F := by
  classical
  have hunit_quad : ∀ F ∈ quadraticSubfields ℚ K,
      NumberField.Units.rank F = if 0 < NumberField.discr F then 1 else 0 := by
    intro F hF
    have hdeg : finrank ℚ F = 2 := (mem_quadraticSubfields_iff F).mp hF
    split_ifs with hpos
    · let _ : IsTotallyReal F := (discr_pos_iff_isTotallyReal_of_finrank_eq_two hdeg).mp hpos
      have h1 := IsTotallyReal.finrank F
      rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyReal.nrComplexPlaces_eq_zero]
      omega
    · have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
      have hneg : NumberField.discr F < 0 := by omega
      let _ : IsTotallyComplex F := (discr_neg_iff_isTotallyComplex_of_finrank_eq_two hdeg).mp hneg
      have h1 := InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hdeg
      rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyComplex.nrRealPlaces_eq_zero]
      omega
  have hsum_eq : (∑ F ∈ quadraticSubfields ℚ K, NumberField.Units.rank F) =
      ((quadraticSubfields ℚ K).filter
        (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)).card := by
    rw [Finset.sum_congr rfl hunit_quad, Finset.sum_boole, Nat.cast_id]
  rw [hsum_eq]
  rcases isTotallyReal_or_isTotallyComplex K with hreal | hcomp
  · let _ := hreal
    have hall : (quadraticSubfields ℚ K).filter
        (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F) =
        quadraticSubfields ℚ K := by
      rw [Finset.filter_eq_self]
      exact (isTotallyReal_iff_forall_discr_pos hexp).mp hreal
    rw [hall, card_quadraticSubfields hexp, NumberField.Units.rank,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero, ← IsTotallyReal.finrank K]
  · let _ := hcomp
    have hpos_count := two_mul_card_filter_discr_pos_add_two_eq_finrank hexp
    have h2r2 : finrank ℚ K = 2 * InfinitePlace.nrComplexPlaces K := IsTotallyComplex.finrank K
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero]
    omega

/-- In a totally real number field, the unit torsion order equals $2$ (only $\pm 1$ are roots of
unity). -/
theorem torsionOrder_eq_two_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] : NumberField.Units.torsionOrder K = 2 :=
  NumberField.Units.torsionOrder_eq_two_of_nrRealPlaces_pos <| by
    rw [← IsTotallyReal.finrank K]; exact Module.finrank_pos

/-- Elementary number theory helper: if every unit modulo $m > 0$ squares to $1$, then
$m \mid 24$. -/
private lemma dvd_twenty_four_of_exponent_units_dvd_two {m : ℕ} (hm : 0 < m)
    (hexp : Monoid.exponent (ZMod m)ˣ ∣ 2) : m ∣ 24 := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [← ArithmeticFunction.carmichael_eq_exponent'] at hexp
  have h24 : (24 : ℕ) = 2 ^ 3 * 3 ^ 1 := by norm_num
  have h24_2 : (24 : ℕ).factorization 2 = 3 := by
    rw [h24, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have h24_3 : (24 : ℕ).factorization 3 = 1 := by
    rw [h24, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  rw [← Nat.factorization_le_iff_dvd hm.ne' (by omega)]
  intro p
  have hc : ArithmeticFunction.carmichael (p ^ m.factorization p) ∣ 2 :=
    dvd_trans (ArithmeticFunction.carmichael_dvd (Nat.ordProj_dvd m p)) hexp
  by_cases hp : p.Prime
  · rcases hp.eq_two_or_odd' with rfl | ⟨q, rfl⟩
    · rw [h24_2]
      by_contra! hgt
      rw [ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega)] at hc
      have hle := Nat.le_of_dvd (by omega) hc
      have h4 : 4 ≤ 2 ^ (m.factorization 2 - 2) :=
        le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    · rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hp (by omega)] at hc
      by_cases hk0 : m.factorization (2 * q + 1) = 0
      · omega
      · rw [Nat.totient_prime_pow hp (by omega)] at hc
        have hle := Nat.le_of_dvd (by omega) hc
        have hsub : 2 * q + 1 - 1 = 2 * q := by omega
        rw [hsub] at hle
        have hq_pos : 1 ≤ q := by
          have := hp.two_le
          omega
        have hpow_le : (2 * q + 1) ^ (m.factorization (2 * q + 1) - 1) ≤ 1 := by
          nlinarith [Nat.one_le_pow (m.factorization (2 * q + 1) - 1) (2 * q + 1) hp.pos]
        have hk1 : m.factorization (2 * q + 1) = 1 := by
          by_contra hne
          have hge : (2 * q + 1) ^ 1 ≤ (2 * q + 1) ^ (m.factorization (2 * q + 1) - 1) :=
            Nat.pow_le_pow_right hp.pos (by omega)
          rw [pow_one] at hge
          omega
        have hq1 : q = 1 := by
          rw [hk1, tsub_self, pow_zero, one_mul] at hle
          omega
        subst hq1
        norm_num [hk1, h24_3]
  · simp [Nat.factorization_eq_zero_of_not_prime m hp]

/-- In any multiquadratic number field $K / \mathbb{Q}$, the order of the torsion unit group
divides $24$: the cyclotomic subfield generated by a primitive $w_K$-th root of unity in $K$ has
Galois group $(\mathbb{Z} / w_K \mathbb{Z})^\times$ a quotient of $\mathrm{Gal}(K / \mathbb{Q})$,
hence of exponent dividing $2$. -/
theorem torsionOrder_dvd_twenty_four {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    NumberField.Units.torsionOrder K ∣ 24 := by
  set m := NumberField.Units.torsionOrder K
  have hm : 0 < m := NumberField.Units.torsionOrder_pos K
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := K)
  let E : IntermediateField ℚ K := adjoin ℚ {ζ}
  let _ : IsCyclotomicExtension {m} ℚ E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {m} ℚ E
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hm
  let e : (E ≃ₐ[ℚ] E) ≃* (ZMod m)ˣ := IsCyclotomicExtension.autEquivPow E hirr
  refine dvd_twenty_four_of_exponent_units_dvd_two hm ?_
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro u
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective K (e.symm u)
  have h1 : (AlgEquiv.restrictNormalHom E σ) ^ 2 = 1 := by
    rw [← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp σ, map_one]
  rw [hσ] at h1
  simpa using congrArg e h1

/-- The torsion unit order of any multiquadratic number field $K / \mathbb{Q}$ belongs to
$\{2, 4, 6, 8, 12, 24\}$, the set of even divisors of $24$. -/
theorem torsionOrder_mem_finset {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    NumberField.Units.torsionOrder K ∈ ({2, 4, 6, 8, 12, 24} : Finset ℕ) := by
  generalize hm : NumberField.Units.torsionOrder K = m
  have hm_pos : 0 < m := hm ▸ NumberField.Units.torsionOrder_pos K
  have hdvd : m ∣ 24 := hm ▸ torsionOrder_dvd_twenty_four hexp
  have heven : 2 ∣ m := hm ▸ even_iff_two_dvd.mp (NumberField.Units.even_torsionOrder K)
  have hle : m ≤ 24 := Nat.le_of_dvd (by omega) hdvd
  interval_cases m <;> first | decide | omega

private lemma range_triquadratic_twenty_four :
    Set.range (![Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)] :
      Fin 3 → ℂ) =
      ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ) := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma sq_triquadratic_twenty_four (i : Fin 3) :
    (![Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)] : Fin 3 → ℂ) i ^ 2 =
      algebraMap ℚ ℂ (((![-1, 2, -3] : Fin 3 → ℤ) i : ℚ)) := by
  fin_cases i
  · simp [Complex.I_sq]
  · simp [← Complex.ofReal_pow]
  · simp [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]

private lemma not_isSquare_prod_triquadratic_twenty_four :
    ∀ S : Finset (Fin 3), S.Nonempty →
      ¬ IsSquare (∏ i ∈ S, (((![-1, 2, -3] : Fin 3 → ℤ) i : ℤ) : ℚ)) := by
  intro S hS
  rw [← Int.cast_prod]
  have hmem : (∏ i ∈ S, (![-1, 2, -3] : Fin 3 → ℤ) i) ∈ ({-6, -3, -2, -1, 2, 3, 6} : Finset ℤ) := by
    revert S hS; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h <;> rw [h]
  · exact not_isSquare_of_neg (by norm_num)
  · exact not_isSquare_of_neg (by norm_num)
  · exact not_isSquare_of_neg (by norm_num)
  · exact not_isSquare_of_neg (by norm_num)
  · exact mt Int.prime_two.squarefree.isSquare_intCast_rat_iff_eq_one.mp (by decide)
  · exact mt Int.prime_three.squarefree.isSquare_intCast_rat_iff_eq_one.mp (by decide)
  · have hsf6 : Squarefree (6 : ℤ) := by
      rw [show (6 : ℤ) = 2 * 3 by norm_num, squarefree_mul_iff]
      exact ⟨(Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).isRelPrime, Int.prime_two.squarefree,
        Int.prime_three.squarefree⟩
    exact mt hsf6.isSquare_intCast_rat_iff_eq_one.mp (by decide)

/-- **Identification $\mathbb{Q}(i, \sqrt{2}, \sqrt{-3}) = \mathbb{Q}(\zeta_{24})$ inside
$\mathbb{C}$.** The triquadratic field generated over $\mathbb{Q}$ by $i$, $\sqrt{2}$, and
$i\sqrt{3}$ coincides with the $24$-th cyclotomic field generated by $\zeta_{24} = e^{2\pi i / 24}$.
-/
theorem adjoin_I_sqrt_two_sqrt_neg_three_eq_adjoin_exp_twenty_four :
    adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ) =
      adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 24)} := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 24)
  have hζ : IsPrimitiveRoot ζ 24 := by simpa using Complex.isPrimitiveRoot_exp 24 (by norm_num)
  have : IsCyclotomicExtension {24} ℚ (adjoin ℚ {ζ}) := by
    rw [hζ.adjoin_singleton_eq_adjoin_nth_roots]
    exact hζ.isCyclotomicExtension_rat_adjoin_nth_roots
  have : FiniteDimensional ℚ (adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {24} ℚ (adjoin ℚ {ζ})
  apply IntermediateField.eq_of_le_of_finrank_eq
  · rw [adjoin_le_iff]
    rintro z (rfl | rfl | rfl)
    · exact mem_of_sq_eq_intCast (m := -1) (by norm_num) hζ
        (mem_adjoin_simple_self ℚ ζ) (by norm_num) (by simp [Complex.I_sq])
    · refine mem_of_sq_eq_intCast (m := 2) (by norm_num) hζ
        (mem_adjoin_simple_self ℚ ζ) (by norm_num) ?_
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · refine mem_of_sq_eq_intCast (m := -3) (by norm_num) hζ
        (mem_adjoin_simple_self ℚ ζ) (by norm_num) ?_
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  · rw [← range_triquadratic_twenty_four,
      finrank_adjoin_range sq_triquadratic_twenty_four not_isSquare_prod_triquadratic_twenty_four,
      Nat.card_eq_fintype_card, Fintype.card_fin, hζ.finrank_adjoin_eq_totient]
    decide

/-- The triquadratic field $\mathbb{Q}(i, \sqrt{2}, \sqrt{-3})$ is an
`IsCyclotomicExtension {24}` of $\mathbb{Q}$. -/
noncomputable scoped instance isCyclotomicExtension_adjoin_I_sqrt_two_sqrt_neg_three :
    IsCyclotomicExtension {24} ℚ
      (adjoin ℚ
        ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 24)) 24 := by
    simpa using Complex.isPrimitiveRoot_exp 24 (by norm_num)
  rw [adjoin_I_sqrt_two_sqrt_neg_three_eq_adjoin_exp_twenty_four,
    hζ.adjoin_singleton_eq_adjoin_nth_roots]
  exact hζ.isCyclotomicExtension_rat_adjoin_nth_roots

/-- The triquadratic field $\mathbb{Q}(i, \sqrt{2}, \sqrt{-3})$ is a `NumberField`. -/
noncomputable scoped instance numberField_adjoin_I_sqrt_two_sqrt_neg_three :
    NumberField
      (adjoin ℚ
        ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) :=
  IsCyclotomicExtension.numberField {24} ℚ _

/-- The triquadratic field $\mathbb{Q}(i, \sqrt{2}, \sqrt{-3})$ is Galois over $\mathbb{Q}$. -/
scoped instance isGalois_adjoin_I_sqrt_two_sqrt_neg_three :
    IsGalois ℚ
      (adjoin ℚ
        ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) :=
  IsCyclotomicExtension.isGalois {24} ℚ _

/-- The Galois group of $\mathbb{Q}(i, \sqrt{2}, \sqrt{-3}) / \mathbb{Q}$ has exponent dividing
$2$. -/
theorem aut_exponent_dvd_two_adjoin_I_sqrt_two_sqrt_neg_three :
    Monoid.exponent
      (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)
        ≃ₐ[ℚ]
      adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ))
      ∣ 2 := by
  let e := IntermediateField.equivOfEq (congrArg (adjoin ℚ) range_triquadratic_twenty_four.symm)
  rw [Monoid.exponent_eq_of_mulEquiv (AlgEquiv.autCongr e)]
  exact aut_exponent_dvd_two sq_triquadratic_twenty_four

/-- **Maximal torsion realization:** the triquadratic multiquadratic number field
$\mathbb{Q}(i, \sqrt{2}, \sqrt{-3}) = \mathbb{Q}(\zeta_{24})$ has unit torsion order $24$,
showing that the divisibility bound $w(K) \mid 24$ of `torsionOrder_dvd_twenty_four` is sharp. -/
theorem torsionOrder_adjoin_I_sqrt_two_sqrt_neg_three :
    NumberField.Units.torsionOrder
      (adjoin ℚ
        ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) =
      24 := by
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 24)]
  decide

end ArchimedeanSignature

end TauCeti.Multiquadratic
