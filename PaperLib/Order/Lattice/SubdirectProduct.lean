/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.KrullDimension
public import Mathlib.Order.Sublattice
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Subdirect Products of Lattices, Direct Decompositions, and Finite Poset Chain Height

This module develops textbook structural theory for binary and indexed subdirect products and
direct-product decompositions of lattices following S. Burris and H. P. Sankappanavar, *A Course in
Universal Algebra*, Graduate Texts in Mathematics, vol. 78, Springer, 1981 (Theorem II.7.5 and
Lemma II.8.2), together with the maximum chain cardinality `Order.chainHeight` of finite preorders
and partial orders, its product and indexed $\Pi$-type formulas, and the exact chain height of the
equivalence-relation lattice `Setoid X` on a nonempty finite set.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Sublattice.IsSubdirectProduct`, `Sublattice.IsIndexedSubdirectProduct`, `Sublattice.diag`:
  binary and indexed subdirect products of lattices and the diagonal sublattice.
- `LatticeHom.prod`, `LatticeHom.pi`, `LatticeHom.orderIsoRange`,
  `LatticeHom.IsBinarySubdirectEmbedding`, `LatticeHom.IsSubdirectEmbedding`,
  `LatticeHom.diag`: product homomorphisms, order isomorphisms onto ranges of injective lattice
  homomorphisms, and binary/indexed subdirect embeddings.
- `LatticeHom.orderIsoProdOfSurjective`, `LatticeHom.orderIsoProdOfKer`: direct-product
  decomposition order isomorphisms (Burris and Sankappanavar, Theorem II.7.5).
- `Order.chainHeight`: maximum cardinality of a finite `(· ≤ ·)`-chain in a finite preorder.

## Main results

- `Sublattice.isSubdirectProduct_iff_forall_exists`, `Sublattice.isSubdirectProduct_iff_surjective`,
  `Sublattice.isSubdirectProduct_diag`, `Sublattice.isIndexedSubdirectProduct_iff_forall_exists`,
  `Sublattice.isIndexedSubdirectProduct_iff_surjective`: coordinate-surjectivity characterizations
  of binary and indexed subdirect products.
- `LatticeHom.le_iff_of_injective`, `LatticeHom.strictMono_of_injective`,
  `LatticeHom.isBinarySubdirectEmbedding_prod_of_surjective`,
  `LatticeHom.isBinarySubdirectEmbedding_prod_of_ker_inf_eq_bot`,
  `LatticeHom.isBinarySubdirectEmbedding_prod_iff`,
  `LatticeHom.isSubdirectEmbedding_pi_of_surjective`,
  `LatticeHom.isSubdirectEmbedding_pi_of_iInf_ker_eq_bot`,
  `LatticeHom.isSubdirectEmbedding_pi_iff`: order-reflection properties and kernel-separation
  subdirect embedding criteria (Burris and Sankappanavar, Lemma II.8.2).
- `Order.exists_finset_isChain_card_eq_chainHeight`,
  `Order.exists_ltSeries_length_add_one_eq_chainHeight`, `Order.length_add_one_le_chainHeight`,
  `Order.krullDim_eq_chainHeight_sub_one`, `Order.coe_chainHeight_eq_krullDim_add_one`,
  `Order.chainHeight_le_of_strictMono`, `OrderEmbedding.chainHeight_le`,
  `LatticeHom.chainHeight_le_of_injective`, `OrderIso.chainHeight_eq`, `Order.chainHeight_prod`,
  `Order.chainHeight_pi_eq_sum_sub_one_add_one`, `Order.chainHeight_pi`: attainment, equivalence
  with `LTSeries` and `Order.krullDim`, monotonicity under strict embeddings and injective lattice
  homomorphisms, and binary/indexed Cartesian product formulas.
- `Setoid.chainHeight_eq_natCard`, `Sublattice.isSubdirectProduct_diag_bool_and_ne_top`,
  `Sublattice.not_isSubdirectProduct_bot_bool`, `Setoid.chainHeight_fin_three`,
  `Order.chainHeight_bool_prod_bool`, `Setoid.chainHeight_empty`: exact height `|X|` of the
  equivalence lattice `Setoid X` for nonempty finite `X`, and concrete non-vacuity and sharpness
  witnesses.

## References

- G. Birkhoff, *Subdirect unions in universal algebra*, Bull. Amer. Math. Soc. 50 (1944), 764–768,
  doi:10.1090/s0002-9904-1944-08235-9.
- S. N. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics, vol. 78, Springer-Verlag, New York, 1981, Theorem II.7.5 and Lemma II.8.2,
  doi:10.1007/978-1-4613-8130-3.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, ISBN 0-521-78451-4, doi:10.1017/cbo9780511809088.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011, ISBN 978-3-0348-0018-1,
  doi:10.1007/978-3-0348-0018-1.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 2012.
* Igor Dolinka, James East, Nik Ruškuc, *Congruences of maximum regular subsemigroups of
  variants of finite full transformation semigroups*, arXiv:2403.05191 (2024) (source licensed
  under CC BY 4.0).

## Tags

lattice, subdirect product, subdirect embedding, direct decomposition, chain height,
Krull dimension, equivalence relation lattice
-/

public section

/-! ### 1. Binary and Indexed Subdirect Products of Lattices -/

namespace Sublattice

section BinarySubdirect

variable {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]

/-- A sublattice `S ≤ L₁ × L₂` is a *subdirect product* of `L₁` and `L₂` if both coordinate
projections map `S` onto the full factor lattices `⊤`. -/
def IsSubdirectProduct (S : Sublattice (L₁ × L₂)) : Prop :=
  S.map LatticeHom.fst = ⊤ ∧ S.map LatticeHom.snd = ⊤

/-- Definitional unfolding of `Sublattice.IsSubdirectProduct`. -/
theorem isSubdirectProduct_def (S : Sublattice (L₁ × L₂)) :
    S.IsSubdirectProduct = (S.map LatticeHom.fst = ⊤ ∧ S.map LatticeHom.snd = ⊤) := by rfl

/-- Characterization of `Sublattice.IsSubdirectProduct` by full coordinate projection images. -/
@[simp, grind =]
theorem isSubdirectProduct_iff {S : Sublattice (L₁ × L₂)} :
    S.IsSubdirectProduct ↔ S.map LatticeHom.fst = ⊤ ∧ S.map LatticeHom.snd = ⊤ := Iff.rfl

/-- The first coordinate projection of `S ≤ L₁ × L₂` equals `⊤` if and only if every `x : L₁`
occurs as the first coordinate of an element of `S`. -/
theorem map_fst_eq_top_iff {S : Sublattice (L₁ × L₂)} :
    S.map LatticeHom.fst = ⊤ ↔ ∀ x : L₁, ∃ y : L₂, (x, y) ∈ S := by
  rw [← SetLike.coe_set_eq]
  simp only [coe_map, coe_top, LatticeHom.coe_fst, Set.eq_univ_iff_forall, Set.mem_image,
    Prod.exists]
  exact ⟨fun h x ↦ let ⟨_, b, hab, hax⟩ := h x; ⟨b, hax ▸ hab⟩, fun h x ↦ let ⟨y, hy⟩ := h x;
    ⟨x, y, hy, rfl⟩⟩

/-- The second coordinate projection of `S ≤ L₁ × L₂` equals `⊤` if and only if every `y : L₂`
occurs as the second coordinate of an element of `S`. -/
theorem map_snd_eq_top_iff {S : Sublattice (L₁ × L₂)} :
    S.map LatticeHom.snd = ⊤ ↔ ∀ y : L₂, ∃ x : L₁, (x, y) ∈ S := by
  rw [← SetLike.coe_set_eq]
  simp only [coe_map, coe_top, LatticeHom.coe_snd, Set.eq_univ_iff_forall, Set.mem_image,
    Prod.exists]
  exact ⟨fun h y ↦ let ⟨a, _, hab, hby⟩ := h y; ⟨a, hby ▸ hab⟩, fun h y ↦ let ⟨x, hx⟩ := h y;
    ⟨x, y, hx, rfl⟩⟩

/-- Elementwise characterization of `Sublattice.IsSubdirectProduct`: every element of each factor
appears as the corresponding coordinate of a pair in `S`. -/
theorem isSubdirectProduct_iff_forall_exists {S : Sublattice (L₁ × L₂)} :
    S.IsSubdirectProduct ↔ (∀ x : L₁, ∃ y : L₂, (x, y) ∈ S) ∧ (∀ y : L₂, ∃ x : L₁, (x, y) ∈ S) := by
  rw [isSubdirectProduct_iff, map_fst_eq_top_iff, map_snd_eq_top_iff]

/-- Characterization of `Sublattice.IsSubdirectProduct` via surjectivity of both restricted
coordinate projections `LatticeHom.fst.comp S.subtype` and `LatticeHom.snd.comp S.subtype`. -/
theorem isSubdirectProduct_iff_surjective {S : Sublattice (L₁ × L₂)} :
    S.IsSubdirectProduct ↔
      Function.Surjective (LatticeHom.fst.comp S.subtype) ∧
        Function.Surjective (LatticeHom.snd.comp S.subtype) := by
  rw [isSubdirectProduct_iff_forall_exists]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := h₁ x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  · obtain ⟨x, hx⟩ := h₂ y
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  · obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := h₁ x
    exact ⟨b, hab⟩
  · obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := h₂ y
    exact ⟨a, hab⟩

/-- For a subdirect product `S ≤ L₁ × L₂`, every `x : L₁` extends to a pair `(x, y) ∈ S`. -/
theorem IsSubdirectProduct.exists_snd {S : Sublattice (L₁ × L₂)} (hS : S.IsSubdirectProduct)
    (x : L₁) : ∃ y : L₂, (x, y) ∈ S :=
  (isSubdirectProduct_iff_forall_exists.mp hS).1 x

/-- For a subdirect product `S ≤ L₁ × L₂`, every `y : L₂` extends to a pair `(x, y) ∈ S`. -/
theorem IsSubdirectProduct.exists_fst {S : Sublattice (L₁ × L₂)} (hS : S.IsSubdirectProduct)
    (y : L₂) : ∃ x : L₁, (x, y) ∈ S :=
  (isSubdirectProduct_iff_forall_exists.mp hS).2 y

/-- The restricted first projection of a subdirect product is surjective. -/
theorem IsSubdirectProduct.surjective_fst {S : Sublattice (L₁ × L₂)} (hS : S.IsSubdirectProduct) :
    Function.Surjective (LatticeHom.fst.comp S.subtype) :=
  (isSubdirectProduct_iff_surjective.mp hS).1

/-- The restricted second projection of a subdirect product is surjective. -/
theorem IsSubdirectProduct.surjective_snd {S : Sublattice (L₁ × L₂)} (hS : S.IsSubdirectProduct) :
    Function.Surjective (LatticeHom.snd.comp S.subtype) :=
  (isSubdirectProduct_iff_surjective.mp hS).2

/-- Any sublattice containing a subdirect product is itself a subdirect product. -/
theorem IsSubdirectProduct.mono {S T : Sublattice (L₁ × L₂)} (hS : S.IsSubdirectProduct)
    (hST : S ≤ T) : T.IsSubdirectProduct :=
  ⟨eq_top_iff.mpr (hS.1 ▸ map_mono hST), eq_top_iff.mpr (hS.2 ▸ map_mono hST)⟩

/-- Over nonempty factor lattices, the full product `⊤ : Sublattice (L₁ × L₂)` is subdirect. -/
theorem isSubdirectProduct_top [Nonempty L₁] [Nonempty L₂] :
    (⊤ : Sublattice (L₁ × L₂)).IsSubdirectProduct := by
  rw [isSubdirectProduct_iff_forall_exists]
  exact ⟨fun x ↦ ⟨Classical.arbitrary L₂, mem_top _⟩, fun y ↦ ⟨Classical.arbitrary L₁, mem_top _⟩⟩

/-- Over a nonempty left factor, the empty sublattice `⊥` is not a subdirect product. -/
theorem not_isSubdirectProduct_bot_left [Nonempty L₁] :
    ¬ (⊥ : Sublattice (L₁ × L₂)).IsSubdirectProduct := by
  rw [isSubdirectProduct_iff_forall_exists]
  rintro ⟨h₁, -⟩
  obtain ⟨_, hy⟩ := h₁ (Classical.arbitrary L₁)
  exact notMem_bot _ hy

/-- Over a nonempty right factor, the empty sublattice `⊥` is not a subdirect product. -/
theorem not_isSubdirectProduct_bot_right [Nonempty L₂] :
    ¬ (⊥ : Sublattice (L₁ × L₂)).IsSubdirectProduct := by
  rw [isSubdirectProduct_iff_forall_exists]
  rintro ⟨-, h₂⟩
  obtain ⟨_, hx⟩ := h₂ (Classical.arbitrary L₂)
  exact notMem_bot _ hx

end BinarySubdirect

section IndexedSubdirect

variable {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)]

/-- A sublattice `S ≤ ∀ i, L i` is an *indexed subdirect product* if every coordinate evaluation
homomorphism `Pi.evalLatticeHom i` maps `S` onto `⊤`. -/
def IsIndexedSubdirectProduct (S : Sublattice (∀ i, L i)) : Prop :=
  ∀ i : ι, S.map (Pi.evalLatticeHom i) = ⊤

/-- Definitional unfolding of `Sublattice.IsIndexedSubdirectProduct`. -/
theorem isIndexedSubdirectProduct_def (S : Sublattice (∀ i, L i)) :
    S.IsIndexedSubdirectProduct = (∀ i : ι, S.map (Pi.evalLatticeHom i) = ⊤) := by rfl

/-- Characterization of `Sublattice.IsIndexedSubdirectProduct` by full coordinate images. -/
@[simp, grind =]
theorem isIndexedSubdirectProduct_iff {S : Sublattice (∀ i, L i)} :
    S.IsIndexedSubdirectProduct ↔ ∀ i : ι, S.map (Pi.evalLatticeHom i) = ⊤ := Iff.rfl

/-- Coordinatewise element characterization of `S.map (Pi.evalLatticeHom i) = ⊤`. -/
theorem map_evalLatticeHom_eq_top_iff {S : Sublattice (∀ i, L i)} {i : ι} :
    S.map (Pi.evalLatticeHom i) = ⊤ ↔ ∀ y : L i, ∃ f ∈ S, f i = y := by
  rw [← SetLike.coe_set_eq]
  simp [Pi.coe_evalLatticeHom, Set.eq_univ_iff_forall]

/-- Elementwise characterization of `Sublattice.IsIndexedSubdirectProduct`: for every index `i` and
element `y : L i`, some `f ∈ S` evaluates to `y` at `i`. -/
theorem isIndexedSubdirectProduct_iff_forall_exists {S : Sublattice (∀ i, L i)} :
    S.IsIndexedSubdirectProduct ↔ ∀ (i : ι) (y : L i), ∃ f ∈ S, f i = y := by
  simp_rw [isIndexedSubdirectProduct_iff, map_evalLatticeHom_eq_top_iff]

/-- Characterization of `Sublattice.IsIndexedSubdirectProduct` via surjectivity of every restricted
evaluation homomorphism `(Pi.evalLatticeHom i).comp S.subtype`. -/
theorem isIndexedSubdirectProduct_iff_surjective {S : Sublattice (∀ i, L i)} :
    S.IsIndexedSubdirectProduct ↔
      ∀ i : ι, Function.Surjective ((Pi.evalLatticeHom i).comp S.subtype) := by
  rw [isIndexedSubdirectProduct_iff_forall_exists]
  refine ⟨fun h i y ↦ ?_, fun h i y ↦ ?_⟩
  · obtain ⟨f, hf, hfy⟩ := h i y
    exact ⟨⟨f, hf⟩, hfy⟩
  · obtain ⟨⟨f, hf⟩, hfy⟩ := h i y
    exact ⟨f, hf, hfy⟩

/-- In an indexed subdirect product `S`, every coordinate value is attained by an element of `S`. -/
theorem IsIndexedSubdirectProduct.exists_mem_eval_eq {S : Sublattice (∀ i, L i)}
    (hS : S.IsIndexedSubdirectProduct) (i : ι) (y : L i) : ∃ f ∈ S, f i = y :=
  isIndexedSubdirectProduct_iff_forall_exists.mp hS i y

/-- Every restricted coordinate evaluation of an indexed subdirect product is surjective. -/
theorem IsIndexedSubdirectProduct.surjective_eval {S : Sublattice (∀ i, L i)}
    (hS : S.IsIndexedSubdirectProduct) (i : ι) :
    Function.Surjective ((Pi.evalLatticeHom i).comp S.subtype) :=
  isIndexedSubdirectProduct_iff_surjective.mp hS i

/-- Any sublattice containing an indexed subdirect product is again an indexed subdirect product. -/
theorem IsIndexedSubdirectProduct.mono {S T : Sublattice (∀ i, L i)}
    (hS : S.IsIndexedSubdirectProduct) (hST : S ≤ T) : T.IsIndexedSubdirectProduct :=
  fun i ↦ eq_top_iff.mpr (hS i ▸ map_mono hST)

/-- Over a family of nonempty lattices, `⊤ : Sublattice (∀ i, L i)` is an indexed subdirect
product. -/
theorem isIndexedSubdirectProduct_top [∀ i, Nonempty (L i)] :
    (⊤ : Sublattice (∀ i, L i)).IsIndexedSubdirectProduct := by
  classical
  rw [isIndexedSubdirectProduct_iff_forall_exists]
  intro i y
  exact ⟨Function.update (fun j ↦ Classical.arbitrary (L j)) i y, mem_top _, by simp⟩

end IndexedSubdirect

end Sublattice

/-! ### 2. Product Lattice Homomorphisms, Subdirect Embeddings, and Direct Decompositions -/

namespace LatticeHom

section ProdPiAndRange

variable {L M N L₁ L₂ : Type*} [Lattice L] [Lattice M] [Lattice N] [Lattice L₁] [Lattice L₂]

/-- Binary product of two lattice homomorphisms `φ₁ : LatticeHom L L₁` and
`φ₂ : LatticeHom L L₂` into `L₁ × L₂`. -/
def prod (φ₁ : LatticeHom L L₁) (φ₂ : LatticeHom L L₂) : LatticeHom L (L₁ × L₂) where
  toFun a := (φ₁ a, φ₂ a)
  map_sup' a b := Prod.ext (map_sup φ₁ a b) (map_sup φ₂ a b)
  map_inf' a b := Prod.ext (map_inf φ₁ a b) (map_inf φ₂ a b)

/-- Definitional unfolding of `LatticeHom.prod` on elements. -/
@[simp, grind =]
theorem prod_apply (φ₁ : LatticeHom L L₁) (φ₂ : LatticeHom L L₂) (a : L) :
    φ₁.prod φ₂ a = (φ₁ a, φ₂ a) := by rfl

@[simp]
theorem fst_comp_prod (φ₁ : LatticeHom L L₁) (φ₂ : LatticeHom L L₂) :
    fst.comp (φ₁.prod φ₂) = φ₁ := ext fun _ ↦ rfl

@[simp]
theorem snd_comp_prod (φ₁ : LatticeHom L L₁) (φ₂ : LatticeHom L L₂) :
    snd.comp (φ₁.prod φ₂) = φ₂ := ext fun _ ↦ rfl

@[simp]
theorem prod_fst_snd : (fst : LatticeHom (L₁ × L₂) L₁).prod snd = LatticeHom.id (L₁ × L₂) :=
  ext fun _ ↦ rfl

/-- Indexed product of a family of lattice homomorphisms `φ : ∀ i, LatticeHom L (M i)` into the
Cartesian product lattice `∀ i, M i`. -/
def pi {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)] (φ : ∀ i, LatticeHom L (M i)) :
    LatticeHom L (∀ i, M i) where
  toFun a i := φ i a
  map_sup' a b := funext fun i ↦ map_sup (φ i) a b
  map_inf' a b := funext fun i ↦ map_inf (φ i) a b

/-- Evaluation of `LatticeHom.pi` at an element `a : L` and coordinate `i : ι`. -/
@[simp, grind =]
theorem pi_apply {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)] (φ : ∀ i, LatticeHom L (M i))
    (a : L) (i : ι) : LatticeHom.pi φ a i = φ i a := by rfl

@[simp]
theorem evalLatticeHom_comp_pi {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    (φ : ∀ i, LatticeHom L (M i)) (i : ι) :
    (Pi.evalLatticeHom i).comp (LatticeHom.pi φ) = φ i := ext fun _ ↦ rfl

/-- An injective lattice homomorphism reflects and preserves the lattice order:
`f x ≤ f y ↔ x ≤ y`. -/
theorem le_iff_of_injective {f : LatticeHom L M} (hf : Function.Injective f) {x y : L} :
    f x ≤ f y ↔ x ≤ y :=
  ⟨fun h ↦ inf_eq_left.mp (hf (by rw [map_inf, inf_eq_left.mpr h])),
    fun h ↦ OrderHomClass.mono f h⟩

/-- Every injective lattice homomorphism is strictly monotone. -/
theorem strictMono_of_injective {f : LatticeHom L M} (hf : Function.Injective f) : StrictMono f :=
  fun _ _ hxy ↦ lt_of_le_of_ne (OrderHomClass.mono f hxy.le) (fun heq ↦ hxy.ne (hf heq))

/-- An injective lattice homomorphism `f : LatticeHom L M` induces an order isomorphism
`L ≃o Sublattice.LatticeHom.range f` onto its range sublattice. -/
noncomputable def orderIsoRange (f : LatticeHom L M) (hf : Function.Injective f) :
    L ≃o Sublattice.LatticeHom.range f where
  toEquiv := Equiv.ofBijective (fun x ↦ ⟨f x, ⟨x, rfl⟩⟩)
    ⟨fun _ _ h ↦ hf (Subtype.ext_iff.mp h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  map_rel_iff' := f.le_iff_of_injective hf

@[simp, grind =]
theorem coe_orderIsoRange_apply (f : LatticeHom L M) (hf : Function.Injective f) (x : L) :
    ((f.orderIsoRange hf x : Sublattice.LatticeHom.range f) : M) = f x := by rfl

@[simp]
theorem orderIsoRange_symm_apply (f : LatticeHom L M) (hf : Function.Injective f) (x : L)
    (hx : f x ∈ Sublattice.LatticeHom.range f) :
    (f.orderIsoRange hf).symm ⟨f x, hx⟩ = x :=
  (f.orderIsoRange hf).symm_apply_apply x

end ProdPiAndRange

section SubdirectEmbeddings

variable {L L₁ L₂ : Type*} [Lattice L] [Lattice L₁] [Lattice L₂]

private lemma sublattice_map_range {M N : Type*} [Lattice M] [Lattice N]
    (f : LatticeHom L M) (g : LatticeHom M N) :
    (Sublattice.LatticeHom.range f).map g = Sublattice.LatticeHom.range (g.comp f) := by
  rw [← SetLike.coe_set_eq, Sublattice.coe_map, Sublattice.LatticeHom.range_coe,
    Sublattice.LatticeHom.range_coe]
  exact (Set.range_comp g f).symm

private lemma sublattice_range_eq_top {M : Type*} [Lattice M] {f : LatticeHom L M} :
    Sublattice.LatticeHom.range f = ⊤ ↔ Function.Surjective f := by
  rw [← SetLike.coe_set_eq, Sublattice.LatticeHom.range_coe, Sublattice.coe_top,
    Set.range_eq_univ]

/-- A lattice homomorphism `e : LatticeHom L (L₁ × L₂)` is a *binary subdirect embedding* if it is
injective and its range `Sublattice.LatticeHom.range e` is a subdirect product in `L₁ × L₂`. -/
def IsBinarySubdirectEmbedding (e : LatticeHom L (L₁ × L₂)) : Prop :=
  Function.Injective e ∧ (Sublattice.LatticeHom.range e).IsSubdirectProduct

/-- Definitional unfolding of `LatticeHom.IsBinarySubdirectEmbedding`. -/
theorem isBinarySubdirectEmbedding_def (e : LatticeHom L (L₁ × L₂)) :
    e.IsBinarySubdirectEmbedding =
      (Function.Injective e ∧ (Sublattice.LatticeHom.range e).IsSubdirectProduct) := by
  rfl

/-- Characterization of `LatticeHom.IsBinarySubdirectEmbedding`. -/
@[simp, grind =]
theorem isBinarySubdirectEmbedding_iff {e : LatticeHom L (L₁ × L₂)} :
    e.IsBinarySubdirectEmbedding ↔
      Function.Injective e ∧ (Sublattice.LatticeHom.range e).IsSubdirectProduct := Iff.rfl

/-- A lattice homomorphism `e : LatticeHom L (L₁ × L₂)` is a binary subdirect embedding if and only
if `e` is injective and both composite projections `fst.comp e` and `snd.comp e` are surjective. -/
theorem isBinarySubdirectEmbedding_iff_surjective {e : LatticeHom L (L₁ × L₂)} :
    e.IsBinarySubdirectEmbedding ↔
      Function.Injective e ∧ Function.Surjective (fst.comp e) ∧
        Function.Surjective (snd.comp e) := by
  rw [isBinarySubdirectEmbedding_iff, Sublattice.isSubdirectProduct_iff, sublattice_map_range,
    sublattice_map_range, sublattice_range_eq_top, sublattice_range_eq_top]

/-- Order isomorphism `L ≃o Sublattice.LatticeHom.range e` induced by a binary subdirect
embedding `e`. -/
noncomputable def IsBinarySubdirectEmbedding.orderIsoRange {e : LatticeHom L (L₁ × L₂)}
    (he : e.IsBinarySubdirectEmbedding) : L ≃o Sublattice.LatticeHom.range e :=
  e.orderIsoRange he.1

@[simp]
theorem IsBinarySubdirectEmbedding.coe_orderIsoRange_apply {e : LatticeHom L (L₁ × L₂)}
    (he : e.IsBinarySubdirectEmbedding) (x : L) :
    ((he.orderIsoRange x : Sublattice.LatticeHom.range e) : L₁ × L₂) = e x := by rfl

/-- A lattice homomorphism `e : LatticeHom L (∀ i, M i)` is an *indexed subdirect embedding* if it
is injective and its range `Sublattice.LatticeHom.range e` is an indexed subdirect product. -/
def IsSubdirectEmbedding {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    (e : LatticeHom L (∀ i, M i)) : Prop :=
  Function.Injective e ∧ (Sublattice.LatticeHom.range e).IsIndexedSubdirectProduct

/-- Definitional unfolding of `LatticeHom.IsSubdirectEmbedding`. -/
theorem isSubdirectEmbedding_def {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    (e : LatticeHom L (∀ i, M i)) :
    e.IsSubdirectEmbedding =
      (Function.Injective e ∧ (Sublattice.LatticeHom.range e).IsIndexedSubdirectProduct) := by
  rfl

/-- Characterization of `LatticeHom.IsSubdirectEmbedding`. -/
@[simp, grind =]
theorem isSubdirectEmbedding_iff {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    {e : LatticeHom L (∀ i, M i)} :
    e.IsSubdirectEmbedding ↔
      Function.Injective e ∧ (Sublattice.LatticeHom.range e).IsIndexedSubdirectProduct := Iff.rfl

/-- A lattice homomorphism `e : LatticeHom L (∀ i, M i)` is a subdirect embedding if and only if
`e` is injective and every coordinate composition `(Pi.evalLatticeHom i).comp e` is surjective. -/
theorem isSubdirectEmbedding_iff_surjective {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    {e : LatticeHom L (∀ i, M i)} :
    e.IsSubdirectEmbedding ↔
      Function.Injective e ∧ ∀ i : ι, Function.Surjective ((Pi.evalLatticeHom i).comp e) := by
  simp_rw [isSubdirectEmbedding_iff, Sublattice.isIndexedSubdirectProduct_iff,
    sublattice_map_range, sublattice_range_eq_top]

/-- Order isomorphism `L ≃o Sublattice.LatticeHom.range e` induced by an indexed subdirect
embedding `e`. -/
noncomputable def IsSubdirectEmbedding.orderIsoRange {ι : Type*} {M : ι → Type*}
    [∀ i, Lattice (M i)] {e : LatticeHom L (∀ i, M i)} (he : e.IsSubdirectEmbedding) :
    L ≃o Sublattice.LatticeHom.range e :=
  e.orderIsoRange he.1

@[simp]
theorem IsSubdirectEmbedding.coe_orderIsoRange_apply {ι : Type*} {M : ι → Type*}
    [∀ i, Lattice (M i)] {e : LatticeHom L (∀ i, M i)} (he : e.IsSubdirectEmbedding) (x : L) :
    ((he.orderIsoRange x : Sublattice.LatticeHom.range e) : ∀ i, M i) = e x := by rfl

end SubdirectEmbeddings

section DirectAndSubdirectCriteria

variable {L L₁ L₂ : Type*} [Lattice L] [Lattice L₁] [Lattice L₂]

/-- Two homomorphisms `φ₁ : LatticeHom L L₁` and `φ₂ : LatticeHom L L₂` have trivial kernel meet
`Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥` if and only if they jointly separate points of `L`. -/
theorem ker_inf_ker_eq_bot_iff {φ₁ : LatticeHom L L₁} {φ₂ : LatticeHom L L₂} :
    Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥ ↔ ∀ x y : L, φ₁ x = φ₁ y → φ₂ x = φ₂ y → x = y := by
  rw [eq_bot_iff]
  exact ⟨fun h x y h₁ h₂ ↦ h ⟨h₁, h₂⟩, fun h x y hxy ↦ h x y hxy.1 hxy.2⟩

/-- The relational composition `Relation.Comp (Setoid.ker φ₁).r (Setoid.ker φ₂).r` is the universal
relation on `L` if and only if every pair of elements `x, y : L` admits a common interpolating
element `z : L` with `φ₁ x = φ₁ z` and `φ₂ z = φ₂ y`. -/
theorem comp_ker_eq_true_iff {φ₁ : LatticeHom L L₁} {φ₂ : LatticeHom L L₂} :
    Relation.Comp (Setoid.ker φ₁).r (Setoid.ker φ₂).r = (fun _ _ ↦ True) ↔
      ∀ x y : L, ∃ z : L, φ₁ x = φ₁ z ∧ φ₂ z = φ₂ y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ funext₂ fun x y ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ h x y⟩⟩
  have hxy : Relation.Comp (Setoid.ker φ₁).r (Setoid.ker φ₂).r x y := by rw [h]; trivial
  exact hxy

/-- **Direct-product decomposition criterion** (Burris and Sankappanavar, Theorem II.7.5,
pointwise form): surjective lattice homomorphisms `φ₁ : LatticeHom L L₁` and `φ₂ : LatticeHom L L₂`
that jointly separate points and satisfy the kernel-permutability interpolation condition induce an
order isomorphism `L ≃o L₁ × L₂` given by `a ↦ (φ₁ a, φ₂ a)`. -/
noncomputable def orderIsoProdOfSurjective (φ₁ : LatticeHom L L₁) (φ₂ : LatticeHom L L₂)
    (h₁ : Function.Surjective φ₁) (h₂ : Function.Surjective φ₂)
    (hsep : ∀ x y : L, φ₁ x = φ₁ y → φ₂ x = φ₂ y → x = y)
    (hcomp : ∀ x y : L, ∃ z : L, φ₁ x = φ₁ z ∧ φ₂ z = φ₂ y) : L ≃o L₁ × L₂ := by
  have hinj : Function.Injective (φ₁.prod φ₂) := fun x y hxy ↦
    hsep x y (congr_arg Prod.fst hxy) (congr_arg Prod.snd hxy)
  have hsurj : Function.Surjective (φ₁.prod φ₂) := fun ⟨u, v⟩ ↦ by
    obtain ⟨x, rfl⟩ := h₁ u
    obtain ⟨y, rfl⟩ := h₂ v
    obtain ⟨z, hxz, hzy⟩ := hcomp x y
    exact ⟨z, Prod.ext hxz.symm hzy⟩
  exact
    { toEquiv := Equiv.ofBijective (φ₁.prod φ₂) ⟨hinj, hsurj⟩
      map_rel_iff' := (φ₁.prod φ₂).le_iff_of_injective hinj }

@[simp, grind =]
theorem orderIsoProdOfSurjective_apply (φ₁ : LatticeHom L L₁) (φ₂ : LatticeHom L L₂)
    (h₁ : Function.Surjective φ₁) (h₂ : Function.Surjective φ₂)
    (hsep : ∀ x y : L, φ₁ x = φ₁ y → φ₂ x = φ₂ y → x = y)
    (hcomp : ∀ x y : L, ∃ z : L, φ₁ x = φ₁ z ∧ φ₂ z = φ₂ y) (a : L) :
    orderIsoProdOfSurjective φ₁ φ₂ h₁ h₂ hsep hcomp a = (φ₁ a, φ₂ a) := by rfl

/-- **Direct-product decomposition criterion** (Burris and Sankappanavar, Theorem II.7.5,
kernel-lattice form): surjective lattice homomorphisms `φ₁ : LatticeHom L L₁` and
`φ₂ : LatticeHom L L₂` whose kernels satisfy `Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥` and
`Relation.Comp (Setoid.ker φ₁).r (Setoid.ker φ₂).r = fun _ _ ↦ True` induce an order isomorphism
`L ≃o L₁ × L₂` sending `a ↦ (φ₁ a, φ₂ a)`. -/
noncomputable def orderIsoProdOfKer (φ₁ : LatticeHom L L₁) (φ₂ : LatticeHom L L₂)
    (h₁ : Function.Surjective φ₁) (h₂ : Function.Surjective φ₂)
    (hker : Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥)
    (hcomp : Relation.Comp (Setoid.ker φ₁).r (Setoid.ker φ₂).r = fun _ _ ↦ True) :
    L ≃o L₁ × L₂ :=
  orderIsoProdOfSurjective φ₁ φ₂ h₁ h₂ (ker_inf_ker_eq_bot_iff.mp hker)
    (comp_ker_eq_true_iff.mp hcomp)

@[simp, grind =]
theorem orderIsoProdOfKer_apply (φ₁ : LatticeHom L L₁) (φ₂ : LatticeHom L L₂)
    (h₁ : Function.Surjective φ₁) (h₂ : Function.Surjective φ₂)
    (hker : Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥)
    (hcomp : Relation.Comp (Setoid.ker φ₁).r (Setoid.ker φ₂).r = fun _ _ ↦ True) (a : L) :
    orderIsoProdOfKer φ₁ φ₂ h₁ h₂ hker hcomp a = (φ₁ a, φ₂ a) := by rfl

/-- **Binary subdirect embedding criterion** (Burris and Sankappanavar, Lemma II.8.2, pointwise
form): surjective lattice homomorphisms `φ₁ : LatticeHom L L₁` and `φ₂ : LatticeHom L L₂` that
jointly separate points induce a binary subdirect embedding `φ₁.prod φ₂ : LatticeHom L (L₁ × L₂)`.
-/
theorem isBinarySubdirectEmbedding_prod_of_surjective {φ₁ : LatticeHom L L₁} {φ₂ : LatticeHom L L₂}
    (h₁ : Function.Surjective φ₁) (h₂ : Function.Surjective φ₂)
    (hsep : ∀ x y : L, φ₁ x = φ₁ y → φ₂ x = φ₂ y → x = y) :
    (φ₁.prod φ₂).IsBinarySubdirectEmbedding := by
  rw [isBinarySubdirectEmbedding_iff_surjective, fst_comp_prod, snd_comp_prod]
  exact ⟨fun x y hxy ↦ hsep x y (congr_arg Prod.fst hxy) (congr_arg Prod.snd hxy), h₁, h₂⟩

/-- **Binary subdirect embedding criterion** (Burris and Sankappanavar, Lemma II.8.2, kernel form):
surjective lattice homomorphisms `φ₁ : LatticeHom L L₁` and `φ₂ : LatticeHom L L₂` with
`Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥` induce a binary subdirect embedding `φ₁.prod φ₂`. -/
theorem isBinarySubdirectEmbedding_prod_of_ker_inf_eq_bot {φ₁ : LatticeHom L L₁}
    {φ₂ : LatticeHom L L₂} (h₁ : Function.Surjective φ₁) (h₂ : Function.Surjective φ₂)
    (hker : Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥) :
    (φ₁.prod φ₂).IsBinarySubdirectEmbedding :=
  isBinarySubdirectEmbedding_prod_of_surjective h₁ h₂ (ker_inf_ker_eq_bot_iff.mp hker)

/-- Exact equivalence for `φ₁.prod φ₂` to be a binary subdirect embedding in terms of factor
surjectivity and `Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥`. -/
theorem isBinarySubdirectEmbedding_prod_iff {φ₁ : LatticeHom L L₁} {φ₂ : LatticeHom L L₂} :
    (φ₁.prod φ₂).IsBinarySubdirectEmbedding ↔
      Function.Surjective φ₁ ∧ Function.Surjective φ₂ ∧ Setoid.ker φ₁ ⊓ Setoid.ker φ₂ = ⊥ := by
  rw [isBinarySubdirectEmbedding_iff_surjective, fst_comp_prod, snd_comp_prod,
    ker_inf_ker_eq_bot_iff]
  refine ⟨fun ⟨hinj, h₁, h₂⟩ ↦ ⟨h₁, h₂, fun x y hx hy ↦ hinj (Prod.ext hx hy)⟩,
    fun ⟨h₁, h₂, hsep⟩ ↦
      ⟨fun x y hxy ↦ hsep x y (congr_arg Prod.fst hxy) (congr_arg Prod.snd hxy), h₁, h₂⟩⟩

/-- A family of homomorphisms `φ : ∀ i, LatticeHom L (M i)` has trivial kernel infimum
`(⨅ i, Setoid.ker (φ i)) = ⊥` if and only if the family jointly separates points of `L`. -/
theorem iInf_ker_eq_bot_iff {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    {φ : ∀ i : ι, LatticeHom L (M i)} :
    (⨅ i, Setoid.ker (φ i)) = ⊥ ↔ ∀ x y : L, (∀ i, φ i x = φ i y) → x = y := by
  rw [eq_bot_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h x y fun i ↦ ?_⟩
  · have hle : Setoid.ker (fun a i ↦ φ i a) ≤ ⨅ i, Setoid.ker (φ i) :=
      le_iInf fun i _ _ hab ↦ congr_fun hab i
    exact h (hle (funext hxy))
  · have hi : (⨅ j, Setoid.ker (φ j)) ≤ Setoid.ker (φ i) := iInf_le (fun j ↦ Setoid.ker (φ j)) i
    exact hi hxy

/-- **Indexed subdirect embedding criterion** (Burris and Sankappanavar, Lemma II.8.2, pointwise
form): a point-separating family of surjective lattice homomorphisms `φ : ∀ i, LatticeHom L (M i)`
induces an indexed subdirect embedding `LatticeHom.pi φ`. -/
theorem isSubdirectEmbedding_pi_of_surjective {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    {φ : ∀ i : ι, LatticeHom L (M i)} (hsurj : ∀ i, Function.Surjective (φ i))
    (hsep : ∀ x y : L, (∀ i, φ i x = φ i y) → x = y) :
    (LatticeHom.pi φ).IsSubdirectEmbedding := by
  rw [isSubdirectEmbedding_iff_surjective]
  simp_rw [evalLatticeHom_comp_pi]
  exact ⟨fun x y hxy ↦ hsep x y (congr_fun hxy), hsurj⟩

/-- **Indexed subdirect embedding criterion** (Burris and Sankappanavar, Lemma II.8.2, kernel
form): surjective lattice homomorphisms `φ : ∀ i, LatticeHom L (M i)` satisfying
`(⨅ i, Setoid.ker (φ i)) = ⊥` induce an indexed subdirect embedding `LatticeHom.pi φ`. -/
theorem isSubdirectEmbedding_pi_of_iInf_ker_eq_bot {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    {φ : ∀ i : ι, LatticeHom L (M i)} (hsurj : ∀ i, Function.Surjective (φ i))
    (hker : (⨅ i, Setoid.ker (φ i)) = ⊥) :
    (LatticeHom.pi φ).IsSubdirectEmbedding :=
  isSubdirectEmbedding_pi_of_surjective hsurj (iInf_ker_eq_bot_iff.mp hker)

/-- Exact equivalence for `LatticeHom.pi φ` to be an indexed subdirect embedding in terms of
coordinate surjectivity and `(⨅ i, Setoid.ker (φ i)) = ⊥`. -/
theorem isSubdirectEmbedding_pi_iff {ι : Type*} {M : ι → Type*} [∀ i, Lattice (M i)]
    {φ : ∀ i : ι, LatticeHom L (M i)} :
    (LatticeHom.pi φ).IsSubdirectEmbedding ↔
      (∀ i, Function.Surjective (φ i)) ∧ (⨅ i, Setoid.ker (φ i)) = ⊥ := by
  rw [isSubdirectEmbedding_iff_surjective, iInf_ker_eq_bot_iff]
  simp_rw [evalLatticeHom_comp_pi]
  exact ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨hsurj, fun x y hxy ↦ hinj (funext hxy)⟩,
    fun ⟨hsurj, hsep⟩ ↦ ⟨fun x y hxy ↦ hsep x y (congr_fun hxy), hsurj⟩⟩

end DirectAndSubdirectCriteria

/-- Diagonal lattice homomorphism `L → L × L` sending `x ↦ (x, x)`. -/
def diag (L : Type*) [Lattice L] : LatticeHom L (L × L) :=
  (LatticeHom.id L).prod (LatticeHom.id L)

@[simp, grind =]
theorem diag_apply {L : Type*} [Lattice L] (x : L) : diag L x = (x, x) := by rfl

/-- The diagonal homomorphism `LatticeHom.diag L` is always a binary subdirect embedding. -/
theorem isBinarySubdirectEmbedding_diag (L : Type*) [Lattice L] :
    (diag L).IsBinarySubdirectEmbedding :=
  isBinarySubdirectEmbedding_prod_of_surjective Function.surjective_id Function.surjective_id
    (fun _ _ h _ ↦ h)

end LatticeHom

namespace Sublattice

/-- The diagonal sublattice `{(x, x) | x : L} ≤ L × L`, defined as the range of `LatticeHom.diag`.
-/
def diag (L : Type*) [Lattice L] : Sublattice (L × L) :=
  Sublattice.LatticeHom.range (LatticeHom.diag L)

/-- Definitional unfolding of `Sublattice.diag`. -/
theorem diag_def (L : Type*) [Lattice L] :
    diag L = Sublattice.LatticeHom.range (LatticeHom.diag L) := by rfl

@[simp, grind =]
theorem mem_diag {L : Type*} [Lattice L] {p : L × L} : p ∈ diag L ↔ p.1 = p.2 := by
  cases p
  rw [diag, ← SetLike.mem_coe, Sublattice.LatticeHom.range_coe]
  simp [eq_comm]

/-- The diagonal sublattice `Sublattice.diag L` is a subdirect product of `L` with itself. -/
theorem isSubdirectProduct_diag (L : Type*) [Lattice L] : (diag L).IsSubdirectProduct :=
  (LatticeHom.isBinarySubdirectEmbedding_diag L).2

/-- Over any nontrivial lattice `L`, the diagonal sublattice `Sublattice.diag L` is a proper
sublattice (`≠ ⊤`) of `L × L`. -/
theorem diag_ne_top (L : Type*) [Lattice L] [Nontrivial L] : diag L ≠ ⊤ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  intro htop
  have hmem : (x, y) ∈ diag L := htop ▸ mem_top (x, y)
  exact hxy (mem_diag.mp hmem)

end Sublattice

/-! ### 3. Maximum Finite Chain Cardinality `Order.chainHeight` -/

namespace Order

section PreorderChainHeight

/-- The maximum cardinality of a finite chain in a finite preorder `α`, defined as the supremum of
`s.card` over all subsets `s : Finset α` forming a `(· ≤ ·)`-chain. -/
noncomputable def chainHeight (α : Type*) [Preorder α] [Finite α] : ℕ :=
  let := Fintype.ofFinite α
  let := Classical.decPred (fun s : Finset α ↦ IsChain (· ≤ ·) (s : Set α))
  ((Finset.univ : Finset α).powerset.filter
    (fun s : Finset α ↦ IsChain (· ≤ ·) (s : Set α))).sup Finset.card

/-- Every finite `(· ≤ ·)`-chain in a finite preorder `α` has cardinality at most
`Order.chainHeight α`. -/
theorem card_le_chainHeight_of_isChain {α : Type*} [Preorder α] [Finite α] {s : Finset α}
    (hs : IsChain (· ≤ ·) (s : Set α)) : s.card ≤ chainHeight α := by
  let := Fintype.ofFinite α
  let := Classical.decPred (fun s : Finset α ↦ IsChain (· ≤ ·) (s : Set α))
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ s), hs⟩)

/-- The chain height of a finite preorder `α` is at most `Nat.card α`. -/
theorem chainHeight_le_natCard (α : Type*) [Preorder α] [Finite α] :
    chainHeight α ≤ Nat.card α := by
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  unfold chainHeight
  exact Finset.sup_le fun s _ ↦ s.card_le_univ

/-- In any finite preorder `α`, there exists a finite `(· ≤ ·)`-chain attaining cardinality
`Order.chainHeight α`. -/
theorem exists_finset_isChain_card_eq_chainHeight (α : Type*) [Preorder α] [Finite α] :
    ∃ s : Finset α, IsChain (· ≤ ·) (s : Set α) ∧ s.card = chainHeight α := by
  let := Fintype.ofFinite α
  let := Classical.decPred (fun s : Finset α ↦ IsChain (· ≤ ·) (s : Set α))
  have hne : ((Finset.univ : Finset α).powerset.filter
      (fun s : Finset α ↦ IsChain (· ≤ ·) (s : Set α))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨s, (Finset.mem_filter.mp hs_mem).2, hs_eq.symm⟩

/-- For an empty preorder `α`, the maximum chain cardinality is `0`. -/
@[simp]
theorem chainHeight_eq_zero_of_isEmpty (α : Type*) [Preorder α] [IsEmpty α] :
    chainHeight α = 0 :=
  Nat.eq_zero_of_le_zero <| by
    unfold chainHeight
    exact Finset.sup_le fun s _ ↦ by simp [Finset.eq_empty_of_isEmpty s]

private lemma chainCardSet_nonempty (α : Type*) [Preorder α] :
    {n : ℕ | ∃ s : Finset α, IsChain (· ≤ ·) (s : Set α) ∧ s.card = n}.Nonempty :=
  ⟨0, ∅, by simp⟩

private lemma chainCardSet_bddAbove (α : Type*) [Preorder α] [Finite α] :
    BddAbove {n : ℕ | ∃ s : Finset α, IsChain (· ≤ ·) (s : Set α) ∧ s.card = n} := by
  have := Fintype.ofFinite α
  refine ⟨Nat.card α, ?_⟩
  rintro _ ⟨s, -, rfl⟩
  simpa [Nat.card_eq_fintype_card] using s.card_le_univ

/-- Supremum characterization of `Order.chainHeight`. -/
theorem chainHeight_def (α : Type*) [Preorder α] [Finite α] :
    chainHeight α = sSup {n : ℕ | ∃ s : Finset α, IsChain (· ≤ ·) (s : Set α) ∧ s.card = n} := by
  obtain ⟨s, hs, hcard⟩ := exists_finset_isChain_card_eq_chainHeight α
  refine le_antisymm ?_ (csSup_le (chainCardSet_nonempty α) ?_)
  · rw [← hcard]
    exact le_csSup (chainCardSet_bddAbove α) ⟨s, hs, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact card_le_chainHeight_of_isChain ht

/-- A nonempty finite preorder has chain height at least `1`. -/
theorem one_le_chainHeight (α : Type*) [Preorder α] [Finite α] [Nonempty α] :
    1 ≤ chainHeight α := by
  obtain ⟨x⟩ := ‹Nonempty α›
  simpa using card_le_chainHeight_of_isChain (s := {x}) (by simp)

/-- A nonempty subsingleton preorder has chain height `1`. -/
@[simp]
theorem chainHeight_eq_one_of_subsingleton (α : Type*) [Preorder α] [Nonempty α] [Subsingleton α] :
    chainHeight α = 1 :=
  le_antisymm ((chainHeight_le_natCard α).trans (by simp)) (one_le_chainHeight α)

end PreorderChainHeight

section PartialOrderChainHeight

/-- Every strict chain `p : LTSeries α` in a finite partial order `α` satisfies
`p.length + 1 ≤ Order.chainHeight α`. -/
theorem length_add_one_le_chainHeight {α : Type*} [PartialOrder α] [Finite α] (p : LTSeries α) :
    p.length + 1 ≤ chainHeight α := by
  let s : Finset α := Finset.univ.map ⟨p, p.strictMono.injective⟩
  have hs : IsChain (· ≤ ·) (s : Set α) := by
    have hcoe : (s : Set α) = Set.range p := by
      ext x
      simp [s]
    rw [hcoe]
    exact p.strictMono.monotone.isChain_range
  simpa [s] using card_le_chainHeight_of_isChain hs

/-- Every nonempty finite partial order `α` admits a strict series `p : LTSeries α` of length
`Order.chainHeight α - 1`, i.e. satisfying `p.length + 1 = Order.chainHeight α`. -/
theorem exists_ltSeries_length_add_one_eq_chainHeight (α : Type*) [PartialOrder α] [Finite α]
    [Nonempty α] : ∃ p : LTSeries α, p.length + 1 = chainHeight α := by
  classical
  obtain ⟨s, hs, hcard⟩ := exists_finset_isChain_card_eq_chainHeight α
  have hpos : 1 ≤ s.card := hcard ▸ one_le_chainHeight α
  let lin : LinearOrder s := hs.lt_of_le.linearOrder
  have hcard_sub : Fintype.card s = (s.card - 1) + 1 := by
    rw [Fintype.card_coe]
    omega
  let e : Fin ((s.card - 1) + 1) ≃o s := @Fintype.orderIsoFinOfCardEq s lin _ _ hcard_sub
  refine ⟨LTSeries.mk (s.card - 1) (fun i ↦ (e i : α)) (fun i j hij ↦ e.strictMono hij), ?_⟩
  change (s.card - 1) + 1 = chainHeight α
  omega

/-- For a nonempty finite partial order `α`, the Krull dimension equals `chainHeight α - 1`. -/
theorem krullDim_eq_chainHeight_sub_one (α : Type*) [PartialOrder α] [Finite α] [Nonempty α] :
    krullDim α = ((chainHeight α - 1 : ℕ) : WithBot ℕ∞) := by
  rw [krullDim_eq_iSup_length]
  congr 1
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · have hp := length_add_one_le_chainHeight p
    exact Nat.cast_le.mpr (by omega)
  · obtain ⟨p, hp⟩ := exists_ltSeries_length_add_one_eq_chainHeight α
    refine le_iSup_of_le p (Nat.cast_le.mpr (by omega))

/-- For a nonempty finite partial order `α`, `(chainHeight α : WithBot ℕ∞) = krullDim α + 1`. -/
theorem coe_chainHeight_eq_krullDim_add_one (α : Type*) [PartialOrder α] [Finite α] [Nonempty α] :
    (chainHeight α : WithBot ℕ∞) = krullDim α + 1 := by
  have h1 : 1 ≤ chainHeight α := one_le_chainHeight α
  rw [krullDim_eq_chainHeight_sub_one α]
  have hnat : (chainHeight α - 1) + 1 = chainHeight α := by omega
  calc
    (chainHeight α : WithBot ℕ∞) = (((chainHeight α - 1) + 1 : ℕ) : WithBot ℕ∞) := by rw [hnat]
    _ = ((chainHeight α - 1 : ℕ) : WithBot ℕ∞) + 1 := by norm_cast

/-- Strictly monotone maps between finite partial orders preserve upper bounds on
`Order.chainHeight`. -/
theorem chainHeight_le_of_strictMono {α β : Type*} [PartialOrder α] [PartialOrder β] [Finite α]
    [Finite β] {f : α → β} (hf : StrictMono f) : chainHeight α ≤ chainHeight β := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  · have : Nonempty β := ⟨f (Classical.arbitrary α)⟩
    obtain ⟨p, hp⟩ := exists_ltSeries_length_add_one_eq_chainHeight α
    simpa [hp] using length_add_one_le_chainHeight (p.map f hf)

/-- Every finite linear order `α` has chain height `Nat.card α`. -/
theorem chainHeight_eq_natCard_of_linearOrder (α : Type*) [LinearOrder α] [Finite α] :
    chainHeight α = Nat.card α := by
  have := Fintype.ofFinite α
  refine le_antisymm (chainHeight_le_natCard α) ?_
  simpa [Nat.card_eq_fintype_card] using
    card_le_chainHeight_of_isChain (s := (Finset.univ : Finset α)) (isChain_of_trichotomous _)

/-- The canonical finite chain `Fin n` has chain height `n`. -/
@[simp]
theorem chainHeight_fin (n : ℕ) : chainHeight (Fin n) = n := by
  rw [chainHeight_eq_natCard_of_linearOrder, Nat.card_fin]

/-- Dualizing a finite partial order preserves `Order.chainHeight`. -/
@[simp]
theorem chainHeight_orderDual (α : Type*) [PartialOrder α] [Finite α] :
    chainHeight αᵒᵈ = chainHeight α := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have : IsEmpty αᵒᵈ := ⟨fun x ↦ hα.false (OrderDual.ofDual x)⟩
    simp
  · refine le_antisymm ?_ ?_
    · obtain ⟨p, hp⟩ := exists_ltSeries_length_add_one_eq_chainHeight αᵒᵈ
      simpa [← hp] using length_add_one_le_chainHeight (α := α) p.reverse
    · obtain ⟨p, hp⟩ := exists_ltSeries_length_add_one_eq_chainHeight α
      simpa [← hp] using length_add_one_le_chainHeight (α := αᵒᵈ) p.reverse

end PartialOrderChainHeight

end Order

/-- Order embeddings between finite partial orders are monotone with respect to
`Order.chainHeight`. -/
theorem OrderEmbedding.chainHeight_le {α β : Type*} [PartialOrder α] [PartialOrder β] [Finite α]
    [Finite β] (e : α ↪o β) : Order.chainHeight α ≤ Order.chainHeight β :=
  Order.chainHeight_le_of_strictMono e.strictMono

/-- Injective lattice homomorphisms between finite lattices do not decrease `Order.chainHeight`. -/
theorem LatticeHom.chainHeight_le_of_injective {L M : Type*} [Lattice L] [Lattice M] [Finite L]
    [Finite M] (f : LatticeHom L M) (hf : Function.Injective f) :
    Order.chainHeight L ≤ Order.chainHeight M :=
  Order.chainHeight_le_of_strictMono (f.strictMono_of_injective hf)

/-- Order-isomorphic finite partial orders have equal `Order.chainHeight`. -/
theorem OrderIso.chainHeight_eq {α β : Type*} [PartialOrder α] [PartialOrder β] [Finite α]
    [Finite β] (e : α ≃o β) : Order.chainHeight α = Order.chainHeight β :=
  le_antisymm e.toOrderEmbedding.chainHeight_le e.symm.toOrderEmbedding.chainHeight_le

/-! ### 4. Binary and Indexed Product Chain Height Formulas -/

namespace Order

private lemma height_le_chainHeight_sub_one {α : Type*} [PartialOrder α] [Finite α] (x : α) :
    height x ≤ ((chainHeight α - 1 : ℕ) : ℕ∞) := by
  refine height_le fun p _ ↦ ?_
  have hp := length_add_one_le_chainHeight p
  exact Nat.cast_le.mpr (by omega)

private lemma prod_height_sum_step {α β : Type*} [PartialOrder α] [PartialOrder β]
    {x y : α × β} (hxy : x < y) :
    (height x.1 + height x.2) + 1 ≤ height y.1 + height y.2 := by
  rcases Prod.lt_iff.mp hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · calc
      (height x.1 + height x.2) + 1 = (height x.1 + 1) + height x.2 := by ac_rfl
      _ ≤ height y.1 + height y.2 := add_le_add (height_add_one_le ha) (height_mono hb)
  · calc
      (height x.1 + height x.2) + 1 = height x.1 + (height x.2 + 1) := add_assoc _ _ _
      _ ≤ height y.1 + height y.2 := add_le_add (height_mono ha) (height_add_one_le hb)

private lemma index_le_prod_height_sum {α β : Type*} [PartialOrder α] [PartialOrder β]
    (p : LTSeries (α × β)) :
    ∀ i : Fin (p.length + 1), (i.val : ℕ∞) ≤ height (p i).1 + height (p i).2 := by
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hstep := prod_height_sum_step (p.step j)
    calc
      ((j.succ.val : ℕ) : ℕ∞) = (j.val : ℕ∞) + 1 := by simp [Fin.val_succ]
      _ ≤ (height (p j.castSucc).1 + height (p j.castSucc).2) + 1 := add_le_add ih le_rfl
      _ ≤ height (p j.succ).1 + height (p j.succ).2 := hstep

/-- **Product chain height formula**: for nonempty finite partial orders `α` and `β`,
`Order.chainHeight (α × β) = Order.chainHeight α + Order.chainHeight β - 1`. -/
theorem chainHeight_prod (α β : Type*) [PartialOrder α] [PartialOrder β] [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] :
    chainHeight (α × β) = chainHeight α + chainHeight β - 1 := by
  have hα : 1 ≤ chainHeight α := one_le_chainHeight α
  have hβ : 1 ≤ chainHeight β := one_le_chainHeight β
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_ltSeries_length_add_one_eq_chainHeight (α × β)
    have hlast : (p.length : ℕ∞) ≤ height (p.last).1 + height (p.last).2 := by
      simpa [RelSeries.last] using index_le_prod_height_sum p (Fin.last p.length)
    have hbound : (p.length : ℕ∞) ≤
        ((chainHeight α - 1 : ℕ) : ℕ∞) + ((chainHeight β - 1 : ℕ) : ℕ∞) :=
      hlast.trans (add_le_add (height_le_chainHeight_sub_one _) (height_le_chainHeight_sub_one _))
    have hnat : p.length ≤ (chainHeight α - 1) + (chainHeight β - 1) := by
      exact_mod_cast hbound
    omega
  · obtain ⟨p, hp⟩ := exists_ltSeries_length_add_one_eq_chainHeight α
    obtain ⟨q, hq⟩ := exists_ltSeries_length_add_one_eq_chainHeight β
    let p' : LTSeries (α × β) :=
      p.map (fun a ↦ (a, q.head)) (fun _ _ h ↦ Prod.lt_iff.mpr (Or.inl ⟨h, le_rfl⟩))
    let q' : LTSeries (α × β) :=
      q.map (fun b ↦ (p.last, b)) (fun _ _ h ↦ Prod.lt_iff.mpr (Or.inr ⟨le_rfl, h⟩))
    have hconn : p'.last = q'.head := rfl
    have hsmash := length_add_one_le_chainHeight (p'.smash q' hconn)
    rw [RelSeries.smash_length] at hsmash
    change p.length + q.length + 1 ≤ chainHeight (α × β) at hsmash
    omega

private def piCongrLeftOrderIso {κ ι : Type*} (α : ι → Type*) [∀ i, Preorder (α i)] (e : κ ≃ ι) :
    (∀ k, α (e k)) ≃o (∀ i, α i) where
  toEquiv := Equiv.piCongrLeft α e
  map_rel_iff' {f g} := by
    change (∀ i, Equiv.piCongrLeft α e f i ≤ Equiv.piCongrLeft α e g i) ↔ ∀ k, f k ≤ g k
    refine ⟨fun h k ↦ ?_, fun h i ↦ ?_⟩
    · simpa [Equiv.piCongrLeft_apply_apply] using h (e k)
    · obtain ⟨k, rfl⟩ := e.surjective i
      simpa [Equiv.piCongrLeft_apply_apply] using h k

private def piFinSuccOrderIso {n : ℕ} (β : Fin (n + 1) → Type*) [∀ k, Preorder (β k)] :
    (∀ k : Fin (n + 1), β k) ≃o β 0 × (∀ k : Fin n, β k.succ) where
  toFun f := (f 0, fun k ↦ f k.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  map_rel_iff' {f g} := by
    change (f 0 ≤ g 0 ∧ ∀ k : Fin n, f k.succ ≤ g k.succ) ↔ ∀ k : Fin (n + 1), f k ≤ g k
    exact ⟨fun ⟨h0, hs⟩ k ↦ Fin.cases h0 hs k, fun h ↦ ⟨h 0, fun k ↦ h k.succ⟩⟩

private lemma chainHeight_pi_fin :
    ∀ (n : ℕ) (β : Fin n → Type*) [∀ k, PartialOrder (β k)] [∀ k, Finite (β k)]
      [∀ k, Nonempty (β k)],
      chainHeight (∀ k : Fin n, β k) = (∑ k : Fin n, (chainHeight (β k) - 1)) + 1
  | 0, β, _, _, _ => by
    have : Subsingleton (∀ k : Fin 0, β k) := ⟨fun _ _ ↦ funext fun k ↦ Fin.elim0 k⟩
    simp
  | n + 1, β, _, _, _ => by
    rw [(piFinSuccOrderIso β).chainHeight_eq, chainHeight_prod, chainHeight_pi_fin n,
      Fin.sum_univ_succ]
    have h0 : 1 ≤ chainHeight (β 0) := one_le_chainHeight (β 0)
    omega

/-- **Indexed Cartesian product chain height formula** (additive rank form): for any finite index
type `ι` and family of nonempty finite partial orders `α : ι → Type*`,
`Order.chainHeight (∀ i, α i) = (∑ i, (Order.chainHeight (α i) - 1)) + 1`. -/
theorem chainHeight_pi_eq_sum_sub_one_add_one {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, PartialOrder (α i)] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] :
    chainHeight (∀ i, α i) = (∑ i, (chainHeight (α i) - 1)) + 1 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← (piCongrLeftOrderIso α e).chainHeight_eq, chainHeight_pi_fin]
  congr 1
  exact e.sum_comp (fun i ↦ chainHeight (α i) - 1)

/-- **Indexed Cartesian product chain height formula**: for any finite index type `ι` and family of
nonempty finite partial orders `α : ι → Type*`,
`Order.chainHeight (∀ i, α i) = (∑ i, Order.chainHeight (α i)) + 1 - Fintype.card ι`. -/
theorem chainHeight_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, PartialOrder (α i)]
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] :
    chainHeight (∀ i, α i) = (∑ i, chainHeight (α i)) + 1 - Fintype.card ι := by
  rw [chainHeight_pi_eq_sum_sub_one_add_one]
  have hsum : (∑ i : ι, (chainHeight (α i) - 1)) + Fintype.card ι = ∑ i : ι, chainHeight (α i) := by
    have h1 : Fintype.card ι = ∑ _i : ι, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 1 ≤ chainHeight (α i) := one_le_chainHeight (α i)
    omega
  omega

end Order

/-! ### 5. Exact Chain Height of the Equivalence Lattice `Setoid X` -/

namespace Setoid

private lemma finite_setoid (X : Type*) [Finite X] : Finite (Setoid X) :=
  Finite.of_injective (fun s : Setoid X ↦ s.r) fun _ _ h ↦ Setoid.ext fun _ _ ↦ by simp [h]

local instance instFiniteSetoidSubdirectProduct (X : Type*) [Finite X] : Finite (Setoid X) :=
  finite_setoid X

private def comapOrderIso {X Y : Type*} (e : X ≃ Y) : Setoid Y ≃o Setoid X where
  toFun s := s.comap e
  invFun t := t.comap e.symm
  left_inv s := Setoid.ext fun x y ↦ by
    change s (e (e.symm x)) (e (e.symm y)) ↔ s x y
    simp
  right_inv t := Setoid.ext fun x y ↦ by
    change t (e.symm (e x)) (e.symm (e y)) ↔ t x y
    simp
  map_rel_iff' {s₁ s₂} := by
    refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h hxy⟩
    have h1 : (s₁.comap e) (e.symm x) (e.symm y) := by
      change s₁ (e (e.symm x)) (e (e.symm y))
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    have h2 : s₂ (e (e.symm x)) (e (e.symm y)) := h h1
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h2

private lemma natCard_quotient_lt_of_lt {X : Type*} [Finite X] {s t : Setoid X} (hst : s < t) :
    Nat.card (Quotient t) < Nat.card (Quotient s) := by
  let f : Quotient s → Quotient t := Setoid.map_of_le hst.le
  have hsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk s x, rfl⟩
  have hle : Nat.card (Quotient t) ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective f hsurj
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnotle : ¬ t ≤ s := hst.not_ge
  have hex : ∃ x y : X, t x y ∧ ¬ s x y := by
    by_contra! hall
    exact hnotle fun x y htxy ↦ hall x y htxy
  obtain ⟨x, y, htxy, hnsxy⟩ := hex
  have eqv : Quotient s ≃ Quotient t :=
    (Finite.equivFin (Quotient s)).trans ((Finite.equivFinOfCardEq heq).symm)
  have hinj : Function.Injective f := (Finite.injective_iff_surjective_of_equiv eqv).mpr hsurj
  have hfxy : f (Quotient.mk s x) = f (Quotient.mk s y) := Quotient.sound htxy
  exact hnsxy (Quotient.exact (hinj hfxy))

private def prefixSetoid {n : ℕ} (k : Fin n) : Setoid (Fin n) where
  r i j := i = j ∨ (i.val ≤ k.val ∧ j.val ≤ k.val)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.imp Eq.symm And.symm
      trans := by
        rintro i j m (rfl | ⟨hi, hj⟩) (rfl | ⟨hj', hm⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hj', hm⟩
        · exact Or.inr ⟨hi, hj⟩
        · exact Or.inr ⟨hi, hm⟩ }

private lemma strictMono_prefixSetoid (n : ℕ) [NeZero n] :
    StrictMono (prefixSetoid (n := n)) := by
  intro k₁ k₂ hk
  have hn : 0 < n := NeZero.pos n
  refine lt_of_le_of_ne ?_ ?_
  · rintro i j (rfl | ⟨hi, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hi.trans hk.le, hj.trans hk.le⟩
  · intro heq
    have hk₂ : (prefixSetoid k₂).r ⟨0, hn⟩ k₂ := Or.inr ⟨Nat.zero_le _, le_rfl⟩
    have hk₁ : (prefixSetoid k₁).r ⟨0, hn⟩ k₂ := heq ▸ hk₂
    rcases hk₁ with hzero | ⟨-, hle⟩
    · have hk20 : k₂.val = 0 := (congr_arg Fin.val hzero).symm
      exact absurd hk20 (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
    · exact not_lt_of_ge hle hk

/-- **Chain height of the equivalence lattice**: for every nonempty finite type `X`, the maximum
chain cardinality of `Setoid X` equals `Nat.card X`. -/
theorem chainHeight_eq_natCard (X : Type*) [Finite X] [Nonempty X] :
    Order.chainHeight (Setoid X) = Nat.card X := by
  have : Finite (Setoid X) := finite_setoid X
  set n := Nat.card X
  have hn : 0 < n := Nat.card_pos
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine le_antisymm ?_ ?_
  · let g : Setoid X → Fin n := fun s ↦
      ⟨n - Nat.card (Quotient s), by
        have : Nonempty (Quotient s) := ⟨Quotient.mk s (Classical.arbitrary X)⟩
        have hpos : 0 < Nat.card (Quotient s) := Nat.card_pos
        omega⟩
    have hg : StrictMono g := by
      intro s t hst
      change n - Nat.card (Quotient s) < n - Nat.card (Quotient t)
      have hlt := natCard_quotient_lt_of_lt hst
      have hs_le : Nat.card (Quotient s) ≤ n :=
        Nat.card_le_card_of_surjective (Quotient.mk s) Quotient.mk_surjective
      omega
    simpa using Order.chainHeight_le_of_strictMono hg
  · have : Finite (Setoid (Fin n)) := finite_setoid (Fin n)
    have hlow : n ≤ Order.chainHeight (Setoid (Fin n)) := by
      simpa using Order.chainHeight_le_of_strictMono (strictMono_prefixSetoid n)
    have hiso : Order.chainHeight (Setoid (Fin n)) = Order.chainHeight (Setoid X) :=
      (comapOrderIso (Finite.equivFin X)).chainHeight_eq
    exact hiso ▸ hlow

end Setoid

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace Sublattice

/-- Non-vacuity witness: the diagonal sublattice of `Bool × Bool` is a proper (`≠ ⊤`) subdirect
product. -/
theorem isSubdirectProduct_diag_bool_and_ne_top :
    (diag Bool).IsSubdirectProduct ∧ diag Bool ≠ ⊤ :=
  ⟨isSubdirectProduct_diag Bool, diag_ne_top Bool⟩

/-- Negative benchmark witness: the empty sublattice `⊥` of `Bool × Bool` is not a subdirect
product. -/
theorem not_isSubdirectProduct_bot_bool :
    ¬ (⊥ : Sublattice (Bool × Bool)).IsSubdirectProduct :=
  not_isSubdirectProduct_bot_left

end Sublattice

namespace Setoid

local instance instFiniteSetoidSubdirectProductWitness (X : Type*) [Finite X] : Finite (Setoid X) :=
  finite_setoid X

/-- Concrete evaluation: the equivalence-relation lattice `Setoid (Fin 3)` has maximum chain
cardinality `3`. -/
theorem chainHeight_fin_three : Order.chainHeight (Setoid (Fin 3)) = 3 := by
  simp [chainHeight_eq_natCard]

/-- Sharpness witness for `[Nonempty X]` in `Setoid.chainHeight_eq_natCard`: for `Empty`,
`Setoid Empty` is a singleton lattice of chain height `1`, whereas `Nat.card Empty = 0`. -/
theorem chainHeight_empty : Order.chainHeight (Setoid Empty) = 1 := by
  have : Subsingleton (Setoid Empty) := ⟨fun _ _ ↦ Setoid.ext fun x ↦ x.elim⟩
  exact Order.chainHeight_eq_one_of_subsingleton (Setoid Empty)

end Setoid

namespace Order

/-- Concrete evaluation: the four-element diamond lattice `Bool × Bool` has chain height `3`. -/
theorem chainHeight_bool_prod_bool : chainHeight (Bool × Bool) = 3 := by
  rw [chainHeight_prod, chainHeight_eq_natCard_of_linearOrder Bool]
  simp

end Order
