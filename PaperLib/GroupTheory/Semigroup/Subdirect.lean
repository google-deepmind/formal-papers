module

public import Mathlib.Data.Set.Countable
public import Mathlib.GroupTheory.Finiteness

/-!
# Subdirect Products and Isomorphism-Class Countability of Semigroups

This module develops foundational theory for binary subdirect products of magmas and semigroups
(`Subsemigroup.IsSubdirectProduct`), countability of collections of finitely generated subsemigroups
in countable ambient magmas (`Subsemigroup.countable_of_forall_isMulFG`), and the subsemigroup
isomorphism setoid (`Subsemigroup.isoSetoid` and `Subsemigroup.isoSetoidOn`) together with
characterizations and injective-homomorphism transfer for countability up to multiplicative
isomorphism.

## Main declarations

- `Subsemigroup.IsSubdirectProduct`, `Subsemigroup.isSubdirectProduct_def`,
  `Subsemigroup.isSubdirectProduct_iff`, `Subsemigroup.isSubdirectProduct_iff_forall_exists`,
  `Subsemigroup.isSubdirectProduct_iff_surjective`, `Subsemigroup.IsSubdirectProduct.exists_snd`,
  `Subsemigroup.IsSubdirectProduct.exists_fst`, `Subsemigroup.isSubdirectProduct_top`,
  `Subsemigroup.isSubdirectProduct_prod_iff`, `Subsemigroup.isSubdirectProduct_srange_prod_iff`,
  `Subsemigroup.isSubdirectProduct_diag`, `Subsemigroup.IsSubdirectProduct.swap`,
  `Subsemigroup.IsSubdirectProduct.map_mulEquiv_prodCongr`: subdirect products of binary magma and
  monoid products, characterizations, and structural closure properties.
- `Subsemigroup.setOf_isMulFG_eq_range_closure`, `Subsemigroup.countable_setOf_isMulFG`,
  `Subsemigroup.instCountableSubtypeIsMulFG`, `Subsemigroup.countable_of_forall_isMulFG`:
  countability of finitely generated subsemigroup families in countable ambient magmas.
- `Subsemigroup.isoSetoid`, `Subsemigroup.isoSetoid_def`, `Subsemigroup.isoSetoid_iff`,
  `Subsemigroup.isoSetoidOn`, `Subsemigroup.isoSetoidOn_def`, `Subsemigroup.isoSetoidOn_iff`,
  `Subsemigroup.countable_quotient_isoSetoidOn_of_countable`,
  `Subsemigroup.countable_quotient_isoSetoidOn_iff_exists_countable`,
  `Subsemigroup.not_countable_quotient_isoSetoidOn_of_pairwise`,
  `Subsemigroup.not_countable_quotient_isoSetoidOn_of_iso_imp_eq`,
  `Subsemigroup.quotientIsoSetoidOnUnivEquiv`,
  `Subsemigroup.countable_quotient_isoSetoid_iff_exists_countable`,
  `Subsemigroup.not_countable_quotient_isoSetoid_of_pairwise`,
  `Subsemigroup.quotientIsoSetoidMap`, `Subsemigroup.countable_quotient_isoSetoid_of_injective`,
  `Subsemigroup.not_countable_quotient_isoSetoid_of_map_of_pairwise`: subsemigroup isomorphism
  setoids, quotient countability criteria, and transfer along injective semigroup homomorphisms.
- `Subsemigroup.isSubdirectProduct_diag_multiplicative_int`,
  `Subsemigroup.not_isSubdirectProduct_bot_multiplicative_int`,
  `Subsemigroup.not_isSubdirectProduct_prod_closure_one_multiplicative_int`,
  `Subsemigroup.not_isoSetoid_bot_top_multiplicative_int`,
  `Subsemigroup.not_isoSetoid_closure_one_top_multiplicative_int`,
  `Subsemigroup.isoSetoid_top_even_multiplicative_int`: concrete `[Nontrivial]` witnesses.

## References

* Ashley Clayton, Catherine Reilly, Nik Ruškuc, *A characterisation of semigroups with only
  countably many subdirect products with $\mathbb{Z}$*, arXiv:2404.18122 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Subsemigroup

/-! ### 1. Binary Subdirect Products of Semigroups -/

section SubdirectProduct

variable {S T : Type*} [Mul S] [Mul T]

/-- A subsemigroup `U ≤ S × T` is a *subdirect product* if both coordinate projections map `U` onto
the full factor magmas `⊤`. -/
def IsSubdirectProduct (U : Subsemigroup (S × T)) : Prop :=
  U.map (MulHom.fst S T) = ⊤ ∧ U.map (MulHom.snd S T) = ⊤

/-- Definitional unfolding of `Subsemigroup.IsSubdirectProduct`. -/
lemma isSubdirectProduct_def (U : Subsemigroup (S × T)) :
    U.IsSubdirectProduct = (U.map (MulHom.fst S T) = ⊤ ∧ U.map (MulHom.snd S T) = ⊤) := rfl

/-- Characterization of `Subsemigroup.IsSubdirectProduct` by surjective coordinate projections. -/
@[simp, grind =]
theorem isSubdirectProduct_iff {U : Subsemigroup (S × T)} :
    U.IsSubdirectProduct ↔ U.map (MulHom.fst S T) = ⊤ ∧ U.map (MulHom.snd S T) = ⊤ := Iff.rfl

/-- The first coordinate projection of `U ≤ S × T` is `⊤` iff every `s : S` extends to a pair in
`U`. -/
theorem map_fst_eq_top_iff {U : Subsemigroup (S × T)} :
    U.map (MulHom.fst S T) = ⊤ ↔ ∀ s : S, ∃ t : T, (s, t) ∈ U := by
  rw [Subsemigroup.eq_top_iff']
  refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Subsemigroup.mem_map.mp (h s)
    exact ⟨p.2, hp⟩
  · obtain ⟨t, ht⟩ := h s
    exact Subsemigroup.mem_map.mpr ⟨(s, t), ht, rfl⟩

/-- The second coordinate projection of `U ≤ S × T` is `⊤` iff every `t : T` extends to a pair in
`U`. -/
theorem map_snd_eq_top_iff {U : Subsemigroup (S × T)} :
    U.map (MulHom.snd S T) = ⊤ ↔ ∀ t : T, ∃ s : S, (s, t) ∈ U := by
  rw [Subsemigroup.eq_top_iff']
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Subsemigroup.mem_map.mp (h t)
    exact ⟨p.1, hp⟩
  · obtain ⟨s, hs⟩ := h t
    exact Subsemigroup.mem_map.mpr ⟨(s, t), hs, rfl⟩

/-- Element-wise characterization of `Subsemigroup.IsSubdirectProduct`: every element of each factor
appears as a coordinate of an element of `U`. -/
theorem isSubdirectProduct_iff_forall_exists {U : Subsemigroup (S × T)} :
    U.IsSubdirectProduct ↔ (∀ s : S, ∃ t : T, (s, t) ∈ U) ∧ (∀ t : T, ∃ s : S, (s, t) ∈ U) := by
  rw [isSubdirectProduct_iff, map_fst_eq_top_iff, map_snd_eq_top_iff]

/-- The first projection `U.map (MulHom.fst S T)` is `⊤` iff the restricted homomorphism
`(MulHom.fst S T).domRestrict U` is surjective. -/
theorem map_fst_eq_top_iff_surjective {U : Subsemigroup (S × T)} :
    U.map (MulHom.fst S T) = ⊤ ↔ Function.Surjective ((MulHom.fst S T).domRestrict U) := by
  rw [map_fst_eq_top_iff]
  refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h s
    exact ⟨⟨(s, t), ht⟩, rfl⟩
  · obtain ⟨⟨⟨p1, p2⟩, hp⟩, hp1⟩ := h s
    dsimp only [MulHom.domRestrict_apply, MulHom.coe_fst] at hp1
    subst hp1
    exact ⟨p2, hp⟩

/-- The second projection `U.map (MulHom.snd S T)` is `⊤` iff the restricted homomorphism
`(MulHom.snd S T).domRestrict U` is surjective. -/
theorem map_snd_eq_top_iff_surjective {U : Subsemigroup (S × T)} :
    U.map (MulHom.snd S T) = ⊤ ↔ Function.Surjective ((MulHom.snd S T).domRestrict U) := by
  rw [map_snd_eq_top_iff]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨s, hs⟩ := h t
    exact ⟨⟨(s, t), hs⟩, rfl⟩
  · obtain ⟨⟨⟨p1, p2⟩, hp⟩, hp2⟩ := h t
    dsimp only [MulHom.domRestrict_apply, MulHom.coe_snd] at hp2
    subst hp2
    exact ⟨p1, hp⟩

/-- Characterization of `Subsemigroup.IsSubdirectProduct` via surjectivity of both domain-restricted
coordinate projections. -/
theorem isSubdirectProduct_iff_surjective {U : Subsemigroup (S × T)} :
    U.IsSubdirectProduct ↔
      Function.Surjective ((MulHom.fst S T).domRestrict U) ∧
        Function.Surjective ((MulHom.snd S T).domRestrict U) := by
  rw [isSubdirectProduct_iff, map_fst_eq_top_iff_surjective, map_snd_eq_top_iff_surjective]

/-- The first coordinate projection of a subdirect product is `⊤`. -/
theorem IsSubdirectProduct.map_fst_eq_top {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct) :
    U.map (MulHom.fst S T) = ⊤ := hU.1

/-- The second coordinate projection of a subdirect product is `⊤`. -/
theorem IsSubdirectProduct.map_snd_eq_top {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct) :
    U.map (MulHom.snd S T) = ⊤ := hU.2

/-- The restricted first projection of a subdirect product is surjective. -/
theorem IsSubdirectProduct.surjective_fst {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct) :
    Function.Surjective ((MulHom.fst S T).domRestrict U) :=
  map_fst_eq_top_iff_surjective.mp hU.1

/-- The restricted second projection of a subdirect product is surjective. -/
theorem IsSubdirectProduct.surjective_snd {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct) :
    Function.Surjective ((MulHom.snd S T).domRestrict U) :=
  map_snd_eq_top_iff_surjective.mp hU.2

/-- Every `s : S` admits a partner `t : T` with `(s, t) ∈ U` when `U` is a subdirect product. -/
theorem IsSubdirectProduct.exists_snd {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct)
    (s : S) : ∃ t : T, (s, t) ∈ U :=
  (isSubdirectProduct_iff_forall_exists.mp hU).1 s

/-- Every `t : T` admits a partner `s : S` with `(s, t) ∈ U` when `U` is a subdirect product. -/
theorem IsSubdirectProduct.exists_fst {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct)
    (t : T) : ∃ s : S, (s, t) ∈ U :=
  (isSubdirectProduct_iff_forall_exists.mp hU).2 t

/-- Any subsemigroup of `S × T` containing a subdirect product is again a subdirect product. -/
theorem IsSubdirectProduct.mono {U V : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct)
    (hUV : U ≤ V) : V.IsSubdirectProduct :=
  ⟨top_le_iff.mp (hU.1 ▸ Subsemigroup.monotone_map hUV),
    top_le_iff.mp (hU.2 ▸ Subsemigroup.monotone_map hUV)⟩

/-- The top subsemigroup `⊤ : Subsemigroup (S × T)` is a subdirect product iff `S` and `T` are
equally nonempty. -/
theorem isSubdirectProduct_top_iff :
    (⊤ : Subsemigroup (S × T)).IsSubdirectProduct ↔ (Nonempty S ↔ Nonempty T) := by
  rw [isSubdirectProduct_iff_forall_exists]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun ⟨s⟩ ↦ let ⟨t, _⟩ := h1 s; ⟨t⟩, fun ⟨t⟩ ↦ let ⟨s, _⟩ := h2 t; ⟨s⟩⟩,
    fun h ↦ ⟨fun s ↦ let ⟨t⟩ := h.mp ⟨s⟩; ⟨t, Subsemigroup.mem_top _⟩,
      fun t ↦ let ⟨s⟩ := h.mpr ⟨t⟩; ⟨s, Subsemigroup.mem_top _⟩⟩⟩

/-- The top subsemigroup `⊤ : Subsemigroup (S × T)` of a product of nonempty magmas is a subdirect
product. -/
theorem isSubdirectProduct_top [Nonempty S] [Nonempty T] :
    (⊤ : Subsemigroup (S × T)).IsSubdirectProduct :=
  isSubdirectProduct_top_iff.mpr ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- The bottom subsemigroup `⊥ : Subsemigroup (S × T)` is a subdirect product iff both `S` and `T`
are empty. -/
theorem isSubdirectProduct_bot_iff :
    (⊥ : Subsemigroup (S × T)).IsSubdirectProduct ↔ IsEmpty S ∧ IsEmpty T := by
  rw [isSubdirectProduct_iff_forall_exists]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun s ↦ let ⟨_, ht⟩ := h1 s; Subsemigroup.notMem_bot ht⟩,
      ⟨fun t ↦ let ⟨_, hs⟩ := h2 t; Subsemigroup.notMem_bot hs⟩⟩,
    fun ⟨hS, hT⟩ ↦ ⟨fun s ↦ hS.false s |>.elim, fun t ↦ hT.false t |>.elim⟩⟩

/-- Over a product with nonempty left factor, the empty subsemigroup `⊥` is not subdirect. -/
theorem not_isSubdirectProduct_bot_of_nonempty_left [Nonempty S] :
    ¬ (⊥ : Subsemigroup (S × T)).IsSubdirectProduct := by
  rw [isSubdirectProduct_bot_iff]
  rintro ⟨hS, -⟩
  exact hS.false (Classical.arbitrary S)

/-- Over a product with nonempty right factor, the empty subsemigroup `⊥` is not subdirect. -/
theorem not_isSubdirectProduct_bot_of_nonempty_right [Nonempty T] :
    ¬ (⊥ : Subsemigroup (S × T)).IsSubdirectProduct := by
  rw [isSubdirectProduct_bot_iff]
  rintro ⟨-, hT⟩
  exact hT.false (Classical.arbitrary T)

/-- Over nonempty factors `S` and `T`, a rectangle `A.prod B` is a subdirect product iff `A = ⊤`
and `B = ⊤`. -/
theorem isSubdirectProduct_prod_iff [Nonempty S] [Nonempty T]
    {A : Subsemigroup S} {B : Subsemigroup T} :
    (A.prod B).IsSubdirectProduct ↔ A = ⊤ ∧ B = ⊤ := by
  rw [isSubdirectProduct_iff_forall_exists, Subsemigroup.eq_top_iff', Subsemigroup.eq_top_iff']
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s ↦ let ⟨_, ht⟩ := h1 s; ht.1, fun t ↦ let ⟨_, hs⟩ := h2 t; hs.2⟩,
    fun ⟨hA, hB⟩ ↦ ⟨fun s ↦ ⟨Classical.arbitrary T, hA s, hB _⟩,
      fun t ↦ ⟨Classical.arbitrary S, hA _, hB t⟩⟩⟩

/-- The range of a paired homomorphism `f.prod g : R →ₙ* S × T` is a subdirect product iff both `f`
and `g` are surjective. -/
theorem isSubdirectProduct_srange_prod_iff {R : Type*} [Mul R] (f : R →ₙ* S) (g : R →ₙ* T) :
    (f.prod g).srange.IsSubdirectProduct ↔ Function.Surjective f ∧ Function.Surjective g := by
  rw [isSubdirectProduct_iff_forall_exists]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s ↦ ?_, fun t ↦ ?_⟩, fun ⟨hf, hg⟩ ↦ ⟨fun s ↦ ?_, fun t ↦ ?_⟩⟩
  · obtain ⟨t, r, hr⟩ := h1 s
    exact ⟨r, (Prod.ext_iff.mp hr).1⟩
  · obtain ⟨s, r, hr⟩ := h2 t
    exact ⟨r, (Prod.ext_iff.mp hr).2⟩
  · obtain ⟨r, hr⟩ := hf s
    exact ⟨g r, r, Prod.ext hr rfl⟩
  · obtain ⟨r, hr⟩ := hg t
    exact ⟨f r, r, Prod.ext rfl hr⟩

/-- Surjective factor homomorphisms `f : S →ₙ* S'` and `g : T →ₙ* T'` preserve subdirect
products under `f.prodMap g`. -/
theorem IsSubdirectProduct.map_prodMap {S' T' : Type*} [Mul S'] [Mul T']
    {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct) {f : S →ₙ* S'} {g : T →ₙ* T'}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (U.map (f.prodMap g)).IsSubdirectProduct := by
  rw [isSubdirectProduct_iff, Subsemigroup.map_map, Subsemigroup.map_map]
  have hfst : (MulHom.fst S' T').comp (f.prodMap g) = f.comp (MulHom.fst S T) := rfl
  have hsnd : (MulHom.snd S' T').comp (f.prodMap g) = g.comp (MulHom.snd S T) := rfl
  rw [hfst, hsnd, ← Subsemigroup.map_map, ← Subsemigroup.map_map, hU.1, hU.2,
    ← MulHom.srange_eq_map, ← MulHom.srange_eq_map,
    MulHom.srange_eq_top_of_surjective f hf, MulHom.srange_eq_top_of_surjective g hg]
  exact ⟨rfl, rfl⟩

/-- Factorwise multiplicative equivalences `e₁ : S ≃* S'` and `e₂ : T ≃* T'` preserve and reflect
subdirect products under `prodMap`. -/
theorem isSubdirectProduct_map_prodMap_mulEquiv_iff {S' T' : Type*} [Mul S'] [Mul T']
    {U : Subsemigroup (S × T)} (e₁ : S ≃* S') (e₂ : T ≃* T') :
    (U.map ((e₁ : S →ₙ* S').prodMap (e₂ : T →ₙ* T'))).IsSubdirectProduct ↔
      U.IsSubdirectProduct := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_prodMap e₁.surjective e₂.surjective⟩
  have hid :
      (U.map ((e₁ : S →ₙ* S').prodMap (e₂ : T →ₙ* T'))).map
          ((e₁.symm : S' →ₙ* S).prodMap (e₂.symm : T' →ₙ* T)) = U := by
    rw [Subsemigroup.map_map]
    have hcomp :
        ((e₁.symm : S' →ₙ* S).prodMap (e₂.symm : T' →ₙ* T)).comp
            ((e₁ : S →ₙ* S').prodMap (e₂ : T →ₙ* T')) = MulHom.id (S × T) := by
      ext p <;> simp
    rw [hcomp, Subsemigroup.map_id]
  exact hid ▸ h.map_prodMap e₁.symm.surjective e₂.symm.surjective

/-- Factorwise multiplicative equivalences map a subdirect product to a subdirect product. -/
theorem IsSubdirectProduct.map_prodMap_mulEquiv {S' T' : Type*} [Mul S'] [Mul T']
    {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct) (e₁ : S ≃* S') (e₂ : T ≃* T') :
    (U.map ((e₁ : S →ₙ* S').prodMap (e₂ : T →ₙ* T'))).IsSubdirectProduct :=
  (isSubdirectProduct_map_prodMap_mulEquiv_iff e₁ e₂).mpr hU

/-- Swapping the two coordinates preserves and reflects subdirect products for arbitrary magmas. -/
theorem isSubdirectProduct_map_swapHom_iff {U : Subsemigroup (S × T)} :
    (U.map ((MulHom.snd S T).prod (MulHom.fst S T))).IsSubdirectProduct ↔ U.IsSubdirectProduct := by
  rw [isSubdirectProduct_iff, Subsemigroup.map_map, Subsemigroup.map_map,
    MulHom.fst_comp_prod, MulHom.snd_comp_prod, isSubdirectProduct_iff, and_comm]

/-- Swapping the two coordinates maps a subdirect product to a subdirect product for arbitrary
magmas. -/
theorem IsSubdirectProduct.map_swapHom {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct) :
    (U.map ((MulHom.snd S T).prod (MulHom.fst S T))).IsSubdirectProduct :=
  isSubdirectProduct_map_swapHom_iff.mpr hU

end SubdirectProduct

/-- The diagonal subsemigroup `MulHom.srange ((MulHom.id S).prod (MulHom.id S))` of `S × S` is a
subdirect product for any magma `S`. -/
theorem isSubdirectProduct_diag {S : Type*} [Mul S] :
    (MulHom.srange ((MulHom.id S).prod (MulHom.id S))).IsSubdirectProduct :=
  (isSubdirectProduct_srange_prod_iff (MulHom.id S) (MulHom.id S)).mpr
    ⟨Function.surjective_id, Function.surjective_id⟩

section SubdirectProductMulOneClass

variable {S T : Type*} [MulOneClass S] [MulOneClass T]

/-- For `MulOneClass` magmas `S` and `T`, swapping coordinates via `MulEquiv.prodComm` preserves
and reflects subdirect products. -/
theorem isSubdirectProduct_swap_iff {U : Subsemigroup (S × T)} :
    (U.map ((MulEquiv.prodComm : S × T ≃* T × S) : S × T →ₙ* T × S)).IsSubdirectProduct ↔
      U.IsSubdirectProduct := by
  have heq :
      ((MulEquiv.prodComm : S × T ≃* T × S) : S × T →ₙ* T × S) =
        (MulHom.snd S T).prod (MulHom.fst S T) :=
    MulHom.ext fun _ ↦ rfl
  rw [heq, isSubdirectProduct_map_swapHom_iff]

/-- For `MulOneClass` magmas `S` and `T`, swapping coordinates via `MulEquiv.prodComm` sends a
subdirect product to a subdirect product. -/
theorem IsSubdirectProduct.swap {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct) :
    (U.map ((MulEquiv.prodComm : S × T ≃* T × S) : S × T →ₙ* T × S)).IsSubdirectProduct :=
  isSubdirectProduct_swap_iff.mpr hU

/-- For `MulOneClass` magmas, factorwise multiplicative equivalences via `MulEquiv.prodCongr`
preserve and reflect subdirect products. -/
theorem isSubdirectProduct_map_mulEquiv_prodCongr_iff {S' T' : Type*}
    [MulOneClass S'] [MulOneClass T'] {U : Subsemigroup (S × T)}
    (e₁ : S ≃* S') (e₂ : T ≃* T') :
    (U.map (MulEquiv.prodCongr e₁ e₂ : S × T →ₙ* S' × T')).IsSubdirectProduct ↔
      U.IsSubdirectProduct := by
  have heq :
      (MulEquiv.prodCongr e₁ e₂ : S × T →ₙ* S' × T') =
        (e₁ : S →ₙ* S').prodMap (e₂ : T →ₙ* T') :=
    MulHom.ext fun _ ↦ rfl
  rw [heq, isSubdirectProduct_map_prodMap_mulEquiv_iff]

/-- For `MulOneClass` magmas, factorwise multiplicative equivalences via `MulEquiv.prodCongr`
send a subdirect product to a subdirect product. -/
theorem IsSubdirectProduct.map_mulEquiv_prodCongr {S' T' : Type*}
    [MulOneClass S'] [MulOneClass T'] {U : Subsemigroup (S × T)} (hU : U.IsSubdirectProduct)
    (e₁ : S ≃* S') (e₂ : T ≃* T') :
    (U.map (MulEquiv.prodCongr e₁ e₂ : S × T →ₙ* S' × T')).IsSubdirectProduct :=
  (isSubdirectProduct_map_mulEquiv_prodCongr_iff e₁ e₂).mpr hU

end SubdirectProductMulOneClass

/-! ### 2. Finite Generation and Countability of Subsemigroup Collections -/

section CountableFG

variable {M : Type*} [Mul M]

/-- The collection of finitely generated subsemigroups of `M` is the range of `Subsemigroup.closure`
on `Finset M`. -/
theorem setOf_isMulFG_eq_range_closure :
    {U : Subsemigroup M | IsMulFG U} =
      Set.range (fun S : Finset M ↦ Subsemigroup.closure (S : Set M)) := by
  ext U
  exact Subsemigroup.isMulFG_iff

/-- In a countable magma `M`, the set of all finitely generated subsemigroups is countable. -/
theorem countable_setOf_isMulFG [Countable M] :
    ({U : Subsemigroup M | IsMulFG U}).Countable := by
  rw [setOf_isMulFG_eq_range_closure]
  exact Set.countable_range _

/-- The subtype `{U : Subsemigroup M // IsMulFG U}` of finitely generated subsemigroups of a
countable magma `M` is countable. -/
instance instCountableSubtypeIsMulFG [Countable M] :
    Countable {U : Subsemigroup M // IsMulFG U} :=
  countable_setOf_isMulFG

/-- Any collection `𝒞 : Set (Subsemigroup M)` of finitely generated subsemigroups of a countable
magma `M` is countable. -/
theorem countable_of_forall_isMulFG [Countable M] {𝒞 : Set (Subsemigroup M)}
    (h𝒞 : ∀ U ∈ 𝒞, IsMulFG U) : 𝒞.Countable :=
  countable_setOf_isMulFG.mono fun _ h ↦ h𝒞 _ h

end CountableFG

/-! ### 3. Subsemigroup Isomorphism Setoid and Isomorphism-Class Countability -/

section IsoSetoid

/-- The isomorphism setoid on `Subsemigroup M`, relating two subsemigroups iff they are
multiplicatively isomorphic. -/
def isoSetoid (M : Type*) [Mul M] : Setoid (Subsemigroup M) where
  r U V := Nonempty (↥U ≃* ↥V)
  iseqv :=
    ⟨fun U ↦ ⟨MulEquiv.refl ↥U⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Definitional unfolding of `(Subsemigroup.isoSetoid M).r`. -/
lemma isoSetoid_def (M : Type*) [Mul M] (U V : Subsemigroup M) :
    (isoSetoid M).r U V = Nonempty (↥U ≃* ↥V) := rfl

/-- Two subsemigroups of `M` are related by `Subsemigroup.isoSetoid M` iff they are
multiplicatively isomorphic. -/
@[simp, grind =]
theorem isoSetoid_iff {M : Type*} [Mul M] {U V : Subsemigroup M} :
    (isoSetoid M).r U V ↔ Nonempty (↥U ≃* ↥V) := Iff.rfl

/-- The restriction of `Subsemigroup.isoSetoid M` to a family `𝒞 : Set (Subsemigroup M)`. -/
def isoSetoidOn {M : Type*} [Mul M] (𝒞 : Set (Subsemigroup M)) : Setoid 𝒞 :=
  Setoid.comap Subtype.val (isoSetoid M)

/-- Definitional unfolding of `Subsemigroup.isoSetoidOn`. -/
lemma isoSetoidOn_def {M : Type*} [Mul M] (𝒞 : Set (Subsemigroup M)) :
    isoSetoidOn 𝒞 = Setoid.comap Subtype.val (isoSetoid M) := rfl

/-- Two members of `𝒞` are related by `Subsemigroup.isoSetoidOn 𝒞` iff their underlying
subsemigroups are multiplicatively isomorphic. -/
@[simp, grind =]
theorem isoSetoidOn_iff {M : Type*} [Mul M] {𝒞 : Set (Subsemigroup M)} {U V : 𝒞} :
    (isoSetoidOn 𝒞).r U V ↔ Nonempty (↥(U : Subsemigroup M) ≃* ↥(V : Subsemigroup M)) := Iff.rfl

/-- If `𝒞 : Set (Subsemigroup M)` is countable, then `𝒞` has countably many isomorphism
classes. -/
theorem countable_quotient_isoSetoidOn_of_countable {M : Type*} [Mul M]
    {𝒞 : Set (Subsemigroup M)} (h𝒞 : 𝒞.Countable) :
    Countable (Quotient (isoSetoidOn 𝒞)) := by
  have hsub : Countable 𝒞 := h𝒞.to_subtype
  infer_instance

/-- If every subsemigroup in `𝒞` is finitely generated and `M` is countable, then `𝒞` has
countably many isomorphism classes. -/
theorem countable_quotient_isoSetoidOn_of_forall_isMulFG {M : Type*} [Mul M] [Countable M]
    {𝒞 : Set (Subsemigroup M)} (h𝒞 : ∀ U ∈ 𝒞, IsMulFG U) :
    Countable (Quotient (isoSetoidOn 𝒞)) :=
  countable_quotient_isoSetoidOn_of_countable (countable_of_forall_isMulFG h𝒞)

/-- A collection `𝒞 : Set (Subsemigroup M)` has countably many isomorphism classes iff `𝒞` admits
a countable subfamily representing every isomorphism class in `𝒞`. -/
theorem countable_quotient_isoSetoidOn_iff_exists_countable {M : Type*} [Mul M]
    {𝒞 : Set (Subsemigroup M)} :
    Countable (Quotient (isoSetoidOn 𝒞)) ↔
      ∃ ℱ ⊆ 𝒞, ℱ.Countable ∧ ∀ U ∈ 𝒞, ∃ V ∈ ℱ, Nonempty (↥U ≃* ↥V) := by
  constructor
  · intro _
    refine ⟨Subtype.val '' Set.range (Quotient.out : Quotient (isoSetoidOn 𝒞) → 𝒞),
      ?_, (Set.countable_range _).image _, fun U hU ↦ ?_⟩
    · rintro _ ⟨⟨V, hV⟩, -, rfl⟩
      exact hV
    · let q : Quotient (isoSetoidOn 𝒞) := Quotient.mk (isoSetoidOn 𝒞) ⟨U, hU⟩
      refine ⟨(Quotient.out q).val, ⟨Quotient.out q, ⟨q, rfl⟩, rfl⟩, ?_⟩
      exact Quotient.exact (Quotient.out_eq q).symm
  · rintro ⟨ℱ, hℱ_sub, hℱ_cnt, hℱ_rep⟩
    let φ : ℱ → Quotient (isoSetoidOn 𝒞) :=
      fun V ↦ Quotient.mk (isoSetoidOn 𝒞) ⟨V.val, hℱ_sub V.property⟩
    have hφ : Function.Surjective φ := by
      intro q
      obtain ⟨⟨U, hU⟩, rfl⟩ := Quotient.exists_rep q
      obtain ⟨V, hV, ⟨e⟩⟩ := hℱ_rep U hU
      refine ⟨⟨V, hV⟩, Quotient.sound ?_⟩
      exact ⟨e.symm⟩
    have hℱ_sub_cnt : Countable ℱ := hℱ_cnt.to_subtype
    exact hφ.countable

/-- Passing to a subcollection preserves countability of subsemigroup isomorphism classes. -/
theorem countable_quotient_isoSetoidOn_mono {M : Type*} [Mul M]
    {𝒞 𝒟 : Set (Subsemigroup M)} (hCD : 𝒞 ⊆ 𝒟)
    (h𝒟 : Countable (Quotient (isoSetoidOn 𝒟))) :
    Countable (Quotient (isoSetoidOn 𝒞)) := by
  let ψ : Quotient (isoSetoidOn 𝒞) → Quotient (isoSetoidOn 𝒟) :=
    Quotient.map (Set.inclusion hCD) fun _ _ h ↦ h
  have hψ : Function.Injective ψ := by
    intro q₁ q₂ hq
    obtain ⟨U, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨V, rfl⟩ := Quotient.exists_rep q₂
    change Quotient.mk (isoSetoidOn 𝒟) ⟨U.val, hCD U.property⟩ =
      Quotient.mk (isoSetoidOn 𝒟) ⟨V.val, hCD V.property⟩ at hq
    have hrel : (isoSetoidOn 𝒟).r ⟨U.val, hCD U.property⟩ ⟨V.val, hCD V.property⟩ :=
      Quotient.exact hq
    exact Quotient.sound hrel
  exact hψ.countable

/-- An uncountable family of pairwise non-isomorphic subsemigroups in `𝒞` witnesses that `𝒞` has
uncountably many isomorphism classes. -/
theorem not_countable_quotient_isoSetoidOn_of_pairwise {M ι : Type*} [Mul M] [Uncountable ι]
    {𝒞 : Set (Subsemigroup M)} (f : ι → Subsemigroup M) (hf : ∀ i, f i ∈ 𝒞)
    (hpair : Pairwise (fun i j ↦ IsEmpty (↥(f i) ≃* ↥(f j)))) :
    ¬ Countable (Quotient (isoSetoidOn 𝒞)) := by
  let g : ι → Quotient (isoSetoidOn 𝒞) := fun i ↦ Quotient.mk (isoSetoidOn 𝒞) ⟨f i, hf i⟩
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    obtain ⟨e⟩ := Quotient.exact hij
    exact (hpair hne).false e
  exact not_countable_iff.mpr hg.uncountable

/-- Variant of `not_countable_quotient_isoSetoidOn_of_pairwise` assuming `Nonempty (f i ≃* f j) →
i = j`. -/
theorem not_countable_quotient_isoSetoidOn_of_iso_imp_eq {M ι : Type*} [Mul M] [Uncountable ι]
    {𝒞 : Set (Subsemigroup M)} (f : ι → Subsemigroup M) (hf : ∀ i, f i ∈ 𝒞)
    (hpair : ∀ i j, Nonempty (↥(f i) ≃* ↥(f j)) → i = j) :
    ¬ Countable (Quotient (isoSetoidOn 𝒞)) :=
  not_countable_quotient_isoSetoidOn_of_pairwise f hf fun _ _ hne ↦
    ⟨fun e ↦ hne (hpair _ _ ⟨e⟩)⟩

/-- Equivalence between `Quotient (isoSetoidOn Set.univ)` and `Quotient (isoSetoid M)`. -/
def quotientIsoSetoidOnUnivEquiv (M : Type*) [Mul M] :
    Quotient (isoSetoidOn (Set.univ : Set (Subsemigroup M))) ≃ Quotient (isoSetoid M) where
  toFun := Quotient.map Subtype.val fun _ _ h ↦ h
  invFun := Quotient.map (fun U ↦ ⟨U, Set.mem_univ U⟩) fun _ _ h ↦ h
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

@[simp]
theorem quotientIsoSetoidOnUnivEquiv_mk {M : Type*} [Mul M]
    (U : (Set.univ : Set (Subsemigroup M))) :
    quotientIsoSetoidOnUnivEquiv M (Quotient.mk (isoSetoidOn Set.univ) U) =
      Quotient.mk (isoSetoid M) U.val := rfl

@[simp]
theorem quotientIsoSetoidOnUnivEquiv_symm_mk {M : Type*} [Mul M] (U : Subsemigroup M) :
    (quotientIsoSetoidOnUnivEquiv M).symm (Quotient.mk (isoSetoid M) U) =
      Quotient.mk (isoSetoidOn Set.univ) ⟨U, Set.mem_univ U⟩ := rfl

/-- If `Subsemigroup M` is countable, then `M` has countably many subsemigroups up to
isomorphism. -/
theorem countable_quotient_isoSetoid_of_countable {M : Type*} [Mul M]
    [Countable (Subsemigroup M)] : Countable (Quotient (isoSetoid M)) :=
  inferInstance

/-- `Subsemigroup M` has countably many isomorphism classes iff there exists a countable family of
subsemigroups representing every subsemigroup of `M` up to isomorphism. -/
theorem countable_quotient_isoSetoid_iff_exists_countable {M : Type*} [Mul M] :
    Countable (Quotient (isoSetoid M)) ↔
      ∃ ℱ : Set (Subsemigroup M), ℱ.Countable ∧
        ∀ U : Subsemigroup M, ∃ V ∈ ℱ, Nonempty (↥U ≃* ↥V) := by
  rw [← (quotientIsoSetoidOnUnivEquiv M).countable_iff,
    countable_quotient_isoSetoidOn_iff_exists_countable]
  refine ⟨fun ⟨ℱ, _, hℱ, hrep⟩ ↦ ⟨ℱ, hℱ, fun U ↦ hrep U (Set.mem_univ U)⟩,
    fun ⟨ℱ, hℱ, hrep⟩ ↦ ⟨ℱ, Set.subset_univ ℱ, hℱ, fun U _ ↦ hrep U⟩⟩

/-- If `M` is countable and every subsemigroup of `M` is finitely generated, then `M` has countably
many subsemigroups up to isomorphism. -/
theorem countable_quotient_isoSetoid_of_forall_isMulFG {M : Type*} [Mul M] [Countable M]
    (hM : ∀ U : Subsemigroup M, IsMulFG U) :
    Countable (Quotient (isoSetoid M)) :=
  (quotientIsoSetoidOnUnivEquiv M).countable_iff.mp
    (countable_quotient_isoSetoidOn_of_forall_isMulFG fun U _ ↦ hM U)

/-- An uncountable family of pairwise non-isomorphic subsemigroups of `M` implies `Quotient
(isoSetoid M)` is uncountable. -/
theorem not_countable_quotient_isoSetoid_of_pairwise {M ι : Type*} [Mul M] [Uncountable ι]
    (f : ι → Subsemigroup M) (hpair : Pairwise (fun i j ↦ IsEmpty (↥(f i) ≃* ↥(f j)))) :
    ¬ Countable (Quotient (isoSetoid M)) := by
  rw [← (quotientIsoSetoidOnUnivEquiv M).countable_iff]
  exact not_countable_quotient_isoSetoidOn_of_pairwise f (fun _ ↦ Set.mem_univ _) hpair

/-- Variant of `not_countable_quotient_isoSetoid_of_pairwise` assuming `Nonempty (f i ≃* f j) →
i = j`. -/
theorem not_countable_quotient_isoSetoid_of_iso_imp_eq {M ι : Type*} [Mul M] [Uncountable ι]
    (f : ι → Subsemigroup M) (hpair : ∀ i j, Nonempty (↥(f i) ≃* ↥(f j)) → i = j) :
    ¬ Countable (Quotient (isoSetoid M)) := by
  rw [← (quotientIsoSetoidOnUnivEquiv M).countable_iff]
  exact not_countable_quotient_isoSetoidOn_of_iso_imp_eq f (fun _ ↦ Set.mem_univ _) hpair

end IsoSetoid

section InjectiveTransfer

variable {M N : Type*} [Mul M] [Mul N]

/-- Pushing subsemigroups forward along an injective homomorphism `g : M →ₙ* N` preserves and
reflects multiplicative isomorphism. -/
theorem nonempty_mulEquiv_map_iff_of_injective {g : M →ₙ* N} (hg : Function.Injective g)
    {U V : Subsemigroup M} :
    Nonempty (↥(U.map g) ≃* ↥(V.map g)) ↔ Nonempty (↥U ≃* ↥V) :=
  ⟨fun ⟨e⟩ ↦ ⟨((Subsemigroup.equivMapOfInjective U g hg).trans e).trans
      (Subsemigroup.equivMapOfInjective V g hg).symm⟩,
   fun ⟨e⟩ ↦ ⟨((Subsemigroup.equivMapOfInjective U g hg).symm.trans e).trans
      (Subsemigroup.equivMapOfInjective V g hg)⟩⟩

/-- Map on subsemigroup isomorphism classes induced by an injective homomorphism `g : M →ₙ* N`. -/
def quotientIsoSetoidMap (g : M →ₙ* N) (hg : Function.Injective g) :
    Quotient (isoSetoid M) → Quotient (isoSetoid N) :=
  Quotient.map (Subsemigroup.map g) fun _ _ h ↦
    (nonempty_mulEquiv_map_iff_of_injective hg).mpr h

@[simp, grind =]
theorem quotientIsoSetoidMap_mk (g : M →ₙ* N) (hg : Function.Injective g)
    (U : Subsemigroup M) :
    quotientIsoSetoidMap g hg (Quotient.mk (isoSetoid M) U) =
      Quotient.mk (isoSetoid N) (U.map g) := rfl

/-- The induced map `Subsemigroup.quotientIsoSetoidMap g hg` is injective whenever `g` is
injective. -/
theorem quotientIsoSetoidMap_injective (g : M →ₙ* N) (hg : Function.Injective g) :
    Function.Injective (quotientIsoSetoidMap g hg) := by
  intro q₁ q₂ hq
  obtain ⟨U, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨V, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound ((nonempty_mulEquiv_map_iff_of_injective hg).mp (Quotient.exact hq))

/-- If `g : M →ₙ* N` is injective and `N` has countably many subsemigroup isomorphism classes,
then `M` also has countably many subsemigroup isomorphism classes. -/
theorem countable_quotient_isoSetoid_of_injective (g : M →ₙ* N) (hg : Function.Injective g)
    (hN : Countable (Quotient (isoSetoid N))) :
    Countable (Quotient (isoSetoid M)) :=
  (quotientIsoSetoidMap_injective g hg).countable

/-- Contrapositive transfer: if `g : M →ₙ* N` is injective and `M` has uncountably many
subsemigroup isomorphism classes, then so does `N`. -/
theorem not_countable_quotient_isoSetoid_of_injective (g : M →ₙ* N) (hg : Function.Injective g)
    (hM : ¬ Countable (Quotient (isoSetoid M))) :
    ¬ Countable (Quotient (isoSetoid N)) :=
  fun hN ↦ hM (countable_quotient_isoSetoid_of_injective g hg hN)

/-- An injective homomorphism `g : M →ₙ* N` preserves pairwise non-isomorphism of a family of
subsemigroups `f : ι → Subsemigroup M`. -/
theorem pairwise_isEmpty_mulEquiv_map_of_injective {ι : Type*} (g : M →ₙ* N)
    (hg : Function.Injective g) {f : ι → Subsemigroup M}
    (hpair : Pairwise (fun i j ↦ IsEmpty (↥(f i) ≃* ↥(f j)))) :
    Pairwise (fun i j ↦ IsEmpty (↥((f i).map g) ≃* ↥((f j).map g))) :=
  fun _ _ hne ↦ ⟨fun e ↦
    let ⟨e'⟩ := (nonempty_mulEquiv_map_iff_of_injective hg).mp ⟨e⟩
    (hpair hne).false e'⟩

/-- Pushing an uncountable pairwise non-isomorphic family in `M` forward along an injective
homomorphism `g : M →ₙ* N` shows `N` has uncountably many subsemigroup isomorphism classes. -/
theorem not_countable_quotient_isoSetoid_of_map_of_pairwise {ι : Type*} [Uncountable ι]
    (g : M →ₙ* N) (hg : Function.Injective g) (f : ι → Subsemigroup M)
    (hpair : Pairwise (fun i j ↦ IsEmpty (↥(f i) ≃* ↥(f j)))) :
    ¬ Countable (Quotient (isoSetoid N)) :=
  not_countable_quotient_isoSetoid_of_pairwise (fun i ↦ (f i).map g)
    (pairwise_isEmpty_mulEquiv_map_of_injective g hg hpair)

/-- Variant of `not_countable_quotient_isoSetoid_of_map_of_pairwise` assuming `Nonempty (f i ≃*
f j) → i = j`. -/
theorem not_countable_quotient_isoSetoid_of_map_of_iso_imp_eq {ι : Type*} [Uncountable ι]
    (g : M →ₙ* N) (hg : Function.Injective g) (f : ι → Subsemigroup M)
    (hpair : ∀ i j, Nonempty (↥(f i) ≃* ↥(f j)) → i = j) :
    ¬ Countable (Quotient (isoSetoid N)) :=
  not_countable_quotient_isoSetoid_of_map_of_pairwise g hg f fun _ _ hne ↦
    ⟨fun e ↦ hne (hpair _ _ ⟨e⟩)⟩

/-- Relative map on `isoSetoidOn` quotients induced by an injective homomorphism `g : M →ₙ* N`
sending `𝒞` into `𝒟`. -/
def quotientIsoSetoidOnMap (g : M →ₙ* N) (hg : Function.Injective g)
    {𝒞 : Set (Subsemigroup M)} {𝒟 : Set (Subsemigroup N)} (hmap : ∀ U ∈ 𝒞, U.map g ∈ 𝒟) :
    Quotient (isoSetoidOn 𝒞) → Quotient (isoSetoidOn 𝒟) :=
  Quotient.map (fun U ↦ ⟨U.val.map g, hmap U.val U.property⟩) fun _ _ h ↦
    (nonempty_mulEquiv_map_iff_of_injective hg).mpr h

@[simp, grind =]
theorem quotientIsoSetoidOnMap_mk (g : M →ₙ* N) (hg : Function.Injective g)
    {𝒞 : Set (Subsemigroup M)} {𝒟 : Set (Subsemigroup N)} (hmap : ∀ U ∈ 𝒞, U.map g ∈ 𝒟)
    (U : 𝒞) :
    quotientIsoSetoidOnMap g hg hmap (Quotient.mk (isoSetoidOn 𝒞) U) =
      Quotient.mk (isoSetoidOn 𝒟) ⟨U.val.map g, hmap U.val U.property⟩ := rfl

/-- The relative map `Subsemigroup.quotientIsoSetoidOnMap g hg hmap` is injective. -/
theorem quotientIsoSetoidOnMap_injective (g : M →ₙ* N) (hg : Function.Injective g)
    {𝒞 : Set (Subsemigroup M)} {𝒟 : Set (Subsemigroup N)} (hmap : ∀ U ∈ 𝒞, U.map g ∈ 𝒟) :
    Function.Injective (quotientIsoSetoidOnMap g hg hmap) := by
  intro q₁ q₂ hq
  obtain ⟨U, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨V, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound ((nonempty_mulEquiv_map_iff_of_injective hg).mp (Quotient.exact hq))

/-- Relative countability transfer along an injective homomorphism `g : M →ₙ* N` sending `𝒞` into
`𝒟`. -/
theorem countable_quotient_isoSetoidOn_of_injective (g : M →ₙ* N) (hg : Function.Injective g)
    {𝒞 : Set (Subsemigroup M)} {𝒟 : Set (Subsemigroup N)} (hmap : ∀ U ∈ 𝒞, U.map g ∈ 𝒟)
    (h𝒟 : Countable (Quotient (isoSetoidOn 𝒟))) :
    Countable (Quotient (isoSetoidOn 𝒞)) :=
  (quotientIsoSetoidOnMap_injective g hg hmap).countable

/-- Pushing an uncountable pairwise non-isomorphic family in `𝒞` forward along an injective
homomorphism `g : M →ₙ* N` into `𝒟` shows `Quotient (isoSetoidOn 𝒟)` is uncountable. -/
theorem not_countable_quotient_isoSetoidOn_of_map_of_pairwise {ι : Type*} [Uncountable ι]
    (g : M →ₙ* N) (hg : Function.Injective g) {𝒞 : Set (Subsemigroup M)}
    {𝒟 : Set (Subsemigroup N)} (hmap : ∀ U ∈ 𝒞, U.map g ∈ 𝒟)
    (f : ι → Subsemigroup M) (hf : ∀ i, f i ∈ 𝒞)
    (hpair : Pairwise (fun i j ↦ IsEmpty (↥(f i) ≃* ↥(f j)))) :
    ¬ Countable (Quotient (isoSetoidOn 𝒟)) :=
  not_countable_quotient_isoSetoidOn_of_pairwise (fun i ↦ (f i).map g)
    (fun i ↦ hmap (f i) (hf i)) (pairwise_isEmpty_mulEquiv_map_of_injective g hg hpair)

/-- Equivalence between `Quotient (isoSetoid M)` and `Quotient (isoSetoid N)` induced by a
multiplicative isomorphism `e : M ≃* N`. -/
def quotientIsoSetoidCongr (e : M ≃* N) :
    Quotient (isoSetoid M) ≃ Quotient (isoSetoid N) where
  toFun := quotientIsoSetoidMap (e : M →ₙ* N) e.injective
  invFun := quotientIsoSetoidMap (e.symm : N →ₙ* M) e.symm.injective
  left_inv q := Quotient.inductionOn q fun U ↦ by
    simp only [quotientIsoSetoidMap_mk, Subsemigroup.map_map]
    congr 1
    have hcomp : (e.symm : N →ₙ* M).comp (e : M →ₙ* N) = MulHom.id M := by
      ext x; simp
    rw [hcomp, Subsemigroup.map_id]
  right_inv q := Quotient.inductionOn q fun U ↦ by
    simp only [quotientIsoSetoidMap_mk, Subsemigroup.map_map]
    congr 1
    have hcomp : (e : M →ₙ* N).comp (e.symm : N →ₙ* M) = MulHom.id N := by
      ext x; simp
    rw [hcomp, Subsemigroup.map_id]

@[simp]
theorem quotientIsoSetoidCongr_mk (e : M ≃* N) (U : Subsemigroup M) :
    quotientIsoSetoidCongr e (Quotient.mk (isoSetoid M) U) =
      Quotient.mk (isoSetoid N) (U.map (e : M →ₙ* N)) := rfl

@[simp]
theorem quotientIsoSetoidCongr_symm_mk (e : M ≃* N) (U : Subsemigroup N) :
    (quotientIsoSetoidCongr e).symm (Quotient.mk (isoSetoid N) U) =
      Quotient.mk (isoSetoid M) (U.map (e.symm : N →ₙ* M)) := rfl

/-- Multiplicatively isomorphic magmas have equally countable subsemigroup isomorphism classes. -/
theorem countable_quotient_isoSetoid_congr (e : M ≃* N) :
    Countable (Quotient (isoSetoid M)) ↔ Countable (Quotient (isoSetoid N)) :=
  (quotientIsoSetoidCongr e).countable_iff

end InjectiveTransfer

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: the diagonal subsemigroup of `Multiplicative ℤ × Multiplicative ℤ` is a
subdirect product. -/
theorem isSubdirectProduct_diag_multiplicative_int :
    (MulHom.srange
      ((MulHom.id (Multiplicative ℤ)).prod (MulHom.id (Multiplicative ℤ)))).IsSubdirectProduct :=
  isSubdirectProduct_diag

/-- Non-degeneracy witness: the diagonal subsemigroup of `Multiplicative ℤ × Multiplicative ℤ` is
strictly smaller than `⊤`. -/
theorem diag_multiplicative_int_ne_top :
    MulHom.srange ((MulHom.id (Multiplicative ℤ)).prod (MulHom.id (Multiplicative ℤ))) ≠ ⊤ := by
  intro h
  have hmem : (Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ)) ∈
      MulHom.srange ((MulHom.id (Multiplicative ℤ)).prod (MulHom.id (Multiplicative ℤ))) :=
    h ▸ Subsemigroup.mem_top _
  obtain ⟨x, hx⟩ := hmem
  have h01 : (Multiplicative.ofAdd (0 : ℤ)) = Multiplicative.ofAdd (1 : ℤ) :=
    (Prod.ext_iff.mp hx).1.symm.trans (Prod.ext_iff.mp hx).2
  exact zero_ne_one (Multiplicative.ofAdd.injective h01)

/-- Negative witness: `⊥` is not a subdirect product of `Multiplicative ℤ × Multiplicative ℤ`. -/
theorem not_isSubdirectProduct_bot_multiplicative_int :
    ¬ (⊥ : Subsemigroup (Multiplicative ℤ × Multiplicative ℤ)).IsSubdirectProduct :=
  not_isSubdirectProduct_bot_of_nonempty_left

/-- Nonempty negative witness: `⊤.prod (closure {1})` has surjective first projection onto
`Multiplicative ℤ` yet fails `IsSubdirectProduct`. -/
theorem not_isSubdirectProduct_prod_closure_one_multiplicative_int :
    ¬ ((⊤ : Subsemigroup (Multiplicative ℤ)).prod
        (Subsemigroup.closure ({(1 : Multiplicative ℤ)}))).IsSubdirectProduct := by
  rw [isSubdirectProduct_prod_iff]
  rintro ⟨-, htop⟩
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ Subsemigroup.closure ({(1 : Multiplicative ℤ)}) :=
    htop ▸ Subsemigroup.mem_top _
  have hle : Subsemigroup.closure ({(1 : Multiplicative ℤ)}) ≤
      ({ carrier := {(1 : Multiplicative ℤ)},
         mul_mem' := by rintro a b rfl rfl; exact mul_one 1 } :
        Subsemigroup (Multiplicative ℤ)) :=
    Subsemigroup.closure_le.mpr (Set.Subset.refl _)
  have heq : Multiplicative.ofAdd (1 : ℤ) = 1 := hle hmem
  exact one_ne_zero (Multiplicative.ofAdd.injective heq)

/-- Pure-semigroup witness (without `MulOneClass`): on the positive subsemigroup
`{x : Multiplicative ℤ | 0 < Multiplicative.toAdd x}`, the diagonal subsemigroup of the square is
a proper subdirect product. -/
theorem isSubdirectProduct_diag_posInt :
    let P : Subsemigroup (Multiplicative ℤ) :=
      { carrier := {x : Multiplicative ℤ | 0 < Multiplicative.toAdd x}
        mul_mem' := fun {a b} ha hb ↦ by
          change 0 < Multiplicative.toAdd (a * b)
          rw [toAdd_mul]
          exact Int.add_pos ha hb }
    (MulHom.srange ((MulHom.id P).prod (MulHom.id P))).IsSubdirectProduct ∧
      MulHom.srange ((MulHom.id P).prod (MulHom.id P)) ≠ ⊤ := by
  intro P
  refine ⟨isSubdirectProduct_diag, fun h ↦ ?_⟩
  let a : P := ⟨Multiplicative.ofAdd (1 : ℤ), show (0 : ℤ) < 1 by decide⟩
  let b : P := ⟨Multiplicative.ofAdd (2 : ℤ), show (0 : ℤ) < 2 by decide⟩
  have hmem : (a, b) ∈ MulHom.srange ((MulHom.id P).prod (MulHom.id P)) :=
    h ▸ Subsemigroup.mem_top _
  obtain ⟨x, hx⟩ := hmem
  have hab : a = b := (Prod.ext_iff.mp hx).1.symm.trans (Prod.ext_iff.mp hx).2
  have h12 : (1 : ℤ) = 2 := Multiplicative.ofAdd.injective (congrArg Subtype.val hab)
  omega

/-- Concrete countability witness: `Multiplicative ℤ` has countably many finitely generated
subsemigroups. -/
theorem countable_subtype_isMulFG_multiplicative_int :
    Countable {U : Subsemigroup (Multiplicative ℤ) // IsMulFG U} := by
  have : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  infer_instance

/-- Separation witness: `Subsemigroup.isoSetoid (Multiplicative ℤ)` distinguishes `⊥` from `⊤`. -/
theorem not_isoSetoid_bot_top_multiplicative_int :
    ¬ (isoSetoid (Multiplicative ℤ)).r ⊥ ⊤ := by
  rw [isoSetoid_iff]
  rintro ⟨e⟩
  let x := e.symm ⟨(1 : Multiplicative ℤ), Subsemigroup.mem_top 1⟩
  exact Subsemigroup.notMem_bot x.property

/-- Nonempty separation witness: `Subsemigroup.isoSetoid (Multiplicative ℤ)` distinguishes the
trivial subsemigroup `closure {1}` from `⊤`. -/
theorem not_isoSetoid_closure_one_top_multiplicative_int :
    ¬ (isoSetoid (Multiplicative ℤ)).r (Subsemigroup.closure ({(1 : Multiplicative ℤ)})) ⊤ := by
  rw [isoSetoid_iff]
  rintro ⟨e⟩
  let a : ↥(⊤ : Subsemigroup (Multiplicative ℤ)) := ⟨Multiplicative.ofAdd 0, Subsemigroup.mem_top _⟩
  let b : ↥(⊤ : Subsemigroup (Multiplicative ℤ)) := ⟨Multiplicative.ofAdd 1, Subsemigroup.mem_top _⟩
  have hle : Subsemigroup.closure ({(1 : Multiplicative ℤ)}) ≤
      ({ carrier := {(1 : Multiplicative ℤ)},
         mul_mem' := by rintro u v rfl rfl; exact mul_one 1 } :
        Subsemigroup (Multiplicative ℤ)) :=
    Subsemigroup.closure_le.mpr (Set.Subset.refl _)
  have ha1 : (e.symm a).val = 1 := hle (e.symm a).property
  have hb1 : (e.symm b).val = 1 := hle (e.symm b).property
  have hab : e.symm a = e.symm b := Subtype.ext (ha1.trans hb1.symm)
  have h01 : (0 : ℤ) = 1 :=
    Multiplicative.ofAdd.injective (congrArg Subtype.val (e.symm.injective hab))
  exact zero_ne_one h01

/-- Positive equivalence witness: `⊤` and the proper subsemigroup of squares in `Multiplicative ℤ`
are related by `Subsemigroup.isoSetoid (Multiplicative ℤ)`. -/
theorem isoSetoid_top_even_multiplicative_int :
    let sqHom : Multiplicative ℤ →ₙ* Multiplicative ℤ :=
      { toFun := fun x ↦ x * x
        map_mul' := fun x y ↦ mul_mul_mul_comm x y x y }
    (isoSetoid (Multiplicative ℤ)).r ⊤ sqHom.srange ∧ sqHom.srange ≠ ⊤ := by
  intro sqHom
  have hinj : Function.Injective sqHom := by
    intro x y hxy
    have hxy' : Multiplicative.toAdd x + Multiplicative.toAdd x =
        Multiplicative.toAdd y + Multiplicative.toAdd y := by
      simpa only [sqHom, MulHom.coe_mk, toAdd_mul] using congrArg Multiplicative.toAdd hxy
    exact Multiplicative.toAdd.injective (by omega)
  refine ⟨⟨(Subsemigroup.equivMapOfInjective ⊤ sqHom hinj).trans
    (MulEquiv.subsemigroupCongr (MulHom.srange_eq_map sqHom).symm)⟩, fun h ↦ ?_⟩
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ sqHom.srange := h ▸ Subsemigroup.mem_top _
  obtain ⟨x, hx⟩ := hmem
  have hx' : Multiplicative.toAdd x + Multiplicative.toAdd x = 1 := by
    simpa only [sqHom, MulHom.coe_mk, toAdd_mul, toAdd_ofAdd] using
      congrArg Multiplicative.toAdd hx
  omega

end Witnesses

end Subsemigroup
