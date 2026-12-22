module

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import PaperLib.Order.Semilattice.Congruence
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Order.CompletePartialOrder

import PaperLib.Order.Lattice.FilterIdeal

/-!
# Ideal Completion, Principal Order Embeddings, and Canonical Scott-Continuous Lifting

This module develops the directed-complete partial order (dcpo) and complete-lattice structure of
order ideals `Order.Ideal P`, the principal ideal order embedding, and the canonical
Scott-continuous ideal lifting `Order.Ideal.map` of monotone maps:

- **Join-semilattice ideals and principal order embedding**: characterization of `Order.IsIdeal`
  on join-semilattices (`Order.isIdeal_iff_nonempty_lower_supClosed`), the principal ideal order
  embedding `Order.Ideal.principalOrderEmbedding` (`P ↪o Order.Ideal P`), order/equality/strict
  order characterizations on principal ideals, and `Order.Ideal.nontrivial`.
- **Directed-completeness and supremum union formulas**: the union ideal `Order.Ideal.sUnionIdeal`
  of any nonempty upward-directed family of ideals, its `IsLUB` property, the
  `Order.IsDirectedComplete (Order.Ideal P)` instance, complete-lattice `sSup`/`iSup` union
  identities on bounded-below join-semilattices, and `Order.Ideal.span` formulas for joining
  arbitrary subsets and singletons to an ideal.
- **Canonical Scott-continuous lifting**: `Order.Ideal.map f hf` sending `I` to
  `{y | ∃ x ∈ I, y ≤ f x}`, monotonicity (`Order.Ideal.mapOrderHom`), functoriality (`map_id`,
  `map_comp`, `map_iterate`), principal-ideal extension `Order.Ideal.map_principal`, unconditional
  Scott-continuity (`Order.Ideal.scottContinuous_map`) and $\omega$-Scott-continuity
  (`Order.Ideal.ωScottContinuous_map`), inflationarity and fixed-point characterization when `f` is
  progressive (`∀ x, x ≤ f x`), non-fixity of principal ideals when `x < f x`, and concrete
  `[Nontrivial]` positive (`Nat.succ`) and negative (`const 0`) benchmarks on `Order.Ideal ℕ`.

## Main declarations

- `Order.isIdeal_iff_nonempty_lower_supClosed`: binary-join characterization of `Order.IsIdeal` on
  a join-semilattice.
- `Order.Ideal.principalOrderEmbedding`, `Order.Ideal.principal_le_principal_iff`,
  `Order.Ideal.principal_eq_principal_iff`, `Order.Ideal.principal_lt_principal_iff`,
  `Order.Ideal.nontrivial`: order embedding $\eta_P : P \hookrightarrow \mathrm{Idl}(P)$.
- `Order.Ideal.sUnionIdeal`, `Order.Ideal.isLUB_sUnionIdeal`, `Order.Ideal.instIsDirectedComplete`,
  `Order.Ideal.sSup_eq_sUnionIdeal_of_directedOn`, `Order.Ideal.coe_sSup_of_directedOn`,
  `Order.Ideal.mem_sSup_of_directedOn`, `Order.Ideal.coe_iSup_of_directed`,
  `Order.Ideal.mem_iSup_of_directed`, `Order.Ideal.coe_iSup_principal_of_monotone`,
  `Order.Ideal.mem_iSup_principal_of_monotone`, `Order.Ideal.span_union_singleton`,
  `Order.Ideal.span_union_eq_sup_biSup`: directed unions, dcpo structure, and `span` formulas.
- `Order.Ideal.map`, `Order.Ideal.mapOrderHom`, `Order.Ideal.scottContinuous_map`,
  `Order.Ideal.ωScottContinuous_map`, `Order.Ideal.le_map_of_inflationary`,
  `Order.Ideal.isInflationaryOperator_map`, `Order.Ideal.map_eq_self_iff_of_inflationary`,
  `Order.Ideal.map_principal_ne_self_of_lt`: canonical ideal lifting and its domain-theoretic API.
- `Order.Ideal.isInflationaryOperator_map_natSucc`, `Order.Ideal.scottContinuous_map_natSucc`,
  `Order.Ideal.map_natSucc_principal_ne_self`, `Order.Ideal.map_natSucc_eq_self_iff`,
  `Order.Ideal.scottContinuous_map_const_zero`,
  `Order.Ideal.not_isInflationaryOperator_map_const_zero`: separating `[Nontrivial]` benchmarks on
  `Order.Ideal ℕ`.

## References

* Miara Sung, *Jump Closure and Limit Uniformization in the Ideal Completion of the Turing
  Degrees*, arXiv:2608.25925 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

/-- On a join-semilattice `P`, a subset `S : Set P` is an order ideal (`Order.IsIdeal S`) if and
only if `S` is nonempty, a lower set, and closed under binary joins `⊔`. -/
theorem isIdeal_iff_nonempty_lower_supClosed {P : Type*} [SemilatticeSup P] {S : Set P} :
    Order.IsIdeal S ↔ S.Nonempty ∧ IsLowerSet S ∧ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ⊔ b ∈ S := by
  rw [Order.isIdeal_iff]
  refine ⟨fun ⟨hlow, hne, hdir⟩ ↦ ⟨hne, hlow, fun a ha b hb ↦ ?_⟩,
    fun ⟨hne, hlow, hsup⟩ ↦
      ⟨hlow, hne, fun a ha b hb ↦ ⟨a ⊔ b, hsup ha hb, le_sup_left, le_sup_right⟩⟩⟩
  obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
  exact hlow (sup_le hac hbc) hc

namespace Ideal

section PrincipalEmbedding

/-- In any preorder `P`, `Order.Ideal.principal x ≤ Order.Ideal.principal y` holds if and only if
`x ≤ y`. -/
theorem principal_le_principal_iff {P : Type*} [Preorder P] {x y : P} :
    principal x ≤ principal y ↔ x ≤ y := by
  rw [principal_le_iff, mem_principal]

/-- The principal-ideal map `x ↦ Order.Ideal.principal x` on a partial order `P` packaged as an
order embedding `P ↪o Order.Ideal P`. -/
def principalOrderEmbedding (P : Type*) [PartialOrder P] : P ↪o Order.Ideal P :=
  OrderEmbedding.ofMapLEIff principal fun _ _ ↦ principal_le_principal_iff

/-- Definitional formula for `Order.Ideal.principalOrderEmbedding`. -/
theorem principalOrderEmbedding_def (P : Type*) [PartialOrder P] :
    principalOrderEmbedding P =
      OrderEmbedding.ofMapLEIff principal fun _ _ ↦ principal_le_principal_iff := rfl

/-- Evaluation of `Order.Ideal.principalOrderEmbedding` at `x : P` equals
`Order.Ideal.principal x`. -/
@[simp, grind =]
theorem principalOrderEmbedding_apply {P : Type*} [PartialOrder P] (x : P) :
    principalOrderEmbedding P x = principal x := rfl

/-- On a partial order `P`, two principal ideals coincide if and only if their generators are
equal. -/
theorem principal_eq_principal_iff {P : Type*} [PartialOrder P] {x y : P} :
    principal x = principal y ↔ x = y :=
  (principalOrderEmbedding P).eq_iff_eq

/-- On a partial order `P`, `Order.Ideal.principal x < Order.Ideal.principal y` holds if and only if
`x < y`. -/
theorem principal_lt_principal_iff {P : Type*} [PartialOrder P] {x y : P} :
    principal x < principal y ↔ x < y :=
  (principalOrderEmbedding P).lt_iff_lt

/-- A nontrivial partial order `P` has at least two distinct order ideals. -/
theorem nontrivial {P : Type*} [PartialOrder P] [Nontrivial P] :
    Nontrivial (Order.Ideal P) :=
  Order.Ideal.principal_injective.nontrivial

end PrincipalEmbedding

section DirectedCompletion

/-- The set-theoretic union $\bigcup_{I \in \mathcal{D}} I$ of a nonempty upward-directed family
`𝒟 : Set (Order.Ideal P)` packaged as an order ideal of `P`. -/
def sUnionIdeal {P : Type*} [LE P] (𝒟 : Set (Order.Ideal P)) (h𝒟ne : 𝒟.Nonempty)
    (h𝒟dir : DirectedOn (· ≤ ·) 𝒟) : Order.Ideal P where
  carrier := ⋃ I ∈ 𝒟, (I : Set P)
  lower' := fun {_ _} hab hb ↦ by
    obtain ⟨I, hI, hbI⟩ := Set.mem_iUnion₂.mp hb
    exact Set.mem_iUnion₂.mpr ⟨I, hI, I.lower hab hbI⟩
  nonempty' := by
    obtain ⟨I, hI⟩ := h𝒟ne
    obtain ⟨x, hx⟩ := I.nonempty
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨I, hI, hx⟩⟩
  directed' := fun x₁ hx₁ x₂ hx₂ ↦ by
    obtain ⟨I₁, hI₁, hx₁I⟩ := Set.mem_iUnion₂.mp hx₁
    obtain ⟨I₂, hI₂, hx₂I⟩ := Set.mem_iUnion₂.mp hx₂
    obtain ⟨J, hJ, h₁J, h₂J⟩ := h𝒟dir I₁ hI₁ I₂ hI₂
    obtain ⟨z, hzJ, hxz₁, hxz₂⟩ := J.directed x₁ (h₁J hx₁I) x₂ (h₂J hx₂I)
    exact ⟨z, Set.mem_iUnion₂.mpr ⟨J, hJ, hzJ⟩, hxz₁, hxz₂⟩

/-- Underlying carrier set of `Order.Ideal.sUnionIdeal`. -/
theorem sUnionIdeal_def {P : Type*} [LE P] (𝒟 : Set (Order.Ideal P)) (h𝒟ne : 𝒟.Nonempty)
    (h𝒟dir : DirectedOn (· ≤ ·) 𝒟) :
    (sUnionIdeal 𝒟 h𝒟ne h𝒟dir : Set P) = ⋃ I ∈ 𝒟, (I : Set P) := rfl

/-- Coercing `Order.Ideal.sUnionIdeal` to `Set P` yields the bi-union $\bigcup_{I \in \mathcal{D}}
I$. -/
@[simp, grind =]
theorem coe_sUnionIdeal {P : Type*} [LE P] (𝒟 : Set (Order.Ideal P)) (h𝒟ne : 𝒟.Nonempty)
    (h𝒟dir : DirectedOn (· ≤ ·) 𝒟) :
    (sUnionIdeal 𝒟 h𝒟ne h𝒟dir : Set P) = ⋃ I ∈ 𝒟, (I : Set P) := rfl

/-- Membership criterion for `Order.Ideal.sUnionIdeal`. -/
@[simp, grind =]
theorem mem_sUnionIdeal_iff {P : Type*} [LE P] {𝒟 : Set (Order.Ideal P)} (h𝒟ne : 𝒟.Nonempty)
    (h𝒟dir : DirectedOn (· ≤ ·) 𝒟) {x : P} :
    x ∈ sUnionIdeal 𝒟 h𝒟ne h𝒟dir ↔ ∃ I ∈ 𝒟, x ∈ I := by
  simp only [← SetLike.mem_coe, coe_sUnionIdeal, Set.mem_iUnion, exists_prop]

/-- `Order.Ideal.sUnionIdeal 𝒟 h𝒟ne h𝒟dir` is the least upper bound of `𝒟` in `Order.Ideal P`. -/
theorem isLUB_sUnionIdeal {P : Type*} [LE P] {𝒟 : Set (Order.Ideal P)} (h𝒟ne : 𝒟.Nonempty)
    (h𝒟dir : DirectedOn (· ≤ ·) 𝒟) :
    IsLUB 𝒟 (sUnionIdeal 𝒟 h𝒟ne h𝒟dir) :=
  ⟨fun _ hI _ hx ↦ (mem_sUnionIdeal_iff h𝒟ne h𝒟dir).mpr ⟨_, hI, hx⟩,
    fun _ hB _ hx ↦ let ⟨_, hI, hxI⟩ := (mem_sUnionIdeal_iff h𝒟ne h𝒟dir).mp hx; hB hI hxI⟩

/-- For any preorder `P`, the ideal poset `Order.Ideal P` is directed-complete (`dcpo`). -/
instance instIsDirectedComplete {P : Type*} [Preorder P] :
    Order.IsDirectedComplete (Order.Ideal P) where
  exists_isLUB 𝒟 h𝒟ne h𝒟dir := ⟨sUnionIdeal 𝒟 h𝒟ne h𝒟dir, isLUB_sUnionIdeal h𝒟ne h𝒟dir⟩

end DirectedCompletion

section SemilatticeSupOrderBot

variable {P : Type*} [SemilatticeSup P] [OrderBot P]

/-- On a join-semilattice with `⊥`, the complete-lattice supremum `sSup 𝒟` of a nonempty
upward-directed family `𝒟 : Set (Order.Ideal P)` coincides with `Order.Ideal.sUnionIdeal`. -/
theorem sSup_eq_sUnionIdeal_of_directedOn {𝒟 : Set (Order.Ideal P)} (h𝒟ne : 𝒟.Nonempty)
    (h𝒟dir : DirectedOn (· ≤ ·) 𝒟) :
    sSup 𝒟 = sUnionIdeal 𝒟 h𝒟ne h𝒟dir :=
  (isLUB_sSup 𝒟).unique (isLUB_sUnionIdeal h𝒟ne h𝒟dir)

/-- On a join-semilattice with `⊥`, the underlying set of `sSup 𝒟` for a nonempty upward-directed
family `𝒟 : Set (Order.Ideal P)` is the set-theoretic union $\bigcup_{I \in \mathcal{D}} I$. -/
theorem coe_sSup_of_directedOn {𝒟 : Set (Order.Ideal P)} (h𝒟ne : 𝒟.Nonempty)
    (h𝒟dir : DirectedOn (· ≤ ·) 𝒟) :
    ((sSup 𝒟 : Order.Ideal P) : Set P) = ⋃ I ∈ 𝒟, (I : Set P) := by
  rw [sSup_eq_sUnionIdeal_of_directedOn h𝒟ne h𝒟dir, coe_sUnionIdeal]

/-- Membership in `sSup 𝒟` for a nonempty upward-directed family `𝒟 : Set (Order.Ideal P)` holds if
and only if the element belongs to some `I ∈ 𝒟`. -/
theorem mem_sSup_of_directedOn {𝒟 : Set (Order.Ideal P)} (h𝒟ne : 𝒟.Nonempty)
    (h𝒟dir : DirectedOn (· ≤ ·) 𝒟) {x : P} :
    x ∈ sSup 𝒟 ↔ ∃ I ∈ 𝒟, x ∈ I := by
  rw [sSup_eq_sUnionIdeal_of_directedOn h𝒟ne h𝒟dir, mem_sUnionIdeal_iff]

/-- On a join-semilattice with `⊥`, the underlying set of `⨆ i, S i` for a nonempty upward-directed
indexed family `S : ι → Order.Ideal P` is $\bigcup_i S(i)$. -/
theorem coe_iSup_of_directed {ι : Sort*} [Nonempty ι] {S : ι → Order.Ideal P}
    (hS : Directed (· ≤ ·) S) :
    ((⨆ i, S i : Order.Ideal P) : Set P) = ⋃ i, (S i : Set P) := by
  rw [iSup, coe_sSup_of_directedOn (Set.range_nonempty S) hS.directedOn_range,
    Set.biUnion_range]

/-- Membership in `⨆ i, S i` for a nonempty upward-directed indexed family `S : ι → Order.Ideal P`
holds if and only if the element belongs to `S i` for some `i : ι`. -/
theorem mem_iSup_of_directed {ι : Sort*} [Nonempty ι] {S : ι → Order.Ideal P}
    (hS : Directed (· ≤ ·) S) {x : P} :
    x ∈ (⨆ i, S i : Order.Ideal P) ↔ ∃ i, x ∈ S i := by
  simp_rw [← SetLike.mem_coe, coe_iSup_of_directed hS, Set.mem_iUnion]

/-- For a monotone map `a : ι → P` from a nonempty upward-directed preorder `ι` into a
join-semilattice `P` with `⊥`, the carrier of `⨆ i, Order.Ideal.principal (a i)` is
$\bigcup_i {\downarrow} a(i)$. -/
theorem coe_iSup_principal_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {a : ι → P} (ha : Monotone a) :
    ((⨆ i, principal (a i) : Order.Ideal P) : Set P) = ⋃ i, Set.Iic (a i) := by
  have hdir : Directed (· ≤ ·) (fun i ↦ principal (a i)) :=
    fun i j ↦ let ⟨k, hik, hjk⟩ := exists_ge_ge i j
      ⟨k, principal_le_principal_iff.mpr (ha hik), principal_le_principal_iff.mpr (ha hjk)⟩
  rw [coe_iSup_of_directed hdir]
  rfl

/-- Membership in `⨆ i, Order.Ideal.principal (a i)` for a monotone map `a : ι → P` over a nonempty
upward-directed preorder `ι` holds if and only if `∃ i, x ≤ a i`. -/
theorem mem_iSup_principal_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {a : ι → P} (ha : Monotone a) {x : P} :
    x ∈ (⨆ i, principal (a i) : Order.Ideal P) ↔ ∃ i, x ≤ a i := by
  rw [← SetLike.mem_coe, coe_iSup_principal_of_monotone ha, Set.mem_iUnion]
  rfl

/-- Generating an ideal from `(I : Set P) ∪ {b}` in a join-semilattice with `⊥` produces the binary
join `I ⊔ Order.Ideal.principal b`. -/
theorem span_union_singleton (I : Order.Ideal P) (b : P) :
    Order.Ideal.span ((I : Set P) ∪ {b}) (I.nonempty.mono Set.subset_union_left) =
      I ⊔ Order.Ideal.principal b := by
  refine le_antisymm ?_ ?_
  · rw [span_le_iff]
    refine Set.union_subset (coe_subset_coe.mpr le_sup_left) ?_
    rw [Set.singleton_subset_iff, SetLike.mem_coe, ← principal_le_iff]
    exact le_sup_right
  · refine sup_le (Set.subset_union_left.trans (subset_span _)) ?_
    rw [principal_le_iff]
    exact subset_span _ (Set.mem_union_right _ rfl)

/-- Generating an ideal from `(I : Set P) ∪ S` in a join-semilattice with `⊥` produces
`I ⊔ ⨆ b ∈ S, Order.Ideal.principal b`. -/
theorem span_union_eq_sup_biSup (I : Order.Ideal P) (S : Set P) :
    Order.Ideal.span ((I : Set P) ∪ S) (I.nonempty.mono Set.subset_union_left) =
      I ⊔ ⨆ b ∈ S, Order.Ideal.principal b := by
  refine le_antisymm ?_ ?_
  · rw [span_le_iff]
    refine Set.union_subset (coe_subset_coe.mpr le_sup_left) fun b hb ↦ ?_
    rw [SetLike.mem_coe, ← principal_le_iff]
    exact le_sup_of_le_right (le_biSup principal hb)
  · refine sup_le (Set.subset_union_left.trans (subset_span _)) (iSup₂_le fun b hb ↦ ?_)
    rw [principal_le_iff]
    exact subset_span _ (Set.mem_union_right _ hb)

end SemilatticeSupOrderBot

section CanonicalLifting

/-- The canonical ideal lifting $\widehat{f}(I) = \{y \in Q \mid \exists x \in I,\, y \le f(x)\}$
of a monotone map `f : P → Q` between preorders. -/
def map {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f)
    (I : Order.Ideal P) : Order.Ideal Q where
  carrier := {y : Q | ∃ x ∈ I, y ≤ f x}
  lower' := fun {_ _} h₁₂ ⟨x, hx, h₂⟩ ↦ ⟨x, hx, h₁₂.trans h₂⟩
  nonempty' := let ⟨x, hx⟩ := I.nonempty; ⟨f x, x, hx, le_rfl⟩
  directed' := fun _ ⟨x₁, hx₁, hy₁⟩ _ ⟨x₂, hx₂, hy₂⟩ ↦
    let ⟨z, hz, hxz₁, hxz₂⟩ := I.directed x₁ hx₁ x₂ hx₂
    ⟨f z, ⟨z, hz, le_rfl⟩, hy₁.trans (hf hxz₁), hy₂.trans (hf hxz₂)⟩

/-- Definitional carrier formula for `Order.Ideal.map`. -/
theorem map_def {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f)
    (I : Order.Ideal P) :
    (map f hf I : Set Q) = {y : Q | ∃ x ∈ I, y ≤ f x} := rfl

/-- Coercing `Order.Ideal.map f hf I` to `Set Q` yields `{y : Q | ∃ x ∈ I, y ≤ f x}`. -/
@[simp]
theorem coe_map {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f)
    (I : Order.Ideal P) :
    (map f hf I : Set Q) = {y : Q | ∃ x ∈ I, y ≤ f x} := rfl

/-- Membership characterization for `Order.Ideal.map f hf I`. -/
@[simp, grind =]
theorem mem_map_iff {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q} {hf : Monotone f}
    {I : Order.Ideal P} {y : Q} :
    y ∈ map f hf I ↔ ∃ x ∈ I, y ≤ f x := Iff.rfl

/-- `Order.Ideal.map f hf` is monotone with respect to ideal inclusion. -/
@[mono]
theorem map_mono {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) :
    Monotone (map f hf) :=
  fun _ _ hIJ _ ⟨x, hx, hy⟩ ↦ ⟨x, hIJ hx, hy⟩

/-- Bundled `OrderHom` packaging `Order.Ideal.map f hf : Order.Ideal P →o Order.Ideal Q`. -/
def mapOrderHom {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) :
    Order.Ideal P →o Order.Ideal Q where
  toFun := map f hf
  monotone' := map_mono f hf

/-- Definitional formula for `Order.Ideal.mapOrderHom`. -/
theorem mapOrderHom_def {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) :
    mapOrderHom f hf = ⟨map f hf, map_mono f hf⟩ := rfl

/-- Evaluation of `Order.Ideal.mapOrderHom` equals `Order.Ideal.map`. -/
@[simp, grind =]
theorem mapOrderHom_apply {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f)
    (I : Order.Ideal P) :
    mapOrderHom f hf I = map f hf I := rfl

/-- Lifting the identity map on `P` gives the identity on `Order.Ideal P`. -/
@[simp, grind =]
theorem map_id {P : Type*} [Preorder P] {hf : Monotone (id : P → P)} (I : Order.Ideal P) :
    map id hf I = I := by
  ext x
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ I.lower hxy hy, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

/-- Functoriality of `Order.Ideal.map` under composition of monotone maps. -/
theorem map_comp {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R] {f : P → Q} {g : Q → R}
    (hf : Monotone f) (hg : Monotone g) (I : Order.Ideal P) :
    map (g ∘ f) (hg.comp hf) I = map g hg (map f hf I) := by
  ext z
  exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨f x, ⟨x, hx, le_rfl⟩, hz⟩,
    fun ⟨y, ⟨x, hx, hy⟩, hz⟩ ↦ ⟨x, hx, hz.trans (hg hy)⟩⟩

/-- `Order.Ideal.map` commutes with finite iteration `f^[n]` of a monotone self-map. -/
theorem map_iterate {P : Type*} [Preorder P] (f : P → P) (hf : Monotone f) (n : ℕ)
    (I : Order.Ideal P) :
    map (f^[n]) (hf.iterate n) I = (map f hf)^[n] I := by
  induction n with
  | zero => exact map_id I
  | succ n ih =>
    simp only [Function.iterate_succ']
    rw [map_comp (hf.iterate n) hf, Function.comp_apply, ih]

/-- `Order.Ideal.map f hf` extends `f` along principal ideals:
`map f hf (principal x) = principal (f x)`. -/
@[simp, grind =]
theorem map_principal {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f)
    (x : P) :
    map f hf (principal x) = principal (f x) := by
  ext y
  exact ⟨fun ⟨z, hzx, hy⟩ ↦ hy.trans (hf hzx), fun hy ↦ ⟨x, le_rfl, hy⟩⟩

/-- **Scott-Continuity of Canonical Ideal Lifting**: for any monotone map `f : P → Q` between
preorders, `Order.Ideal.map f hf : Order.Ideal P → Order.Ideal Q` is Scott-continuous. -/
theorem scottContinuous_map {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) :
    UpperScottContinuous (map f hf) := by
  intro 𝒟 h𝒟ne h𝒟dir I hI
  have hIeq : I = sUnionIdeal 𝒟 h𝒟ne h𝒟dir := hI.unique (isLUB_sUnionIdeal h𝒟ne h𝒟dir)
  refine ⟨?_, fun B hB y hy ↦ ?_⟩
  · rintro _ ⟨J, hJ, rfl⟩
    exact map_mono f hf (hI.1 hJ)
  · rw [hIeq] at hy
    obtain ⟨x, hx, hyfx⟩ := mem_map_iff.mp hy
    obtain ⟨J, hJ, hxJ⟩ := (mem_sUnionIdeal_iff h𝒟ne h𝒟dir).mp hx
    exact hB (Set.mem_image_of_mem (map f hf) hJ) (mem_map_iff.mpr ⟨x, hxJ, hyfx⟩)

/-- For join-semilattices `P` and `Q` with `⊥`, `Order.Ideal.map f hf` is $\omega$-Scott-continuous
on the complete lattices `Order.Ideal P` and `Order.Ideal Q`. -/
theorem ωScottContinuous_map {P Q : Type*} [SemilatticeSup P] [OrderBot P] [SemilatticeSup Q]
    [OrderBot Q] (f : P → Q) (hf : Monotone f) :
    OmegaCompletePartialOrder.ωScottContinuous (map f hf) :=
  (scottContinuous_map f hf).ωScottContinuous

/-- If `f : P → P` is progressive (`∀ x, x ≤ f x`), then `I ≤ Order.Ideal.map f hf I` for every
ideal `I : Order.Ideal P`. -/
theorem le_map_of_inflationary {P : Type*} [Preorder P] {f : P → P} {hf : Monotone f}
    (hle : ∀ x : P, x ≤ f x) (I : Order.Ideal P) :
    I ≤ map f hf I :=
  fun x hx ↦ ⟨x, hx, hle x⟩

/-- If `f : P → P` is monotone and progressive (`∀ x, x ≤ f x`), then `Order.Ideal.map f hf` is an
inflationary operator (`Order.IsInflationaryOperator`) on `Order.Ideal P`. -/
theorem isInflationaryOperator_map {P : Type*} [Preorder P] {f : P → P} {hf : Monotone f}
    (hle : ∀ x : P, x ≤ f x) :
    Order.IsInflationaryOperator (map f hf) :=
  ⟨map_mono f hf, le_map_of_inflationary hle⟩

/-- For a monotone progressive map `f : P → P` (`∀ x, x ≤ f x`), an ideal `I : Order.Ideal P` is a
fixed point of `Order.Ideal.map f hf` if and only if `I` is closed under `f`
(`∀ x ∈ I, f x ∈ I`). -/
theorem map_eq_self_iff_of_inflationary {P : Type*} [Preorder P] {f : P → P} {hf : Monotone f}
    (hle : ∀ x : P, x ≤ f x) {I : Order.Ideal P} :
    map f hf I = I ↔ ∀ x ∈ I, f x ∈ I := by
  refine ⟨fun h x hx ↦ h ▸ mem_map_iff.mpr ⟨x, hx, le_rfl⟩, fun hclosed ↦ ?_⟩
  refine le_antisymm (fun y hy ↦ ?_) (le_map_of_inflationary hle I)
  obtain ⟨x, hx, hyfx⟩ := mem_map_iff.mp hy
  exact I.lower hyfx (hclosed x hx)

/-- If `x < f x` for a monotone self-map `f : P → P`, then the principal ideal
`Order.Ideal.principal x` is not a fixed point of `Order.Ideal.map f hf`. -/
theorem map_principal_ne_self_of_lt {P : Type*} [Preorder P] {f : P → P} (hf : Monotone f) {x : P}
    (hx : x < f x) :
    map f hf (principal x) ≠ principal x := by
  rw [map_principal]
  intro h
  exact hx.not_ge (mem_principal.mp (h ▸ mem_principal_self))

end CanonicalLifting

section Benchmarks

/-- Positive `[Nontrivial]` benchmark: lifting `Nat.succ` to `Order.Ideal ℕ` defines an
inflationary operator. -/
theorem isInflationaryOperator_map_natSucc :
    Order.IsInflationaryOperator
      (map Nat.succ (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ)) :=
  isInflationaryOperator_map Nat.le_succ

/-- Positive `[Nontrivial]` benchmark: lifting `Nat.succ` to `Order.Ideal ℕ` is Scott-continuous. -/
theorem scottContinuous_map_natSucc :
    UpperScottContinuous (map Nat.succ (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ)) :=
  scottContinuous_map Nat.succ (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ)

/-- Positive `[Nontrivial]` benchmark: no principal ideal `Order.Ideal.principal n` of `ℕ` is fixed
by `Order.Ideal.map Nat.succ`. -/
theorem map_natSucc_principal_ne_self (n : ℕ) :
    map Nat.succ (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ) (principal n) ≠
      principal n :=
  map_principal_ne_self_of_lt (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ)
    (Nat.lt_succ_self n)

/-- Positive `[Nontrivial]` benchmark: the top ideal `⊤ : Order.Ideal ℕ` is the unique fixed point
of `Order.Ideal.map Nat.succ`. -/
theorem map_natSucc_eq_self_iff {I : Order.Ideal ℕ} :
    map Nat.succ (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ) I = I ↔ I = ⊤ := by
  rw [map_eq_self_iff_of_inflationary Nat.le_succ]
  refine ⟨fun hsucc ↦ ?_, fun htop n _ ↦ htop ▸ trivial⟩
  have hall : ∀ n : ℕ, n ∈ I := by
    intro n
    induction n with
    | zero => exact I.bot_mem
    | succ k ih => exact hsucc k ih
  exact top_unique fun n _ ↦ hall n

/-- Negative `[Nontrivial]` benchmark: lifting the constant-zero map `fun _ : ℕ ↦ 0` to
`Order.Ideal ℕ` is Scott-continuous. -/
theorem scottContinuous_map_const_zero :
    UpperScottContinuous
      (map (fun _ : ℕ ↦ (0 : ℕ)) (show Monotone (fun _ : ℕ ↦ (0 : ℕ)) from fun _ _ _ ↦ le_rfl)) :=
  scottContinuous_map _ (show Monotone (fun _ : ℕ ↦ (0 : ℕ)) from fun _ _ _ ↦ le_rfl)

/-- Negative `[Nontrivial]` benchmark: lifting the non-progressive constant-zero map to
`Order.Ideal ℕ` fails to be inflationary (`principal 1 ≰ principal 0`). -/
theorem not_isInflationaryOperator_map_const_zero :
    ¬ Order.IsInflationaryOperator
        (map (fun _ : ℕ ↦ (0 : ℕ))
          (show Monotone (fun _ : ℕ ↦ (0 : ℕ)) from fun _ _ _ ↦ le_rfl)) := by
  intro h
  have hle : principal (1 : ℕ) ≤
      map (fun _ : ℕ ↦ (0 : ℕ)) (show Monotone (fun _ : ℕ ↦ (0 : ℕ)) from fun _ _ _ ↦ le_rfl)
        (principal 1) :=
    h.le_apply (principal 1)
  rw [map_principal, principal_le_principal_iff] at hle
  exact Nat.not_succ_le_zero 0 hle

end Benchmarks

end Ideal

end Order
