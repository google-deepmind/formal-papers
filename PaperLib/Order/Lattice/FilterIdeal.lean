module

public import Mathlib.Order.PrimeIdeal
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Order Filters, Order Ideals, Subset-Collapse Setoids, and Cardinal Bounds

This module formalizes principal and proper order filters and ideals on preorders and partial
orders, subset-collapse equivalence relations on sets, order-duality and pushforward isomorphisms
between filters and ideals, prime and proper complementation bijections on preorders and chains, and
cardinal bounds together with the Generalized Continuum Hypothesis dichotomy for filters and ideals.

## Main declarations

- `Order.PFilter.IsPrincipal`, `Order.Ideal.IsPrincipal`, `Order.PFilter.principalEquiv`,
  `Order.Ideal.principalEquiv`: principal filter and ideal predicates and canonical bijections with
  the underlying partial order.
- `Setoid.collapseSubset`, `Cardinal.mk_setoid_le_two_power_mul`,
  `Cardinal.mk_setoid_le_power`, `Cardinal.mk_setoid_le_two_power`: the subset-collapse equivalence
  relation on a type and cardinal upper bounds for `Setoid M`.
- `Order.PFilter.IsProper`, `Order.PFilter.mapOrderIso`, `Order.PFilter.dualIdealOrderIso`,
  `Order.Ideal.dualPFilterOrderIso`, `Order.Ideal.primeComplEquiv`,
  `Order.Ideal.properComplEquiv`, `Order.PFilter.chainIdealEquiv`: proper filters, pushforward and
  duality order isomorphisms, and prime and proper complement bijections on preorders and chains.
- `Cardinal.mk_le_mk_pfilter`, `Cardinal.mk_pfilter_le_two_power`, `Cardinal.mk_le_mk_ideal`,
  `Cardinal.mk_ideal_le_two_power`, `Cardinal.mk_pfilter_mem_pair_of_succ_eq`,
  `Cardinal.mk_ideal_mem_pair_of_succ_eq`, `Cardinal.mk_eq_of_pair_pfilter_ideal_eq`: sharp
  cardinal bounds and Generalized Continuum Hypothesis dichotomy for filters and ideals.

## References

* A. Mani, *On Deductive Systems of AC Semantics for Rough Sets*, arXiv:1610.02634 (2016)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section PrincipalFoundations

namespace Order.PFilter

variable {P : Type*} [Preorder P]

/-- A filter `F : Order.PFilter P` on a preorder `P` is principal if it equals
`Order.PFilter.principal a` for some `a : P`. -/
def IsPrincipal (F : Order.PFilter P) : Prop := ∃ a : P, F = Order.PFilter.principal a

/-- Definitional characterization of `Order.PFilter.IsPrincipal`. -/
@[grind =]
lemma isPrincipal_iff (F : Order.PFilter P) :
    F.IsPrincipal ↔ ∃ a : P, F = Order.PFilter.principal a := Iff.rfl

/-- Every principal filter `Order.PFilter.principal a` satisfies `IsPrincipal`. -/
@[simp]
theorem isPrincipal_principal (a : P) : (Order.PFilter.principal a).IsPrincipal := ⟨a, rfl⟩

/-- Non-tautology witness: the universal filter `⟨⊤⟩ : Order.PFilter ℕᵒᵈ` on `ℕᵒᵈ` is not
principal. -/
theorem not_isPrincipal_top_orderDual_nat : ¬ (⟨⊤⟩ : Order.PFilter ℕᵒᵈ).IsPrincipal := by
  rintro ⟨a, ha⟩
  have h : OrderDual.toDual (OrderDual.ofDual a + 1) ∈ (⟨⊤⟩ : Order.PFilter ℕᵒᵈ) := trivial
  rw [ha, Order.PFilter.mem_principal, OrderDual.le_toDual] at h
  omega

/-- On a meet-semilattice `L`, if a filter `F : Order.PFilter L` is not principal, then for every
`x ∈ F` there exists `y ∈ F` with `y < x`. -/
theorem exists_lt_of_not_isPrincipal {L : Type*} [SemilatticeInf L] {F : Order.PFilter L}
    (hF : ¬ F.IsPrincipal) {x : L} (hx : x ∈ F) : ∃ y ∈ F, y < x := by
  by_contra! hmin
  apply hF
  refine ⟨x, ?_⟩
  ext z
  simp only [SetLike.mem_coe, mem_principal]
  refine ⟨fun hz ↦ ?_, fun hxz ↦ F.mem_of_le hxz hx⟩
  have hinf : x ⊓ z ∈ F := F.inf_mem hx hz
  exact inf_eq_left.mp (eq_of_le_of_not_lt inf_le_left (hmin (x ⊓ z) hinf))

end Order.PFilter

namespace Order.Ideal

variable {P : Type*} [Preorder P]

/-- An ideal `I : Order.Ideal P` on a preorder `P` is principal if it equals
`Order.Ideal.principal a` for some `a : P`. -/
def IsPrincipal (I : Order.Ideal P) : Prop := ∃ a : P, I = Order.Ideal.principal a

/-- Definitional characterization of `Order.Ideal.IsPrincipal`. -/
@[grind =]
lemma isPrincipal_iff (I : Order.Ideal P) :
    I.IsPrincipal ↔ ∃ a : P, I = Order.Ideal.principal a := Iff.rfl

/-- Every principal ideal `Order.Ideal.principal a` satisfies `Order.Ideal.IsPrincipal`. -/
@[simp]
theorem isPrincipal_principal (a : P) : (Order.Ideal.principal a).IsPrincipal := ⟨a, rfl⟩

/-- Non-tautology witness: the top ideal `⊤ : Order.Ideal ℕ` on `ℕ` is not principal. -/
theorem not_isPrincipal_top_nat : ¬ (⊤ : Order.Ideal ℕ).IsPrincipal := by
  rintro ⟨a, ha⟩
  have h : a + 1 ∈ (⊤ : Order.Ideal ℕ) := trivial
  rw [ha, Order.Ideal.mem_principal] at h
  omega

end Order.Ideal

end PrincipalFoundations

section CollapseSetoid

open Set Cardinal

variable {M : Type*}

namespace Setoid

/-- The equivalence relation on `M` collapsing a subset `S : Set M` into a single equivalence class
and leaving all elements of `M \ S` in singleton classes:
$\mathrm{eq}(\{S\} \cup \{\{x\} \mid x \in M \setminus S\})$. -/
def collapseSubset (S : Set M) : Setoid M where
  r x y := x = y ∨ (x ∈ S ∧ y ∈ S)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro _ _ (rfl | ⟨hx, hy⟩); exacts [Or.inl rfl, Or.inr ⟨hy, hx⟩]
      trans := by
        rintro _ _ _ (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
        exacts [Or.inl rfl, Or.inr ⟨hy', hz⟩, Or.inr ⟨hx, hy⟩, Or.inr ⟨hx, hz⟩] }

/-- Relational formula for `Setoid.collapseSubset S`. -/
@[simp]
lemma collapseSubset_rel {S : Set M} {x y : M} :
    collapseSubset S x y ↔ x = y ∨ (x ∈ S ∧ y ∈ S) := Iff.rfl

/-- Collapsing the empty subset of `M` yields the bottom (equality) equivalence relation `⊥`. -/
@[simp, grind =]
theorem collapseSubset_empty : collapseSubset (∅ : Set M) = ⊥ := by ext x y; simp

/-- Collapsing the universal subset `Set.univ` of `M` yields the top equivalence relation `⊤`. -/
@[simp, grind =]
theorem collapseSubset_univ : collapseSubset (Set.univ : Set M) = ⊤ := by ext x y; simp

/-- Monotonicity of `Setoid.collapseSubset` with respect to subset inclusion. -/
lemma collapseSubset_mono {S₁ S₂ : Set M} (h : S₁ ⊆ S₂) :
    collapseSubset S₁ ≤ collapseSubset S₂ := by
  rintro x y (rfl | ⟨hx, hy⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨h hx, h hy⟩

/-- The subset-collapse equivalence relation `Setoid.collapseSubset S` equals the equality relation
`⊥` if and only if `S` has at most one element (`Set.Subsingleton S`). -/
@[simp, grind =]
lemma collapseSubset_eq_bot_iff {S : Set M} : collapseSubset S = ⊥ ↔ S.Subsingleton := by
  rw [Setoid.ext_iff]
  refine ⟨fun h x hx y hy ↦ (h x y).mp (Or.inr ⟨hx, hy⟩), fun h x y ↦ ?_⟩
  simp only [collapseSubset_rel, bot_def]
  exact ⟨fun hxy ↦ hxy.elim id (fun ⟨hx, hy⟩ ↦ h hx hy), Or.inl⟩

/-- If `S` has at least two distinct elements (`Set.Nontrivial S`), then
`Setoid.collapseSubset S ≠ ⊥`. -/
lemma collapseSubset_ne_bot_of_nontrivial {S : Set M} (hS : S.Nontrivial) :
    collapseSubset S ≠ ⊥ := by
  rw [ne_eq, collapseSubset_eq_bot_iff]; exact hS.not_subsingleton

/-- On a nontrivial type `M`, `Setoid.collapseSubset S = ⊤` if and only if `S = Set.univ`. -/
lemma collapseSubset_eq_top_iff [Nontrivial M] {S : Set M} :
    collapseSubset S = ⊤ ↔ S = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_, fun h ↦ h ▸ collapseSubset_univ⟩
  obtain ⟨y, hy⟩ := exists_ne x
  have hxy : collapseSubset S x y := by rw [h]; trivial
  rcases hxy with rfl | ⟨hx, _⟩
  · exact (hy rfl).elim
  · exact hx

/-- If `S₁` is nonempty and strictly contained in `S₂` (`S₁ ⊂ S₂`), then
`Setoid.collapseSubset S₁ ≠ Setoid.collapseSubset S₂`. -/
lemma collapseSubset_ne_of_ssubset {S₁ S₂ : Set M} (hne : S₁.Nonempty) (hss : S₁ ⊂ S₂) :
    collapseSubset S₁ ≠ collapseSubset S₂ := by
  intro h
  obtain ⟨x, hx₁⟩ := hne
  obtain ⟨y, hy₂, hy₁⟩ := Set.exists_of_ssubset hss
  have hxy : collapseSubset S₂ x y := Or.inr ⟨hss.1 hx₁, hy₂⟩
  rw [← h, collapseSubset_rel] at hxy
  rcases hxy with rfl | ⟨_, hy₁'⟩
  · exact hy₁ hx₁
  · exact hy₁ hy₁'

/-- If `S₁` has at least two distinct elements (`S₁.Nontrivial`), then
`Setoid.collapseSubset S₁ ≤ Setoid.collapseSubset S₂` if and only if `S₁ ⊆ S₂`. -/
lemma collapseSubset_le_collapseSubset_iff {S₁ S₂ : Set M} (h₁ : S₁.Nontrivial) :
    collapseSubset S₁ ≤ collapseSubset S₂ ↔ S₁ ⊆ S₂ := by
  refine ⟨fun h x hx ↦ ?_, collapseSubset_mono⟩
  obtain ⟨y, hy, hyx⟩ := h₁.exists_ne x
  rcases h (Or.inr ⟨hx, hy⟩) with rfl | ⟨hx₂, _⟩
  · exact (hyx rfl).elim
  · exact hx₂

/-- For subsets `S₁, S₂ ⊆ M` of cardinality at least $2$ (`S₁.Nontrivial` and `S₂.Nontrivial`),
`Setoid.collapseSubset S₁ = Setoid.collapseSubset S₂` if and only if `S₁ = S₂`. -/
lemma collapseSubset_eq_collapseSubset_iff {S₁ S₂ : Set M}
    (h₁ : S₁.Nontrivial) (h₂ : S₂.Nontrivial) :
    collapseSubset S₁ = collapseSubset S₂ ↔ S₁ = S₂ := by
  rw [le_antisymm_iff, Set.Subset.antisymm_iff,
    collapseSubset_le_collapseSubset_iff h₁, collapseSubset_le_collapseSubset_iff h₂]

end Setoid

variable (M) in
/-- The cardinality of `Setoid M` is bounded above by `2 ^ (#M * #M)`. -/
theorem Cardinal.mk_setoid_le_two_power_mul : #(Setoid M) ≤ 2 ^ (#M * #M) := by
  have hinj : Function.Injective (fun (r : Setoid M) ↦ {p : M × M | r p.1 p.2}) :=
    fun _ _ h ↦ Setoid.ext fun x y ↦ Set.ext_iff.mp h (x, y)
  calc
    #(Setoid M) ≤ #(Set (M × M)) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ #(M × M) := Cardinal.mk_set
    _ = 2 ^ (#M * #M) := by rw [Cardinal.mk_prod, Cardinal.lift_id]

variable (M) in
/-- The cardinality of `Setoid M` is bounded above by `(2 ^ #M) ^ #M`. -/
theorem Cardinal.mk_setoid_le_power : #(Setoid M) ≤ (2 ^ #M) ^ #M := by
  rw [← Cardinal.power_mul]
  exact Cardinal.mk_setoid_le_two_power_mul M

variable (M) in
/-- On an infinite type `M`, the cardinality of `Setoid M` is bounded above by `2 ^ #M`. -/
theorem Cardinal.mk_setoid_le_two_power [Infinite M] : #(Setoid M) ≤ 2 ^ #M := by
  calc
    #(Setoid M) ≤ 2 ^ (#M * #M) := Cardinal.mk_setoid_le_two_power_mul M
    _ = 2 ^ #M := by rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk M)]

end CollapseSetoid

section PreorderFiltersIdeals

open Set Order OrderDual

variable {L : Type*} [Preorder L]

namespace Order.PFilter

/-- A filter `F : Order.PFilter L` is proper if its underlying set is not `Set.univ`. -/
def IsProper (F : Order.PFilter L) : Prop := (F : Set L) ≠ Set.univ

/-- Definitional characterization of `Order.PFilter.IsProper`. -/
@[grind =]
lemma isProper_iff {F : Order.PFilter L} : F.IsProper ↔ (F : Set L) ≠ Set.univ := Iff.rfl

/-- A filter is proper if and only if its dual ideal is proper. -/
@[simp, grind =]
lemma isProper_dual_iff {F : Order.PFilter L} : F.dual.IsProper ↔ F.IsProper := by
  rw [Order.Ideal.isProper_iff, isProper_iff]; rfl

/-- Any filter omitting at least one element of `L` is proper. -/
lemma isProper_of_notMem {F : Order.PFilter L} {x : L} (hx : x ∉ F) : F.IsProper :=
  fun h ↦ hx (by rw [← SetLike.mem_coe, h]; trivial)

/-- Every prime filter on a preorder is proper. -/
lemma IsPrime.isProper {F : Order.PFilter L} (hF : F.IsPrime) : F.IsProper := by
  rw [← isProper_dual_iff]
  obtain ⟨x, hx⟩ := hF.compl_ideal.Nonempty
  exact Order.Ideal.isProper_of_notMem (p := toDual x) hx

/-- Pushforward of filters along an order isomorphism `e : P ≃o Q` as an order isomorphism
`Order.PFilter P ≃o Order.PFilter Q`. -/
def mapOrderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    Order.PFilter P ≃o Order.PFilter Q where
  toFun F :=
    { dual :=
        { carrier := {q : Qᵒᵈ | e.symm (ofDual q) ∈ F}
          lower' := fun {_ _} hab ha ↦ F.mem_of_le (e.symm.monotone hab) ha
          nonempty' :=
            let ⟨x₀, hx₀⟩ := F.nonempty
            ⟨toDual (e x₀), by simpa using hx₀⟩
          directed' := fun a ha b hb ↦ by
            obtain ⟨z, hz, hza, hzb⟩ := F.directed (e.symm (ofDual a)) ha (e.symm (ofDual b)) hb
            exact ⟨toDual (e z), by simpa using hz,
              e.le_symm_apply.mp hza, e.le_symm_apply.mp hzb⟩ } }
  invFun G :=
    { dual :=
        { carrier := {p : Pᵒᵈ | e (ofDual p) ∈ G}
          lower' := fun {_ _} hab ha ↦ G.mem_of_le (e.monotone hab) ha
          nonempty' :=
            let ⟨y₀, hy₀⟩ := G.nonempty
            ⟨toDual (e.symm y₀), by simpa using hy₀⟩
          directed' := fun a ha b hb ↦ by
            obtain ⟨z, hz, hza, hzb⟩ := G.directed (e (ofDual a)) ha (e (ofDual b)) hb
            exact ⟨toDual (e.symm z), by simpa using hz,
              e.symm.le_symm_apply.mp hza, e.symm.le_symm_apply.mp hzb⟩ } }
  left_inv F := SetLike.ext fun x ↦
    ⟨fun hx : e.symm (e x) ∈ F ↦ (e.symm_apply_apply x) ▸ hx,
      fun hx : x ∈ F ↦ (e.symm_apply_apply x).symm ▸ hx⟩
  right_inv G := SetLike.ext fun y ↦
    ⟨fun hy : e (e.symm y) ∈ G ↦ (e.apply_symm_apply y) ▸ hy,
      fun hy : y ∈ G ↦ (e.apply_symm_apply y).symm ▸ hy⟩
  map_rel_iff' {F₁ F₂} :=
    ⟨fun h x hx ↦ (e.symm_apply_apply x) ▸ h ((e.symm_apply_apply x).symm ▸ hx),
      fun h _ hy ↦ h hy⟩

/-- Membership in `Order.PFilter.mapOrderIso e F` pulls back along `e.symm`. -/
@[simp, grind =]
lemma mem_mapOrderIso_apply {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    (F : Order.PFilter P) (y : Q) :
    y ∈ mapOrderIso e F ↔ e.symm y ∈ F := Iff.rfl

/-- Membership in `(Order.PFilter.mapOrderIso e).symm F` pulls back along `e`. -/
@[simp, grind =]
lemma mem_mapOrderIso_symm_apply {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    (F : Order.PFilter Q) (x : P) :
    x ∈ (mapOrderIso e).symm F ↔ e x ∈ F := Iff.rfl

/-- `Order.PFilter.mapOrderIso` sends the identity order isomorphism to the identity. -/
@[simp]
lemma mapOrderIso_refl (P : Type*) [Preorder P] :
    mapOrderIso (OrderIso.refl P) = OrderIso.refl (Order.PFilter P) := by
  ext F x
  rfl

/-- `Order.PFilter.mapOrderIso` is covariant with respect to composition of order isomorphisms. -/
lemma mapOrderIso_trans {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (e₁ : P ≃o Q) (e₂ : Q ≃o R) :
    mapOrderIso (e₁.trans e₂) = (mapOrderIso e₁).trans (mapOrderIso e₂) := by
  ext F z
  rfl

variable (L) in
/-- The canonical order isomorphism $\mathrm{Id}(L^d) \simeq_o \mathrm{Filt}(L)$ between ideals of
the dual order $L^d$ and filters of $L$. -/
def _root_.Order.Ideal.dualPFilterOrderIso : Order.Ideal Lᵒᵈ ≃o Order.PFilter L where
  toFun I := ⟨I⟩
  invFun F := F.dual
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `Order.Ideal.dualPFilterOrderIso`. -/
@[simp, grind =]
lemma _root_.Order.Ideal.dualPFilterOrderIso_apply (I : Order.Ideal Lᵒᵈ) :
    Order.Ideal.dualPFilterOrderIso L I = ⟨I⟩ := rfl

/-- Inverse evaluation of `Order.Ideal.dualPFilterOrderIso`. -/
@[simp, grind =]
lemma _root_.Order.Ideal.dualPFilterOrderIso_symm_apply (F : Order.PFilter L) :
    (Order.Ideal.dualPFilterOrderIso L).symm F = F.dual := rfl

variable (L) in
/-- The canonical order isomorphism $\mathrm{Filt}(L^d) \simeq_o \mathrm{Id}(L)$ between filters of
the dual order $L^d$ and ideals of $L$. -/
def dualIdealOrderIso : Order.PFilter Lᵒᵈ ≃o Order.Ideal L where
  toFun F :=
    { carrier := ofDual ⁻¹' (F : Set Lᵒᵈ)
      lower' := fun _ _ hxy hx ↦ F.mem_of_le hxy hx
      nonempty' := F.nonempty
      directed' := F.directed }
  invFun I :=
    { dual :=
        { carrier := ofDual ⁻¹' (I : Set L)
          lower' := fun _ _ hxy hx ↦ I.lower hxy hx
          nonempty' := I.nonempty
          directed' := I.directed } }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Membership characterization for `Order.PFilter.dualIdealOrderIso`. -/
@[simp, grind =]
lemma mem_dualIdealOrderIso_apply {F : Order.PFilter Lᵒᵈ} {x : L} :
    x ∈ dualIdealOrderIso L F ↔ toDual x ∈ F := Iff.rfl

/-- Membership characterization for `(Order.PFilter.dualIdealOrderIso L).symm`. -/
@[simp, grind =]
lemma mem_dualIdealOrderIso_symm_apply {I : Order.Ideal L} {x : Lᵒᵈ} :
    x ∈ (dualIdealOrderIso L).symm I ↔ ofDual x ∈ I := Iff.rfl

end Order.PFilter

namespace Order.Ideal

variable (L) in
/-- The canonical complement bijection $\mathrm{Spec}_{\mathrm{Id}}(L) \simeq
\mathrm{Spec}_{\mathrm{Filt}}(L)$ between prime ideals and prime filters of a preorder $L$,
sending a prime ideal $I$ to $L \setminus I$. -/
def primeComplEquiv :
    {I : Order.Ideal L // I.IsPrime} ≃ {F : Order.PFilter L // F.IsPrime} where
  toFun I := ⟨I.property.toPrimePair.F, I.property.toPrimePair.F_isPrime⟩
  invFun F := ⟨F.property.toPrimePair.I, F.property.toPrimePair.I_isPrime⟩
  left_inv I := Subtype.ext (Order.Ideal.ext (compl_compl (I.val : Set L)))
  right_inv F := Subtype.ext (SetLike.ext' (compl_compl (F.val : Set L)))

/-- Carrier set of `Order.Ideal.primeComplEquiv L I` as the complement of `I`. -/
@[simp, grind =]
lemma coe_primeComplEquiv_apply (I : {I : Order.Ideal L // I.IsPrime}) :
    ((primeComplEquiv L I).val : Set L) = (I.val : Set L)ᶜ := rfl

/-- Carrier set of `(Order.Ideal.primeComplEquiv L).symm F` as the complement of `F`. -/
@[simp, grind =]
lemma coe_primeComplEquiv_symm_apply (F : {F : Order.PFilter L // F.IsPrime}) :
    (((primeComplEquiv L).symm F).val : Set L) = (F.val : Set L)ᶜ := rfl

end Order.Ideal

end PreorderFiltersIdeals

section OrderBotFilters

variable {L : Type*} [Preorder L] [OrderBot L] {F : Order.PFilter L}

namespace Order.PFilter

/-- Every proper filter on a preorder with bottom is distinct from `⊤`. -/
lemma IsProper.ne_top (hF : F.IsProper) : F ≠ ⊤ :=
  fun h ↦ hF (congr_arg SetLike.coe h)

/-- Any filter distinct from `⊤` on a preorder with bottom is proper. -/
lemma isProper_of_ne_top (hF : F ≠ ⊤) : F.IsProper :=
  fun h ↦ hF (SetLike.ext' h)

/-- On a preorder with bottom, a filter is proper if and only if it is not `⊤`. -/
lemma isProper_iff_ne_top : F.IsProper ↔ F ≠ ⊤ :=
  ⟨IsProper.ne_top, isProper_of_ne_top⟩

/-- On a preorder with bottom, `⊥` belongs to a filter `F` if and only if `F = ⊤`. -/
lemma bot_mem_iff_eq_top : (⊥ : L) ∈ F ↔ F = ⊤ :=
  Order.Ideal.top_mem_iff_eq_top (P := Lᵒᵈ) (I := F.dual) |>.trans
    ⟨fun h ↦ by cases F; exact congr_arg Order.PFilter.mk h,
      fun h ↦ congr_arg Order.PFilter.dual h⟩

/-- On a preorder with bottom, a filter is proper if and only if `⊥ ∉ F`. -/
lemma isProper_iff_bot_notMem : F.IsProper ↔ (⊥ : L) ∉ F := by
  rw [isProper_iff_ne_top, ne_eq, bot_mem_iff_eq_top]

end Order.PFilter

end OrderBotFilters

section LinearOrderFiltersIdeals

open Set Order OrderDual Cardinal

variable {L : Type*} [LinearOrder L]

namespace Order.Ideal

/-- In a chain (`LinearOrder L`), every proper ideal is prime. -/
theorem IsProper.isPrime {I : Order.Ideal L} (hI : I.IsProper) : I.IsPrime := by
  have : I.IsProper := hI
  refine Order.Ideal.IsPrime.of_mem_or_mem fun {x y} hxy ↦ ?_
  rcases min_choice x y with hmin | hmin
  · exact Or.inl (hmin ▸ hxy)
  · exact Or.inr (hmin ▸ hxy)

/-- In a chain (`LinearOrder L`), an ideal is prime if and only if it is proper. -/
@[simp, grind =]
theorem isPrime_iff_isProper {I : Order.Ideal L} : I.IsPrime ↔ I.IsProper :=
  ⟨fun h ↦ h.toIsProper, IsProper.isPrime⟩

/-- In a chain (`LinearOrder L`), every proper filter is prime. -/
theorem _root_.Order.PFilter.IsProper.isPrime {F : Order.PFilter L} (hF : F.IsProper) :
    F.IsPrime := by
  rw [Order.PFilter.isPrime_iff]
  refine ⟨fun x y hxy hx hy ↦ hx (F.mem_of_le hxy hy), Set.nonempty_compl.mpr hF, ?_⟩
  intro x hx y hy
  refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
  rcases max_choice x y with hmax | hmax
  · exact hmax.symm ▸ hx
  · exact hmax.symm ▸ hy

/-- In a chain (`LinearOrder L`), a filter is prime if and only if it is proper. -/
@[simp, grind =]
theorem _root_.Order.PFilter.isPrime_iff_isProper {F : Order.PFilter L} :
    F.IsPrime ↔ F.IsProper :=
  ⟨Order.PFilter.IsPrime.isProper, Order.PFilter.IsProper.isPrime⟩

variable (L) in
/-- In a chain (`LinearOrder L`), set complementation defines a canonical bijection between proper
ideals and proper filters of `L`. -/
def properComplEquiv :
    {I : Order.Ideal L // I.IsProper} ≃ {F : Order.PFilter L // F.IsProper} :=
  (Equiv.subtypeEquivRight fun _ ↦ isPrime_iff_isProper.symm).trans <|
    (primeComplEquiv L).trans (Equiv.subtypeEquivRight fun _ ↦ Order.PFilter.isPrime_iff_isProper)

/-- Carrier set of `Order.Ideal.properComplEquiv L I` as the complement of `I`. -/
@[simp, grind =]
lemma coe_properComplEquiv_apply (I : {I : Order.Ideal L // I.IsProper}) :
    ((properComplEquiv L I).val : Set L) = (I.val : Set L)ᶜ := rfl

/-- Carrier set of `(Order.Ideal.properComplEquiv L).symm F` as the complement of `F`. -/
@[simp, grind =]
lemma coe_properComplEquiv_symm_apply (F : {F : Order.PFilter L // F.IsProper}) :
    (((properComplEquiv L).symm F).val : Set L) = (F.val : Set L)ᶜ := rfl

variable (L) in
/-- In a chain (`LinearOrder L`), the filters and ideals of `L` are in bijection via set
complementation on proper filters/ideals and preservation of the improper filter/ideal
`Set.univ`. -/
noncomputable def _root_.Order.PFilter.chainIdealEquiv : Order.PFilter L ≃ Order.Ideal L where
  toFun F :=
    @dite _ F.IsProper (Classical.propDecidable _)
      (fun h ↦ ((properComplEquiv L).symm ⟨F, h⟩).val)
      (fun _ ↦ ⟨⟨Set.univ, isLowerSet_univ⟩,
        F.nonempty.mono (Set.subset_univ _), directedOn_univ⟩)
  invFun I :=
    @dite _ I.IsProper (Classical.propDecidable _)
      (fun h ↦ (properComplEquiv L ⟨I, h⟩).val)
      (fun _ ↦
        ⟨⟨⟨Set.univ, isLowerSet_univ⟩,
          let ⟨x, _⟩ := I.nonempty; ⟨toDual x, trivial⟩, directedOn_univ⟩⟩)
  left_inv F := by
    by_cases h₁ : F.IsProper
    · simp only [h₁, (((properComplEquiv L).symm ⟨F, h₁⟩).property : _), ↓reduceDIte]
      exact congr_arg Subtype.val ((properComplEquiv L).right_inv ⟨F, h₁⟩)
    · have h₂ : ¬ (⟨⟨Set.univ, isLowerSet_univ⟩, F.nonempty.mono (Set.subset_univ _),
          directedOn_univ⟩ : Order.Ideal L).IsProper := fun h ↦ h.ne_univ rfl
      simp only [h₁, h₂, ↓reduceDIte]
      exact SetLike.ext' (not_ne_iff.mp h₁).symm
  right_inv I := by
    by_cases h₁ : I.IsProper
    · simp only [h₁, ((properComplEquiv L ⟨I, h₁⟩).property : _), ↓reduceDIte]
      exact congr_arg Subtype.val ((properComplEquiv L).left_inv ⟨I, h₁⟩)
    · have h₂ : ¬ (⟨⟨⟨Set.univ, isLowerSet_univ⟩,
          let ⟨x, _⟩ := I.nonempty; ⟨toDual x, trivial⟩, directedOn_univ⟩⟩ :
          Order.PFilter L).IsProper := fun h ↦ h rfl
      simp only [h₁, h₂, ↓reduceDIte]
      exact Order.Ideal.ext (not_ne_iff.mp (I.isProper_iff.not.mp h₁)).symm

/-- On a chain, `Order.PFilter.chainIdealEquiv` sends a proper filter to its complement. -/
@[simp, grind =]
lemma _root_.Order.PFilter.coe_chainIdealEquiv_of_isProper
    {F : Order.PFilter L} (hF : F.IsProper) :
    (Order.PFilter.chainIdealEquiv L F : Set L) = (F : Set L)ᶜ := by
  dsimp [Order.PFilter.chainIdealEquiv]
  simp only [hF, ↓reduceDIte, coe_properComplEquiv_symm_apply]

/-- On a chain, `Order.PFilter.chainIdealEquiv` sends the improper filter to `Set.univ`. -/
@[simp, grind =]
lemma _root_.Order.PFilter.coe_chainIdealEquiv_of_not_isProper
    {F : Order.PFilter L} (hF : ¬ F.IsProper) :
    (Order.PFilter.chainIdealEquiv L F : Set L) = Set.univ := by
  dsimp [Order.PFilter.chainIdealEquiv]; simp only [hF, ↓reduceDIte]; rfl

/-- On a chain, `(Order.PFilter.chainIdealEquiv L).symm` sends a proper ideal to its complement. -/
@[simp, grind =]
lemma _root_.Order.PFilter.coe_chainIdealEquiv_symm_of_isProper
    {I : Order.Ideal L} (hI : I.IsProper) :
    ((Order.PFilter.chainIdealEquiv L).symm I : Set L) = (I : Set L)ᶜ := by
  dsimp [Order.PFilter.chainIdealEquiv]
  simp only [hI, ↓reduceDIte, coe_properComplEquiv_apply]

/-- On a chain, `(Order.PFilter.chainIdealEquiv L).symm` sends the improper ideal to `Set.univ`. -/
@[simp, grind =]
lemma _root_.Order.PFilter.coe_chainIdealEquiv_symm_of_not_isProper
    {I : Order.Ideal L} (hI : ¬ I.IsProper) :
    ((Order.PFilter.chainIdealEquiv L).symm I : Set L) = Set.univ := by
  dsimp [Order.PFilter.chainIdealEquiv]; simp only [hI, ↓reduceDIte]; rfl

end Order.Ideal

variable (L) in
/-- For any chain (`LinearOrder L`), `#(Order.PFilter L) = #(Order.Ideal L)`. -/
theorem Cardinal.mk_pfilter_eq_mk_ideal_of_linearOrder :
    #(Order.PFilter L) = #(Order.Ideal L) :=
  Cardinal.mk_congr (Order.PFilter.chainIdealEquiv L)

end LinearOrderFiltersIdeals

section PrincipalCardinalBounds

open Set Order OrderDual Cardinal

variable {L : Type*} [PartialOrder L]

/-- A filter `F : Order.PFilter P` is principal if and only if its dual ideal
`Order.PFilter.dual F` is principal. -/
@[simp, grind =]
lemma Order.PFilter.isPrincipal_dual_iff {P : Type*} [Preorder P] {F : Order.PFilter P} :
    F.dual.IsPrincipal ↔ F.IsPrincipal :=
  ⟨fun ⟨a, h⟩ ↦ ⟨ofDual a, by cases F; exact congr_arg Order.PFilter.mk h⟩,
    fun ⟨a, h⟩ ↦ ⟨toDual a, congr_arg Order.PFilter.dual h⟩⟩

/-- On a partial order `L`, `Order.Ideal.principal` is injective. -/
theorem Order.Ideal.principal_injective :
    Function.Injective (Order.Ideal.principal : L → Order.Ideal L) := fun _ _ h ↦
  le_antisymm ((Order.Ideal.mem_principal.mp (h ▸ Order.Ideal.mem_principal_self)))
    ((Order.Ideal.mem_principal.mp (h.symm ▸ Order.Ideal.mem_principal_self)))

/-- On a partial order `L`, `Order.PFilter.principal` is injective. -/
theorem Order.PFilter.principal_injective :
    Function.Injective (Order.PFilter.principal : L → Order.PFilter L) := fun _ _ h ↦
  toDual.injective (Order.Ideal.principal_injective (congr_arg Order.PFilter.dual h))

variable (L) in
/-- The canonical bijection $L \simeq \mathrm{PId}(L)$ sending $a \in L$ to its principal ideal
$(a]_L$. -/
noncomputable def Order.Ideal.principalEquiv :
    L ≃ {I : Order.Ideal L // I.IsPrincipal} where
  toFun a := ⟨Order.Ideal.principal a, Order.Ideal.isPrincipal_principal a⟩
  invFun I := I.property.choose
  left_inv a :=
    Order.Ideal.principal_injective (Order.Ideal.isPrincipal_principal a).choose_spec.symm
  right_inv I := Subtype.ext I.property.choose_spec.symm

/-- Underlying ideal of `Order.Ideal.principalEquiv L a`. -/
@[simp, grind =]
lemma Order.Ideal.coe_principalEquiv_apply (a : L) :
    (Order.Ideal.principalEquiv L a).val = Order.Ideal.principal a := rfl

/-- The principal ideal generated by `(Order.Ideal.principalEquiv L).symm I` equals `I`. -/
@[simp, grind =]
lemma Order.Ideal.principal_principalEquiv_symm
    (I : {I : Order.Ideal L // I.IsPrincipal}) :
    Order.Ideal.principal ((Order.Ideal.principalEquiv L).symm I) = I.val :=
  congr_arg Subtype.val ((Order.Ideal.principalEquiv L).apply_symm_apply I)

/-- `(Order.Ideal.principalEquiv L).symm` recovers the generator of a principal ideal. -/
@[simp, grind =]
lemma Order.Ideal.principalEquiv_symm_principal (a : L) :
    (Order.Ideal.principalEquiv L).symm
      ⟨Order.Ideal.principal a, Order.Ideal.isPrincipal_principal a⟩ = a :=
  (Order.Ideal.principalEquiv L).symm_apply_apply a

variable (L) in
/-- The canonical bijection $L \simeq \mathrm{PFilt}(L)$ sending $a \in L$ to its principal filter
$[a)_L$, obtained from `Order.Ideal.principalEquiv Lᵒᵈ` via `Order.Ideal.dualPFilterOrderIso`. -/
noncomputable def Order.PFilter.principalEquiv :
    L ≃ {F : Order.PFilter L // F.IsPrincipal} :=
  toDual.trans <| (Order.Ideal.principalEquiv Lᵒᵈ).trans <|
    Equiv.subtypeEquiv (Order.Ideal.dualPFilterOrderIso L).toEquiv fun _ ↦
      Order.PFilter.isPrincipal_dual_iff

/-- Underlying filter of `Order.PFilter.principalEquiv L a`. -/
@[simp, grind =]
lemma Order.PFilter.coe_principalEquiv_apply (a : L) :
    (Order.PFilter.principalEquiv L a).val = Order.PFilter.principal a := rfl

/-- The principal filter generated by `(Order.PFilter.principalEquiv L).symm F` equals `F`. -/
@[simp, grind =]
lemma Order.PFilter.principal_principalEquiv_symm
    (F : {F : Order.PFilter L // F.IsPrincipal}) :
    Order.PFilter.principal ((Order.PFilter.principalEquiv L).symm F) = F.val :=
  congr_arg Subtype.val ((Order.PFilter.principalEquiv L).apply_symm_apply F)

/-- `(Order.PFilter.principalEquiv L).symm` recovers the generator of a principal filter. -/
@[simp, grind =]
lemma Order.PFilter.principalEquiv_symm_principal (a : L) :
    (Order.PFilter.principalEquiv L).symm
      ⟨Order.PFilter.principal a, Order.PFilter.isPrincipal_principal a⟩ = a :=
  (Order.PFilter.principalEquiv L).symm_apply_apply a

variable (L) in
/-- The cardinality of the subtype of principal ideals of `L` equals `#L`. -/
theorem Cardinal.mk_subtype_isPrincipal_ideal :
    #{I : Order.Ideal L // I.IsPrincipal} = #L :=
  Cardinal.mk_congr (Order.Ideal.principalEquiv L).symm

variable (L) in
/-- The cardinality of the subtype of principal filters of `L` equals `#L`. -/
theorem Cardinal.mk_subtype_isPrincipal_pfilter :
    #{F : Order.PFilter L // F.IsPrincipal} = #L :=
  Cardinal.mk_congr (Order.PFilter.principalEquiv L).symm

variable (L) in
/-- For any partial order `L`, `#L ≤ #(Order.Ideal L)`. -/
theorem Cardinal.mk_le_mk_ideal :
    #L ≤ #(Order.Ideal L) :=
  Cardinal.mk_le_of_injective Order.Ideal.principal_injective

/-- For any type `P` with `LE P`, `#(Order.Ideal P) ≤ 2 ^ #P`. -/
theorem Cardinal.mk_ideal_le_two_power (P : Type*) [LE P] :
    #(Order.Ideal P) ≤ 2 ^ #P :=
  (Cardinal.mk_le_of_injective (SetLike.coe_injective (A := Order.Ideal P))).trans_eq
    Cardinal.mk_set

variable (L) in
/-- For any partial order `L`, `#L ≤ #(Order.PFilter L)`. -/
theorem Cardinal.mk_le_mk_pfilter :
    #L ≤ #(Order.PFilter L) :=
  Cardinal.mk_le_of_injective Order.PFilter.principal_injective

/-- For any preorder `P`, `#(Order.PFilter P) ≤ 2 ^ #P`. -/
theorem Cardinal.mk_pfilter_le_two_power (P : Type*) [Preorder P] :
    #(Order.PFilter P) ≤ 2 ^ #P :=
  (Cardinal.mk_le_of_injective (SetLike.coe_injective (A := Order.PFilter P))).trans_eq
    Cardinal.mk_set

variable (L) in
/-- Under the Generalized Continuum Hypothesis at `#L` (`Order.succ #L = 2 ^ #L`), the number of
ideals of `L` belongs to `{#L, 2 ^ #L}`. -/
theorem Cardinal.mk_ideal_mem_pair_of_succ_eq (hgch : Order.succ #L = 2 ^ #L) :
    #(Order.Ideal L) ∈ ({#L, 2 ^ #L} : Set Cardinal) := by
  rcases eq_or_lt_of_le (Cardinal.mk_le_mk_ideal L) with heq | hlt
  · exact Or.inl heq.symm
  · exact Or.inr (le_antisymm (Cardinal.mk_ideal_le_two_power L)
      (hgch ▸ Order.succ_le_of_lt hlt))

variable (L) in
/-- Under the Generalized Continuum Hypothesis at `#L` (`Order.succ #L = 2 ^ #L`), the number of
filters of `L` belongs to `{#L, 2 ^ #L}`. -/
theorem Cardinal.mk_pfilter_mem_pair_of_succ_eq (hgch : Order.succ #L = 2 ^ #L) :
    #(Order.PFilter L) ∈ ({#L, 2 ^ #L} : Set Cardinal) := by
  have hd : #Lᵒᵈ = #L := Cardinal.mk_congr toDual
  rw [← Cardinal.mk_congr (Order.Ideal.dualPFilterOrderIso L).toEquiv, ← hd]
  exact Cardinal.mk_ideal_mem_pair_of_succ_eq Lᵒᵈ (hd.symm ▸ hgch)

variable (L) in
/-- If `{#(Order.PFilter L), #(Order.Ideal L)} = {ν, 2 ^ ν}` for a cardinal `ν`, then under the
Generalized Continuum Hypothesis at `#L` (`Order.succ #L = 2 ^ #L`), `#L = ν`. -/
theorem Cardinal.mk_eq_of_pair_pfilter_ideal_eq {ν : Cardinal}
    (hgch : Order.succ #L = 2 ^ #L)
    (hpair : ({#(Order.PFilter L), #(Order.Ideal L)} : Set Cardinal) = {ν, 2 ^ ν}) :
    #L = ν := by
  have hsub : ({ν, 2 ^ ν} : Set Cardinal) ⊆ {#L, 2 ^ #L} := hpair ▸ by
    rintro κ (rfl | rfl)
    · exact Cardinal.mk_pfilter_mem_pair_of_succ_eq L hgch
    · exact Cardinal.mk_ideal_mem_pair_of_succ_eq L hgch
  have hlt : ν < (2 : Cardinal) ^ ν := Cardinal.cantor ν
  rcases hsub (Or.inl rfl) with rfl | hν_eq
  · rfl
  · rcases hsub (Or.inr rfl) with h2ν_eq | h2ν_eq
    · exact (lt_asymm (hν_eq.symm ▸ Cardinal.cantor #L) (h2ν_eq ▸ hlt)).elim
    · exact (hlt.ne (hν_eq.trans h2ν_eq.symm)).elim

/-- Non-vacuity witness: `Order.PFilter.IsPrincipal` holds on a nontrivial lattice (`Bool`). -/
theorem Order.PFilter.exists_nontrivial_isPrincipal :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L) (F : Order.PFilter L),
      F.IsPrincipal :=
  ⟨Bool, inferInstance, inferInstance, Order.PFilter.principal true,
    Order.PFilter.isPrincipal_principal true⟩

/-- Non-vacuity witness: `Order.PFilter.IsProper` holds on a nontrivial lattice (`Bool`). -/
theorem Order.PFilter.exists_nontrivial_isProper :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L) (F : Order.PFilter L),
      F.IsProper :=
  ⟨Bool, inferInstance, inferInstance, Order.PFilter.principal true,
    Order.PFilter.isProper_of_notMem (x := false) (by simp [Order.PFilter.mem_principal])⟩

/-- Non-tautology witness: on `ℕᵒᵈ`, the improper filter `⟨⊤⟩` is not principal. -/
theorem Order.PFilter.exists_nontrivial_not_isPrincipal :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L) (F : Order.PFilter L),
      ¬ F.IsPrincipal :=
  ⟨ℕᵒᵈ, inferInstance, inferInstance, ⟨(⊤ : Order.Ideal ℕ)⟩,
    Order.PFilter.not_isPrincipal_top_orderDual_nat⟩

/-- Non-tautology witness: on `Bool`, the top filter `⊤` is not proper. -/
theorem Order.PFilter.exists_nontrivial_not_isProper :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L) (F : Order.PFilter L),
      ¬ F.IsProper :=
  ⟨Bool, inferInstance, inferInstance, ⊤, fun h ↦ h rfl⟩

/-- Non-vacuity witness: `Order.Ideal.IsPrincipal` holds on a nontrivial lattice (`Bool`). -/
theorem Order.Ideal.exists_nontrivial_isPrincipal :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L) (I : Order.Ideal L),
      I.IsPrincipal :=
  ⟨Bool, inferInstance, inferInstance, Order.Ideal.principal false,
    Order.Ideal.isPrincipal_principal false⟩

/-- Non-tautology witness: on `ℕ`, the improper ideal `⊤` is not principal. -/
theorem Order.Ideal.exists_nontrivial_not_isPrincipal :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L) (I : Order.Ideal L),
      ¬ I.IsPrincipal :=
  ⟨ℕ, inferInstance, inferInstance, ⊤, Order.Ideal.not_isPrincipal_top_nat⟩

end PrincipalCardinalBounds
