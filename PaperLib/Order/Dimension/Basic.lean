module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear
import Mathlib.Topology.Compactness.Compact

/-!
# Order Dimension, Dushnik–Miller Realizers, and Chain-Product Embeddings

This module develops the foundational theory of Dushnik–Miller order dimension for finite and
arbitrary partially ordered sets:

1. **Dushnik–Miller realizers and Szpilrajn's extension theorem** (`Order.IsRealizer`,
   `Order.singlePairExtension`, `Order.exists_linearExtension_of_not_le`,
   `Order.isRealizer_linearExtensions`): families of linear extensions whose intersection recovers
   the partial order, single-pair partial-order extensions reversing an uncomparable pair
   $a \not\le b$, pair-reversing linear extensions, the canonical realizer of all linear
   extensions, index equivalences, finite-coordinate padding, pullback along order embeddings,
   transport across order isomorphisms, and order-dual reversal.
2. **Chain-product embeddings and the Dushnik–Miller theorem** (`Order.HasChainProductEmbedding`,
   `Order.hasChainProductEmbedding_iff_exists_isRealizer`): equivalence between order embeddings of
   $P$ into products of $d$ chains and realizers of size $d$, universe-polymorphic and
   $\mathbb{N}$-coordinate characterizations for finite posets, and the principal-ideal indicator
   bound $d = |P|$ (`Order.hasChainProductEmbedding_natCard`).
3. **Finite and extended order dimension** (`Order.posetDim`, `Order.orderDim`): minimal realizer
   dimension $\dim(P) \in \mathbb{N}$ for finite posets, infimal dimension
   $\dim(P) \in \mathbb{N}_\infty$ for arbitrary posets, agreement on finite posets
   (`Order.coe_posetDim_eq_orderDim`), and upper/lower threshold characterizations.
4. **Low-dimension characterizations, functoriality, duality, and compactness**: characterizations
   of finite and extended dimension $0$, $> 0$, $\le 1$, $1$, and $\ge 2$, monotonicity under
   `OrderEmbedding`, invariance under `OrderIso` and `OrderDual`, the topological compactness
   theorem reducing `Order.orderDim` to the supremum over finite induced subposets
   (`Order.orderDim_le_coe_iff_forall_finset`, `Order.orderDim_eq_iSup_finset`), and concrete
   dimension benchmarks.

## Main declarations

- `Order.IsRealizer`, `Order.singlePairExtension`, `Order.isPartialOrder_singlePairExtension`,
  `Order.exists_linearExtension`, `Order.exists_linearExtension_of_not_le`,
  `Order.isRealizer_linearExtensions`, `Order.IsRealizer.comp_equiv`,
  `Order.exists_isRealizer_of_le`, `Order.IsRealizer.comap`, `Order.IsRealizer.dual`:
  Dushnik–Miller realizers, Szpilrajn linear extensions, and structural transport operations.
- `Order.HasChainProductEmbedding`, `Order.hasChainProductEmbedding_iff_exists_isRealizer`,
  `Order.hasChainProductEmbedding_iff_univ`,
  `Order.hasChainProductEmbedding_iff_nonempty_orderEmbedding_nat`,
  `Order.hasChainProductEmbedding_natCard`: chain-product embeddings and the Dushnik–Miller
  realizer equivalence.
- `Order.posetDim`, `Order.orderDim`, `Order.posetDim_le_iff`,
  `Order.posetDim_le_iff_exists_isRealizer`, `Order.posetDim_le_natCard`,
  `Order.coe_posetDim_eq_orderDim`, `Order.orderDim_le_coe_iff`: finite and extended poset
  dimension.
- `Order.posetDim_eq_zero_iff`, `Order.posetDim_pos_iff`, `Order.posetDim_le_one_iff`,
  `Order.posetDim_eq_one_iff`, `Order.two_le_posetDim_iff`, `Order.orderDim_eq_zero_iff`,
  `Order.orderDim_pos_iff`, `Order.orderDim_le_one_iff`, `Order.orderDim_eq_one_iff`,
  `Order.two_le_orderDim_iff`: low-dimension characterizations.
- `OrderEmbedding.hasChainProductEmbedding`, `OrderEmbedding.posetDim_le`, `OrderIso.posetDim_eq`,
  `OrderEmbedding.orderDim_le`, `OrderIso.orderDim_eq`, `Order.posetDim_orderDual`,
  `Order.orderDim_orderDual`: functoriality and order-dual invariance.
- `Order.orderDim_le_coe_iff_forall_finset`, `Order.orderDim_eq_iSup_finset`: compactness theorem
  for order dimension.
- `Order.posetDim_fin_one`, `Order.posetDim_fin_two`, `Order.posetDim_bool`,
  `Order.posetDim_sum_punit`, `Order.orderDim_nat`: concrete dimension benchmarks.

## References

* George M. Bergman, *Further thoughts on dimensions of posets*, arXiv:2607.13385 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

universe u v

/-! ### Dushnik–Miller realizers -/

section Realizer

/-- Given a type $P$ equipped with a binary relation $\le$ and an index type $\iota$, a family
$L : \iota \to P \to P \to \mathrm{Prop}$ is a *Dushnik–Miller realizer* of $(P, \le)$ if each
$L_i$ is a linear order on $P$ extending $\le$ and $x \le y$ holds if and only if $L_i(x, y)$ holds
for every $i : \iota$. -/
def IsRealizer {P : Type*} [LE P] {ι : Type*} (L : ι → P → P → Prop) : Prop :=
  (∀ i, IsLinearOrder P (L i) ∧ (· ≤ ·) ≤ L i) ∧ ∀ x y : P, x ≤ y ↔ ∀ i, L i x y

/-- Definitional unfolding of `Order.IsRealizer`. -/
lemma isRealizer_def {P : Type*} [LE P] {ι : Type*} (L : ι → P → P → Prop) :
    IsRealizer L =
      ((∀ i, IsLinearOrder P (L i) ∧ (· ≤ ·) ≤ L i) ∧ ∀ x y : P, x ≤ y ↔ ∀ i, L i x y) :=
  rfl

/-- Characterization of `Order.IsRealizer` via coordinatewise linear extensions and intersection. -/
@[simp, grind =]
lemma isRealizer_iff {P : Type*} [LE P] {ι : Type*} {L : ι → P → P → Prop} :
    IsRealizer L ↔
      (∀ i, IsLinearOrder P (L i) ∧ (· ≤ ·) ≤ L i) ∧ ∀ x y : P, x ≤ y ↔ ∀ i, L i x y :=
  Iff.rfl

/-- Each coordinate $L_i$ of a realizer $L$ is a linear order on $P$. -/
lemma IsRealizer.isLinearOrder {P : Type*} [LE P] {ι : Type*} {L : ι → P → P → Prop}
    (hL : IsRealizer L) (i : ι) : IsLinearOrder P (L i) :=
  (hL.1 i).1

/-- Each coordinate $L_i$ of a realizer $L$ extends the underlying relation $\le$ on $P$. -/
lemma IsRealizer.le_of_le {P : Type*} [LE P] {ι : Type*} {L : ι → P → P → Prop}
    (hL : IsRealizer L) (i : ι) {x y : P} (hxy : x ≤ y) : L i x y :=
  (hL.1 i).2 x y hxy

/-- The relation $x \le y$ holds in $P$ if and only if $L_i(x, y)$ holds in every coordinate of a
realizer $L$. -/
lemma IsRealizer.le_iff {P : Type*} [LE P] {ι : Type*} {L : ι → P → P → Prop}
    (hL : IsRealizer L) {x y : P} : x ≤ y ↔ ∀ i, L i x y :=
  hL.2 x y

/-- Constructor for `Order.IsRealizer` from coordinatewise `IsLinearOrder` and intersection
recovery (from which coordinatewise extension $(· \le ·) \le L_i$ follows). -/
lemma IsRealizer.of_forall_isLinearOrder {P : Type*} [LE P] {ι : Type*} {L : ι → P → P → Prop}
    (hlin : ∀ i, IsLinearOrder P (L i)) (hle : ∀ x y : P, x ≤ y ↔ ∀ i, L i x y) :
    IsRealizer L :=
  ⟨fun i ↦ ⟨hlin i, fun x y hxy ↦ (hle x y).mp hxy i⟩, hle⟩

/-- If $x \not\le y$ in $P$, then any realizer $L$ of $P$ admits a coordinate $i$ with
$L_i(y, x)$ and $\neg L_i(x, y)$. -/
lemma IsRealizer.exists_swap_of_not_le {P : Type*} [LE P] {ι : Type*} {L : ι → P → P → Prop}
    (hL : IsRealizer L) {x y : P} (hxy : ¬ x ≤ y) :
    ∃ i, L i y x ∧ ¬ L i x y := by
  have hnot : ¬ ∀ i, L i x y := mt hL.le_iff.mpr hxy
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact ⟨i, ((hL.isLinearOrder i).total x y).resolve_left hi, hi⟩

/-- Reindexing a realizer along an equivalence $e : \iota' \simeq \iota$ yields a realizer. -/
theorem IsRealizer.comp_equiv {P : Type*} [LE P] {ι ι' : Type*} {L : ι → P → P → Prop}
    (hL : IsRealizer L) (e : ι' ≃ ι) : IsRealizer (L ∘ e) :=
  ⟨fun i ↦ hL.1 (e i), fun x y ↦ hL.le_iff.trans
    ⟨fun h i' ↦ h (e i'), fun h i ↦ by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (e.symm i)⟩⟩

/-- Reindexing along an equivalence $e : \iota' \simeq \iota$ preserves `Order.IsRealizer`. -/
theorem isRealizer_comp_equiv_iff {P : Type*} [LE P] {ι ι' : Type*} {L : ι → P → P → Prop}
    (e : ι' ≃ ι) : IsRealizer (L ∘ e) ↔ IsRealizer L :=
  ⟨fun h ↦ by
    have heq : (L ∘ e) ∘ e.symm = L := funext fun i ↦ congrArg L (e.apply_symm_apply i)
    exact heq ▸ h.comp_equiv e.symm,
    fun h ↦ h.comp_equiv e⟩

/-- Pulling back a realizer $L$ of $Q$ along an order embedding $f : P \hookrightarrow_o Q$ yields
a realizer of $P$. -/
theorem IsRealizer.comap {P Q : Type*} [LE P] [LE Q] {ι : Type*} {L : ι → Q → Q → Prop}
    (hL : IsRealizer L) (f : P ↪o Q) :
    IsRealizer (fun i x y ↦ L i (f x) (f y)) :=
  IsRealizer.of_forall_isLinearOrder
    (fun i ↦
      { refl := fun x ↦ (hL.isLinearOrder i).refl (f x)
        trans := fun x y z hxy hyz ↦ (hL.isLinearOrder i).trans (f x) (f y) (f z) hxy hyz
        antisymm := fun x y hxy hyx ↦
          f.injective ((hL.isLinearOrder i).antisymm (f x) (f y) hxy hyx)
        total := fun x y ↦ (hL.isLinearOrder i).total (f x) (f y) })
    (fun _ _ ↦ f.map_rel_iff.symm.trans hL.le_iff)

/-- Pushing a realizer $L$ of $P$ forward along an order isomorphism $e : P \simeq_o Q$ yields a
realizer of $Q$. -/
theorem IsRealizer.map_orderIso {P Q : Type*} [LE P] [LE Q] {ι : Type*} {L : ι → P → P → Prop}
    (hL : IsRealizer L) (e : P ≃o Q) :
    IsRealizer (fun i x y ↦ L i (e.symm x) (e.symm y)) :=
  hL.comap e.symm.toOrderEmbedding

/-- Pulling back along an order isomorphism $e : P \simeq_o Q$ preserves and reflects
`Order.IsRealizer`. -/
theorem _root_.OrderIso.isRealizer_comp_iff {P Q : Type*} [LE P] [LE Q] {ι : Type*}
    {L : ι → Q → Q → Prop} (e : P ≃o Q) :
    IsRealizer (fun i x y ↦ L i (e x) (e y)) ↔ IsRealizer L :=
  ⟨fun h ↦ by
    have heq : (fun i x y ↦ L i (e (e.symm x)) (e (e.symm y))) = L := by
      ext i x y
      simp only [OrderIso.apply_symm_apply]
    exact heq ▸ h.map_orderIso e,
    fun h ↦ h.comap e.toOrderEmbedding⟩

/-- Order-isomorphic relations admit $\iota$-indexed realizers simultaneously. -/
theorem _root_.OrderIso.exists_isRealizer_iff {P Q : Type*} [LE P] [LE Q] {ι : Type*}
    (e : P ≃o Q) :
    (∃ L : ι → P → P → Prop, IsRealizer L) ↔ ∃ L : ι → Q → Q → Prop, IsRealizer L :=
  ⟨fun ⟨_, hL⟩ ↦ ⟨_, hL.map_orderIso e⟩, fun ⟨_, hL⟩ ↦ ⟨_, hL.comap e.toOrderEmbedding⟩⟩

/-- Reversing every linear order in a realizer $L$ of $P$ produces a realizer of the dual order
$P^{\mathrm{od}}$. -/
theorem IsRealizer.dual {P : Type*} [LE P] {ι : Type*} {L : ι → P → P → Prop}
    (hL : IsRealizer L) :
    IsRealizer (fun i (x y : Pᵒᵈ) ↦ L i (OrderDual.ofDual y) (OrderDual.ofDual x)) :=
  IsRealizer.of_forall_isLinearOrder
    (fun i ↦
      { refl := fun x ↦ (hL.isLinearOrder i).refl (OrderDual.ofDual x)
        trans := fun x y z hxy hyz ↦
          (hL.isLinearOrder i).trans
            (OrderDual.ofDual z) (OrderDual.ofDual y) (OrderDual.ofDual x) hyz hxy
        antisymm := fun x y hxy hyx ↦
          OrderDual.ofDual.injective
            ((hL.isLinearOrder i).antisymm (OrderDual.ofDual x) (OrderDual.ofDual y) hyx hxy)
        total := fun x y ↦ (hL.isLinearOrder i).total (OrderDual.ofDual y) (OrderDual.ofDual x) })
    (fun _ _ ↦ hL.le_iff)

/-- Reversing coordinates characterizes realizers on the order dual $P^{\mathrm{od}}$. -/
theorem isRealizer_dual_iff {P : Type*} [LE P] {ι : Type*} {L : ι → P → P → Prop} :
    IsRealizer (fun i (x y : Pᵒᵈ) ↦ L i (OrderDual.ofDual y) (OrderDual.ofDual x)) ↔
      IsRealizer L :=
  ⟨fun h ↦ h.dual, fun h ↦ h.dual⟩

/-- A relation $(P, \le)$ admits an $\iota$-indexed realizer if and only if its order dual
$P^{\mathrm{od}}$ admits an $\iota$-indexed realizer. -/
theorem exists_isRealizer_orderDual_iff {P : Type*} [LE P] {ι : Type*} :
    (∃ L : ι → Pᵒᵈ → Pᵒᵈ → Prop, IsRealizer L) ↔ ∃ L : ι → P → P → Prop, IsRealizer L :=
  ⟨fun ⟨_, hL⟩ ↦ ⟨_, hL.dual⟩, fun ⟨_, hL⟩ ↦ ⟨_, hL.dual⟩⟩

/-- Padding a finite realizer from `Fin d` to a larger index type `Fin d'`: if $P$ admits a
realizer indexed by `Fin d` and $d \le d'$ (with $1 \le d' \vee d = d'$), then $P$ admits a
realizer indexed by `Fin d'`. -/
theorem exists_isRealizer_of_le {P : Type*} [PartialOrder P] {d d' : ℕ}
    (hd : 1 ≤ d' ∨ d = d') (h : ∃ L : Fin d → P → P → Prop, IsRealizer L) (hle : d ≤ d') :
    ∃ L' : Fin d' → P → P → Prop, IsRealizer L' := by
  rcases hd with hd' | rfl
  · obtain ⟨L, hL⟩ := h
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · have hle_all : ∀ x y : P, x ≤ y := fun x y ↦ hL.le_iff.mpr fun i ↦ i.elim0
      have hlin : IsLinearOrder P (· ≤ ·) :=
        { refl := le_refl
          trans := fun _ _ _ ↦ le_trans
          antisymm := fun _ _ ↦ le_antisymm
          total := fun x y ↦ Or.inl (hle_all x y) }
      refine ⟨fun _ ↦ (· ≤ ·), IsRealizer.of_forall_isLinearOrder (fun _ ↦ hlin) ?_⟩
      exact fun _ _ ↦ ⟨fun hxy _ ↦ hxy, fun hxy ↦ hxy ⟨0, hd'⟩⟩
    · refine ⟨fun j ↦ if hj : (j : ℕ) < d then L ⟨j, hj⟩ else L ⟨0, hd0⟩, ?_⟩
      refine IsRealizer.of_forall_isLinearOrder (fun j ↦ ?_) (fun x y ↦ ?_)
      · split_ifs with hj
        · exact hL.isLinearOrder ⟨j, hj⟩
        · exact hL.isLinearOrder ⟨0, hd0⟩
      · refine ⟨fun hxy j ↦ ?_, fun hall ↦ hL.le_iff.mpr fun i ↦ ?_⟩
        · split_ifs with hj
          · exact hL.le_of_le ⟨j, hj⟩ hxy
          · exact hL.le_of_le ⟨0, hd0⟩ hxy
        · have hj := hall ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
          simpa only [i.isLt, ↓reduceDIte] using hj
  · exact h

/-- Single-pair extension relation on $(P, \le)$ for elements $a, b \in P$: $x \le' y$ holds if and
only if $x \le y$ or ($x \le b$ and $a \le y$). -/
def singlePairExtension {P : Type*} [LE P] (a b x y : P) : Prop :=
  x ≤ y ∨ (x ≤ b ∧ a ≤ y)

/-- Definitional unfolding of `Order.singlePairExtension`. -/
lemma singlePairExtension_def {P : Type*} [LE P] (a b x y : P) :
    singlePairExtension a b x y = (x ≤ y ∨ (x ≤ b ∧ a ≤ y)) := rfl

@[simp, grind =]
lemma singlePairExtension_iff {P : Type*} [LE P] {a b x y : P} :
    singlePairExtension a b x y ↔ x ≤ y ∨ (x ≤ b ∧ a ≤ y) := Iff.rfl

/-- `Order.singlePairExtension a b` extends the underlying relation $\le$ on $P$. -/
theorem le_singlePairExtension {P : Type*} [LE P] (a b : P) :
    ((· ≤ ·) : P → P → Prop) ≤ singlePairExtension a b :=
  fun _ _ hxy ↦ Or.inl hxy

/-- When $a \not\le b$ in a partial order $P$, `Order.singlePairExtension a b` is a partial order on
$P$. -/
theorem isPartialOrder_singlePairExtension {P : Type*} [PartialOrder P] {a b : P}
    (hab : ¬ a ≤ b) : IsPartialOrder P (singlePairExtension a b) where
  refl _ := Or.inl le_rfl
  trans x y z hxy hyz := by
    rcases hxy with hxy | ⟨hxb, hay⟩ <;> rcases hyz with hyz | ⟨hyb, haz⟩
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr ⟨hxy.trans hyb, haz⟩
    · exact Or.inr ⟨hxb, hay.trans hyz⟩
    · exact Or.inr ⟨hxb, haz⟩
  antisymm x y hxy hyx := by
    rcases hxy with hxy | ⟨hxb, hay⟩ <;> rcases hyx with hyx | ⟨hyb, hax⟩
    · exact le_antisymm hxy hyx
    · exact (hab (hax.trans (hxy.trans hyb))).elim
    · exact (hab (hay.trans (hyx.trans hxb))).elim
    · exact (hab (hay.trans hyb)).elim

/-- When $a \not\le b$ in a preorder $P$, `Order.singlePairExtension a b` places $b$ strictly below
$a$ ($b \le' a$ and $a \not\le' b$). -/
theorem singlePairExtension_swap {P : Type*} [Preorder P] {a b : P} (hab : ¬ a ≤ b) :
    singlePairExtension a b b a ∧ ¬ singlePairExtension a b a b := by
  refine ⟨Or.inr ⟨le_rfl, le_rfl⟩, ?_⟩
  rintro (h | ⟨h, _⟩) <;> exact hab h

/-- **Szpilrajn's linear extension theorem**: every partial order $(P, \le)$ admits at least one
linear extension. -/
theorem exists_linearExtension (P : Type*) [PartialOrder P] :
    ∃ L : P → P → Prop, IsLinearOrder P L ∧ (· ≤ ·) ≤ L :=
  extend_partialOrder ((· ≤ ·) : P → P → Prop)

/-- **Pair-reversing Szpilrajn extension**: whenever $a \not\le b$ in a partial order $P$, there
exists a linear extension $L$ of $(P, \le)$ placing $b$ strictly below $a$ ($L(b, a)$ and
$\neg L(a, b)$). -/
theorem exists_linearExtension_of_not_le {P : Type*} [PartialOrder P] {a b : P}
    (hab : ¬ a ≤ b) :
    ∃ L : P → P → Prop, IsLinearOrder P L ∧ (· ≤ ·) ≤ L ∧ L b a ∧ ¬ L a b := by
  have : IsPartialOrder P (singlePairExtension a b) := isPartialOrder_singlePairExtension hab
  obtain ⟨L, hlin, hle⟩ := extend_partialOrder (singlePairExtension a b)
  have hba : L b a := hle b a (singlePairExtension_swap hab).1
  refine ⟨L, hlin, (le_singlePairExtension a b).trans hle, hba, fun habL ↦ ?_⟩
  exact hab (le_of_eq (hlin.antisymm a b habL hba))

/-- **Dushnik–Miller canonical realizer**: for any partial order $P$, the family of all linear
extensions of $(P, \le)$ is a realizer of $P$. -/
theorem isRealizer_linearExtensions (P : Type*) [PartialOrder P] :
    IsRealizer (fun L : {L : P → P → Prop // IsLinearOrder P L ∧ (· ≤ ·) ≤ L} ↦ L.val) := by
  refine ⟨fun L ↦ L.property, fun x y ↦ ⟨fun hxy L ↦ L.property.2 x y hxy, fun hall ↦ ?_⟩⟩
  by_contra hxy
  obtain ⟨L, hlin, hle, _, hnot⟩ := exists_linearExtension_of_not_le hxy
  exact hnot (hall ⟨L, hlin, hle⟩)

end Realizer

/-! ### Chain-product embeddings and the Dushnik–Miller theorem -/

section ChainProductEmbedding

/-- Private one-field wrapper equipping a copy of $P$ with the linear order induced by a binary
relation $r$. -/
private structure RealizerChain {P : Type u} (_r : P → P → Prop) : Type u where
  ofVal ::
  val : P

@[instance_reducible]
private noncomputable def linearOrderRealizerChain {P : Type u} {r : P → P → Prop}
    (hr : IsLinearOrder P r) : LinearOrder (RealizerChain r) where
  le a b := r a.val b.val
  le_refl a := hr.refl a.val
  le_trans a b c := hr.trans a.val b.val c.val
  le_antisymm a b hab hba := by
    cases a
    cases b
    congr
    exact hr.antisymm _ _ hab hba
  le_total a b := hr.total a.val b.val
  toDecidableLE := Classical.decRel _

private lemma exists_isRealizer_of_orderEmbedding_pi {P : Type u} [PartialOrder P] {d : ℕ}
    {C : Fin d → Type v} [∀ i, LinearOrder (C i)] (f : P ↪o ∀ i, C i) :
    ∃ L : Fin d → P → P → Prop, IsRealizer L := by
  obtain ⟨s₀, hs₀, hle_s₀⟩ := extend_partialOrder ((· ≤ ·) : P → P → Prop)
  let L : Fin d → P → P → Prop := fun i x y ↦ f x i < f y i ∨ (f x i = f y i ∧ s₀ x y)
  refine ⟨L, IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_) (fun x y ↦ ?_)⟩
  · refine
      { refl := fun x ↦ Or.inr ⟨rfl, hs₀.refl x⟩
        trans := fun x y z hxy hyz ↦ ?_
        antisymm := fun x y hxy hyx ↦ ?_
        total := fun x y ↦ ?_ }
    · rcases hxy with hxy | ⟨hxy, hsxy⟩ <;> rcases hyz with hyz | ⟨hyz, hsyz⟩
      · exact Or.inl (lt_trans hxy hyz)
      · exact Or.inl (hyz ▸ hxy)
      · exact Or.inl (hxy.symm ▸ hyz)
      · exact Or.inr ⟨hxy.trans hyz, hs₀.trans x y z hsxy hsyz⟩
    · rcases hxy with hxy | ⟨hxy, hsxy⟩ <;> rcases hyx with hyx | ⟨hyx, hsyx⟩
      · exact absurd (lt_trans hxy hyx) (lt_irrefl _)
      · exact absurd (hyx ▸ hxy) (lt_irrefl _)
      · exact absurd (hxy ▸ hyx) (lt_irrefl _)
      · exact hs₀.antisymm x y hsxy hsyx
    · rcases lt_trichotomy (f x i) (f y i) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact (hs₀.total x y).imp (fun h ↦ Or.inr ⟨heq, h⟩) (fun h ↦ Or.inr ⟨heq.symm, h⟩)
      · exact Or.inr (Or.inl hgt)
  · refine ⟨fun hxy i ↦ ?_, fun hall ↦ f.le_iff_le.mp fun i ↦ ?_⟩
    · rcases lt_or_eq_of_le (f.monotone hxy i) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hle_s₀ x y hxy⟩
    · rcases hall i with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq

/-- A partial order $P$ in `Type u` admits a *chain-product embedding* of dimension $d$ if $P$
order-embeds into a product $\prod_{i < d} C_i$ of $d$ linear orders in `Type u`. -/
def HasChainProductEmbedding (P : Type u) [PartialOrder P] (d : ℕ) : Prop :=
  ∃ (C : Fin d → Type u) (_ : ∀ i, LinearOrder (C i)), Nonempty (P ↪o ∀ i, C i)

/-- Definitional unfolding of `Order.HasChainProductEmbedding`. -/
lemma hasChainProductEmbedding_def (P : Type u) [PartialOrder P] (d : ℕ) :
    HasChainProductEmbedding P d =
      ∃ (C : Fin d → Type u) (_ : ∀ i, LinearOrder (C i)), Nonempty (P ↪o ∀ i, C i) :=
  rfl

/-- Characterization of `Order.HasChainProductEmbedding` as existence of an order embedding into a
`Fin d`-indexed product of linear orders. -/
@[simp, grind =]
lemma hasChainProductEmbedding_iff {P : Type u} [PartialOrder P] {d : ℕ} :
    HasChainProductEmbedding P d ↔
      ∃ (C : Fin d → Type u) (_ : ∀ i, LinearOrder (C i)), Nonempty (P ↪o ∀ i, C i) :=
  Iff.rfl

/-- **Dushnik–Miller theorem**: a partial order $P$ admits a chain-product embedding into a product
of $d$ linear orders if and only if $P$ admits a Dushnik–Miller realizer indexed by `Fin d`. -/
theorem hasChainProductEmbedding_iff_exists_isRealizer {P : Type u} [PartialOrder P] {d : ℕ} :
    HasChainProductEmbedding P d ↔ ∃ L : Fin d → P → P → Prop, IsRealizer L := by
  refine ⟨fun ⟨C, hC, ⟨f⟩⟩ ↦ @exists_isRealizer_of_orderEmbedding_pi P _ d C hC f, fun ⟨L, hL⟩ ↦ ?_⟩
  refine ⟨fun i ↦ RealizerChain (L i), fun i ↦ linearOrderRealizerChain (hL.isLinearOrder i), ⟨?_⟩⟩
  exact
    { toFun := fun x i ↦ ⟨x⟩
      inj' := fun x y hxy ↦
        le_antisymm
          (hL.le_iff.mpr fun i ↦ by
            have hxy' : x = y := congrArg RealizerChain.val (congr_fun hxy i)
            exact hxy' ▸ (hL.isLinearOrder i).refl x)
          (hL.le_iff.mpr fun i ↦ by
            have hxy' : x = y := congrArg RealizerChain.val (congr_fun hxy i)
            exact hxy' ▸ (hL.isLinearOrder i).refl y)
      map_rel_iff' := hL.le_iff.symm }

/-- Upward monotonicity of chain-product embeddings in the number of coordinates $d$. -/
theorem HasChainProductEmbedding.mono {P : Type u} [PartialOrder P] {d d' : ℕ} (hle : d ≤ d')
    (h : HasChainProductEmbedding P d) : HasChainProductEmbedding P d' := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact h
  · exact hasChainProductEmbedding_iff_exists_isRealizer.mpr
      (exists_isRealizer_of_le (Or.inl (Nat.one_le_of_lt hlt))
        (hasChainProductEmbedding_iff_exists_isRealizer.mp h) hle)

private def piOrderEmbeddingULift {ι : Type*} {α : Type*} [LE α] :
    (ι → α) ↪o (∀ _ : ι, ULift.{v} α) where
  toFun g i := ULift.up (g i)
  inj' _ _ h := funext fun i ↦ ULift.up.inj (congr_fun h i)
  map_rel_iff' := Iff.rfl

/-- A finite partial order $P$ admits a chain-product embedding of dimension $d$ if and only if $P$
order-embeds into $\mathrm{Fin}\,d \to \mathbb{N}$ equipped with the coordinatewise order. -/
theorem hasChainProductEmbedding_iff_nonempty_orderEmbedding_nat
    {P : Type u} [PartialOrder P] [Finite P] {d : ℕ} :
    HasChainProductEmbedding P d ↔ Nonempty (P ↪o (Fin d → ℕ)) := by
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ ↦ ⟨fun _ ↦ ULift.{u} ℕ, fun _ ↦ inferInstance,
    ⟨f.trans piOrderEmbeddingULift⟩⟩⟩
  obtain ⟨L, hL⟩ := hasChainProductEmbedding_iff_exists_isRealizer.mp h
  have hfin : ∀ i : Fin d, Finite (RealizerChain (L i)) := fun _ ↦
    Finite.of_equiv P ⟨RealizerChain.ofVal, RealizerChain.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  have hembs : ∀ i : Fin d, Nonempty (@OrderEmbedding (RealizerChain (L i)) ℕ
      (linearOrderRealizerChain (hL.isLinearOrder i)).toLE instLENat) := fun i ↦
    @nonempty_orderEmbedding_of_finite_infinite (RealizerChain (L i))
      (linearOrderRealizerChain (hL.isLinearOrder i)) (hfin i) ℕ _ _
  let g := fun i ↦ (hembs i).some
  refine ⟨{
    toFun := fun x i ↦ g i ⟨x⟩
    inj' := fun x y hxy ↦
      le_antisymm
        (hL.le_iff.mpr fun i ↦ (g i).map_rel_iff.mp (le_of_eq (congr_fun hxy i)))
        (hL.le_iff.mpr fun i ↦ (g i).map_rel_iff.mp (le_of_eq (congr_fun hxy i).symm))
    map_rel_iff' := fun {x y} ↦
      (forall_congr' fun i ↦ (g i).map_rel_iff).trans hL.le_iff.symm }⟩

/-- Universe invariance of chain-product embeddings for finite partial orders: $P$ admits a
$d$-dimensional chain-product embedding in `Type u` if and only if it admits one in `Type v`. -/
theorem hasChainProductEmbedding_iff_univ {P : Type u} [PartialOrder P] [Finite P] {d : ℕ} :
    HasChainProductEmbedding P d ↔
      ∃ (C : Fin d → Type v) (_ : ∀ i, LinearOrder (C i)), Nonempty (P ↪o ∀ i, C i) := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, ⟨f⟩⟩ ↦ hasChainProductEmbedding_iff_exists_isRealizer.mpr
    (@exists_isRealizer_of_orderEmbedding_pi P _ d C hC f)⟩
  obtain ⟨f⟩ := hasChainProductEmbedding_iff_nonempty_orderEmbedding_nat.mp h
  exact ⟨fun _ ↦ ULift.{v} ℕ, fun _ ↦ inferInstance, ⟨f.trans piOrderEmbeddingULift⟩⟩

/-- **Principal-ideal indicator bound**: every finite partial order $P$ admits a chain-product
embedding of dimension $|P|$. -/
theorem hasChainProductEmbedding_natCard (P : Type u) [PartialOrder P] [Finite P] :
    HasChainProductEmbedding P (Nat.card P) := by
  classical
  have := Fintype.ofFinite P
  let e : P ≃ Fin (Nat.card P) :=
    (Fintype.equivFin P).trans (Equiv.cast (congrArg Fin Nat.card_eq_fintype_card.symm))
  refine hasChainProductEmbedding_iff_nonempty_orderEmbedding_nat.mpr ⟨?_⟩
  have hiff : ∀ {x y : P},
      (∀ i : Fin (Nat.card P),
        (if e.symm i ≤ x then (1 : ℕ) else 0) ≤ (if e.symm i ≤ y then 1 else 0)) ↔ x ≤ y := by
    intro x y
    refine ⟨fun h ↦ ?_, fun hxy i ↦ ?_⟩
    · have hx := h (e x)
      simp only [Equiv.symm_apply_apply, le_rfl, ↓reduceIte] at hx
      by_contra hxy
      simp only [hxy, ↓reduceIte] at hx
      exact Nat.not_succ_le_zero 0 hx
    · by_cases hi : e.symm i ≤ x
      · simp only [hi, hi.trans hxy, ↓reduceIte, le_rfl]
      · simp only [hi, ↓reduceIte, Nat.zero_le]
  exact
    { toFun := fun x i ↦ if e.symm i ≤ x then 1 else 0
      inj' := fun _ _ hxy ↦
        le_antisymm
          (hiff.mp fun i ↦ le_of_eq (congr_fun hxy i))
          (hiff.mp fun i ↦ le_of_eq (congr_fun hxy i).symm)
      map_rel_iff' := hiff }

/-- A partial order $P$ admits a $0$-dimensional chain-product embedding if and only if $P$ is a
subsingleton. -/
theorem hasChainProductEmbedding_zero_iff {P : Type u} [PartialOrder P] :
    HasChainProductEmbedding P 0 ↔ Subsingleton P := by
  rw [hasChainProductEmbedding_iff_exists_isRealizer]
  refine ⟨fun ⟨_, hL⟩ ↦ ⟨fun x y ↦
    le_antisymm (hL.le_iff.mpr fun i ↦ i.elim0) (hL.le_iff.mpr fun i ↦ i.elim0)⟩, fun hsub ↦ ?_⟩
  exact ⟨Fin.elim0, IsRealizer.of_forall_isLinearOrder (fun i ↦ i.elim0) fun x y ↦
    ⟨fun _ i ↦ i.elim0, fun _ ↦ le_of_eq (hsub.elim x y)⟩⟩

/-- A partial order $P$ admits a $1$-dimensional chain-product embedding if and only if its order
relation $\le$ is total. -/
theorem hasChainProductEmbedding_one_iff {P : Type u} [PartialOrder P] :
    HasChainProductEmbedding P 1 ↔ Std.Total (α := P) (· ≤ ·) := by
  rw [hasChainProductEmbedding_iff_exists_isRealizer]
  refine ⟨fun ⟨_, hL⟩ ↦ ⟨fun x y ↦ ?_⟩, fun htot ↦ ?_⟩
  · rcases (hL.isLinearOrder 0).total x y with hxy | hyx
    · exact Or.inl (hL.le_iff.mpr (Fin.forall_fin_one.mpr hxy))
    · exact Or.inr (hL.le_iff.mpr (Fin.forall_fin_one.mpr hyx))
  · have hlin : IsLinearOrder P (· ≤ ·) :=
      { refl := le_refl
        trans := fun _ _ _ ↦ le_trans
        antisymm := fun _ _ ↦ le_antisymm
        total := htot.total }
    exact ⟨fun _ ↦ (· ≤ ·), IsRealizer.of_forall_isLinearOrder (fun _ ↦ hlin) fun _ _ ↦
      ⟨fun hxy _ ↦ hxy, fun hxy ↦ hxy 0⟩⟩

end ChainProductEmbedding

/-! ### Finite poset dimension and extended order dimension -/

section Dimension

/-- The *Dushnik–Miller order dimension* $\dim(P) \in \mathbb{N}$ of a finite partial order $P$,
defined as the least natural number $d$ for which $P$ admits a $d$-dimensional chain-product
embedding. -/
noncomputable def posetDim (P : Type u) [PartialOrder P] [Finite P] : ℕ :=
  by classical exact Nat.find ⟨Nat.card P, hasChainProductEmbedding_natCard P⟩

/-- The *extended order dimension* $\dim(P) \in \mathbb{N}_\infty$ of an arbitrary partial order
$P$, defined as the infimum of all $d \in \mathbb{N}$ for which $P$ admits a $d$-dimensional
chain-product embedding (and $\top$ if no finite realizer exists). -/
noncomputable def orderDim (P : Type u) [PartialOrder P] : ℕ∞ :=
  ⨅ d : {d : ℕ // HasChainProductEmbedding P d}, (d.val : ℕ∞)

/-- Definitional unfolding of `Order.posetDim`. -/
lemma posetDim_def (P : Type u) [PartialOrder P] [Finite P] :
    posetDim P =
      @Nat.find (HasChainProductEmbedding P) (Classical.decPred _)
        ⟨Nat.card P, hasChainProductEmbedding_natCard P⟩ :=
  rfl

/-- Definitional unfolding of `Order.orderDim`. -/
lemma orderDim_def (P : Type u) [PartialOrder P] :
    orderDim P = ⨅ d : {d : ℕ // HasChainProductEmbedding P d}, (d.val : ℕ∞) :=
  rfl

/-- Every finite partial order $P$ admits a chain-product embedding of dimension `posetDim P`. -/
theorem hasChainProductEmbedding_posetDim (P : Type u) [PartialOrder P] [Finite P] :
    HasChainProductEmbedding P (posetDim P) := by
  classical
  exact Nat.find_spec ⟨Nat.card P, hasChainProductEmbedding_natCard P⟩

/-- Every finite partial order $P$ admits a Dushnik–Miller realizer indexed by `Fin (posetDim P)`.
-/
theorem exists_isRealizer_posetDim (P : Type u) [PartialOrder P] [Finite P] :
    ∃ L : Fin (posetDim P) → P → P → Prop, IsRealizer L :=
  hasChainProductEmbedding_iff_exists_isRealizer.mp (hasChainProductEmbedding_posetDim P)

/-- Upper-bound characterization of `Order.posetDim`: $\dim(P) \le d$ if and only if $P$ admits a
$d$-dimensional chain-product embedding. -/
theorem posetDim_le_iff {P : Type u} [PartialOrder P] [Finite P] {d : ℕ} :
    posetDim P ≤ d ↔ HasChainProductEmbedding P d := by
  refine ⟨fun hle ↦ (hasChainProductEmbedding_posetDim P).mono hle, fun hd ↦ ?_⟩
  classical
  exact Nat.find_min' ⟨Nat.card P, hasChainProductEmbedding_natCard P⟩ hd

/-- Realizer characterization of `Order.posetDim`: $\dim(P) \le d$ if and only if $P$ admits a
Dushnik–Miller realizer indexed by `Fin d`. -/
theorem posetDim_le_iff_exists_isRealizer {P : Type u} [PartialOrder P] [Finite P] {d : ℕ} :
    posetDim P ≤ d ↔ ∃ L : Fin d → P → P → Prop, IsRealizer L :=
  posetDim_le_iff.trans hasChainProductEmbedding_iff_exists_isRealizer

/-- Coordinate characterization of `Order.posetDim`: $\dim(P) \le d$ if and only if $P$
order-embeds into $\mathrm{Fin}\,d \to \mathbb{N}$. -/
theorem posetDim_le_iff_nonempty_orderEmbedding_nat
    {P : Type u} [PartialOrder P] [Finite P] {d : ℕ} :
    posetDim P ≤ d ↔ Nonempty (P ↪o (Fin d → ℕ)) :=
  posetDim_le_iff.trans hasChainProductEmbedding_iff_nonempty_orderEmbedding_nat

/-- Strict lower-bound characterization of `Order.posetDim`: $d < \dim(P)$ if and only if $P$ has
no $d$-dimensional chain-product embedding. -/
theorem lt_posetDim_iff {P : Type u} [PartialOrder P] [Finite P] {d : ℕ} :
    d < posetDim P ↔ ¬ HasChainProductEmbedding P d :=
  not_le.symm.trans posetDim_le_iff.not

/-- The order dimension of any finite partial order $P$ is at most $|P|$. -/
theorem posetDim_le_natCard (P : Type u) [PartialOrder P] [Finite P] :
    posetDim P ≤ Nat.card P :=
  posetDim_le_iff.mpr (hasChainProductEmbedding_natCard P)

/-- Upper-bound characterization of `Order.orderDim` at finite thresholds: $\dim(P) \le d$ in
$\mathbb{N}_\infty$ if and only if $P$ admits a $d$-dimensional chain-product embedding. -/
theorem orderDim_le_coe_iff {P : Type u} [PartialOrder P] {d : ℕ} :
    orderDim P ≤ d ↔ HasChainProductEmbedding P d := by
  refine ⟨fun hle ↦ ?_, fun hd ↦
    iInf_le (fun k : {k : ℕ // HasChainProductEmbedding P k} ↦ (k.val : ℕ∞)) ⟨d, hd⟩⟩
  have hlt : (⨅ k : {k : ℕ // HasChainProductEmbedding P k}, (k.val : ℕ∞)) < ((d + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self d))
  obtain ⟨k, hkd⟩ := iInf_lt_iff.mp hlt
  exact k.property.mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hkd))

/-- Realizer characterization of `Order.orderDim` at finite thresholds: $\dim(P) \le d$ in
$\mathbb{N}_\infty$ if and only if $P$ admits a realizer indexed by `Fin d`. -/
theorem orderDim_le_coe_iff_exists_isRealizer {P : Type u} [PartialOrder P] {d : ℕ} :
    orderDim P ≤ d ↔ ∃ L : Fin d → P → P → Prop, IsRealizer L :=
  orderDim_le_coe_iff.trans hasChainProductEmbedding_iff_exists_isRealizer

/-- The extended order dimension of a partial order $P$ is finite ($\dim(P) < \top$) if and only if
$P$ admits a finite-dimensional chain-product embedding. -/
theorem orderDim_lt_top_iff {P : Type u} [PartialOrder P] :
    orderDim P < ⊤ ↔ ∃ d : ℕ, HasChainProductEmbedding P d :=
  (ENat.iInf_natCast_lt_top (f := fun d : {d : ℕ // HasChainProductEmbedding P d} ↦ d.val)).trans
    nonempty_subtype

/-- On a finite partial order $P$, the finite dimension `posetDim P` coerced to $\mathbb{N}_\infty$
agrees with `orderDim P`. -/
theorem coe_posetDim_eq_orderDim (P : Type u) [PartialOrder P] [Finite P] :
    (posetDim P : ℕ∞) = orderDim P :=
  le_antisymm
    (le_iInf fun d ↦ Nat.cast_le.mpr (posetDim_le_iff.mpr d.property))
    (orderDim_le_coe_iff.mpr (hasChainProductEmbedding_posetDim P))

end Dimension

/-! ### Low-dimension characterizations -/

section LowDimension

/-- A finite partial order has dimension $0$ if and only if it is a subsingleton (at most one
element). -/
@[simp, grind =]
theorem posetDim_eq_zero_iff {P : Type*} [PartialOrder P] [Finite P] :
    posetDim P = 0 ↔ Subsingleton P :=
  Nat.le_zero.symm.trans (posetDim_le_iff.trans hasChainProductEmbedding_zero_iff)

/-- Every subsingleton partial order has order dimension $0$. -/
theorem posetDim_of_subsingleton (P : Type*) [PartialOrder P] [Subsingleton P] :
    posetDim P = 0 :=
  posetDim_eq_zero_iff.mpr inferInstance

/-- A finite partial order has positive order dimension if and only if it has at least two distinct
elements (`Nontrivial P`). -/
@[simp, grind =]
theorem posetDim_pos_iff {P : Type*} [PartialOrder P] [Finite P] :
    0 < posetDim P ↔ Nontrivial P :=
  Nat.pos_iff_ne_zero.trans (posetDim_eq_zero_iff.not.trans not_subsingleton_iff_nontrivial)

/-- A finite partial order has dimension at most $1$ if and only if its order relation is total (a
chain). -/
theorem posetDim_le_one_iff {P : Type*} [PartialOrder P] [Finite P] :
    posetDim P ≤ 1 ↔ Std.Total (α := P) (· ≤ ·) :=
  posetDim_le_iff.trans hasChainProductEmbedding_one_iff

/-- A finite partial order has dimension $1$ if and only if it is a nontrivial chain. -/
theorem posetDim_eq_one_iff {P : Type*} [PartialOrder P] [Finite P] :
    posetDim P = 1 ↔ Nontrivial P ∧ Std.Total (α := P) (· ≤ ·) := by
  rw [le_antisymm_iff, and_comm, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, posetDim_pos_iff,
    posetDim_le_one_iff]

/-- Every finite nontrivial linear order has order dimension $1$. -/
theorem posetDim_of_linearOrder (P : Type*) [LinearOrder P] [Finite P] [Nontrivial P] :
    posetDim P = 1 :=
  posetDim_eq_one_iff.mpr ⟨‹_›, inferInstance⟩

/-- A finite partial order has order dimension at least $2$ if and only if it contains a pair of
incomparable elements. -/
theorem two_le_posetDim_iff {P : Type*} [PartialOrder P] [Finite P] :
    2 ≤ posetDim P ↔ ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x := by
  have hnotle : 2 ≤ posetDim P ↔ ¬ posetDim P ≤ 1 := by omega
  rw [hnotle, posetDim_le_one_iff]
  refine ⟨fun hnot ↦ ?_, fun ⟨x, y, hxy, hyx⟩ htot ↦ (htot.total x y).elim hxy hyx⟩
  by_contra! htot
  exact hnot ⟨fun x y ↦ or_iff_not_imp_left.mpr (htot x y)⟩

/-- An arbitrary partial order has extended dimension $0$ if and only if it is a subsingleton. -/
@[simp, grind =]
theorem orderDim_eq_zero_iff {P : Type*} [PartialOrder P] :
    orderDim P = 0 ↔ Subsingleton P := by
  rw [← nonpos_iff_eq_zero]
  exact (orderDim_le_coe_iff (d := 0)).trans hasChainProductEmbedding_zero_iff

/-- Every subsingleton partial order has extended order dimension $0$. -/
theorem orderDim_of_subsingleton (P : Type*) [PartialOrder P] [Subsingleton P] :
    orderDim P = 0 :=
  orderDim_eq_zero_iff.mpr inferInstance

/-- An arbitrary partial order has positive extended order dimension if and only if it has at least
two distinct elements (`Nontrivial P`). -/
@[simp, grind =]
theorem orderDim_pos_iff {P : Type*} [PartialOrder P] :
    0 < orderDim P ↔ Nontrivial P :=
  pos_iff_ne_zero.trans (orderDim_eq_zero_iff.not.trans not_subsingleton_iff_nontrivial)

/-- An arbitrary partial order has extended dimension at most $1$ if and only if its order relation
is total. -/
theorem orderDim_le_one_iff {P : Type*} [PartialOrder P] :
    orderDim P ≤ 1 ↔ Std.Total (α := P) (· ≤ ·) :=
  (orderDim_le_coe_iff (d := 1)).trans hasChainProductEmbedding_one_iff

/-- An arbitrary partial order has extended dimension $1$ if and only if it is a nontrivial chain.
-/
theorem orderDim_eq_one_iff {P : Type*} [PartialOrder P] :
    orderDim P = 1 ↔ Nontrivial P ∧ Std.Total (α := P) (· ≤ ·) := by
  refine ⟨fun h ↦ ?_, fun ⟨hnt, htot⟩ ↦ ?_⟩
  · have hle : orderDim P ≤ 1 := le_of_eq h
    have hne : orderDim P ≠ 0 := by rw [h]; exact one_ne_zero
    exact ⟨not_subsingleton_iff_nontrivial.mp (mt orderDim_eq_zero_iff.mpr hne),
      orderDim_le_one_iff.mp hle⟩
  · refine le_antisymm (orderDim_le_one_iff.mpr htot) ?_
    have hne : orderDim P ≠ 0 :=
      mt orderDim_eq_zero_iff.mp (not_subsingleton_iff_nontrivial.mpr hnt)
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)

/-- Every nontrivial linear order (finite or infinite) has extended order dimension $1$. -/
theorem orderDim_of_linearOrder (P : Type*) [LinearOrder P] [Nontrivial P] :
    orderDim P = 1 :=
  orderDim_eq_one_iff.mpr ⟨‹_›, inferInstance⟩

/-- An arbitrary partial order has extended order dimension at least $2$ if and only if it contains
a pair of incomparable elements. -/
theorem two_le_orderDim_iff {P : Type*} [PartialOrder P] :
    2 ≤ orderDim P ↔ ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x := by
  have hnotle : 2 ≤ orderDim P ↔ ¬ orderDim P ≤ 1 := by
    cases orderDim P with
    | top => exact iff_of_true le_top (not_le_of_gt (WithTop.coe_lt_top 1))
    | coe n => norm_cast; omega
  rw [hnotle, orderDim_le_one_iff]
  refine ⟨fun hnot ↦ ?_, fun ⟨x, y, hxy, hyx⟩ htot ↦ (htot.total x y).elim hxy hyx⟩
  by_contra! htot
  exact hnot ⟨fun x y ↦ or_iff_not_imp_left.mpr (htot x y)⟩

end LowDimension

/-! ### Functoriality and order duality -/

section Functoriality

/-- Pulling back along an order embedding $f : P \hookrightarrow_o Q$ (across arbitrary universes)
preserves $d$-dimensional chain-product embeddings. -/
theorem _root_.OrderEmbedding.hasChainProductEmbedding {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) {d : ℕ}
    (hQ : HasChainProductEmbedding Q d) : HasChainProductEmbedding P d := by
  obtain ⟨_, hL⟩ := hasChainProductEmbedding_iff_exists_isRealizer.mp hQ
  exact hasChainProductEmbedding_iff_exists_isRealizer.mpr ⟨_, hL.comap f⟩

/-- Order-isomorphic partial orders admit $d$-dimensional chain-product embeddings simultaneously.
-/
theorem _root_.OrderIso.hasChainProductEmbedding_iff {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) {d : ℕ} :
    HasChainProductEmbedding P d ↔ HasChainProductEmbedding Q d :=
  ⟨e.symm.toOrderEmbedding.hasChainProductEmbedding, e.toOrderEmbedding.hasChainProductEmbedding⟩

/-- Monotonicity of finite poset dimension under order embeddings: if $P \hookrightarrow_o Q$, then
$\dim(P) \le \dim(Q)$. -/
theorem _root_.OrderEmbedding.posetDim_le {P : Type*} {Q : Type*}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] (f : P ↪o Q) :
    posetDim P ≤ posetDim Q :=
  posetDim_le_iff.mpr (f.hasChainProductEmbedding (hasChainProductEmbedding_posetDim Q))

/-- Order-isomorphic finite partial orders have equal order dimension. -/
theorem _root_.OrderIso.posetDim_eq {P : Type*} {Q : Type*}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] (e : P ≃o Q) :
    posetDim P = posetDim Q :=
  le_antisymm e.toOrderEmbedding.posetDim_le e.symm.toOrderEmbedding.posetDim_le

/-- Monotonicity of extended order dimension under order embeddings: if $P \hookrightarrow_o Q$,
then $\dim(P) \le \dim(Q)$ in $\mathbb{N}_\infty$. -/
theorem _root_.OrderEmbedding.orderDim_le {P : Type*} {Q : Type*}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) :
    orderDim P ≤ orderDim Q :=
  le_iInf fun d ↦ orderDim_le_coe_iff.mpr (f.hasChainProductEmbedding d.property)

/-- Order-isomorphic partial orders have equal extended order dimension. -/
theorem _root_.OrderIso.orderDim_eq {P : Type*} {Q : Type*}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    orderDim P = orderDim Q :=
  le_antisymm e.toOrderEmbedding.orderDim_le e.symm.toOrderEmbedding.orderDim_le

/-- A partial order $P$ admits a $d$-dimensional chain-product embedding if and only if its order
dual $P^{\mathrm{od}}$ does. -/
theorem hasChainProductEmbedding_orderDual_iff {P : Type u} [PartialOrder P] {d : ℕ} :
    HasChainProductEmbedding Pᵒᵈ d ↔ HasChainProductEmbedding P d :=
  hasChainProductEmbedding_iff_exists_isRealizer.trans
    (exists_isRealizer_orderDual_iff.trans hasChainProductEmbedding_iff_exists_isRealizer.symm)

/-- Finite poset dimension is invariant under passing to the order dual $P^{\mathrm{od}}$. -/
@[simp]
theorem posetDim_orderDual (P : Type*) [PartialOrder P] [Finite P] :
    posetDim Pᵒᵈ = posetDim P :=
  le_antisymm
    (posetDim_le_iff.mpr (hasChainProductEmbedding_orderDual_iff.mpr
      (hasChainProductEmbedding_posetDim P)))
    (posetDim_le_iff.mpr (hasChainProductEmbedding_orderDual_iff.mp
      (hasChainProductEmbedding_posetDim Pᵒᵈ)))

/-- Extended order dimension is invariant under passing to the order dual $P^{\mathrm{od}}$. -/
@[simp]
theorem orderDim_orderDual (P : Type*) [PartialOrder P] :
    orderDim Pᵒᵈ = orderDim P :=
  le_antisymm
    (le_iInf fun d ↦ orderDim_le_coe_iff.mpr
      (hasChainProductEmbedding_orderDual_iff.mpr d.property))
    (le_iInf fun d ↦ orderDim_le_coe_iff.mpr
      (hasChainProductEmbedding_orderDual_iff.mp d.property))

end Functoriality

/-! ### Compactness theorem for order dimension -/

section Compactness

/-- **Compactness theorem for order dimension** (threshold form): an arbitrary partial order $P$
satisfies $\dim(P) \le d$ if and only if every finite induced subposet $s \subseteq P$ satisfies
$\dim(s) \le d$. -/
theorem orderDim_le_coe_iff_forall_finset {P : Type u} [PartialOrder P] {d : ℕ} :
    orderDim P ≤ d ↔ ∀ s : Finset P, posetDim s ≤ d := by
  refine ⟨fun h s ↦ ?_, fun hs ↦ ?_⟩
  · exact Nat.cast_le.mp ((coe_posetDim_eq_orderDim s).trans_le
      ((OrderEmbedding.subtype (· ∈ s)).orderDim_le.trans h))
  · classical
    let K : Finset P → Set (Fin d → P → P → Bool) :=
      fun s ↦ {ω | IsRealizer (fun i (x y : s) ↦ ω i x.val y.val = true)}
    have hK_closed : ∀ s : Finset P, IsClosed (K s) := fun s ↦ by
      let res : (Fin d → P → P → Bool) → (Fin d → s → s → Bool) :=
        fun ω i x y ↦ ω i x.val y.val
      have hcont : Continuous res :=
        continuous_pi fun i ↦ continuous_pi fun x ↦ continuous_pi fun y ↦
          (continuous_apply y.val).comp ((continuous_apply x.val).comp (continuous_apply i))
      exact (isClosed_discrete {τ : Fin d → s → s → Bool |
        IsRealizer (fun i x y ↦ τ i x y = true)}).preimage hcont
    have hK_nonempty : ∀ s : Finset P, (K s).Nonempty := fun s ↦ by
      obtain ⟨L, hL⟩ := posetDim_le_iff_exists_isRealizer.mp (hs s)
      let ω : Fin d → P → P → Bool :=
        fun i x y ↦ if hx : x ∈ s then if hy : y ∈ s then decide (L i ⟨x, hx⟩ ⟨y, hy⟩)
          else false else false
      have heq : (fun i (x y : s) ↦ ω i x.val y.val = true) = L := by
        ext i x y
        simp only [ω, x.property, y.property, ↓reduceDIte, decide_eq_true_eq]
      refine ⟨ω, ?_⟩
      change IsRealizer (fun i (x y : s) ↦ ω i x.val y.val = true)
      rw [heq]
      exact hL
    have hK_anti : ∀ ⦃s t : Finset P⦄, s ⊆ t → K t ⊆ K s := fun _ _ hst _ hω ↦
      hω.comap
        { toFun := fun x ↦ ⟨x.val, hst x.property⟩
          inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := Iff.rfl }
    have hinter : (Set.univ ∩ ⋂ s : Finset P, K s).Nonempty := by
      refine isCompact_univ.inter_iInter_nonempty K hK_closed fun u ↦ ?_
      let S : Finset P := u.biUnion id
      obtain ⟨ω, hω⟩ := hK_nonempty S
      exact ⟨ω, Set.mem_univ ω, Set.mem_iInter₂.mpr fun s hsu ↦
        hK_anti (Finset.subset_biUnion_of_mem id hsu) hω⟩
    obtain ⟨ω, -, hω⟩ := hinter
    have hmem : ∀ s : Finset P, ω ∈ K s := Set.mem_iInter.mp hω
    refine orderDim_le_coe_iff_exists_isRealizer.mpr ⟨fun i x y ↦ ω i x y = true, ?_⟩
    refine IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_) (fun x y ↦ ?_)
    · refine
        { refl := fun x ↦ ((hmem {x}).isLinearOrder i).refl ⟨x, Finset.mem_singleton_self x⟩
          trans := fun x y z hxy hyz ↦
            ((hmem {x, y, z}).isLinearOrder i).trans
              ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩ hxy hyz
          antisymm := fun x y hxy hyx ↦ congrArg Subtype.val <|
            ((hmem {x, y}).isLinearOrder i).antisymm ⟨x, by simp⟩ ⟨y, by simp⟩ hxy hyx
          total := fun x y ↦
            ((hmem {x, y}).isLinearOrder i).total ⟨x, by simp⟩ ⟨y, by simp⟩ }
    · exact ((hmem {x, y}).le_iff (x := ⟨x, by simp⟩) (y := ⟨y, by simp⟩))

/-- Compactness characterization of $d$-dimensional chain-product embeddings in terms of finite
induced subposets. -/
theorem hasChainProductEmbedding_iff_forall_finset {P : Type u} [PartialOrder P] {d : ℕ} :
    HasChainProductEmbedding P d ↔ ∀ s : Finset P, posetDim s ≤ d :=
  orderDim_le_coe_iff.symm.trans orderDim_le_coe_iff_forall_finset

/-- **Compactness theorem for order dimension** (supremum form): the extended order dimension of any
partial order $P$ equals the supremum in $\mathbb{N}_\infty$ of the dimensions of its finite induced
subposets. -/
theorem orderDim_eq_iSup_finset (P : Type u) [PartialOrder P] :
    orderDim P = ⨆ s : Finset P, (posetDim s : ℕ∞) := by
  refine le_antisymm ?_ (iSup_le fun s ↦
    (coe_posetDim_eq_orderDim s).trans_le (OrderEmbedding.subtype (· ∈ s)).orderDim_le)
  rcases eq_top_or_lt_top (⨆ s : Finset P, (posetDim s : ℕ∞)) with htop | hlt
  · rw [htop]
    exact le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hd]
    refine orderDim_le_coe_iff_forall_finset.mpr fun s ↦ (Nat.cast_le (α := ℕ∞)).mp ?_
    rw [hd]
    exact le_iSup (fun t : Finset P ↦ (posetDim t : ℕ∞)) s

end Compactness

/-! ### Concrete dimension benchmarks -/

section Benchmarks

/-- The $1$-element chain `Fin 1` has order dimension $0$. -/
theorem posetDim_fin_one : posetDim (Fin 1) = 0 :=
  posetDim_of_subsingleton (Fin 1)

/-- The $2$-element chain `Fin 2` has order dimension $1$. -/
theorem posetDim_fin_two : posetDim (Fin 2) = 1 :=
  posetDim_of_linearOrder (Fin 2)

/-- The $2$-element Boolean chain `Bool` has order dimension $1$. -/
theorem posetDim_bool : posetDim Bool = 1 :=
  posetDim_of_linearOrder Bool

/-- The $2$-element antichain `PUnit ⊕ PUnit` (equipped with the disjoint-sum partial order) has
order dimension $2$. -/
theorem posetDim_sum_punit : posetDim (PUnit ⊕ PUnit) = 2 :=
  le_antisymm
    (le_trans (posetDim_le_natCard (PUnit ⊕ PUnit)) (by simp))
    (two_le_posetDim_iff.mpr ⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit,
      Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩)

/-- The infinite chain $\mathbb{N}$ has extended order dimension $1$. -/
theorem orderDim_nat : orderDim ℕ = 1 :=
  orderDim_of_linearOrder ℕ

end Benchmarks

end Order
