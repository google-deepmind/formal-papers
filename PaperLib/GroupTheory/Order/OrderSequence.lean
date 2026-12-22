module

public import PaperLib.GroupTheory.Order.OrderType
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Multiset.Sort

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.List.Sort

/-!
# Order Sequences, Order Domination, and Hall's Marriage Criterion

This module develops the sorted element-order sequence $\mathrm{os}(G)$ of a finite group $G$,
compares groups of equal order via weak domination ($\mathrm{os}(G) \ge \mathrm{os}(H)$
entrywise) and strong domination (existence of a bijection $f : G \to H$ with
$\mathrm{ord}(f(g)) \mid \mathrm{ord}(g)$ for all $g \in G$), establishes divisibility-count
obstructions and Hall's marriage equivalence for strong domination, proves unique commuting
coprime-order factorization in arbitrary groups, and records explicit separation witnesses on
$\mathbb{Z}/4\mathbb{Z}$ and $(\mathbb{Z}/2\mathbb{Z})^2$.

## Main declarations

- **Order sequence of a finite group**:
  - `Group.orderSequence`, `Group.orderSequence_def`, `Group.length_orderSequence`,
    `Group.pairwise_orderSequence`, `Group.count_orderSequence`,
    `Group.orderSequence_eq_iff_orderType_eq`, `MulEquiv.orderSequence_eq`.
- **Weak and strong domination**:
  - `Group.osDominates`, `Group.osDominates_def`, `Group.osDominates_iff_getElem`,
    `Group.osDominates_refl`, `Group.osDominates_trans`,
    `Group.orderSequence_eq_of_osDominates_of_osDominates`.
  - `Group.osStronglyDominates`, `Group.osStronglyDominates_def`,
    `Group.osStronglyDominates_refl`, `Group.osStronglyDominates_trans`.
- **Obstructions and Hall's marriage criterion**:
  - `Group.osStronglyDominates.osDominates`,
    `Group.not_osStronglyDominates_of_not_osDominates`,
    `Group.not_osStronglyDominates_of_orderMultipleCount_lt`,
    `Group.osStronglyDominates_iff_hall`.
- **Coprime-order commuting factorization**:
  - `Group.existsUnique_mul_of_orderOf_eq_mul_of_coprime`.
- **Concrete witnesses**:
  - `Group.osStronglyDominates_zmod_four_prod_zmod_two`,
    `Group.not_osDominates_prod_zmod_two_zmod_four`.

## References

* Mihai-Silviu Lazorec, *On the strong domination relation of order sequences for some group
  extensions*, arXiv:2610.24950 (2026) (source licensed under CC BY 4.0).
-/

private lemma list_forall₂_iff_getElem {α β : Type*} {r : α → β → Prop}
    {l₁ : List α} {l₂ : List β} :
    List.Forall₂ r l₁ l₂ ↔
      l₁.length = l₂.length ∧
        ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), r l₁[i] l₂[i] := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.forall₂_cons, List.length_cons, Nat.succ.injEq, ih]
      refine ⟨fun ⟨hab, hlen, hget⟩ ↦ ⟨hlen, fun i h₁ h₂ ↦ ?_⟩,
        fun ⟨hlen, hget⟩ ↦ ⟨hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hlen,
          fun i h₁ h₂ ↦ hget (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)⟩⟩
      cases i with
      | zero => exact hab
      | succ k => exact hget k (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

/-! ### 1. Order Sequence of a Finite Group -/

namespace Group

section OrderSequence

variable (G : Type*) [Group G] [Finite G]

/-- The order sequence $\mathrm{os}(G)$ of a finite group $G$: the nondecreasing list of
element orders $\mathrm{ord}(g)$ as $g$ ranges over $G$. -/
@[expose]
public noncomputable def orderSequence : List ℕ :=
  let _ := Fintype.ofFinite G
  Multiset.sort (Finset.univ.val.map (orderOf : G → ℕ)) (· ≤ ·)

/-- Definitional expansion of `Group.orderSequence`. -/
public theorem orderSequence_def :
    orderSequence G =
      let _ := Fintype.ofFinite G
      Multiset.sort (Finset.univ.val.map (orderOf : G → ℕ)) (· ≤ ·) := rfl

/-- The length of the order sequence of a finite group $G$ equals $|G|$. -/
@[simp]
public theorem length_orderSequence : (orderSequence G).length = Nat.card G := by
  let _ := Fintype.ofFinite G
  rw [orderSequence_def, Multiset.length_sort, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Nat.card_eq_fintype_card]

/-- The order sequence of a finite group is sorted in nondecreasing order (`· ≤ ·`). -/
public theorem pairwise_orderSequence : (orderSequence G).Pairwise (· ≤ ·) := by
  let _ := Fintype.ofFinite G
  rw [orderSequence_def]
  exact Multiset.pairwise_sort _ (· ≤ ·)

/-- The multiplicity of $d$ in the order sequence of a finite group $G$ equals the order type
$o_G(d) = |\Omega_d(G)|$. -/
@[simp]
public theorem count_orderSequence (d : ℕ) :
    (orderSequence G).count d = Monoid.orderType G d := by
  classical
  let _ := Fintype.ofFinite G
  rw [orderSequence_def, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_map]
  have hfilt : (Multiset.filter (fun g : G ↦ d = orderOf g) Finset.univ.val).card =
      (Finset.univ.filter fun g : G ↦ orderOf g = d).card := by
    rw [← Finset.filter_val]
    exact congrArg Finset.card (Finset.filter_congr fun g _ ↦ eq_comm)
  rw [hfilt, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, Monoid.orderType_def]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
    fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩, fun _ ↦ rfl, fun _ ↦
        rfl⟩

/-- Two finite groups have the same order sequence if and only if they have the same order type
function. -/
public theorem orderSequence_eq_iff_orderType_eq {H : Type*} [Group H] [Finite H] :
    orderSequence G = orderSequence H ↔ ∀ d : ℕ, Monoid.orderType G d = Monoid.orderType H d := by
  refine ⟨fun h d ↦ ?_, fun h ↦ ?_⟩
  · rw [← count_orderSequence G d, ← count_orderSequence H d, h]
  · have hperm : List.Perm (orderSequence G) (orderSequence H) :=
      List.perm_iff_count.mpr fun d ↦ by rw [count_orderSequence, count_orderSequence, h d]
    exact hperm.eq_of_pairwise' (pairwise_orderSequence G) (pairwise_orderSequence H)

end OrderSequence

end Group

namespace MulEquiv

/-- Multiplicative isomorphisms preserve the order sequence of finite groups. -/
public theorem orderSequence_eq {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) :
    Group.orderSequence G = Group.orderSequence H :=
  (Group.orderSequence_eq_iff_orderType_eq G).mpr fun d ↦ e.orderType_eq d

end MulEquiv

/-! ### 2. Domination and Strong Domination of Order Sequences -/

namespace Group

section Domination

/-- Weak domination of order sequences: $G$ dominates $H$ if $|G| = |H|$ and $\mathrm{os}(G)$
dominates $\mathrm{os}(H)$ entrywise ($\mathrm{os}(G)_i \ge \mathrm{os}(H)_i$ for all $i$). -/
@[expose]
public def osDominates (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] : Prop :=
  Nat.card G = Nat.card H ∧ List.Forall₂ (· ≥ ·) (orderSequence G) (orderSequence H)

/-- Definitional expansion of `Group.osDominates`. -/
public theorem osDominates_def (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] :
    osDominates G H ↔
      Nat.card G = Nat.card H ∧ List.Forall₂ (· ≥ ·) (orderSequence G) (orderSequence H) :=
  Iff.rfl

/-- Entrywise index characterization of weak order-sequence domination. -/
public theorem osDominates_iff_getElem (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] :
    osDominates G H ↔
      Nat.card G = Nat.card H ∧
        ∀ (i : ℕ) (hiG : i < (orderSequence G).length) (hiH : i < (orderSequence H).length),
          (orderSequence H)[i]'hiH ≤ (orderSequence G)[i]'hiG := by
  rw [osDominates_def, list_forall₂_iff_getElem]
  refine ⟨fun ⟨hc, _, h⟩ ↦ ⟨hc, h⟩, fun ⟨hc, h⟩ ↦ ⟨hc, ?_, h⟩⟩
  rw [length_orderSequence, length_orderSequence]
  exact hc

/-- Weak order-sequence domination is reflexive. -/
public theorem osDominates_refl (G : Type*) [Group G] [Finite G] : osDominates G G := by
  rw [osDominates_iff_getElem]
  exact ⟨rfl, fun _ _ _ ↦ le_rfl⟩

/-- Weak order-sequence domination is transitive. -/
public theorem osDominates_trans {G H K : Type*} [Group G] [Group H] [Group K]
    [Finite G] [Finite H] [Finite K] (hGH : osDominates G H) (hHK : osDominates H K) :
    osDominates G K := by
  rw [osDominates_iff_getElem] at hGH hHK ⊢
  refine ⟨hGH.1.trans hHK.1, fun i hiG hiK ↦ ?_⟩
  have hiH : i < (orderSequence H).length := by
    rw [length_orderSequence, ← hGH.1, ← length_orderSequence]
    exact hiG
  exact (hHK.2 i hiH hiK).trans (hGH.2 i hiG hiH)

/-- Mutual weak domination implies equality of order sequences. -/
public theorem orderSequence_eq_of_osDominates_of_osDominates {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hGH : osDominates G H) (hHG : osDominates H G) :
    orderSequence G = orderSequence H := by
  rw [osDominates_iff_getElem] at hGH hHG
  refine List.ext_getElem ?_ fun i hiG hiH ↦ le_antisymm (hHG.2 i hiH hiG) (hGH.2 i hiG hiH)
  rw [length_orderSequence, length_orderSequence, hGH.1]

/-- Strong domination of order sequences: $G$ strongly dominates $H$ if there exists a bijection
$f : G \simeq H$ such that $\mathrm{ord}(f(g)) \mid \mathrm{ord}(g)$ for every $g \in G$. -/
@[expose]
public def osStronglyDominates (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ f : G ≃ H, ∀ g : G, orderOf (f g) ∣ orderOf g

/-- Definitional expansion of `Group.osStronglyDominates`. -/
public theorem osStronglyDominates_def (G H : Type*) [Group G] [Group H] :
    osStronglyDominates G H ↔ ∃ f : G ≃ H, ∀ g : G, orderOf (f g) ∣ orderOf g :=
  Iff.rfl

/-- Strong order-sequence domination is reflexive. -/
public theorem osStronglyDominates_refl (G : Type*) [Group G] : osStronglyDominates G G :=
  ⟨Equiv.refl G, fun _ ↦ dvd_rfl⟩

/-- Strong order-sequence domination is transitive. -/
public theorem osStronglyDominates_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (hGH : osStronglyDominates G H) (hHK : osStronglyDominates H K) :
    osStronglyDominates G K := by
  obtain ⟨f, hf⟩ := hGH
  obtain ⟨e, he⟩ := hHK
  exact ⟨f.trans e, fun g ↦ (he (f g)).trans (hf g)⟩

end Domination

/-! ### 3. Obstructions and Hall's Marriage Theorem Equivalence -/

section ObstructionsAndHall

private lemma orderedInsert_eq_cons_of_pairwise {a : ℕ} {l : List ℕ}
    (hp : (a :: l).Pairwise (· ≤ ·)) : l.orderedInsert (· ≤ ·) a = a :: l := by
  cases l with
  | nil => exact List.orderedInsert_nil (· ≤ ·) a
  | cons b bs =>
    rw [List.orderedInsert_cons, ite_eq_left (List.rel_of_pairwise_cons hp List.mem_cons_self)]

private lemma orderedInsert_forall₂_le {l₁ l₂ : List ℕ}
    (hs₁ : l₁.Pairwise (· ≤ ·)) (hs₂ : l₂.Pairwise (· ≤ ·))
    (h : List.Forall₂ (· ≤ ·) l₁ l₂) {a b : ℕ} (hab : a ≤ b) :
    List.Forall₂ (· ≤ ·) (l₁.orderedInsert (· ≤ ·) a) (l₂.orderedInsert (· ≤ ·) b) := by
  induction h generalizing a b with
  | nil =>
    rw [List.orderedInsert_nil, List.orderedInsert_nil]
    exact List.Forall₂.cons hab .nil
  | @cons x y xs ys hxy hrest ih =>
    simp only [List.orderedInsert_cons]
    by_cases hax : a ≤ x
    · rw [ite_eq_left hax]
      by_cases hby : b ≤ y
      · rw [ite_eq_left hby]
        exact List.Forall₂.cons hab (List.Forall₂.cons hxy hrest)
      · rw [ite_eq_right hby]
        have hcons : xs.orderedInsert (· ≤ ·) x = x :: xs := orderedInsert_eq_cons_of_pairwise hs₁
        exact List.Forall₂.cons (le_trans hax hxy)
          (hcons ▸ ih hs₁.of_cons hs₂.of_cons (by omega))
    · rw [ite_eq_right hax]
      by_cases hby : b ≤ y
      · rw [ite_eq_left hby]
        have hcons : ys.orderedInsert (· ≤ ·) y = y :: ys := orderedInsert_eq_cons_of_pairwise hs₂
        exact List.Forall₂.cons (by omega)
          (hcons ▸ ih hs₁.of_cons hs₂.of_cons (by omega))
      · rw [ite_eq_right hby]
        exact List.Forall₂.cons hxy (ih hs₁.of_cons hs₂.of_cons hab)

private lemma insertionSort_map_forall₂_le {α : Type*} (u v : α → ℕ) (l : List α)
    (h : ∀ x ∈ l, v x ≤ u x) :
    List.Forall₂ (· ≤ ·) ((l.map v).insertionSort (· ≤ ·)) ((l.map u).insertionSort (· ≤ ·)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.insertionSort_cons]
    exact orderedInsert_forall₂_le
      (List.pairwise_insertionSort (· ≤ ·) _)
      (List.pairwise_insertionSort (· ≤ ·) _)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)) (h x List.mem_cons_self)

private lemma multiset_sort_map_forall₂_le {α : Type*} (u v : α → ℕ) (s : Multiset α)
    (h : ∀ x ∈ s, v x ≤ u x) :
    List.Forall₂ (· ≤ ·) (Multiset.sort (s.map v) (· ≤ ·)) (Multiset.sort (s.map u) (· ≤ ·)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s _ =>
    revert h
    refine Quot.inductionOn s fun l hl ↦ ?_
    change List.Forall₂ (· ≤ ·)
      (Multiset.sort (Multiset.ofList ((a :: l).map v)) (· ≤ ·))
      (Multiset.sort (Multiset.ofList ((a :: l).map u)) (· ≤ ·))
    simp only [Multiset.coe_sort, List.mergeSort_eq_insertionSort]
    exact insertionSort_map_forall₂_le u v (a :: l) fun x hx ↦ hl x (Multiset.mem_coe.mpr hx)

/-- Strong domination implies weak domination of order sequences. -/
public theorem osStronglyDominates.osDominates {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (h : osStronglyDominates G H) : osDominates G H := by
  obtain ⟨f, hf⟩ := h
  refine ⟨Nat.card_congr f, ?_⟩
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have huniv : (Finset.univ : Finset H).val = (Finset.univ : Finset G).val.map f := by
    have hmap : (Finset.univ : Finset G).map f.toEmbedding = Finset.univ :=
      Finset.map_univ_equiv f
    exact congrArg Finset.val hmap.symm
  have hle : List.Forall₂ (· ≤ ·) (orderSequence H) (orderSequence G) := by
    rw [orderSequence_def, orderSequence_def, huniv, Multiset.map_map]
    exact multiset_sort_map_forall₂_le orderOf (fun g ↦ orderOf (f g)) _ fun g _ ↦
      Nat.le_of_dvd (orderOf_pos g) (hf g)
  rw [list_forall₂_iff_getElem] at hle ⊢
  obtain ⟨hlen, hget⟩ := hle
  exact ⟨hlen.symm, fun i hiG hiH ↦ hget i hiH hiG⟩

/-- Failure of weak order-sequence domination obstructs strong domination. -/
public theorem not_osStronglyDominates_of_not_osDominates {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hnot : ¬ osDominates G H) : ¬ osStronglyDominates G H :=
  fun h ↦ hnot h.osDominates

private lemma natCard_add_natCard_not {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x : α // p x} + Nat.card {x : α // ¬ p x} = Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_filter_add_card_filter_not p

/-- If $G$ and $H$ are finite groups of the same order and $H$ has strictly more elements of
order divisible by $d$ than $G$, then $G$ cannot strongly dominate $H$. -/
public theorem not_osStronglyDominates_of_orderMultipleCount_lt {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcard : Nat.card G = Nat.card H) {d : ℕ}
    (hlt : Nat.card {x : G // d ∣ orderOf x} < Nat.card {x : H // d ∣ orderOf x}) :
    ¬ osStronglyDominates G H := by
  classical
  rintro ⟨f, hf⟩
  let φ : {x : G // ¬ d ∣ orderOf x} → {y : H // ¬ d ∣ orderOf y} :=
    fun x ↦ ⟨f x.val, fun hdvd ↦ x.property (hdvd.trans (hf x.val))⟩
  have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦
    Subtype.ext (f.injective (congrArg Subtype.val h))
  have hle_not : Nat.card {x : G // ¬ d ∣ orderOf x} ≤ Nat.card {y : H // ¬ d ∣ orderOf y} := by
    let _ := Fintype.ofFinite {x : G // ¬ d ∣ orderOf x}
    let _ := Fintype.ofFinite {y : H // ¬ d ∣ orderOf y}
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective φ hφ_inj
  have hsumG := natCard_add_natCard_not (fun x : G ↦ d ∣ orderOf x)
  have hsumH := natCard_add_natCard_not (fun y : H ↦ d ∣ orderOf y)
  omega

/-- Hall's marriage criterion for strong domination: for finite groups $G$ and $H$ with
$|G| = |H|$, $G$ strongly dominates $H$ if and only if every subset $X \subseteq H$ satisfies
$|X| \le |\{g \in G \mid \exists x \in X,\; \mathrm{ord}(x) \mid \mathrm{ord}(g)\}|$. -/
public theorem osStronglyDominates_iff_hall {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcard : Nat.card G = Nat.card H) :
    osStronglyDominates G H ↔
      ∀ X : Set H, Nat.card X ≤ Nat.card {g : G | ∃ x ∈ X, orderOf x ∣ orderOf g} := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  let t : H → Finset G := fun y ↦ Finset.univ.filter fun g : G ↦ orderOf y ∣ orderOf g
  have hset_eq : ∀ s : Finset H,
      ((s.biUnion t : Finset G) : Set G) =
        {g : G | ∃ x ∈ (s : Set H), orderOf x ∣ orderOf g} := fun s ↦ by
    ext g
    simp [t]
  have hhall :
      (∀ X : Set H, Nat.card X ≤ Nat.card {g : G | ∃ x ∈ X, orderOf x ∣ orderOf g}) ↔
        ∀ s : Finset H, s.card ≤ (s.biUnion t).card := by
    refine ⟨fun hX s ↦ ?_, fun hs X ↦ ?_⟩
    · have h1 := hX (s : Set H)
      rw [← hset_eq s, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Set.ncard_coe_finset] at h1
      exact h1
    · have hfin : X.Finite := Set.toFinite X
      have h1 := hs hfin.toFinset
      have hcoe : (hfin.toFinset : Set H) = X := hfin.coe_toFinset
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Set.ncard_coe_finset,
        ← Nat.card_coe_set_eq, hset_eq, hcoe] at h1
      exact h1
  rw [hhall, Finset.all_card_le_biUnion_card_iff_exists_injective t]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hex ↦ ?_⟩
  · refine ⟨f.symm, f.symm.injective, fun y ↦ ?_⟩
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [Equiv.apply_symm_apply] using hf (f.symm y)
  · obtain ⟨φ, hφ_inj, hφ_mem⟩ := hex
    have hcard_fin : Fintype.card H = Fintype.card G := by
      simpa only [Nat.card_eq_fintype_card] using hcard.symm
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_fin⟩
    let f : G ≃ H := (Equiv.ofBijective φ hφ_bij).symm
    refine ⟨f, fun g ↦ ?_⟩
    have hmem := hφ_mem (f g)
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hfg : φ (f g) = g := (Equiv.ofBijective φ hφ_bij).apply_symm_apply g
    rwa [hfg] at hmem

end ObstructionsAndHall

/-! ### 4. Coprime-Order Commuting Factorization -/

section CoprimeFactorization

/-- Unique commuting coprime-order factorization: if $\gcd(m, n) = 1$ and $\mathrm{ord}(g) = m n$
in a group $G$, then there exists a unique pair $(x, y) \in G \times G$ such that $g = x y$,
$x$ and $y$ commute, $\mathrm{ord}(x) = m$, and $\mathrm{ord}(y) = n$. -/
public theorem existsUnique_mul_of_orderOf_eq_mul_of_coprime {G : Type*} [Group G] {m n : ℕ}
    (hcop : Nat.Coprime m n) {g : G} (hg : orderOf g = m * n) :
    ∃! p : G × G, g = p.1 * p.2 ∧ Commute p.1 p.2 ∧ orderOf p.1 = m ∧ orderOf p.2 = n := by
  let u : ℤ := Nat.gcdA m n
  let v : ℤ := Nat.gcdB m n
  have hbez : (1 : ℤ) = (m : ℤ) * u + (n : ℤ) * v := by
    have h0 := Nat.gcd_eq_gcd_ab m n
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h0
  let x : G := g ^ ((n : ℤ) * v)
  let y : G := g ^ ((m : ℤ) * u)
  have hmul : g = x * y := by
    dsimp only [x, y]
    rw [← zpow_add, add_comm, ← hbez, zpow_one]
  have hcomm : Commute x y := Commute.zpow_zpow_self g _ _
  have hcop_mv : Nat.Coprime m v.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpm hpv ↦ ?_
    have hpm' : (p : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hpm
    have hpv' : (p : ℤ) ∣ v := Int.ofNat_dvd_left.mpr hpv
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [hbez]
      exact dvd_add (dvd_mul_of_dvd_left hpm' u) (dvd_mul_of_dvd_right hpv' (n : ℤ))
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)
  have hcop_nu : Nat.Coprime n u.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpn hpu ↦ ?_
    have hpn' : (p : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hpn
    have hpu' : (p : ℤ) ∣ u := Int.ofNat_dvd_left.mpr hpu
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [hbez]
      exact dvd_add (dvd_mul_of_dvd_right hpu' (m : ℤ)) (dvd_mul_of_dvd_left hpn' v)
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)
  have hord_x : orderOf x = m := by
    by_cases hnv0 : (n : ℤ) * v = 0
    · have hmu1 : (m : ℤ) * u = 1 := by linarith
      have hm1 : m = 1 := by
        have hdvd : (m : ℤ) ∣ 1 := ⟨u, hmu1.symm⟩
        exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)
      simp [x, hnv0, hm1]
    · have hn0 : n ≠ 0 := fun h0 ↦ hnv0 (by simp [h0])
      dsimp only [x]
      rw [orderOf_zpow' g hnv0, hg, Int.natAbs_mul, Int.natAbs_natCast, mul_comm m n,
        Nat.gcd_mul_left, hcop_mv.gcd_eq_one, mul_one,
        Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hn0)]
  have hord_y : orderOf y = n := by
    by_cases hmu0 : (m : ℤ) * u = 0
    · have hnv1 : (n : ℤ) * v = 1 := by linarith
      have hn1 : n = 1 := by
        have hdvd : (n : ℤ) ∣ 1 := ⟨v, hnv1.symm⟩
        exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)
      simp [y, hmu0, hn1]
    · have hm0 : m ≠ 0 := fun h0 ↦ hmu0 (by simp [h0])
      dsimp only [y]
      rw [orderOf_zpow' g hmu0, hg, Int.natAbs_mul, Int.natAbs_natCast,
        Nat.gcd_mul_left, hcop_nu.gcd_eq_one, mul_one,
        Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm0)]
  refine ⟨(x, y), ⟨hmul, hcomm, hord_x, hord_y⟩, fun ⟨x', y'⟩ ⟨hmul', hcomm', hx', hy'⟩ ↦ ?_⟩
  have hxp : x = x' := by
    have hz : g ^ ((n : ℤ) * v) = x' ^ ((n : ℤ) * v) * y' ^ ((n : ℤ) * v) := by
      rw [hmul', hcomm'.mul_zpow]
    have hy1 : y' ^ ((n : ℤ) * v) = 1 := by
      rw [zpow_mul, zpow_natCast, ← hy', pow_orderOf_eq_one, one_zpow]
    have hx1 : x' ^ ((n : ℤ) * v) = x' := by
      have hnv : (n : ℤ) * v = 1 - (m : ℤ) * u := by linarith
      rw [hnv, zpow_sub, zpow_one, zpow_mul, zpow_natCast, ← hx', pow_orderOf_eq_one, one_zpow,
        inv_one, mul_one]
    dsimp only [x]
    rw [hz, hy1, hx1, mul_one]
  refine Prod.ext hxp.symm ?_
  apply mul_left_cancel (a := x')
  rw [← hmul', hmul, hxp]

end CoprimeFactorization

/-! ### 5. Concrete Benchmark Witnesses -/

section Witnesses

private def zmodFourEquivKlein : Multiplicative (ZMod 4) ≃ Multiplicative (ZMod 2 × ZMod 2) where
  toFun x :=
    let a := Multiplicative.toAdd x
    Multiplicative.ofAdd
      (if a = 0 then (0, 0) else if a = 1 then (1, 0) else if a = 2 then (0, 1) else (1, 1))
  invFun y :=
    let b := Multiplicative.toAdd y
    Multiplicative.ofAdd
      (if b = (0, 0) then 0 else if b = (1, 0) then 1 else if b = (0, 1) then 2 else 3)
  left_inv := by
    have h : ∀ a : ZMod 4,
        (if (if a = 0 then ((0, 0) : ZMod 2 × ZMod 2)
          else if a = 1 then (1, 0) else if a = 2 then (0, 1) else (1, 1)) = (0, 0)
        then (0 : ZMod 4)
        else if (if a = 0 then ((0, 0) : ZMod 2 × ZMod 2)
          else if a = 1 then (1, 0) else if a = 2 then (0, 1) else (1, 1)) = (1, 0) then 1
        else if (if a = 0 then ((0, 0) : ZMod 2 × ZMod 2)
          else if a = 1 then (1, 0) else if a = 2 then (0, 1) else (1, 1)) = (0, 1) then 2
        else 3) = a := by decide
    intro x
    exact Multiplicative.toAdd.injective (h (Multiplicative.toAdd x))
  right_inv := by
    have h : ∀ b : ZMod 2 × ZMod 2,
        (let a : ZMod 4 := if b = (0, 0) then 0 else if b = (1, 0) then 1
          else if b = (0, 1) then 2 else 3
         if a = 0 then ((0, 0) : ZMod 2 × ZMod 2)
         else if a = 1 then (1, 0) else if a = 2 then (0, 1) else (1, 1)) = b := by decide
    intro y
    exact Multiplicative.toAdd.injective (h (Multiplicative.toAdd y))

/-- The cyclic group of order $4$ strongly dominates the Klein four-group
$(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$. -/
theorem osStronglyDominates_zmod_four_prod_zmod_two :
    osStronglyDominates (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2 × ZMod 2)) := by
  refine ⟨zmodFourEquivKlein, fun g ↦ ?_⟩
  have h0 : orderOf (zmodFourEquivKlein (Multiplicative.ofAdd (0 : ZMod 4))) ∣
      orderOf (Multiplicative.ofAdd (0 : ZMod 4)) := by
    simp [zmodFourEquivKlein]
  have h1 : orderOf (zmodFourEquivKlein (Multiplicative.ofAdd (1 : ZMod 4))) ∣
      orderOf (Multiplicative.ofAdd (1 : ZMod 4)) := by
    have ha : orderOf (zmodFourEquivKlein (Multiplicative.ofAdd (1 : ZMod 4))) = 2 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact by decide
    have hb : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact by decide
    rw [ha, hb]; norm_num
  have h2 : orderOf (zmodFourEquivKlein (Multiplicative.ofAdd (2 : ZMod 4))) ∣
      orderOf (Multiplicative.ofAdd (2 : ZMod 4)) := by
    have ha : orderOf (zmodFourEquivKlein (Multiplicative.ofAdd (2 : ZMod 4))) = 2 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact by decide
    have hb : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact by decide
    rw [ha, hb]
  have h3 : orderOf (zmodFourEquivKlein (Multiplicative.ofAdd (3 : ZMod 4))) ∣
      orderOf (Multiplicative.ofAdd (3 : ZMod 4)) := by
    have ha : orderOf (zmodFourEquivKlein (Multiplicative.ofAdd (3 : ZMod 4))) = 2 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact by decide
    have hb : orderOf (Multiplicative.ofAdd (3 : ZMod 4)) = 4 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact by decide
    rw [ha, hb]; norm_num
  have hall : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hall (Multiplicative.toAdd g) with ha | ha | ha | ha <;>
    rw [← ofAdd_toAdd g, ha] <;> assumption

/-- The Klein four-group $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ does not
weakly dominate the cyclic group of order $4$. -/
theorem not_osDominates_prod_zmod_two_zmod_four :
    ¬ osDominates (Multiplicative (ZMod 2 × ZMod 2)) (Multiplicative (ZMod 4)) := by
  intro hdom
  rw [osDominates_iff_getElem] at hdom
  have hlenK : (orderSequence (Multiplicative (ZMod 2 × ZMod 2))).length = 4 := by
    rw [length_orderSequence, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hlenC : (orderSequence (Multiplicative (ZMod 4))).length = 4 := by
    rw [length_orderSequence, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hle3 : (orderSequence (Multiplicative (ZMod 4)))[3] ≤
      (orderSequence (Multiplicative (ZMod 2 × ZMod 2)))[3] :=
    hdom.2 3 (by omega) (by omega)
  have hK_bound : ∀ x ∈ orderSequence (Multiplicative (ZMod 2 × ZMod 2)), x ≤ 2 := by
    let _ := Fintype.ofFinite (Multiplicative (ZMod 2 × ZMod 2))
    intro x hx
    rw [orderSequence_def, Multiset.mem_sort, Multiset.mem_map] at hx
    obtain ⟨g, _, rfl⟩ := hx
    have hpow_all : ∀ b : ZMod 2 × ZMod 2, (Multiplicative.ofAdd b) ^ 2 = 1 := by decide
    have hpow : g ^ 2 = 1 := by
      rw [← ofAdd_toAdd g]
      exact hpow_all _
    exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hpow)
  have hK3 : (orderSequence (Multiplicative (ZMod 2 × ZMod 2)))[3] ≤ 2 :=
    hK_bound _ (List.getElem_mem _)
  have hC_mem : 4 ∈ orderSequence (Multiplicative (ZMod 4)) := by
    let _ := Fintype.ofFinite (Multiplicative (ZMod 4))
    rw [orderSequence_def, Multiset.mem_sort, Multiset.mem_map]
    refine ⟨Multiplicative.ofAdd (1 : ZMod 4), Finset.mem_univ _, ?_⟩
    rw [orderOf_eq_iff (by norm_num)]
    exact by decide
  obtain ⟨i, hi, hCi⟩ := List.mem_iff_getElem.mp hC_mem
  have hC_le3 : (orderSequence (Multiplicative (ZMod 4)))[i] ≤
      (orderSequence (Multiplicative (ZMod 4)))[3] := by
    rcases Nat.lt_or_eq_of_le (show i ≤ 3 by omega) with hlt | rfl
    · exact List.pairwise_iff_getElem.mp (pairwise_orderSequence (Multiplicative (ZMod 4)))
        i 3 (by omega) (by omega) hlt
    · exact le_rfl
  omega

end Witnesses

end Group
