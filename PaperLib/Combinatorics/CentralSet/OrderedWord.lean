module

public import PaperLib.Combinatorics.Ramsey.CombinatoriallyRich
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.PNat.Basic

/-!
# Block-Ordered Products, Additive Sums, and Block Combinatorial Words

Develops the elementwise strict block order `Finset.BlockLt` on finsets in a linear order or
preorder, the increasing ordered product `Semigroup.orderedProd` in an arbitrary semigroup, its
additive counterpart `AddSemigroup.orderedAddProd`, and block-substituted combinatorial words
`Semigroup.blockWord`.

## Main declarations

- `Finset.BlockLt`, `Finset.blockLt_def`, `Finset.blockLt_iff`, `Finset.blockLt_singleton`,
  `Finset.blockLt_iff_max'_lt_min'`, `Finset.BlockLt.disjoint`, `Finset.BlockLt.trans`,
  `Finset.BlockLt.mono`: elementwise strict block order on finsets.
- `Semigroup.prod_sort_coe_ne_one`, `Semigroup.orderedProd`, `Semigroup.orderedProd_def`,
  `Semigroup.coe_orderedProd`, `Semigroup.orderedProd_singleton`,
  `Semigroup.orderedProd_union_of_blockLt`, `Semigroup.orderedProd_congr`,
  `Semigroup.map_orderedProd`, `Semigroup.orderedProd_eq_prod`, `Semigroup.orderedProd_map`,
  `Semigroup.orderedProd_univ_fin_pnat_one`, `Semigroup.orderedProd_univ_fin_succ_right`:
  increasing ordered products in arbitrary semigroups.
- `AddSemigroup.orderedAddProd`, `AddSemigroup.orderedAddProd_def`,
  `AddSemigroup.orderedAddProd_singleton`, `AddSemigroup.orderedAddProd_union_of_blockLt`,
  `AddSemigroup.orderedAddProd_eq_nonemptyAddSum`, `AddSemigroup.orderedAddProd_eq_sum`,
  `AddSemigroup.orderedAddProd_congr`, `AddSemigroup.orderedAddProd_map`,
  `AddSemigroup.map_orderedAddProd`: increasing ordered sums in additive semigroups.
- `Semigroup.blockWord`, `Semigroup.blockWord_def`, `Semigroup.blockWord_zero`,
  `Semigroup.blockWord_succ`, `Semigroup.blockWord_eq_combWord_singleton`,
  `Semigroup.blockWord_congr`, `Semigroup.map_blockWord`, `Semigroup.mul_blockWord`,
  `Semigroup.blockWord_mul`: block-substituted combinatorial words.
-/

@[expose] public section

/-! ### 1. Block Ordering on Finsets -/

namespace Finset

section BlockLt

/-- Elementwise strict order `A.BlockLt B`: every $a \in A$ and $b \in B$ satisfies $a < b$. -/
def BlockLt {α : Type*} [LT α] (A B : Finset α) : Prop := ∀ a ∈ A, ∀ b ∈ B, a < b

/-- Definitional unfolding of `Finset.BlockLt`. -/
theorem blockLt_def {α : Type*} [LT α] (A B : Finset α) :
    A.BlockLt B = (∀ a ∈ A, ∀ b ∈ B, a < b) := rfl

/-- Unfolding equivalence for `Finset.BlockLt`. -/
@[simp, grind =] theorem blockLt_iff {α : Type*} [LT α] {A B : Finset α} :
    A.BlockLt B ↔ ∀ a ∈ A, ∀ b ∈ B, a < b := Iff.rfl

/-- Singleton specialization of `Finset.BlockLt`. -/
@[simp 1100] theorem blockLt_singleton {α : Type*} [LT α] {a b : α} :
    ({a} : Finset α).BlockLt {b} ↔ a < b := by simp only [blockLt_iff, mem_singleton, forall_eq]

/-- For nonempty finsets in a linear order, `A.BlockLt B` iff `A.max' hA < B.min' hB`. -/
theorem blockLt_iff_max'_lt_min' {α : Type*} [LinearOrder α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) : A.BlockLt B ↔ A.max' hA < B.min' hB :=
  ⟨fun h ↦ h _ (A.max'_mem hA) _ (B.min'_mem hB),
   fun h _ ha _ hb ↦ lt_of_le_of_lt (A.le_max' _ ha) (lt_of_lt_of_le h (B.min'_le _ hb))⟩

/-- Two finsets satisfying `A.BlockLt B` in a preorder are disjoint. -/
theorem BlockLt.disjoint {α : Type*} [Preorder α] {A B : Finset α} (h : A.BlockLt B) :
    Disjoint A B := disjoint_left.mpr fun a haA haB ↦ lt_irrefl a (h a haA a haB)

/-- Transitivity of `Finset.BlockLt` across a nonempty middle finset `B`. -/
theorem BlockLt.trans {α : Type*} [Preorder α] {A B C : Finset α} (hB : B.Nonempty)
    (hAB : A.BlockLt B) (hBC : B.BlockLt C) : A.BlockLt C :=
  let ⟨b, hb⟩ := hB; fun a ha c hc ↦ lt_trans (hAB a ha b hb) (hBC b hb c hc)

/-- Contravariant monotonicity of `Finset.BlockLt` under subsets. -/
theorem BlockLt.mono {α : Type*} [LT α] {A A' B B' : Finset α} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h : A.BlockLt B) : A'.BlockLt B' := fun _ ha _ hb ↦ h _ (hA ha) _ (hB hb)

open scoped List in
private lemma sort_union_of_blockLt {α : Type*} [LinearOrder α] [DecidableEq α]
    {H₁ H₂ : Finset α} (hlt : H₁.BlockLt H₂) :
    (H₁ ∪ H₂).sort (· ≤ ·) = H₁.sort (· ≤ ·) ++ H₂.sort (· ≤ ·) :=
  have hperm : (H₁ ∪ H₂).sort (· ≤ ·) ~ H₁.sort (· ≤ ·) ++ H₂.sort (· ≤ ·) := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, ← Multiset.coe_add, Finset.sort_eq, Finset.sort_eq,
      ← Finset.disjUnion_eq_union H₁ H₂ hlt.disjoint, Finset.disjUnion_val]
  hperm.eq_of_pairwise' ((H₁ ∪ H₂).pairwise_sort (· ≤ ·))
    (List.pairwise_append.mpr ⟨H₁.pairwise_sort (· ≤ ·), H₂.pairwise_sort (· ≤ ·), fun _ ha _ hb ↦
      le_of_lt (hlt _ ((H₁.mem_sort _).mp ha) _ ((H₂.mem_sort _).mp hb))⟩)

end BlockLt

end Finset

/-! ### 2. Ordered Block Products and Block Combinatorial Words -/

namespace Semigroup

section OrderedProd

private lemma list_prod_coe_ne_one {S α : Type*} [Semigroup S] (f : α → S) :
    ∀ {l : List α}, l ≠ [] → (l.map (fun a ↦ (WithOne.coe (f a) : WithOne S))).prod ≠ 1
  | [], h => absurd rfl h | [a], _ => by simp
  | a :: b :: t, _ => by
    obtain ⟨y, hy⟩ := WithOne.ne_one_iff_exists.mp (list_prod_coe_ne_one f (List.cons_ne_nil b t))
    rw [List.map_cons, List.prod_cons, ← hy, ← WithOne.coe_mul]; exact WithOne.coe_ne_one

/-- Nonemptiness of the sorted list of a nonempty finset ensures its `WithOne.coe` list product
is not `1`. -/
theorem prod_sort_coe_ne_one {S α : Type*} [Semigroup S] [LinearOrder α] (f : α → S)
    {H : Finset α} (hH : H.Nonempty) :
    (((H.sort (· ≤ ·)).map (fun a ↦ (WithOne.coe (f a) : WithOne S))).prod) ≠ 1 :=
  list_prod_coe_ne_one f (List.ne_nil_of_mem ((H.mem_sort _).mpr hH.choose_spec))

/-- Ordered product $\prod_{a \in H}^{<} f(a)$ over a nonempty finset $H$ in a linear order,
evaluated in increasing order inside `[Semigroup S]`. -/
def orderedProd {S α : Type*} [Semigroup S] [LinearOrder α] (f : α → S) (H : Finset α)
    (hH : H.Nonempty) : S := WithOne.unone (prod_sort_coe_ne_one f hH)

/-- Definitional unfolding of `Semigroup.orderedProd`. -/
theorem orderedProd_def {S α : Type*} [Semigroup S] [LinearOrder α] (f : α → S) (H : Finset α)
    (hH : H.Nonempty) : orderedProd f H hH = WithOne.unone (prod_sort_coe_ne_one f hH) := rfl

/-- Embedding `Semigroup.orderedProd` into `WithOne S` recovers the sorted list product. -/
theorem coe_orderedProd {S α : Type*} [Semigroup S] [LinearOrder α] (f : α → S) (H : Finset α)
    (hH : H.Nonempty) : WithOne.coe (orderedProd f H hH) =
      ((H.sort (· ≤ ·)).map (fun a ↦ (WithOne.coe (f a) : WithOne S))).prod := WithOne.coe_unone _

private lemma orderedProd_eq_of_prod_eq {S α : Type*} [Semigroup S] [LinearOrder α] {f : α → S}
    {H : Finset α} {hH : H.Nonempty} {x : S}
    (h : ((H.sort (· ≤ ·)).map (fun a ↦ (WithOne.coe (f a) : WithOne S))).prod = WithOne.coe x) :
    orderedProd f H hH = x := WithOne.coe_injective ((coe_orderedProd f H hH).trans h)

/-- Evaluation of `Semigroup.orderedProd` on a singleton finset `{a}`. -/
@[simp, grind =] theorem orderedProd_singleton {S α : Type*} [Semigroup S] [LinearOrder α]
    (f : α → S) (a : α) (hH : ({a} : Finset α).Nonempty) : orderedProd f {a} hH = f a :=
  orderedProd_eq_of_prod_eq (by simp)

/-- Multiplicativity of `Semigroup.orderedProd` over block-ordered unions `H₁ ∪ H₂`. -/
theorem orderedProd_union_of_blockLt {S α : Type*} [Semigroup S] [LinearOrder α] [DecidableEq α]
    (f : α → S) {H₁ H₂ : Finset α} (hH₁ : H₁.Nonempty) (hH₂ : H₂.Nonempty)
    (hU : (H₁ ∪ H₂).Nonempty) (hlt : H₁.BlockLt H₂) :
    orderedProd f (H₁ ∪ H₂) hU = orderedProd f H₁ hH₁ * orderedProd f H₂ hH₂ := by
  apply orderedProd_eq_of_prod_eq; rw [Finset.sort_union_of_blockLt hlt, List.map_append,
    List.prod_append, ← coe_orderedProd f H₁ hH₁, ← coe_orderedProd f H₂ hH₂, ← WithOne.coe_mul]

/-- Congruence for `Semigroup.orderedProd` under finset equality and pointwise equality on `H₂`.
-/
theorem orderedProd_congr {S α : Type*} [Semigroup S] [LinearOrder α] {f g : α → S}
    {H₁ H₂ : Finset α} {hH₁ : H₁.Nonempty} {hH₂ : H₂.Nonempty} (hH : H₁ = H₂)
    (hfg : ∀ a ∈ H₂, f a = g a) : orderedProd f H₁ hH₁ = orderedProd g H₂ hH₂ := by
  subst hH; apply WithOne.coe_injective; rw [coe_orderedProd, coe_orderedProd]; congr 1
  exact List.map_congr_left fun a ha ↦ congrArg WithOne.coe (hfg a ((H₁.mem_sort _).mp ha))

private lemma list_prod_coe_map {S T α : Type*} [Semigroup S] [Semigroup T] (φ : S →ₙ* T)
    (f : α → S) : ∀ {l : List α} (hl : l ≠ []),
      WithOne.coe (φ (WithOne.unone (list_prod_coe_ne_one f hl))) =
        (l.map (fun a ↦ (WithOne.coe (φ (f a)) : WithOne T))).prod
  | [], h => absurd rfl h | [a], _ => by simp
  | a :: b :: t, _ => by
    have hcons : WithOne.unone (list_prod_coe_ne_one f (List.cons_ne_nil a (b :: t))) =
        f a * WithOne.unone (list_prod_coe_ne_one f (List.cons_ne_nil b t)) :=
      WithOne.coe_injective (by simp [WithOne.coe_unone])
    rw [hcons, map_mul, WithOne.coe_mul, list_prod_coe_map φ f (List.cons_ne_nil b t)]
    conv_rhs => rw [List.map_cons, List.prod_cons]

/-- Semigroup homomorphisms preserve `Semigroup.orderedProd`. -/
theorem map_orderedProd {S T α : Type*} [Semigroup S] [Semigroup T] [LinearOrder α]
    (φ : S →ₙ* T) (f : α → S) (H : Finset α) (hH : H.Nonempty) :
    φ (orderedProd f H hH) = orderedProd (fun a ↦ φ (f a)) H hH :=
  WithOne.coe_injective <| (congrArg WithOne.coe rfl).trans <| by
    rw [coe_orderedProd]
    exact list_prod_coe_map φ f (List.ne_nil_of_mem ((H.mem_sort _).mpr hH.choose_spec))

private lemma list_prod_coe_eq_coe_list_prod {M α : Type*} [Monoid M] (f : α → M) :
    ∀ {l : List α}, l ≠ [] →
      (l.map (fun a ↦ (WithOne.coe (f a) : WithOne M))).prod = WithOne.coe (l.map f).prod
  | [], h => absurd rfl h | [a], _ => by simp
  | a :: b :: t, _ => by
    rw [List.map_cons, List.prod_cons, list_prod_coe_eq_coe_list_prod f (List.cons_ne_nil b t),
      ← WithOne.coe_mul]; conv_rhs => rw [List.map_cons, List.prod_cons]

/-- In a commutative monoid `M`, `Semigroup.orderedProd` agrees with `Finset.prod`. -/
theorem orderedProd_eq_prod {M α : Type*} [CommMonoid M] [LinearOrder α] (f : α → M)
    (H : Finset α) (hH : H.Nonempty) : orderedProd f H hH = ∏ a ∈ H, f a := by
  apply orderedProd_eq_of_prod_eq; rw [list_prod_coe_eq_coe_list_prod f
    (List.ne_nil_of_mem ((H.mem_sort _).mpr hH.choose_spec))]
  congr 1; rw [Finset.prod_eq_multiset_prod, ← H.sort_eq (· ≤ ·), Multiset.map_coe,
    Multiset.prod_coe]

/-- Reindexing `Semigroup.orderedProd` along an order embedding `e : α ↪o β`. -/
theorem orderedProd_map {S α β : Type*} [Semigroup S] [LinearOrder α] [LinearOrder β]
    (f : β → S) (H : Finset α) (hH : H.Nonempty) (e : α ↪o β)
    (hmap : (H.map e.toEmbedding).Nonempty) :
    orderedProd f (H.map e.toEmbedding) hmap = orderedProd (fun a ↦ f (e a)) H hH := by
  apply WithOne.coe_injective; rw [coe_orderedProd, coe_orderedProd]
  have hsort : (H.sort (· ≤ ·)).map e = (H.map e.toEmbedding).sort (· ≤ ·) :=
    StrictMonoOn.map_finsetSort e.toEmbedding H (e.strictMono.strictMonoOn H)
  rw [← hsort, List.map_map]; rfl

/-- Evaluation of `Semigroup.orderedProd` over all of `Fin (1 : ℕ+)`. -/
theorem orderedProd_univ_fin_pnat_one {S : Type*} [Semigroup S] (f : Fin (1 : ℕ+) → S)
    (h : (Finset.univ : Finset (Fin (1 : ℕ+))).Nonempty) : orderedProd f Finset.univ h = f 0 := by
  have huniv : (Finset.univ : Finset (Fin (1 : ℕ+))) = {0} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hx : x.val < 1 := by simpa only [PNat.one_coe] using x.isLt
    have h0 : (0 : Fin (1 : ℕ+)).val = 0 := Fin.val_zero _; omega
  rw [orderedProd_congr (hH₂ := Finset.singleton_nonempty 0) huniv (fun _ _ ↦ rfl),
    orderedProd_singleton]

/-- Right-splitting of `Semigroup.orderedProd` over all of `Fin (m + 2)`. -/
theorem orderedProd_univ_fin_succ_right {S : Type*} [Semigroup S] (m : ℕ)
    (f : Fin (m + 2) → S) (h : (Finset.univ : Finset (Fin (m + 2))).Nonempty) :
    orderedProd f Finset.univ h = orderedProd (fun j : Fin (m + 1) ↦ f j.castSucc) Finset.univ
      Finset.univ_nonempty * f (Fin.last (m + 1)) := by
  let e : Fin (m + 1) ↪o Fin (m + 2) :=
    ⟨⟨Fin.castSucc, fun _ _ h ↦ Fin.castSucc_inj.mp h⟩, fun {_ _} ↦ Iff.rfl⟩
  let H₁ : Finset (Fin (m + 2)) := (Finset.univ : Finset (Fin (m + 1))).map e.toEmbedding
  have hU : H₁ ∪ {Fin.last (m + 1)} = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_singleton, iff_true, H₁, e]
    exact (Fin.eq_castSucc_or_eq_last i).imp (fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩) id
  have hlt : H₁.BlockLt {Fin.last (m + 1)} := fun _ ha _ hb ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha; rw [Finset.mem_singleton.mp hb]
    exact Fin.castSucc_lt_last j
  have hU_ne : (H₁ ∪ {Fin.last (m + 1)}).Nonempty :=
    (Finset.singleton_nonempty _).mono Finset.subset_union_right
  rw [orderedProd_congr (hH₂ := hU_ne) hU.symm (fun _ _ ↦ rfl), orderedProd_union_of_blockLt f
      Finset.univ_nonempty.map (Finset.singleton_nonempty _) hU_ne hlt,
    orderedProd_map f Finset.univ Finset.univ_nonempty e Finset.univ_nonempty.map,
    orderedProd_singleton]; rfl

end OrderedProd

end Semigroup

namespace AddSemigroup

section OrderedAddProd

/-- Ordered additive sum $\sum_{a \in H}^{<} f(a)$ over a nonempty finset $H$ in a linear order,
transported from `Semigroup.orderedProd` via `Multiplicative S`. -/
def orderedAddProd {S α : Type*} [AddSemigroup S] [LinearOrder α] (f : α → S) (H : Finset α)
    (hH : H.Nonempty) : S :=
  Multiplicative.toAdd (Semigroup.orderedProd (fun x ↦ Multiplicative.ofAdd (f x)) H hH)

/-- Definitional unfolding of `AddSemigroup.orderedAddProd`. -/
theorem orderedAddProd_def {S α : Type*} [AddSemigroup S] [LinearOrder α] (f : α → S)
    (H : Finset α) (hH : H.Nonempty) : orderedAddProd f H hH =
      Multiplicative.toAdd (Semigroup.orderedProd (fun x ↦ Multiplicative.ofAdd (f x)) H hH) :=
  rfl

/-- Evaluation of `AddSemigroup.orderedAddProd` on a singleton finset `{a}`. -/
@[simp, grind =] theorem orderedAddProd_singleton {S α : Type*} [AddSemigroup S] [LinearOrder α]
    (f : α → S) (a : α) (hH : ({a} : Finset α).Nonempty) : orderedAddProd f {a} hH = f a := by
  rw [orderedAddProd_def, Semigroup.orderedProd_singleton, toAdd_ofAdd]

/-- Additivity of `AddSemigroup.orderedAddProd` over block-ordered unions `H₁ ∪ H₂`. -/
theorem orderedAddProd_union_of_blockLt {S α : Type*} [AddSemigroup S] [LinearOrder α]
    [DecidableEq α] (f : α → S) {H₁ H₂ : Finset α} (hH₁ : H₁.Nonempty) (hH₂ : H₂.Nonempty)
    (hU : (H₁ ∪ H₂).Nonempty) (hlt : H₁.BlockLt H₂) :
    orderedAddProd f (H₁ ∪ H₂) hU = orderedAddProd f H₁ hH₁ + orderedAddProd f H₂ hH₂ := by
  rw [orderedAddProd_def, Semigroup.orderedProd_union_of_blockLt _ hH₁ hH₂ hU hlt, toAdd_mul]; rfl

/-- Congruence for `AddSemigroup.orderedAddProd` under finset equality and pointwise equality on
`H₂`. -/
theorem orderedAddProd_congr {S α : Type*} [AddSemigroup S] [LinearOrder α] {f g : α → S}
    {H₁ H₂ : Finset α} {hH₁ : H₁.Nonempty} {hH₂ : H₂.Nonempty} (hH : H₁ = H₂)
    (hfg : ∀ a ∈ H₂, f a = g a) : orderedAddProd f H₁ hH₁ = orderedAddProd g H₂ hH₂ := by
  rw [orderedAddProd_def, orderedAddProd_def]
  exact congrArg Multiplicative.toAdd
    (Semigroup.orderedProd_congr hH fun a ha ↦ congrArg Multiplicative.ofAdd (hfg a ha))

/-- Reindexing `AddSemigroup.orderedAddProd` along an order embedding `e : α ↪o β`. -/
theorem orderedAddProd_map {S α β : Type*} [AddSemigroup S] [LinearOrder α] [LinearOrder β]
    (f : β → S) (H : Finset α) (hH : H.Nonempty) (e : α ↪o β)
    (hmap : (H.map e.toEmbedding).Nonempty) :
    orderedAddProd f (H.map e.toEmbedding) hmap = orderedAddProd (fun a ↦ f (e a)) H hH := by
  rw [orderedAddProd_def, orderedAddProd_def, Semigroup.orderedProd_map _ H hH e hmap]

/-- In `[AddCommSemigroup S]`, `AddSemigroup.orderedAddProd` agrees with `Finset.nonemptyAddSum`.
-/
@[simp, grind =] theorem orderedAddProd_eq_nonemptyAddSum {S α : Type*} [AddCommSemigroup S]
    [LinearOrder α] (f : α → S) (H : Finset α) (hH : H.Nonempty) :
    orderedAddProd f H hH = H.nonemptyAddSum hH f := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
  rw [orderedAddProd_def, ofAdd_toAdd, Semigroup.coe_orderedProd, Finset.coe_ofAdd_nonemptyAddSum,
    Finset.prod_eq_multiset_prod, ← H.sort_eq (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]

/-- In a commutative additive monoid `S`, `AddSemigroup.orderedAddProd` agrees with `Finset.sum`.
-/
@[simp 1100, grind =] theorem orderedAddProd_eq_sum {S α : Type*} [AddCommMonoid S]
    [LinearOrder α] (f : α → S) (H : Finset α) (hH : H.Nonempty) :
    orderedAddProd f H hH = ∑ a ∈ H, f a := by
  rw [orderedAddProd_eq_nonemptyAddSum, Finset.nonemptyAddSum_eq_sum]

/-- Additive semigroup homomorphisms preserve `AddSemigroup.orderedAddProd`. -/
theorem map_orderedAddProd {S T α : Type*} [AddSemigroup S] [AddSemigroup T] [LinearOrder α]
    (φ : S →ₙ+ T) (f : α → S) (H : Finset α) (hH : H.Nonempty) :
    φ (orderedAddProd f H hH) = orderedAddProd (fun a ↦ φ (f a)) H hH := by
  let ψ : Multiplicative S →ₙ* Multiplicative T :=
    ⟨fun x ↦ Multiplicative.ofAdd (φ x.toAdd), fun x y ↦ by simp [map_add]⟩
  exact Multiplicative.ofAdd.injective (by
    simpa [orderedAddProd_def, ψ] using
      Semigroup.map_orderedProd ψ (fun x ↦ Multiplicative.ofAdd (f x)) H hH)

end OrderedAddProd

end AddSemigroup

namespace Semigroup

section BlockWord

/-- Block-substituted combinatorial word in `[Semigroup S]`. -/
def blockWord {S α : Type*} [Semigroup S] [LinearOrder α] (m : ℕ) (a : Fin (m + 1) → S)
    (H : Fin m → Finset α) (hH : ∀ j, (H j).Nonempty) (f : α → S) : S :=
  combWord m a (fun j ↦ ⟨H j, hH j⟩)
    (fun K : {K : Finset α // K.Nonempty} ↦ orderedProd f K.val K.property)

/-- Definitional unfolding of `Semigroup.blockWord`. -/
theorem blockWord_def {S α : Type*} [Semigroup S] [LinearOrder α] (m : ℕ) (a : Fin (m + 1) → S)
    (H : Fin m → Finset α) (hH : ∀ j, (H j).Nonempty) (f : α → S) :
    blockWord m a H hH f = combWord m a (fun j ↦ ⟨H j, hH j⟩)
      (fun K : {K : Finset α // K.Nonempty} ↦ orderedProd f K.val K.property) := rfl

/-- Evaluation of a length-$0$ block word: `blockWord 0 a H hH f = a 0`. -/
@[simp, grind =] theorem blockWord_zero {S α : Type*} [Semigroup S] [LinearOrder α]
    (a : Fin 1 → S) (H : Fin 0 → Finset α) (hH : ∀ j, (H j).Nonempty) (f : α → S) :
    blockWord 0 a H hH f = a 0 := rfl

/-- Recursive unfolding of `Semigroup.blockWord` at `m + 1`. -/
@[simp, grind =] theorem blockWord_succ {S α : Type*} [Semigroup S] [LinearOrder α] (m : ℕ)
    (a : Fin (m + 2) → S) (H : Fin (m + 1) → Finset α) (hH : ∀ j, (H j).Nonempty) (f : α → S) :
    blockWord (m + 1) a H hH f = a 0 * orderedProd f (H 0) (hH 0) *
      blockWord m (Fin.tail a) (Fin.tail H) (fun j ↦ hH j.succ) f := rfl

/-- On singleton blocks `fun j ↦ {t j}`, `Semigroup.blockWord` reduces to `Semigroup.combWord`. -/
@[simp, grind =] theorem blockWord_eq_combWord_singleton {S α : Type*} [Semigroup S] [LinearOrder α]
    (m : ℕ) (a : Fin (m + 1) → S) (t : Fin m → α) (f : α → S)
    (hH : ∀ j, ({t j} : Finset α).Nonempty) :
    blockWord m a (fun j ↦ {t j}) hH f = combWord m a t f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blockWord_succ, combWord_succ, orderedProd_singleton]
    exact congrArg (a 0 * f (t 0) * ·) (ih (Fin.tail a) (Fin.tail t) (fun j ↦ hH j.succ))

/-- Congruence for `Semigroup.blockWord`. -/
theorem blockWord_congr {S α : Type*} [Semigroup S] [LinearOrder α] {m : ℕ}
    {a₁ a₂ : Fin (m + 1) → S} {H₁ H₂ : Fin m → Finset α}
    {hH₁ : ∀ j, (H₁ j).Nonempty} {hH₂ : ∀ j, (H₂ j).Nonempty} {f₁ f₂ : α → S}
    (ha : ∀ i, a₁ i = a₂ i) (hH : ∀ j, H₁ j = H₂ j) (hf : ∀ j, ∀ x ∈ H₂ j, f₁ x = f₂ x) :
    blockWord m a₁ H₁ hH₁ f₁ = blockWord m a₂ H₂ hH₂ f₂ := by
  induction m with
  | zero => exact ha 0
  | succ m ih =>
    rw [blockWord_succ, blockWord_succ, ha 0, orderedProd_congr (hH 0) (fun x hx ↦ hf 0 x hx)]
    exact congrArg _ (ih (fun i ↦ ha i.succ) (fun j ↦ hH j.succ) (fun j x hx ↦ hf j.succ x hx))

/-- Semigroup homomorphisms preserve `Semigroup.blockWord`. -/
theorem map_blockWord {S T α : Type*} [Semigroup S] [Semigroup T] [LinearOrder α]
    (φ : S →ₙ* T) (m : ℕ) (a : Fin (m + 1) → S) (H : Fin m → Finset α)
    (hH : ∀ j, (H j).Nonempty) (f : α → S) :
    φ (blockWord m a H hH f) = blockWord m (fun i ↦ φ (a i)) H hH (fun x ↦ φ (f x)) := by
  rw [blockWord_def, map_combWord]
  exact combWord_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j ↦ map_orderedProd φ f (H j) (hH j))

/-- Left multiplication absorbs into the leading constant `a 0` of `Semigroup.blockWord`. -/
theorem mul_blockWord {S α : Type*} [Semigroup S] [LinearOrder α] (x : S) (m : ℕ)
    (a : Fin (m + 1) → S) (H : Fin m → Finset α) (hH : ∀ j, (H j).Nonempty) (f : α → S) :
    x * blockWord m a H hH f = blockWord m (Fin.cons (x * a 0) (Fin.tail a)) H hH f :=
  mul_combWord x m a _ _

/-- Right multiplication absorbs into the terminal constant `a (Fin.last m)` of
`Semigroup.blockWord`. -/
theorem blockWord_mul {S α : Type*} [Semigroup S] [LinearOrder α] (m : ℕ) (a : Fin (m + 1) → S)
    (H : Fin m → Finset α) (hH : ∀ j, (H j).Nonempty) (f : α → S) (y : S) :
    blockWord m a H hH f * y =
      blockWord m (Function.update a (Fin.last m) (a (Fin.last m) * y)) H hH f :=
  combWord_mul m a _ _ y

end BlockWord

end Semigroup
