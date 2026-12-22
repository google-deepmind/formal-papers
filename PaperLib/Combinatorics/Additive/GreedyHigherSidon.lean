module

public import PaperLib.Combinatorics.Additive.GreedySidon
public import PaperLib.Combinatorics.Additive.HigherSidon

/-!
# Greedy Higher-Order Sidon Sequences and Initial-Term Formulas

This module develops structural characterizations of higher-order Sidon sets ($B_h^\times[g]$ and
$B_h^+[g]$ sets), one-step positive $B_h$-admissibility and reduced-multiplicity collision
equations over finite subsets of $\mathbb{N}$, the greedy $B_h$-sequence `Nat.greedyBhSeq` and
infinite greedy $B_h$-set `Nat.greedyBhSet`, the $h = 1$ linear and $h = 2$ Mian–Chowla bridges,
Nathanson's geometric upper bounds, and exact formulas for $a_1(h), a_2(h), a_3(h)$ together with
the four-element prefix collision interface for $A_3(h)$.

## Main declarations

* `Set.isMulSidonOfOrder_one_iff_monotone_prod_eq`,
  `Set.isAddSidonOfOrder_one_iff_monotone_sum_eq`, `Set.IsMulSidonOfOrder.of_le`,
  `Set.IsAddSidonOfOrder.of_le`, `Set.IsMulSidonOfOrder.image_mul_right`,
  `Set.IsAddSidonOfOrder.image_add_right`, `Set.isMulSidonOfOrder_image_mul_right`,
  `Set.isAddSidonOfOrder_image_add_right`: ordered-tuple characterization at multiplicity `1`,
  downward monotonicity in the order parameter, and right-translation invariance.
* `Nat.IsBhExt`, `Nat.isBhExt_def`, `Nat.isBhExt_iff`, `Nat.IsBhExt.instDecidable`,
  `Nat.IsBhExt.pos`, `Nat.IsBhExt.notMem`, `Nat.IsBhExt.isAddSidonOfOrder`,
  `Nat.IsBhExt.isAddSidonOfOrder_base`, `Nat.IsBhExt.mono`,
  `Nat.isBhExt_max_mul_sup_add_one`, `Nat.isBhExt_mul_sup_add_one`, `Nat.exists_isBhExt`,
  `Nat.exists_isBhExt_iff`, `Nat.not_isBhExt_zero`,
  `Nat.isAddSidonOfOrder_insert_zero_mem_iff`, `Nat.greedyBhNext`, `Nat.greedyBhNext_def`,
  `Nat.isBhExt_greedyBhNext`, `Nat.greedyBhNext_pos`, `Nat.greedyBhNext_notMem`,
  `Nat.greedyBhNext_le`, `Nat.not_isBhExt_of_lt_greedyBhNext`, `Nat.greedyBhNext_eq_iff`,
  `Nat.greedyBhNext_of_not_isAddSidonOfOrder`: positive $B_h$-admissibility, explicit admissible
  witnesses, reduced-multiplicity collision criterion, and the greedy step operator.
* `Nat.greedyBhPrefix`, `Nat.greedyBhPrefix_def`, `Nat.greedyBhPrefix_zero`,
  `Nat.greedyBhPrefix_succ`, `Nat.greedyBhSeq`, `Nat.greedyBhSeq_def`, `Nat.greedyBhSeq_zero`,
  `Nat.greedyBhSeq_succ`, `Nat.greedyBhSet`, `Nat.greedyBhSet_def`, `Nat.mem_greedyBhSet_iff`,
  `Nat.zero_mem_greedyBhPrefix`, `Nat.isAddSidonOfOrder_greedyBhPrefix`,
  `Nat.isBhExt_greedyBhSeq_succ`, `Nat.not_isBhExt_of_lt_greedyBhSeq_succ`,
  `Nat.greedyBhSeq_succ_le_of_isBhExt`, `Nat.greedyBhPrefix_eq_image_Iic`,
  `Nat.mem_greedyBhPrefix_iff`, `Nat.strictMono_greedyBhSeq`, `Nat.greedyBhSeq_pos`,
  `Nat.card_greedyBhPrefix`, `Nat.greedyBhSeq_succ_eq_iff`,
  `Nat.isAddSidonOfOrder_greedyBhSet`, `Nat.infinite_greedyBhSet`: the greedy $B_h$-sequence,
  strict monotonicity, stepwise minimality, and infinite $B_h$-set validity.
* `Nat.greedyBhSeq_one_left`, `Nat.greedyBhSet_one`, `Nat.greedyBhSeq_two_add_one`,
  `Nat.greedyBhSeq_two_left`, `Nat.greedyBhSeq_succ_le`, `Nat.greedyBhSeq_le_sum_pow`,
  `Nat.sum_pow_lt_pow_add_two_mul_pow`, `Nat.greedyBhSeq_lt_pow_add_two_mul_pow`,
  `Nat.greedyBhSeq_one_right`, `Nat.greedyBhSeq_two_right`, `Nat.greedyBhSeq_three_right`,
  `Nat.greedyBhPrefix_three`, `Nat.isAddSidonOfOrder_insert_greedyBhPrefix_three_iff`,
  `Nat.greedyBhSeq_four_ne_of_linear_eq`: $h = 1$ and $h = 2$ specializations, geometric upper
  bounds, Nathanson's exact formulas for $a_1(h), a_2(h), a_3(h)$, and the four-element prefix
  collision interface.

## References

* Melvyn B. Nathanson, Kevin O'Bryant, *The fourth positive element in the greedy $B_h$-set*,
  arXiv:2311.14021 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

private lemma sym_ext {α : Type*} {h : ℕ} {m₁ m₂ : Sym α h}
    (heq : (m₁ : Multiset α) = (m₂ : Multiset α)) : m₁ = m₂ :=
  Subtype.ext heq

@[to_additive addSidonOfOrder_one_iff_eq]
private lemma mulSidonOfOrder_one_iff_eq {α : Type*} [CommMonoid α] {S : Set α} {h : ℕ} :
    Set.IsMulSidonOfOrder S h 1 ↔
      ∀ m₁ m₂ : Sym α h, (∀ a ∈ m₁, a ∈ S) → (∀ a ∈ m₂, a ∈ S) →
        (m₁ : Multiset α).prod = (m₂ : Multiset α).prod → m₁ = m₂ := by
  classical
  rw [Set.isMulSidonOfOrder_iff]
  refine ⟨fun hS m₁ m₂ hm₁ hm₂ hprod ↦ ?_, fun heq p F hF ↦ ?_⟩
  · have hcard : ({m₁, m₂} : Finset (Sym α h)).card ≤ 1 :=
      hS (m₁ : Multiset α).prod {m₁, m₂} fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact ⟨hm₁, rfl⟩
        · obtain rfl := Finset.mem_singleton.mp hm'
          exact ⟨hm₂, hprod.symm⟩
    exact Finset.card_le_one.mp hcard m₁ (by simp) m₂ (by simp)
  · exact Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦
      heq m₁ m₂ (hF m₁ hm₁).1 (hF m₂ hm₂).1 ((hF m₁ hm₁).2.trans (hF m₂ hm₂).2.symm)

namespace Set

/-! ### Ordered-Tuple Characterization, Order Monotonicity, and Translation Invariance -/

section CommMonoid

private lemma exists_monotone_ofFn_eq_sort {α : Type*} [LinearOrder α] {S : Set α} {h : ℕ}
    (m : Sym α h) (hm : ∀ a ∈ m, a ∈ S) :
    ∃ f : Fin h → α, List.ofFn f = (m : Multiset α).sort (· ≤ ·) ∧
      Monotone f ∧ ∀ i, f i ∈ S := by
  let l : List α := (m : Multiset α).sort (· ≤ ·)
  have hl : l.length = h := (Multiset.length_sort (· ≤ ·)).trans Sym.card_coe
  let f : Fin h → α := fun i ↦ l[i.val]'(i.isLt.trans_eq hl.symm)
  have hof : List.ofFn f = l := by
    apply List.ext_getElem (by simp [hl])
    intro i _ _; simp [f]
  have hpw : (List.ofFn f).Pairwise (· ≤ ·) := by
    rw [hof]; exact Multiset.pairwise_sort _ (· ≤ ·)
  refine ⟨f, hof, fun i j hij ↦ ?_, fun i ↦
    hm _ ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_ofFn.mp hpw hlt

/-- A subset `S` of a linearly ordered commutative monoid is a multiplicative $B_h[1]$ set if and
only if any two monotone `h`-tuples `f, g : Fin h → α` with entries in `S` and equal products are
equal. -/
@[to_additive isAddSidonOfOrder_one_iff_monotone_sum_eq
/-- A subset `S` of a linearly ordered additive commutative monoid is an additive $B_h[1]$ set if
and only if any two monotone `h`-tuples `f, g : Fin h → α` with entries in `S` and equal sums are
equal. -/]
theorem isMulSidonOfOrder_one_iff_monotone_prod_eq {α : Type*} [CommMonoid α] [LinearOrder α]
    {S : Set α} {h : ℕ} :
    IsMulSidonOfOrder S h 1 ↔
      ∀ f g : Fin h → α, Monotone f → Monotone g →
        (∀ i, f i ∈ S) → (∀ i, g i ∈ S) → ∏ i, f i = ∏ i, g i → f = g := by
  classical
  rw [mulSidonOfOrder_one_iff_eq]
  refine ⟨fun hS f g hf hg hfS hgS hprod ↦ ?_, fun hord m₁ m₂ hm₁ hm₂ hprod ↦ ?_⟩
  · let m₁ : Sym α h := ⟨↑(List.ofFn f), by simp⟩
    let m₂ : Sym α h := ⟨↑(List.ofFn g), by simp⟩
    have hm₁ : ∀ a ∈ m₁, a ∈ S := fun a ha ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [m₁] using ha); exact hfS i
    have hm₂ : ∀ a ∈ m₂, a ∈ S := fun a ha ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [m₂] using ha); exact hgS i
    have hmp : (m₁ : Multiset α).prod = (m₂ : Multiset α).prod := by
      change (List.ofFn f : Multiset α).prod = (List.ofFn g : Multiset α).prod
      rw [Multiset.prod_coe, Multiset.prod_coe, List.prod_ofFn, List.prod_ofFn, hprod]
    have hperm : (List.ofFn f).Perm (List.ofFn g) :=
      Multiset.coe_eq_coe.mp (congrArg Sym.toMultiset (hS m₁ m₂ hm₁ hm₂ hmp))
    exact List.ofFn_injective (hperm.eq_of_pairwise'
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ hf hij.le)
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ hg hij.le))
  · obtain ⟨f₁, hof₁, hmono₁, hf₁S⟩ := exists_monotone_ofFn_eq_sort m₁ hm₁
    obtain ⟨f₂, hof₂, hmono₂, hf₂S⟩ := exists_monotone_ofFn_eq_sort m₂ hm₂
    have hfprod : ∏ i, f₁ i = ∏ i, f₂ i := by
      calc ∏ i, f₁ i
          = (List.ofFn f₁).prod := List.prod_ofFn.symm
        _ = (m₁ : Multiset α).prod := by
            rw [hof₁, ← Multiset.prod_coe, Multiset.sort_eq]
        _ = (m₂ : Multiset α).prod := hprod
        _ = (List.ofFn f₂).prod := by
            rw [hof₂, ← Multiset.prod_coe, Multiset.sort_eq]
        _ = ∏ i, f₂ i := List.prod_ofFn
    have hfeq : f₁ = f₂ := hord f₁ f₂ hmono₁ hmono₂ hf₁S hf₂S hfprod
    apply sym_ext
    rw [← Multiset.sort_eq (m₁ : Multiset α) (· ≤ ·), ← hof₁, hfeq, hof₂, Multiset.sort_eq]

/-- Downward monotonicity in the order parameter: for `h₁ ≤ h₂` and `1 ≤ g`, every multiplicative
$B_{h₂}[g]$ set is also a multiplicative $B_{h₁}[g]$ set. -/
@[to_additive
/-- Downward monotonicity in the order parameter: for `h₁ ≤ h₂` and `1 ≤ g`, every additive
$B_{h₂}[g]$ set is also an additive $B_{h₁}[g]$ set. -/]
theorem IsMulSidonOfOrder.of_le {α : Type*} [CommMonoid α] {S : Set α} {h₁ h₂ g : ℕ}
    (hle : h₁ ≤ h₂) (hg : 1 ≤ g) (hS : IsMulSidonOfOrder S h₂ g) :
    IsMulSidonOfOrder S h₁ g := by
  rcases Nat.eq_zero_or_pos h₁ with rfl | hh₁
  · exact isMulSidonOfOrder_zero hg
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact hS
    | succ d ih => exact ih (hS.of_succ (Nat.le_add_right_of_le hh₁))

end CommMonoid

section CancelCommMonoid

@[to_additive]
private lemma multiset_prod_map_mul_right {α : Type*} [CommMonoid α] (M : Multiset α) (c : α) :
    (M.map (· * c)).prod = M.prod * c ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ', mul_assoc,
      mul_left_comm c M.prod]

/-- Right-translating a multiplicative $B_h[g]$ set in a cancellative commutative monoid preserves
the $B_h[g]$ property. -/
@[to_additive
/-- Right-translating an additive $B_h[g]$ set in a cancellative additive commutative monoid
preserves the $B_h[g]$ property. -/]
theorem IsMulSidonOfOrder.image_mul_right {α : Type*} [CancelCommMonoid α] {S : Set α} {h g : ℕ}
    (c : α) (hS : IsMulSidonOfOrder S h g) :
    IsMulSidonOfOrder ((· * c) '' S) h g := by
  classical
  rw [isMulSidonOfOrder_iff] at hS ⊢
  intro p F hF
  rcases F.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · simp
  · let unshift : α → α := fun b ↦ if hb : ∃ s ∈ S, s * c = b then hb.choose else b
    have hunshift : ∀ {b : α}, b ∈ (· * c) '' S → unshift b ∈ S ∧ unshift b * c = b := by
      rintro b ⟨s, hs, rfl⟩
      have hex : ∃ s' ∈ S, s' * c = s * c := ⟨s, hs, rfl⟩
      simp only [unshift, hex, ↓reduceDIte]
      exact ⟨hex.choose_spec.1, hex.choose_spec.2⟩
    have hmap_id : ∀ m ∈ F, Sym.map (· * c) (Sym.map unshift m) = m := fun m hm ↦ by
      apply sym_ext
      change Multiset.map (· * c) (Multiset.map unshift (m : Multiset α)) = (m : Multiset α)
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun a ha ↦ (hunshift ((hF m hm).1 a ha)).2).trans
        (Multiset.map_id' (m : Multiset α))
    have hinj : Set.InjOn (Sym.map unshift) (F : Set (Sym α h)) := fun m₁ hm₁ m₂ hm₂ heq ↦
      (hmap_id m₁ hm₁).symm.trans ((congrArg (Sym.map (· * c)) heq).trans (hmap_id m₂ hm₂))
    let q : α := ((Sym.map unshift m₀ : Sym α h) : Multiset α).prod
    have hprod_mul : ∀ m ∈ F, ((Sym.map unshift m : Sym α h) : Multiset α).prod * c ^ h = p := by
      intro m hm
      have hmap_p : ((Sym.map (· * c) (Sym.map unshift m) : Sym α h) : Multiset α).prod =
          ((Sym.map unshift m : Sym α h) : Multiset α).prod * c ^ h := by
        change (Multiset.map (· * c) (Sym.map unshift m : Multiset α)).prod = _
        rw [multiset_prod_map_mul_right, Sym.card_coe]
      exact hmap_p.symm.trans
        ((congrArg Multiset.prod (congrArg Sym.toMultiset (hmap_id m hm))).trans (hF m hm).2)
    rw [← Finset.card_image_of_injOn hinj]
    refine hS q (F.image (Sym.map unshift)) fun m' hm' ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
    refine ⟨fun a ha ↦ ?_, mul_right_cancel ((hprod_mul m hm).trans (hprod_mul m₀ hm₀).symm)⟩
    obtain ⟨b, hb, rfl⟩ := Sym.mem_map.mp ha
    exact (hunshift ((hF m hm).1 b hb)).1

/-- Right-translation invariance of `Set.IsMulSidonOfOrder` in a cancellative commutative
monoid. -/
@[to_additive (attr := simp)
/-- Right-translation invariance of `Set.IsAddSidonOfOrder` in a cancellative additive commutative
monoid. -/]
theorem isMulSidonOfOrder_image_mul_right {α : Type*} [CancelCommMonoid α] {S : Set α} {h g : ℕ}
    (c : α) :
    IsMulSidonOfOrder ((· * c) '' S) h g ↔ IsMulSidonOfOrder S h g := by
  classical
  refine ⟨fun hSc ↦ ?_, IsMulSidonOfOrder.image_mul_right c⟩
  rw [isMulSidonOfOrder_iff] at hSc ⊢
  intro p F hF
  have hinj : Function.Injective (Sym.map (· * c) : Sym α h → Sym α h) :=
    Sym.map_injective (fun _ _ hxy ↦ mul_right_cancel hxy) h
  rw [← Finset.card_image_of_injective F hinj]
  refine hSc (p * c ^ h) (F.image (Sym.map (· * c))) fun m' hm' ↦ ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Sym.mem_map.mp ha
    exact ⟨b, (hF m hm).1 b hb, rfl⟩
  · change ((m : Multiset α).map (· * c)).prod = p * c ^ h
    rw [multiset_prod_map_mul_right, Sym.card_coe, (hF m hm).2]

end CancelCommMonoid

end Set

namespace Nat

/-! ### Positive $B_h$-Admissibility, Reduced-Multiplicity Collisions, and Greedy Step Operator -/

/-- Positive $B_h$-admissibility: `b : ℕ` validly extends a finite set `S : Finset ℕ` at order `h`
if `0 < b`, `b ∉ S`, and `insert b S` is an additive $B_h[1]$ set. -/
def IsBhExt (h : ℕ) (S : Finset ℕ) (b : ℕ) : Prop :=
  0 < b ∧ b ∉ S ∧ Set.IsAddSidonOfOrder ((insert b S : Finset ℕ) : Set ℕ) h 1

/-- Definitional equality unfolding `Nat.IsBhExt`. -/
theorem isBhExt_def (h : ℕ) (S : Finset ℕ) (b : ℕ) :
    IsBhExt h S b =
      (0 < b ∧ b ∉ S ∧ Set.IsAddSidonOfOrder ((insert b S : Finset ℕ) : Set ℕ) h 1) :=
  rfl

/-- Logical characterization unfolding `Nat.IsBhExt`. -/
@[simp, grind =]
theorem isBhExt_iff {h : ℕ} {S : Finset ℕ} {b : ℕ} :
    IsBhExt h S b ↔
      0 < b ∧ b ∉ S ∧ Set.IsAddSidonOfOrder ((insert b S : Finset ℕ) : Set ℕ) h 1 :=
  Iff.rfl

/-- Decidability of positive $B_h$-admissibility `Nat.IsBhExt h S b`. -/
instance IsBhExt.instDecidable (h : ℕ) (S : Finset ℕ) (b : ℕ) : Decidable (IsBhExt h S b) :=
  decidable_of_iff _ isBhExt_iff.symm

/-- Every positively $B_h$-admissible extension `b` is strictly positive. -/
theorem IsBhExt.pos {h : ℕ} {S : Finset ℕ} {b : ℕ} (hb : IsBhExt h S b) : 0 < b :=
  hb.1

/-- A positively $B_h$-admissible extension `b` does not belong to `S`. -/
theorem IsBhExt.notMem {h : ℕ} {S : Finset ℕ} {b : ℕ} (hb : IsBhExt h S b) : b ∉ S :=
  hb.2.1

/-- Adjoining a positively $B_h$-admissible extension `b` to `S` yields an additive $B_h[1]$
set. -/
theorem IsBhExt.isAddSidonOfOrder {h : ℕ} {S : Finset ℕ} {b : ℕ} (hb : IsBhExt h S b) :
    Set.IsAddSidonOfOrder ((insert b S : Finset ℕ) : Set ℕ) h 1 :=
  hb.2.2

/-- If `S` admits a positively $B_h$-admissible extension `b`, then `S` itself is an additive
$B_h[1]$ set. -/
theorem IsBhExt.isAddSidonOfOrder_base {h : ℕ} {S : Finset ℕ} {b : ℕ} (hb : IsBhExt h S b) :
    Set.IsAddSidonOfOrder (S : Set ℕ) h 1 :=
  hb.isAddSidonOfOrder.mono (Finset.coe_subset.mpr (Finset.subset_insert b S))

/-- Positive $B_h$-admissibility is downward monotone under subset inclusion on `S`. -/
theorem IsBhExt.mono {h : ℕ} {S₁ S₂ : Finset ℕ} {b : ℕ} (hsub : S₁ ⊆ S₂) (hb : IsBhExt h S₂ b) :
    IsBhExt h S₁ b :=
  ⟨hb.pos, fun hm ↦ hb.notMem (hsub hm),
    hb.isAddSidonOfOrder.mono (Finset.coe_subset.mpr (Finset.insert_subset_insert b hsub))⟩

private lemma multiset_eq_replicate_add_filter_ne (M : Multiset ℕ) (b : ℕ) :
    M = Multiset.replicate (Multiset.count b M) b + M.filter (· ≠ b) := by
  ext x
  by_cases hbx : b = x
  · subst hbx; simp
  · have hxb : x ≠ b := Ne.symm hbx
    simp [Multiset.mem_replicate, hxb]

/-- Explicit admissible extension: for any finite additive $B_h[1]$ set `S ⊆ ℕ`,
`max h 1 * S.sup id + 1` is positively $B_h$-admissible over `S`. -/
theorem isBhExt_max_mul_sup_add_one {h : ℕ} {S : Finset ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) :
    IsBhExt h S (max h 1 * S.sup id + 1) := by
  let M : ℕ := S.sup id
  let b : ℕ := max h 1 * M + 1
  have hb_pos : 0 < b := Nat.succ_pos _
  have hb_notMem : b ∉ S := fun hbS ↦ by
    have hle : b ≤ M := Finset.le_sup (f := id) hbS
    have h1 : 1 * M ≤ max h 1 * M := Nat.mul_le_mul_right M (Nat.le_max_right h 1)
    omega
  refine ⟨hb_pos, hb_notMem, ?_⟩
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact Set.isAddSidonOfOrder_zero le_rfl
  · have hb_eq : b = h * M + 1 := by simp [b, Nat.max_eq_left (Nat.succ_le_of_lt hh)]
    rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · have hsub : (((insert b ∅ : Finset ℕ) : Set ℕ)).Subsingleton := by
        simp [Set.subsingleton_singleton]
      exact hsub.isAddSidonOfOrder le_rfl
    · rw [addSidonOfOrder_one_iff_eq]
      intro m₁ m₂ hm₁ hm₂ hsum
      let r₁ : ℕ := Multiset.count b (m₁ : Multiset ℕ)
      let r₂ : ℕ := Multiset.count b (m₂ : Multiset ℕ)
      let u₁ : Multiset ℕ := (m₁ : Multiset ℕ).filter (· ≠ b)
      let u₂ : Multiset ℕ := (m₂ : Multiset ℕ).filter (· ≠ b)
      have hdecomp₁ := multiset_eq_replicate_add_filter_ne (m₁ : Multiset ℕ) b
      have hdecomp₂ := multiset_eq_replicate_add_filter_ne (m₂ : Multiset ℕ) b
      have hcard₁ : r₁ + u₁.card = h := by
        simpa [r₁, u₁, Multiset.card_replicate] using
          (congrArg Multiset.card hdecomp₁).symm.trans Sym.card_coe
      have hcard₂ : r₂ + u₂.card = h := by
        simpa [r₂, u₂, Multiset.card_replicate] using
          (congrArg Multiset.card hdecomp₂).symm.trans Sym.card_coe
      have hu₁S : ∀ x ∈ u₁, x ∈ S := fun x hx ↦ by
        obtain ⟨hxm, hxb⟩ := Multiset.mem_filter.mp hx
        exact (Finset.mem_insert.mp (Finset.mem_coe.mp (hm₁ x hxm))).resolve_left hxb
      have hu₂S : ∀ x ∈ u₂, x ∈ S := fun x hx ↦ by
        obtain ⟨hxm, hxb⟩ := Multiset.mem_filter.mp hx
        exact (Finset.mem_insert.mp (Finset.mem_coe.mp (hm₂ x hxm))).resolve_left hxb
      have hu₁_lt : u₁.sum < b := by
        have h1 := Multiset.sum_le_card_nsmul u₁ M fun x hx ↦ Finset.le_sup (f := id) (hu₁S x hx)
        rw [smul_eq_mul] at h1
        have h2 : u₁.card * M ≤ h * M := Nat.mul_le_mul_right M (by omega)
        omega
      have hu₂_lt : u₂.sum < b := by
        have h1 := Multiset.sum_le_card_nsmul u₂ M fun x hx ↦ Finset.le_sup (f := id) (hu₂S x hx)
        rw [smul_eq_mul] at h1
        have h2 : u₂.card * M ≤ h * M := Nat.mul_le_mul_right M (by omega)
        omega
      have hsum_eq : r₁ * b + u₁.sum = r₂ * b + u₂.sum := by
        have hs₁ : (m₁ : Multiset ℕ).sum = r₁ * b + u₁.sum := by
          simpa [r₁, u₁, Multiset.sum_replicate] using congrArg Multiset.sum hdecomp₁
        have hs₂ : (m₂ : Multiset ℕ).sum = r₂ * b + u₂.sum := by
          simpa [r₂, u₂, Multiset.sum_replicate] using congrArg Multiset.sum hdecomp₂
        exact hs₁.symm.trans (hsum.trans hs₂)
      have hr_eq : r₁ = r₂ := by
        have hdiv₁ : (b * r₁ + u₁.sum) / b = r₁ := by
          rw [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hu₁_lt, add_zero]
        have hdiv₂ : (b * r₂ + u₂.sum) / b = r₂ := by
          rw [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hu₂_lt, add_zero]
        have heq_mul : b * r₁ + u₁.sum = b * r₂ + u₂.sum := by linarith
        rw [← hdiv₁, heq_mul, hdiv₂]
      have husum_eq : u₁.sum = u₂.sum := by rw [hr_eq] at hsum_eq; omega
      let w₁ : Sym ℕ h := ⟨Multiset.replicate r₁ a₀ + u₁, by simp [hcard₁]⟩
      let w₂ : Sym ℕ h := ⟨Multiset.replicate r₁ a₀ + u₂, by simp [hr_eq, hcard₂]⟩
      have hw₁S : ∀ x ∈ w₁, x ∈ (S : Set ℕ) := fun x hx ↦ by
        rcases Multiset.mem_add.mp hx with hxrep | hxu
        · exact Finset.mem_coe.mpr ((Multiset.eq_of_mem_replicate hxrep).symm ▸ ha₀)
        · exact Finset.mem_coe.mpr (hu₁S x hxu)
      have hw₂S : ∀ x ∈ w₂, x ∈ (S : Set ℕ) := fun x hx ↦ by
        rcases Multiset.mem_add.mp hx with hxrep | hxu
        · exact Finset.mem_coe.mpr ((Multiset.eq_of_mem_replicate hxrep).symm ▸ ha₀)
        · exact Finset.mem_coe.mpr (hu₂S x hxu)
      have hwsum : (w₁ : Multiset ℕ).sum = (w₂ : Multiset ℕ).sum := by
        change (Multiset.replicate r₁ a₀ + u₁).sum = (Multiset.replicate r₁ a₀ + u₂).sum
        simp [husum_eq]
      have hw_eq := addSidonOfOrder_one_iff_eq.mp hS w₁ w₂ hw₁S hw₂S hwsum
      have hu_eq : u₁ = u₂ := add_left_cancel (congrArg Sym.toMultiset hw_eq)
      apply sym_ext
      rw [hdecomp₁, hdecomp₂]
      dsimp only [r₁, r₂, u₁, u₂] at hr_eq hu_eq
      rw [hr_eq, hu_eq]

/-- For `1 ≤ h` and any finite additive $B_h[1]$ set `S ⊆ ℕ`, `h * S.sup id + 1` is positively
$B_h$-admissible over `S`. -/
theorem isBhExt_mul_sup_add_one {h : ℕ} (hh : 1 ≤ h) {S : Finset ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) :
    IsBhExt h S (h * S.sup id + 1) := by
  simpa [Nat.max_eq_left hh] using isBhExt_max_mul_sup_add_one hS

/-- Every finite additive $B_h[1]$ set `S ⊆ ℕ` admits a positively $B_h$-admissible extension. -/
theorem exists_isBhExt {h : ℕ} {S : Finset ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) :
    ∃ b, IsBhExt h S b :=
  ⟨_, isBhExt_max_mul_sup_add_one hS⟩

/-- A finite set `S : Finset ℕ` admits a positively $B_h$-admissible extension if and only if `S`
is an additive $B_h[1]$ set. -/
theorem exists_isBhExt_iff {h : ℕ} {S : Finset ℕ} :
    (∃ b, IsBhExt h S b) ↔ Set.IsAddSidonOfOrder (S : Set ℕ) h 1 :=
  ⟨fun ⟨_, hb⟩ ↦ hb.isAddSidonOfOrder_base, exists_isBhExt⟩

/-- Non-tautology witness: `0` is never positively $B_h$-admissible over `S`. -/
theorem not_isBhExt_zero (h : ℕ) (S : Finset ℕ) : ¬ IsBhExt h S 0 :=
  fun h0 ↦ Nat.lt_irrefl 0 h0.pos

private lemma multiset_card_and_sum_eq_of_subset {M : Multiset ℕ} {T : Finset ℕ}
    (hMT : ∀ z ∈ M, z ∈ T) :
    M.card = ∑ z ∈ T, Multiset.count z M ∧ M.sum = ∑ z ∈ T, Multiset.count z M * z := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons w M ih =>
    have hw : w ∈ T := hMT w (Multiset.mem_cons_self w M)
    obtain ⟨hcard, hsum⟩ := ih (fun z hz ↦ hMT z (Multiset.mem_cons_of_mem hz))
    refine ⟨?_, ?_⟩
    · calc (w ::ₘ M).card
          = M.card + 1 := Multiset.card_cons w M
        _ = (∑ z ∈ T, Multiset.count z M) + ∑ z ∈ T, (if z = w then 1 else 0) := by
            simp only [hcard, Finset.sum_ite_eq' T w, hw, ↓reduceIte]
        _ = ∑ z ∈ T, Multiset.count z (w ::ₘ M) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun z _ ↦ (Multiset.count_cons z w M).symm
    · calc (w ::ₘ M).sum
          = w + M.sum := Multiset.sum_cons w M
        _ = (∑ z ∈ T, Multiset.count z M * z) + ∑ z ∈ T, (if z = w then 1 else 0) * z := by
            rw [hsum, add_comm w]; congr 1; simp [Finset.sum_ite_eq', hw]
        _ = ∑ z ∈ T, Multiset.count z (w ::ₘ M) * z := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Multiset.count_cons, add_mul]

private lemma finset_multiset_card_and_sum (T : Finset ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ T, Multiset.replicate (f a) a).card = ∑ a ∈ T, f a ∧
      (∑ a ∈ T, Multiset.replicate (f a) a).sum = ∑ a ∈ T, f a * a ∧
      ∀ z ∈ ∑ a ∈ T, Multiset.replicate (f a) a, z ∈ T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    obtain ⟨hcard, hsum, hmem⟩ := ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨by rw [Multiset.card_add, Multiset.card_replicate, hcard],
      by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum], fun z hz ↦ ?_⟩
    rcases Multiset.mem_add.mp hz with hza | hzT
    · exact Finset.mem_insert.mpr (Or.inl (Multiset.eq_of_mem_replicate hza))
    · exact Finset.mem_insert_of_mem (hmem z hzT)

private lemma sum_sub_add_min_mul (T : Finset ℕ) (f g : ℕ → ℕ) :
    (∑ a ∈ T, (f a - g a) * a) + ∑ a ∈ T, min (f a) (g a) * a = ∑ a ∈ T, f a * a := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← add_mul]; congr 1; omega

private lemma sym_eq_of_insert_zero_mem {h : ℕ} {S : Finset ℕ} (h0 : 0 ∈ S)
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) {b : ℕ} (hb : b ∉ S)
    (hno : ¬ ∃ (x₀ : ℕ) (x y : ℕ → ℕ),
      1 ≤ x₀ ∧ x₀ + ∑ a ∈ S.erase 0, x a ≤ h ∧ ∑ a ∈ S.erase 0, y a ≤ h ∧
      (∀ a ∈ S.erase 0, x a * y a = 0) ∧
      x₀ * b + ∑ a ∈ S.erase 0, x a * a = ∑ a ∈ S.erase 0, y a * a)
    {u v : Sym ℕ h} (hu : ∀ z ∈ u, z ∈ insert b S) (hv : ∀ z ∈ v, z ∈ insert b S)
    (huv : (u : Multiset ℕ).sum = (v : Multiset ℕ).sum)
    (hle_b : Multiset.count b (v : Multiset ℕ) ≤ Multiset.count b (u : Multiset ℕ)) :
    u = v := by
  have hT_eq : insert b S = insert b (insert 0 (S.erase 0)) := by rw [Finset.insert_erase h0]
  have hb_not_0S : b ∉ insert 0 (S.erase 0) := by rw [Finset.insert_erase h0]; exact hb
  have h0_not_Spos : (0 : ℕ) ∉ S.erase 0 := Finset.notMem_erase 0 S
  obtain ⟨hUcard, hUsum⟩ := multiset_card_and_sum_eq_of_subset (M := (u : Multiset ℕ)) hu
  obtain ⟨hVcard, hVsum⟩ := multiset_card_and_sum_eq_of_subset (M := (v : Multiset ℕ)) hv
  rw [hT_eq, Finset.sum_insert hb_not_0S, Finset.sum_insert h0_not_Spos]
    at hUcard hUsum hVcard hVsum
  simp only [mul_zero, zero_add] at hUsum hVsum
  rcases eq_or_lt_of_le hle_b with heq_b | hlt_b
  · let U' : Multiset ℕ :=
      Multiset.replicate (Multiset.count b (u : Multiset ℕ)) 0 + (u : Multiset ℕ).filter (· ≠ b)
    let V' : Multiset ℕ :=
      Multiset.replicate (Multiset.count b (v : Multiset ℕ)) 0 + (v : Multiset ℕ).filter (· ≠ b)
    have hUd := multiset_eq_replicate_add_filter_ne (u : Multiset ℕ) b
    have hVd := multiset_eq_replicate_add_filter_ne (v : Multiset ℕ) b
    have hU'_card : U'.card = h := by
      simpa [U', Multiset.card_replicate] using
        (congrArg Multiset.card hUd).symm.trans Sym.card_coe
    have hV'_card : V'.card = h := by
      simpa [V', Multiset.card_replicate] using
        (congrArg Multiset.card hVd).symm.trans Sym.card_coe
    let u' : Sym ℕ h := ⟨U', hU'_card⟩
    let v' : Sym ℕ h := ⟨V', hV'_card⟩
    have hu'S : ∀ z ∈ u', z ∈ (S : Set ℕ) := fun z hz ↦ by
      rcases Multiset.mem_add.mp hz with hz0 | hzf
      · exact Finset.mem_coe.mpr ((Multiset.eq_of_mem_replicate hz0).symm ▸ h0)
      · obtain ⟨hzm, hzb⟩ := Multiset.mem_filter.mp hzf
        exact Finset.mem_coe.mpr ((Finset.mem_insert.mp (hu z hzm)).resolve_left hzb)
    have hv'S : ∀ z ∈ v', z ∈ (S : Set ℕ) := fun z hz ↦ by
      rcases Multiset.mem_add.mp hz with hz0 | hzf
      · exact Finset.mem_coe.mpr ((Multiset.eq_of_mem_replicate hz0).symm ▸ h0)
      · obtain ⟨hzm, hzb⟩ := Multiset.mem_filter.mp hzf
        exact Finset.mem_coe.mpr ((Finset.mem_insert.mp (hv z hzm)).resolve_left hzb)
    have hu'v'_sum : (u' : Multiset ℕ).sum = (v' : Multiset ℕ).sum := by
      have hsU : (u : Multiset ℕ).sum = Multiset.count b (u : Multiset ℕ) * b + U'.sum := by
        simpa [U', Multiset.sum_replicate] using congrArg Multiset.sum hUd
      have hsV : (v : Multiset ℕ).sum = Multiset.count b (v : Multiset ℕ) * b + V'.sum := by
        simpa [V', Multiset.sum_replicate] using congrArg Multiset.sum hVd
      change U'.sum = V'.sum
      have hsum_eq' := hsU.symm.trans (huv.trans hsV)
      rw [heq_b] at hsum_eq'
      exact Nat.add_left_cancel hsum_eq'
    have hUV'_eq : U' = V' := congrArg Sym.toMultiset
      (addSidonOfOrder_one_iff_eq.mp hS u' v' hu'S hv'S hu'v'_sum)
    have hfilt_eq : (u : Multiset ℕ).filter (· ≠ b) = (v : Multiset ℕ).filter (· ≠ b) := by
      dsimp only [U', V'] at hUV'_eq; rw [heq_b] at hUV'_eq; exact add_left_cancel hUV'_eq
    exact sym_ext (by rw [hUd, hVd, heq_b, hfilt_eq])
  · exfalso
    let cu : ℕ → ℕ := fun z ↦ Multiset.count z (u : Multiset ℕ)
    let cv : ℕ → ℕ := fun z ↦ Multiset.count z (v : Multiset ℕ)
    refine hno ⟨cu b - cv b, fun a ↦ cu a - cv a, fun a ↦ cv a - cu a,
      by dsimp only [cu, cv]; omega, ?_, ?_, fun a _ ↦ ?_, ?_⟩
    · dsimp only [cu, cv]
      calc (Multiset.count b (u : Multiset ℕ) - Multiset.count b (v : Multiset ℕ)) +
            ∑ a ∈ S.erase 0,
              (Multiset.count a (u : Multiset ℕ) - Multiset.count a (v : Multiset ℕ))
          ≤ Multiset.count b (u : Multiset ℕ) +
              ∑ a ∈ S.erase 0, Multiset.count a (u : Multiset ℕ) :=
            Nat.add_le_add (Nat.sub_le _ _) (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _)
        _ ≤ Multiset.count b (u : Multiset ℕ) +
              (Multiset.count 0 (u : Multiset ℕ) +
                ∑ a ∈ S.erase 0, Multiset.count a (u : Multiset ℕ)) := by omega
        _ = h := hUcard.symm.trans Sym.card_coe
    · dsimp only [cu, cv]
      calc ∑ a ∈ S.erase 0,
            (Multiset.count a (v : Multiset ℕ) - Multiset.count a (u : Multiset ℕ))
          ≤ ∑ a ∈ S.erase 0, Multiset.count a (v : Multiset ℕ) :=
            Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _
        _ ≤ Multiset.count b (v : Multiset ℕ) +
              (Multiset.count 0 (v : Multiset ℕ) +
                ∑ a ∈ S.erase 0, Multiset.count a (v : Multiset ℕ)) := by omega
        _ = h := hVcard.symm.trans Sym.card_coe
    · dsimp only [cu, cv]
      rcases le_total (Multiset.count a (u : Multiset ℕ))
          (Multiset.count a (v : Multiset ℕ)) with hle | hge
      · rw [Nat.sub_eq_zero_of_le hle, zero_mul]
      · rw [Nat.sub_eq_zero_of_le hge, mul_zero]
    · apply Nat.add_right_cancel (m := cv b * b + ∑ a ∈ S.erase 0, min (cu a) (cv a) * a)
      have hmin_sym : ∑ a ∈ S.erase 0, min (cu a) (cv a) * a =
          ∑ a ∈ S.erase 0, min (cv a) (cu a) * a :=
        Finset.sum_congr rfl fun a _ ↦ by rw [min_comm]
      have hL : (cu b - cv b) * b + (∑ a ∈ S.erase 0, (cu a - cv a) * a) +
          (cv b * b + ∑ a ∈ S.erase 0, min (cu a) (cv a) * a) = (u : Multiset ℕ).sum := by
        calc _
            = ((cu b - cv b) * b + cv b * b) +
                ((∑ a ∈ S.erase 0, (cu a - cv a) * a) +
                  ∑ a ∈ S.erase 0, min (cu a) (cv a) * a) := by ring
          _ = cu b * b + ∑ a ∈ S.erase 0, cu a * a := by
              rw [← add_mul, Nat.sub_add_cancel hlt_b.le, sum_sub_add_min_mul]
          _ = (u : Multiset ℕ).sum := hUsum.symm
      have hR : (∑ a ∈ S.erase 0, (cv a - cu a) * a) +
          (cv b * b + ∑ a ∈ S.erase 0, min (cu a) (cv a) * a) = (v : Multiset ℕ).sum := by
        calc _
            = cv b * b + ((∑ a ∈ S.erase 0, (cv a - cu a) * a) +
                ∑ a ∈ S.erase 0, min (cv a) (cu a) * a) := by rw [hmin_sym]; ring
          _ = cv b * b + ∑ a ∈ S.erase 0, cv a * a := by rw [sum_sub_add_min_mul]
          _ = (v : Multiset ℕ).sum := hVsum.symm
      exact hL.trans (huv.trans hR.symm)

/-- **Reduced-multiplicity collision criterion**: when `1 ≤ h`, `0 ∈ S`, `S` is a finite additive
$B_h[1]$ set in `ℕ`, and `b ∉ S`, adjoining `b` to `S` preserves the $B_h[1]$ property if and only
if no positive multiple `x₀ * b` (`1 ≤ x₀`) satisfies a support-disjoint linear relation over
`S.erase 0` of total multiplicity at most `h` on each side. -/
theorem isAddSidonOfOrder_insert_zero_mem_iff {h : ℕ} (hh : 1 ≤ h) {S : Finset ℕ} (h0 : 0 ∈ S)
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) {b : ℕ} (hb : b ∉ S) :
    Set.IsAddSidonOfOrder ((insert b S : Finset ℕ) : Set ℕ) h 1 ↔
      ¬ ∃ (x₀ : ℕ) (x y : ℕ → ℕ),
        1 ≤ x₀ ∧
        x₀ + ∑ a ∈ S.erase 0, x a ≤ h ∧
        ∑ a ∈ S.erase 0, y a ≤ h ∧
        (∀ a ∈ S.erase 0, x a * y a = 0) ∧
        x₀ * b + ∑ a ∈ S.erase 0, x a * a = ∑ a ∈ S.erase 0, y a * a := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh) with ⟨h', rfl⟩
  refine ⟨fun hIns ⟨x₀, x, y, hx₀, hx_le, hy_le, _, heq⟩ ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨hcx, hsx, hmx⟩ := finset_multiset_card_and_sum (S.erase 0) x
    obtain ⟨hcy, hsy, hmy⟩ := finset_multiset_card_and_sum (S.erase 0) y
    let rx : ℕ := (h' + 1) - (x₀ + ∑ a ∈ S.erase 0, x a)
    let ry : ℕ := (h' + 1) - ∑ a ∈ S.erase 0, y a
    let M₁ : Multiset ℕ :=
      Multiset.replicate x₀ b + Multiset.replicate rx 0 +
        ∑ a ∈ S.erase 0, Multiset.replicate (x a) a
    let M₂ : Multiset ℕ :=
      Multiset.replicate ry 0 + ∑ a ∈ S.erase 0, Multiset.replicate (y a) a
    have hM₁_card : M₁.card = h' + 1 := by
      simp only [M₁, Multiset.card_add, Multiset.card_replicate, hcx]; omega
    have hM₂_card : M₂.card = h' + 1 := by
      simp only [M₂, Multiset.card_add, Multiset.card_replicate, hcy]; omega
    let m₁ : Sym ℕ (h' + 1) := ⟨M₁, hM₁_card⟩
    let m₂ : Sym ℕ (h' + 1) := ⟨M₂, hM₂_card⟩
    have hm₁_mem : ∀ z ∈ m₁, z ∈ ((insert b S : Finset ℕ) : Set ℕ) := fun z hz ↦ by
      rw [Finset.mem_coe, Finset.mem_insert]
      rcases Multiset.mem_add.mp hz with hz1 | hz2
      · rcases Multiset.mem_add.mp hz1 with hzb | hz0
        · exact Or.inl (Multiset.eq_of_mem_replicate hzb)
        · exact Or.inr ((Multiset.eq_of_mem_replicate hz0).symm ▸ h0)
      · exact Or.inr (Finset.erase_subset 0 S (hmx z hz2))
    have hm₂_S : ∀ z ∈ M₂, z ∈ S := fun z hz ↦ by
      rcases Multiset.mem_add.mp hz with hz0 | hzy
      · exact (Multiset.eq_of_mem_replicate hz0).symm ▸ h0
      · exact Finset.erase_subset 0 S (hmy z hzy)
    have hm₂_mem : ∀ z ∈ m₂, z ∈ ((insert b S : Finset ℕ) : Set ℕ) := fun z hz ↦
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hm₂_S z hz))
    have hsum_eq : (m₁ : Multiset ℕ).sum = (m₂ : Multiset ℕ).sum := by
      change M₁.sum = M₂.sum
      simp only [M₁, M₂, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_zero,
        add_zero, zero_add, hsx, hsy, heq]
    have hM_eq : M₁ = M₂ := congrArg Sym.toMultiset
      (addSidonOfOrder_one_iff_eq.mp hIns m₁ m₂ hm₁_mem hm₂_mem hsum_eq)
    have hb_in_M₁ : b ∈ M₁ :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
        (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    exact hb (hm₂_S b (hM_eq ▸ hb_in_M₁))
  · rw [addSidonOfOrder_one_iff_eq]
    intro m₁ m₂ hm₁ hm₂ hm_sum
    have hm₁_ins : ∀ z ∈ m₁, z ∈ insert b S := fun z hz ↦ Finset.mem_coe.mp (hm₁ z hz)
    have hm₂_ins : ∀ z ∈ m₂, z ∈ insert b S := fun z hz ↦ Finset.mem_coe.mp (hm₂ z hz)
    rcases le_total (Multiset.count b (m₂ : Multiset ℕ)) (Multiset.count b (m₁ : Multiset ℕ)) with
      hle | hge
    · exact sym_eq_of_insert_zero_mem h0 hS hb hno hm₁_ins hm₂_ins hm_sum hle
    · exact (sym_eq_of_insert_zero_mem h0 hS hb hno hm₂_ins hm₁_ins hm_sum.symm hge).symm

/-- The greedy $B_h$-extension operator: returns the least positively $B_h$-admissible integer over
`S` when `S` is an additive $B_h[1]$ set, and `0` otherwise. -/
def greedyBhNext (h : ℕ) (S : Finset ℕ) : ℕ :=
  if hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1 then Nat.find (exists_isBhExt hS) else 0

/-- Definitional equality unfolding `Nat.greedyBhNext`. -/
theorem greedyBhNext_def (h : ℕ) (S : Finset ℕ) :
    greedyBhNext h S =
      if hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1 then Nat.find (exists_isBhExt hS) else 0 :=
  rfl

/-- When `S` is an additive $B_h[1]$ set, `Nat.greedyBhNext h S` is positively $B_h$-admissible over
`S`. -/
theorem isBhExt_greedyBhNext {h : ℕ} {S : Finset ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) :
    IsBhExt h S (greedyBhNext h S) := by
  simp only [greedyBhNext_def, hS, ↓reduceDIte]
  exact Nat.find_spec (exists_isBhExt hS)

/-- When `S` is an additive $B_h[1]$ set, `Nat.greedyBhNext h S` is strictly positive. -/
theorem greedyBhNext_pos {h : ℕ} {S : Finset ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) :
    0 < greedyBhNext h S :=
  (isBhExt_greedyBhNext hS).pos

/-- When `S` is an additive $B_h[1]$ set, `Nat.greedyBhNext h S` does not belong to `S`. -/
theorem greedyBhNext_notMem {h : ℕ} {S : Finset ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) :
    greedyBhNext h S ∉ S :=
  (isBhExt_greedyBhNext hS).notMem

/-- Minimality upper bound: any positively $B_h$-admissible `b` over `S` satisfies
`Nat.greedyBhNext h S ≤ b`. -/
theorem greedyBhNext_le {h : ℕ} {S : Finset ℕ} {b : ℕ} (hb : IsBhExt h S b) :
    greedyBhNext h S ≤ b := by
  simp only [greedyBhNext_def, hb.isAddSidonOfOrder_base, ↓reduceDIte]
  exact Nat.find_min' (exists_isBhExt hb.isAddSidonOfOrder_base) hb

/-- Every integer strictly below `Nat.greedyBhNext h S` fails positive $B_h$-admissibility when `S`
is an additive $B_h[1]$ set. -/
theorem not_isBhExt_of_lt_greedyBhNext {h : ℕ} {S : Finset ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) {c : ℕ} (hlt : c < greedyBhNext h S) :
    ¬ IsBhExt h S c := by
  simp only [greedyBhNext_def, hS, ↓reduceDIte] at hlt
  exact Nat.find_min (exists_isBhExt hS) hlt

/-- Uniqueness characterization of `Nat.greedyBhNext h S` when `S` is an additive $B_h[1]$ set. -/
theorem greedyBhNext_eq_iff {h : ℕ} {S : Finset ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) h 1) {b : ℕ} :
    greedyBhNext h S = b ↔ IsBhExt h S b ∧ ∀ c < b, ¬ IsBhExt h S c := by
  simp only [greedyBhNext_def, hS, ↓reduceDIte]
  exact Nat.find_eq_iff (exists_isBhExt hS)

/-- Fallback value of `Nat.greedyBhNext h S` when `S` is not an additive $B_h[1]$ set. -/
theorem greedyBhNext_of_not_isAddSidonOfOrder {h : ℕ} {S : Finset ℕ}
    (hS : ¬ Set.IsAddSidonOfOrder (S : Set ℕ) h 1) :
    greedyBhNext h S = 0 := by
  simp only [greedyBhNext_def, hS, ↓reduceDIte]

/-! ### The Greedy $B_h$-Sequence and Infinite Greedy $B_h$-Set -/

/-- Finite prefix `A_k(h) = {a_0(h), ..., a_k(h)}` of the greedy $B_h$-sequence starting from
`A_0(h) = {0}`. -/
def greedyBhPrefix (h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => insert (greedyBhNext h (greedyBhPrefix h k)) (greedyBhPrefix h k)

/-- Definitional case equation unfolding `Nat.greedyBhPrefix`. -/
theorem greedyBhPrefix_def (h k : ℕ) :
    greedyBhPrefix h k =
      match k with
      | 0 => {0}
      | m + 1 => insert (greedyBhNext h (greedyBhPrefix h m)) (greedyBhPrefix h m) := by
  cases k <;> rfl

/-- Initial prefix `A_0(h) = {0}` of the greedy $B_h$-sequence. -/
@[simp, grind =]
theorem greedyBhPrefix_zero (h : ℕ) : greedyBhPrefix h 0 = {0} :=
  rfl

/-- Stepwise recurrence `A_{k+1}(h) = insert (greedyBhNext h (A_k(h))) (A_k(h))`. -/
theorem greedyBhPrefix_succ (h k : ℕ) :
    greedyBhPrefix h (k + 1) = insert (greedyBhNext h (greedyBhPrefix h k)) (greedyBhPrefix h k) :=
  rfl

/-- The greedy $B_h$-sequence `a_k(h)` in `ℕ` starting at `a_0(h) = 0` and choosing at index
`k + 1` the least positive $B_h$-admissible integer over `Nat.greedyBhPrefix h k`. -/
def greedyBhSeq (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => greedyBhNext h (greedyBhPrefix h k)

/-- Definitional case equation unfolding `Nat.greedyBhSeq`. -/
theorem greedyBhSeq_def (h k : ℕ) :
    greedyBhSeq h k =
      match k with
      | 0 => 0
      | m + 1 => greedyBhNext h (greedyBhPrefix h m) := by
  cases k <;> rfl

/-- Initial term `a_0(h) = 0` of the greedy $B_h$-sequence. -/
@[simp, grind =]
theorem greedyBhSeq_zero (h : ℕ) : greedyBhSeq h 0 = 0 :=
  rfl

/-- Stepwise recurrence `a_{k+1}(h) = greedyBhNext h (greedyBhPrefix h k)`. -/
theorem greedyBhSeq_succ (h k : ℕ) :
    greedyBhSeq h (k + 1) = greedyBhNext h (greedyBhPrefix h k) :=
  rfl

/-- The infinite greedy $B_h$-set `A(h) = Set.range (Nat.greedyBhSeq h) ⊆ ℕ`. -/
def greedyBhSet (h : ℕ) : Set ℕ :=
  Set.range (greedyBhSeq h)

/-- Definitional equality unfolding `Nat.greedyBhSet`. -/
theorem greedyBhSet_def (h : ℕ) : greedyBhSet h = Set.range (greedyBhSeq h) :=
  rfl

/-- Membership characterization of `Nat.greedyBhSet`. -/
@[simp, grind =]
theorem mem_greedyBhSet_iff {h x : ℕ} :
    x ∈ greedyBhSet h ↔ ∃ k, greedyBhSeq h k = x :=
  Iff.rfl

/-- Every finite prefix `Nat.greedyBhPrefix h k` contains `0`. -/
theorem zero_mem_greedyBhPrefix (h k : ℕ) : 0 ∈ greedyBhPrefix h k := by
  induction k with
  | zero => simp
  | succ k ih => rw [greedyBhPrefix_succ]; exact Finset.mem_insert_of_mem ih

/-- Every finite prefix `Nat.greedyBhPrefix h k` is an additive $B_h[1]$ set. -/
theorem isAddSidonOfOrder_greedyBhPrefix (h k : ℕ) :
    Set.IsAddSidonOfOrder ((greedyBhPrefix h k : Finset ℕ) : Set ℕ) h 1 := by
  induction k with
  | zero =>
    rw [greedyBhPrefix_zero]
    have hsub : ((({0} : Finset ℕ) : Set ℕ)).Subsingleton := by simp [Set.subsingleton_singleton]
    exact hsub.isAddSidonOfOrder le_rfl
  | succ k ih =>
    rw [greedyBhPrefix_succ]
    exact (isBhExt_greedyBhNext ih).isAddSidonOfOrder

/-- Each step `Nat.greedyBhSeq h (k + 1)` is positively $B_h$-admissible over
`Nat.greedyBhPrefix h k`. -/
theorem isBhExt_greedyBhSeq_succ (h k : ℕ) :
    IsBhExt h (greedyBhPrefix h k) (greedyBhSeq h (k + 1)) := by
  rw [greedyBhSeq_succ]
  exact isBhExt_greedyBhNext (isAddSidonOfOrder_greedyBhPrefix h k)

/-- Every natural number strictly below `Nat.greedyBhSeq h (k + 1)` fails positive
$B_h$-admissibility over `Nat.greedyBhPrefix h k`. -/
theorem not_isBhExt_of_lt_greedyBhSeq_succ {h k c : ℕ} (hc : c < greedyBhSeq h (k + 1)) :
    ¬ IsBhExt h (greedyBhPrefix h k) c := by
  rw [greedyBhSeq_succ] at hc
  exact not_isBhExt_of_lt_greedyBhNext (isAddSidonOfOrder_greedyBhPrefix h k) hc

/-- Minimality bound: `Nat.greedyBhSeq h (k + 1) ≤ b` for every positively $B_h$-admissible `b`
over `Nat.greedyBhPrefix h k`. -/
theorem greedyBhSeq_succ_le_of_isBhExt {h k b : ℕ} (hb : IsBhExt h (greedyBhPrefix h k) b) :
    greedyBhSeq h (k + 1) ≤ b := by
  rw [greedyBhSeq_succ]
  exact greedyBhNext_le hb

/-- Image representation: `Nat.greedyBhPrefix h k = (Finset.Iic k).image (Nat.greedyBhSeq h)`. -/
theorem greedyBhPrefix_eq_image_Iic (h k : ℕ) :
    greedyBhPrefix h k = (Finset.Iic k).image (greedyBhSeq h) := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
      ext i; simp [Nat.le_succ_iff, or_comm]
    rw [greedyBhPrefix_succ, ← greedyBhSeq_succ, ih, hIic, Finset.image_insert]

/-- Membership characterization of `Nat.greedyBhPrefix h k` in terms of `Nat.greedyBhSeq h`. -/
theorem mem_greedyBhPrefix_iff {h k x : ℕ} :
    x ∈ greedyBhPrefix h k ↔ ∃ i ≤ k, greedyBhSeq h i = x := by
  rw [greedyBhPrefix_eq_image_Iic]
  simp

/-- The greedy $B_h$-sequence `Nat.greedyBhSeq h` is strictly increasing for every `h : ℕ`. -/
theorem strictMono_greedyBhSeq (h : ℕ) : StrictMono (greedyBhSeq h) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  cases k with
  | zero => simpa using (isBhExt_greedyBhSeq_succ h 0).pos
  | succ m =>
    have hb := isBhExt_greedyBhSeq_succ h (m + 1)
    have hsub : greedyBhPrefix h m ⊆ greedyBhPrefix h (m + 1) := by
      rw [greedyBhPrefix_succ]; exact Finset.subset_insert _ _
    have hle := greedyBhSeq_succ_le_of_isBhExt (hb.mono hsub)
    have hmem : greedyBhSeq h (m + 1) ∈ greedyBhPrefix h (m + 1) :=
      mem_greedyBhPrefix_iff.mpr ⟨m + 1, le_rfl, rfl⟩
    exact lt_of_le_of_ne hle fun heq ↦ hb.notMem (heq ▸ hmem)

/-- Every term `Nat.greedyBhSeq h k` with `1 ≤ k` is strictly positive. -/
theorem greedyBhSeq_pos {h k : ℕ} (hk : 1 ≤ k) : 0 < greedyBhSeq h k := by
  simpa using strictMono_greedyBhSeq h (Nat.pos_of_ne_zero (by omega) : 0 < k)

/-- The finite prefix `Nat.greedyBhPrefix h k` has cardinality `k + 1`. -/
theorem card_greedyBhPrefix (h k : ℕ) : #(greedyBhPrefix h k) = k + 1 := by
  rw [greedyBhPrefix_eq_image_Iic,
    Finset.card_image_of_injective _ (strictMono_greedyBhSeq h).injective, Nat.card_Iic]

/-- Order-theoretic characterization of `Nat.greedyBhSeq h (k + 1)`: it equals `b` if and only if
`greedyBhSeq h k < b`, adjoining `b` to `greedyBhPrefix h k` preserves the $B_h[1]$ property, and
every `c` strictly between `greedyBhSeq h k` and `b` breaks the $B_h[1]$ property. -/
theorem greedyBhSeq_succ_eq_iff {h k b : ℕ} :
    greedyBhSeq h (k + 1) = b ↔
      greedyBhSeq h k < b ∧
      Set.IsAddSidonOfOrder ((insert b (greedyBhPrefix h k) : Finset ℕ) : Set ℕ) h 1 ∧
      ∀ c, greedyBhSeq h k < c → c < b →
        ¬ Set.IsAddSidonOfOrder ((insert c (greedyBhPrefix h k) : Finset ℕ) : Set ℕ) h 1 := by
  refine ⟨?_, fun ⟨hgt, hsid, hmin⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨strictMono_greedyBhSeq h (Nat.lt_succ_self k),
      (isBhExt_greedyBhSeq_succ h k).isAddSidonOfOrder, fun c hgt hlt hc_sid ↦ ?_⟩
    have hc_notMem : c ∉ greedyBhPrefix h k := fun hc_mem ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_greedyBhPrefix_iff.mp hc_mem
      exact not_le_of_gt hgt ((strictMono_greedyBhSeq h).monotone hi)
    exact not_isBhExt_of_lt_greedyBhSeq_succ hlt ⟨by omega, hc_notMem, hc_sid⟩
  · rw [greedyBhSeq_succ, greedyBhNext_eq_iff (isAddSidonOfOrder_greedyBhPrefix h k)]
    have hb_notMem : b ∉ greedyBhPrefix h k := fun hb_mem ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_greedyBhPrefix_iff.mp hb_mem
      exact not_le_of_gt hgt ((strictMono_greedyBhSeq h).monotone hi)
    refine ⟨⟨by omega, hb_notMem, hsid⟩, fun c hcb hc_ext ↦ ?_⟩
    rcases lt_or_ge (greedyBhSeq h k) c with hkc | hck
    · exact hmin c hkc hcb hc_ext.isAddSidonOfOrder
    · have hc_pos : 0 < c := hc_ext.pos
      have hk_mem : greedyBhSeq h k ∈ greedyBhPrefix h k :=
        mem_greedyBhPrefix_iff.mpr ⟨k, le_rfl, rfl⟩
      have hck_lt : c < greedyBhSeq h k :=
        lt_of_le_of_ne hck fun heq ↦ hc_ext.notMem (heq ▸ hk_mem)
      cases k with
      | zero => simp at hck_lt
      | succ m =>
        have hsub : greedyBhPrefix h m ⊆ greedyBhPrefix h (m + 1) := by
          rw [greedyBhPrefix_succ]; exact Finset.subset_insert _ _
        exact not_isBhExt_of_lt_greedyBhSeq_succ hck_lt (hc_ext.mono hsub)

/-- The greedy $B_h$-set `Nat.greedyBhSet h` is an additive $B_h[1]$ set in `ℕ`. -/
theorem isAddSidonOfOrder_greedyBhSet (h : ℕ) :
    Set.IsAddSidonOfOrder (greedyBhSet h) h 1 := by
  rw [Set.isAddSidonOfOrder_iff]
  intro p F hF
  refine Set.isAddSidonOfOrder_iff.mp (isAddSidonOfOrder_greedyBhPrefix h p) p F fun m hm ↦ ?_
  refine ⟨fun x hx ↦ ?_, (hF m hm).2⟩
  obtain ⟨i, rfl⟩ := mem_greedyBhSet_iff.mp ((hF m hm).1 x hx)
  have hx_le : greedyBhSeq h i ≤ p := (Multiset.le_sum_of_mem hx).trans_eq (hF m hm).2
  exact Finset.mem_coe.mpr (mem_greedyBhPrefix_iff.mpr
    ⟨i, ((strictMono_greedyBhSeq h).id_le i).trans hx_le, rfl⟩)

/-- The greedy $B_h$-set `Nat.greedyBhSet h` is infinite for every `h : ℕ`. -/
theorem infinite_greedyBhSet (h : ℕ) : (greedyBhSet h).Infinite := by
  rw [greedyBhSet_def]
  exact Set.infinite_range_of_injective (strictMono_greedyBhSeq h).injective

/-! ### Special Cases ($h = 1, 2$), Geometric Upper Bounds, and Initial Terms -/

/-- At order `h = 1`, the greedy $B_1$-sequence is the identity `greedyBhSeq 1 k = k`. -/
@[simp, grind =]
theorem greedyBhSeq_one_left (k : ℕ) : greedyBhSeq 1 k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine greedyBhSeq_succ_eq_iff.mpr ⟨by omega, Set.isAddSidonOfOrder_one le_rfl, ?_⟩
    intro c _ _; omega

/-- At order `h = 1`, the greedy $B_1$-set equals all of `ℕ`. -/
@[simp]
theorem greedyBhSet_one : greedyBhSet 1 = Set.univ := by
  ext x; simp [mem_greedyBhSet_iff]

/-- **Bridge to Mian–Chowla**: shifting the greedy $B_2$-sequence by `+ 1` yields the Mian–Chowla
greedy Sidon sequence `Nat.mianChowlaSeq`. -/
theorem greedyBhSeq_two_add_one (k : ℕ) : greedyBhSeq 2 k + 1 = mianChowlaSeq k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hmc := isPosSidonSeq_mianChowlaSeq
      have hm_eq : greedyBhSeq 2 m + 1 = mianChowlaSeq m := ih m (Nat.lt_succ_self m)
      have hm_lt : mianChowlaSeq m < mianChowlaSeq (m + 1) := hmc.strictMono (Nat.lt_succ_self m)
      let b : ℕ := mianChowlaSeq (m + 1) - 1
      have hb1 : b + 1 = mianChowlaSeq (m + 1) := by omega
      have hmb : greedyBhSeq 2 m < b := by omega
      have hbridge : ∀ d : ℕ, greedyBhSeq 2 m < d →
          (Set.IsAddSidonOfOrder ((insert d (greedyBhPrefix 2 m) : Finset ℕ) : Set ℕ) 2 1 ↔
            IsSidonExt mianChowlaSeq (m + 1) (d + 1)) := by
        intro d hd
        rw [← Set.isAddSidonOfOrder_image_add_right 1, Set.isAddSidonOfOrder_two_one_iff_isAddSidon,
          Set.isAddSidon_iff, isSidonExt_iff]
        let T : Set ℕ := (· + 1) '' ((insert d (greedyBhPrefix 2 m) : Finset ℕ) : Set ℕ)
        have hT_mem : ∀ x, x ∈ T ↔ x = d + 1 ∨ ∃ i ≤ m, mianChowlaSeq i = x := by
          intro x
          simp only [T, Set.mem_image, Finset.mem_coe, Finset.mem_insert, mem_greedyBhPrefix_iff]
          refine ⟨?_, ?_⟩
          · rintro ⟨y, rfl | ⟨i, hi, rfl⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨i, hi, (ih i (Nat.lt_succ_of_le hi)).symm⟩
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨d, Or.inl rfl, rfl⟩
            · exact ⟨greedyBhSeq 2 i, Or.inr ⟨i, hi, rfl⟩, ih i (Nat.lt_succ_of_le hi)⟩
        have hd_gt : ∀ i < m + 1, mianChowlaSeq i < d + 1 := fun i hi ↦
          calc mianChowlaSeq i
              ≤ mianChowlaSeq m := hmc.strictMono.monotone (Nat.le_of_lt_succ hi)
            _ = greedyBhSeq 2 m + 1 := hm_eq.symm
            _ < d + 1 := by omega
        refine ⟨fun hsid ↦ ⟨hd_gt, Nat.succ_pos d, fun i hi j hj l hl heq ↦ ?_⟩,
          fun ⟨_, _, hne⟩ u hu v hv w hw z hz heq ↦ ?_⟩
        · have hiT := (hT_mem _).mpr (Or.inr ⟨i, Nat.le_of_lt_succ hi, rfl⟩)
          have hjT := (hT_mem _).mpr (Or.inr ⟨j, Nat.le_of_lt_succ hj, rfl⟩)
          have hlT := (hT_mem _).mpr (Or.inr ⟨l, Nat.le_of_lt_succ hl, rfl⟩)
          rcases hsid hiT hjT hlT ((hT_mem _).mpr (Or.inl rfl)) heq with ⟨_, hjd⟩ | ⟨hid, _⟩
          · exact (hd_gt j hj).ne hjd
          · exact (hd_gt i hi).ne hid
        · rcases (hT_mem u).mp hu with rfl | ⟨i, hi, rfl⟩ <;>
            rcases (hT_mem v).mp hv with rfl | ⟨j, hj, rfl⟩ <;>
            rcases (hT_mem w).mp hw with rfl | ⟨p, hp, rfl⟩ <;>
            rcases (hT_mem z).mp hz with rfl | ⟨q, hq, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · have := hd_gt q (Nat.lt_succ_of_le hq); omega
          · have := hd_gt p (Nat.lt_succ_of_le hp); omega
          · have := hd_gt p (Nat.lt_succ_of_le hp); have := hd_gt q (Nat.lt_succ_of_le hq); omega
          · have := hd_gt j (Nat.lt_succ_of_le hj); omega
          · exact Or.inl ⟨rfl, by omega⟩
          · exact Or.inr ⟨rfl, by omega⟩
          · exact (hne p (Nat.lt_succ_of_le hp) q (Nat.lt_succ_of_le hq)
              j (Nat.lt_succ_of_le hj) (by omega)).elim
          · have := hd_gt i (Nat.lt_succ_of_le hi); omega
          · exact Or.inr ⟨by omega, rfl⟩
          · exact Or.inl ⟨by omega, rfl⟩
          · exact (hne p (Nat.lt_succ_of_le hp) q (Nat.lt_succ_of_le hq)
              i (Nat.lt_succ_of_le hi) (by omega)).elim
          · have := hd_gt i (Nat.lt_succ_of_le hi); have := hd_gt j (Nat.lt_succ_of_le hj); omega
          · exact (hne i (Nat.lt_succ_of_le hi) j (Nat.lt_succ_of_le hj)
              q (Nat.lt_succ_of_le hq) (by omega)).elim
          · exact (hne i (Nat.lt_succ_of_le hi) j (Nat.lt_succ_of_le hj)
              p (Nat.lt_succ_of_le hp) heq).elim
          · exact hmc.isAddSidon_range ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨p, rfl⟩ ⟨q, rfl⟩ heq
      have hb_ext : IsSidonExt mianChowlaSeq (m + 1) (b + 1) := by
        rw [hb1, mianChowlaSeq_eq_greedySidonNext (m + 1)]
        exact greedySidonNext_spec mianChowlaSeq (m + 1)
      have hb_eq : greedyBhSeq 2 (m + 1) = b := by
        refine greedyBhSeq_succ_eq_iff.mpr ⟨hmb, (hbridge b hmb).mpr hb_ext, fun c hmc_lt hcb ↦ ?_⟩
        rw [hbridge c hmc_lt]
        have hc_lt : c + 1 < greedySidonNext mianChowlaSeq (m + 1) := by
          rw [← mianChowlaSeq_eq_greedySidonNext (m + 1), ← hb1]; omega
        exact lt_greedySidonNext_imp_not_isSidonExt hc_lt
      rw [hb_eq, hb1]

/-- Expressing the greedy $B_2$-sequence in terms of `Nat.mianChowlaSeq`:
`greedyBhSeq 2 k = mianChowlaSeq k - 1`. -/
theorem greedyBhSeq_two_left (k : ℕ) : greedyBhSeq 2 k = mianChowlaSeq k - 1 := by
  rw [← greedyBhSeq_two_add_one k]; omega

private lemma sup_greedyBhPrefix (h k : ℕ) :
    (greedyBhPrefix h k).sup id = greedyBhSeq h k := by
  refine le_antisymm (Finset.sup_le fun x hx ↦ ?_)
    (Finset.le_sup (f := id) (mem_greedyBhPrefix_iff.mpr ⟨k, le_rfl, rfl⟩))
  obtain ⟨i, hi, rfl⟩ := mem_greedyBhPrefix_iff.mp hx
  exact (strictMono_greedyBhSeq h).monotone hi

/-- Stepwise geometric growth bound: for `1 ≤ h` and `k : ℕ`,
`greedyBhSeq h (k + 1) ≤ h * greedyBhSeq h k + 1`. -/
theorem greedyBhSeq_succ_le {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    greedyBhSeq h (k + 1) ≤ h * greedyBhSeq h k + 1 := by
  have hb := isBhExt_mul_sup_add_one hh (isAddSidonOfOrder_greedyBhPrefix h k)
  rw [sup_greedyBhPrefix] at hb
  exact greedyBhSeq_succ_le_of_isBhExt hb

/-- Nathanson's geometric sum upper bound: for `1 ≤ h` and `k : ℕ`,
`greedyBhSeq h k ≤ ∑ i ∈ Finset.range k, h ^ i`. -/
theorem greedyBhSeq_le_sum_pow {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    greedyBhSeq h k ≤ ∑ i ∈ Finset.range k, h ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc greedyBhSeq h (k + 1)
        ≤ h * greedyBhSeq h k + 1 := greedyBhSeq_succ_le hh k
      _ ≤ h * (∑ i ∈ Finset.range k, h ^ i) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left h ih) 1
      _ = (∑ i ∈ Finset.range k, h ^ (i + 1)) + h ^ 0 := by
          rw [Finset.mul_sum, pow_zero]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ pow_succ'.symm
      _ = ∑ i ∈ Finset.range (k + 1), h ^ i := (Finset.sum_range_succ' (h ^ ·) k).symm

/-- Elementary geometric tail inequality: for `2 ≤ h` and `2 ≤ k`,
`∑ i ∈ Finset.range k, h ^ i < h ^ (k - 1) + 2 * h ^ (k - 2)`. -/
theorem sum_pow_lt_pow_add_two_mul_pow {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range k, h ^ i < h ^ (k - 1) + 2 * h ^ (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have haux : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), h ^ i < 2 * h ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hmul : 2 * h ^ n ≤ h * h ^ n := Nat.mul_le_mul_right (h ^ n) hh
      calc (∑ i ∈ Finset.range (n + 1), h ^ i) + h ^ (n + 1)
          < 2 * h ^ n + h ^ (n + 1) := Nat.add_lt_add_right ih _
        _ ≤ h * h ^ n + h ^ (n + 1) := Nat.add_le_add_right hmul _
        _ = 2 * h ^ (n + 1) := by rw [← pow_succ', two_mul]
  have hm := haux m
  rw [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega,
    show 2 + m = (m + 1) + 1 by omega, Finset.sum_range_succ]
  omega

/-- Strict leading-term geometric bound: for `2 ≤ h` and `2 ≤ k`,
`greedyBhSeq h k < h ^ (k - 1) + 2 * h ^ (k - 2)`. -/
theorem greedyBhSeq_lt_pow_add_two_mul_pow {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    greedyBhSeq h k < h ^ (k - 1) + 2 * h ^ (k - 2) :=
  (greedyBhSeq_le_sum_pow (by omega) k).trans_lt (sum_pow_lt_pow_add_two_mul_pow hh hk)

/-- Exact first positive term of the greedy $B_h$-sequence: `greedyBhSeq h 1 = 1` for all
`1 ≤ h`. -/
@[simp, grind =]
theorem greedyBhSeq_one_right {h : ℕ} (hh : 1 ≤ h) : greedyBhSeq h 1 = 1 := by
  have hpos : 0 < greedyBhSeq h 1 := greedyBhSeq_pos le_rfl
  have hle := greedyBhSeq_succ_le hh 0
  simp only [greedyBhSeq_zero, mul_zero, zero_add] at hle
  omega

/-- Exact second positive term of the greedy $B_h$-sequence: `greedyBhSeq h 2 = h + 1` for all
`1 ≤ h`. -/
theorem greedyBhSeq_two_right {h : ℕ} (hh : 1 ≤ h) : greedyBhSeq h 2 = h + 1 := by
  have hle : greedyBhSeq h 2 ≤ h + 1 := by
    have h1 := greedyBhSeq_succ_le hh 1
    rw [greedyBhSeq_one_right hh, mul_one] at h1; exact h1
  by_contra hne
  have hlt : greedyBhSeq h 2 < h + 1 := lt_of_le_of_ne hle hne
  have hgt : 1 < greedyBhSeq h 2 := by
    simpa [greedyBhSeq_one_right hh] using strictMono_greedyBhSeq h (by omega : 1 < 2)
  have hpref1 : greedyBhPrefix h 1 = {0, 1} := by
    rw [greedyBhPrefix_succ, ← greedyBhSeq_succ, greedyBhPrefix_zero, greedyBhSeq_one_right hh]
    ext x; simp [or_comm]
  have herase1 : (greedyBhPrefix h 1).erase 0 = {1} := by
    rw [hpref1]; ext x; simp
  have hb_ext := isBhExt_greedyBhSeq_succ h 1
  have hno := (isAddSidonOfOrder_insert_zero_mem_iff hh (zero_mem_greedyBhPrefix h 1)
    (isAddSidonOfOrder_greedyBhPrefix h 1) hb_ext.notMem).mp hb_ext.isAddSidonOfOrder
  refine hno ⟨1, fun _ ↦ 0, fun _ ↦ greedyBhSeq h 2, le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [herase1]; simp [hh]
  · rw [herase1]; simp; omega
  · rw [herase1]; simp
  · rw [herase1]; simp

/-- Exact third positive term of the greedy $B_h$-sequence: `greedyBhSeq h 3 = h ^ 2 + h + 1` for
all `1 ≤ h`. -/
theorem greedyBhSeq_three_right {h : ℕ} (hh : 1 ≤ h) : greedyBhSeq h 3 = h ^ 2 + h + 1 := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · simp
  · have hle : greedyBhSeq h 3 ≤ h ^ 2 + h + 1 := by
      have h1 := greedyBhSeq_succ_le hh 2
      rw [greedyBhSeq_two_right hh] at h1
      calc greedyBhSeq h 3 ≤ h * (h + 1) + 1 := h1
        _ = h ^ 2 + h + 1 := by ring
    by_contra hne
    have hlt : greedyBhSeq h 3 < h ^ 2 + h + 1 := lt_of_le_of_ne hle hne
    let c : ℕ := greedyBhSeq h 3
    have hgt : h + 1 < c := by
      simpa [c, greedyBhSeq_two_right hh] using strictMono_greedyBhSeq h (by omega : 2 < 3)
    have hpref2 : greedyBhPrefix h 2 = {0, 1, h + 1} := by
      rw [greedyBhPrefix_succ, ← greedyBhSeq_succ, greedyBhPrefix_succ, ← greedyBhSeq_succ,
        greedyBhPrefix_zero, greedyBhSeq_one_right hh, greedyBhSeq_two_right hh]
      ext x; simp; tauto
    have herase2 : (greedyBhPrefix h 2).erase 0 = {1, h + 1} := by
      rw [hpref2]; ext x
      simp only [Finset.mem_erase, ne_eq, Finset.mem_insert, Finset.mem_singleton]; omega
    have h1_ne : (1 : ℕ) ≠ h + 1 := by omega
    have hh0 : h ≠ 0 := by omega
    have hb_ext := isBhExt_greedyBhSeq_succ h 2
    have hno := (isAddSidonOfOrder_insert_zero_mem_iff hh (zero_mem_greedyBhPrefix h 2)
      (isAddSidonOfOrder_greedyBhPrefix h 2) hb_ext.notMem).mp hb_ext.isAddSidonOfOrder
    let y₂ : ℕ := (c - 1) / h
    let r : ℕ := (c - 1) % h
    have hdiv : h * y₂ + r = c - 1 := Nat.div_add_mod (c - 1) h
    have hr_lt : r < h := Nat.mod_lt (c - 1) (by omega)
    have hc_eq : c = y₂ * h + r + 1 := by
      have : y₂ * h = h * y₂ := mul_comm y₂ h; omega
    have hy₂_pos : 1 ≤ y₂ := by
      rcases Nat.eq_zero_or_pos y₂ with hy0 | hpos
      · rw [hy0, mul_zero, zero_add] at hdiv; omega
      · exact hpos
    have hy₂_le : y₂ ≤ h := by
      by_contra hyh
      have hmul : h * (h + 1) ≤ h * y₂ := Nat.mul_le_mul_left h (by omega)
      have hsq : h ^ 2 + h = h * (h + 1) := by ring
      omega
    have hyh_eq : y₂ * (h + 1) = y₂ * h + y₂ := by ring
    rcases le_or_gt y₂ (r + 1) with hyr | hry
    · let y : ℕ → ℕ := fun a ↦ if a = 1 then r + 1 - y₂ else y₂
      have hy1 : y 1 = r + 1 - y₂ := by simp [y]
      have hy2 : y (h + 1) = y₂ := by simp [y, hh0]
      refine hno ⟨1, fun _ ↦ 0, y, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [herase2]; simp [hh]
      · rw [herase2, Finset.sum_pair h1_ne, hy1, hy2]; omega
      · rw [herase2]; simp
      · rw [herase2, Finset.sum_pair h1_ne, Finset.sum_pair h1_ne, hy1, hy2]
        simp only [zero_mul, add_zero, mul_one, one_mul]
        change c = r + 1 - y₂ + y₂ * (h + 1); omega
    · let x : ℕ → ℕ := fun a ↦ if a = 1 then y₂ - (r + 1) else 0
      let y : ℕ → ℕ := fun a ↦ if a = 1 then 0 else y₂
      have hx1 : x 1 = y₂ - (r + 1) := by simp [x]
      have hx2 : x (h + 1) = 0 := by simp [x, hh0]
      have hy1 : y 1 = 0 := by simp [y]
      have hy2 : y (h + 1) = y₂ := by simp [y, hh0]
      refine hno ⟨1, x, y, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [herase2, Finset.sum_pair h1_ne, hx1, hx2]; omega
      · rw [herase2, Finset.sum_pair h1_ne, hy1, hy2]; omega
      · rw [herase2]
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rw [hx1, hy1, mul_zero]
        · obtain rfl := Finset.mem_singleton.mp ha'; rw [hx2, zero_mul]
      · rw [herase2, Finset.sum_pair h1_ne, Finset.sum_pair h1_ne, hx1, hx2, hy1, hy2]
        simp only [mul_one, zero_mul, add_zero, zero_add, one_mul]
        change c + (y₂ - (r + 1)) = y₂ * (h + 1); omega

/-- Explicit evaluation of the four-element prefix `Nat.greedyBhPrefix h 3` for `1 ≤ h`. -/
theorem greedyBhPrefix_three {h : ℕ} (hh : 1 ≤ h) :
    greedyBhPrefix h 3 = {0, 1, h + 1, h ^ 2 + h + 1} := by
  rw [greedyBhPrefix_succ, ← greedyBhSeq_succ, greedyBhPrefix_succ, ← greedyBhSeq_succ,
    greedyBhPrefix_succ, ← greedyBhSeq_succ, greedyBhPrefix_zero, greedyBhSeq_one_right hh,
    greedyBhSeq_two_right hh, greedyBhSeq_three_right hh]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **Four-element prefix collision criterion**: for `1 ≤ h` and `b ∉ greedyBhPrefix h 3`,
`insert b (greedyBhPrefix h 3)` is an additive $B_h[1]$ set if and only if no support-disjoint
linear collision holds over `{1, h + 1, h ^ 2 + h + 1}` with positive `b`-multiplicity. -/
theorem isAddSidonOfOrder_insert_greedyBhPrefix_three_iff {h b : ℕ} (hh : 1 ≤ h)
    (hb : b ∉ greedyBhPrefix h 3) :
    Set.IsAddSidonOfOrder ((insert b (greedyBhPrefix h 3) : Finset ℕ) : Set ℕ) h 1 ↔
      ¬ ∃ x₀ x₁ x₂ x₃ y₁ y₂ y₃ : ℕ,
        1 ≤ x₀ ∧
        x₀ + x₁ + x₂ + x₃ ≤ h ∧
        y₁ + y₂ + y₃ ≤ h ∧
        x₁ * y₁ = 0 ∧
        x₂ * y₂ = 0 ∧
        x₃ * y₃ = 0 ∧
        x₀ * b + x₁ + x₂ * (h + 1) + x₃ * (h ^ 2 + h + 1) =
          y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1) := by
  rw [isAddSidonOfOrder_insert_zero_mem_iff hh (zero_mem_greedyBhPrefix h 3)
    (isAddSidonOfOrder_greedyBhPrefix h 3) hb]
  have hsq_pos : 1 ≤ h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := by omega
  have herase : (greedyBhPrefix h 3).erase 0 = {1, h + 1, h ^ 2 + h + 1} := by
    rw [greedyBhPrefix_three hh]; ext x
    simp only [Finset.mem_erase, ne_eq, Finset.mem_insert, Finset.mem_singleton]; omega
  have h1_notMem : (1 : ℕ) ∉ ({h + 1, h ^ 2 + h + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2_ne : h + 1 ≠ h ^ 2 + h + 1 := by omega
  have hsum_three : ∀ f : ℕ → ℕ,
      ∑ a ∈ (greedyBhPrefix h 3).erase 0, f a = f 1 + f (h + 1) + f (h ^ 2 + h + 1) := fun f ↦ by
    rw [herase, Finset.sum_insert h1_notMem, Finset.sum_pair h2_ne, ← add_assoc]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨x₀, x, y, hx₀, hx_le, hy_le, hdisj, heq⟩
    have hm1 : (1 : ℕ) ∈ (greedyBhPrefix h 3).erase 0 := by rw [herase]; simp
    have hm2 : h + 1 ∈ (greedyBhPrefix h 3).erase 0 := by rw [herase]; simp
    have hm3 : h ^ 2 + h + 1 ∈ (greedyBhPrefix h 3).erase 0 := by rw [herase]; simp
    rw [hsum_three] at hx_le hy_le
    rw [hsum_three, hsum_three] at heq
    refine ⟨x₀, x 1, x (h + 1), x (h ^ 2 + h + 1), y 1, y (h + 1), y (h ^ 2 + h + 1),
      hx₀, by omega, hy_le, hdisj 1 hm1, hdisj (h + 1) hm2, hdisj (h ^ 2 + h + 1) hm3, ?_⟩
    linarith
  · rintro ⟨x₀, x₁, x₂, x₃, y₁, y₂, y₃, hx₀, hx_le, hy_le, hxy₁, hxy₂, hxy₃, heq⟩
    let x : ℕ → ℕ := fun a ↦ if a = 1 then x₁ else if a = h + 1 then x₂ else x₃
    let y : ℕ → ℕ := fun a ↦ if a = 1 then y₁ else if a = h + 1 then y₂ else y₃
    have hx1 : x 1 = x₁ := by simp [x]
    have hx2 : x (h + 1) = x₂ := by simp [x, hh0]
    have hx3 : x (h ^ 2 + h + 1) = x₃ := by simp [x, hh0]
    have hy1 : y 1 = y₁ := by simp [y]
    have hy2 : y (h + 1) = y₂ := by simp [y, hh0]
    have hy3 : y (h ^ 2 + h + 1) = y₃ := by simp [y, hh0]
    refine ⟨x₀, x, y, hx₀, ?_, ?_, ?_, ?_⟩
    · rw [hsum_three, hx1, hx2, hx3]; omega
    · rw [hsum_three, hy1, hy2, hy3]; exact hy_le
    · rw [herase]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · rw [hx1, hy1]; exact hxy₁
      · rw [hx2, hy2]; exact hxy₂
      · rw [hx3, hy3]; exact hxy₃
    · rw [hsum_three, hsum_three, hx1, hx2, hx3, hy1, hy2, hy3]
      linarith

/-- Linear collision obstruction for `a_4(h)`: any `b` satisfying a support-disjoint linear
equation `b + x₁ + x₂ * (h + 1) = y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1)` with
`x₁ + x₂ ≤ h - 1` and `y₁ + y₂ + y₃ ≤ h` cannot equal `Nat.greedyBhSeq h 4`. -/
theorem greedyBhSeq_four_ne_of_linear_eq {h b x₁ x₂ y₁ y₂ y₃ : ℕ} (hh : 1 ≤ h)
    (hx : x₁ + x₂ ≤ h - 1) (hy : y₁ + y₂ + y₃ ≤ h)
    (hxy₁ : x₁ * y₁ = 0) (hxy₂ : x₂ * y₂ = 0)
    (heq : b + x₁ + x₂ * (h + 1) = y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1)) :
    greedyBhSeq h 4 ≠ b := by
  rintro rfl
  have hb_ext := isBhExt_greedyBhSeq_succ h 3
  have hnot := (isAddSidonOfOrder_insert_greedyBhPrefix_three_iff hh hb_ext.notMem).mp
    hb_ext.isAddSidonOfOrder
  exact hnot ⟨1, x₁, x₂, 0, y₁, y₂, y₃, le_rfl, by omega, hy, hxy₁, hxy₂, by simp,
    by simpa using heq⟩

end Nat
