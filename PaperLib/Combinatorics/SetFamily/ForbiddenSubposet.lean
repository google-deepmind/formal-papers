module

public import PaperLib.Combinatorics.SetFamily.Sperner
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Forbidden Weak Subposets, Extremal Function $\mathrm{ex}(n, P)$, and Boolean Tail Bounds

This module develops the foundational extremal theory of forbidden weak subposets in the Boolean
lattice $\mathcal{B}_n = \mathrm{Finset}\,(\mathrm{Fin}\,n)$, together with elementary
exponential-tilting tail bounds for families outside the near-central layers:

1. **Weak subposets**: `Order.IsWeakSubposet P Q` holds when there exists an injective monotone
   map $f : P \to Q$. This relation is reflexive, transitive, order-isomorphism invariant, self-dual
   under `OrderDual`, and respects finite cardinalities.
2. **$P$-free sets and poset characterizations**: `Set.IsPosetFree P s` asserts that $P$ is not a
   weak subposet of $s$. It is contravariant in $s$, covariant in $P$ under weak subposet inclusion,
   preserved by order embeddings and complementation duality (`Finset.compls`), and specializes
   canonically to `Set.IsChainFree k` for $P = \mathrm{Fin}\,(k + 1)$, to `IsAntichain (· ≤ ·)` for
   $P = \mathrm{Finset}\,(\mathrm{Fin}\,1)$, and to the four-element diamond configuration for
   $P = \mathrm{Finset}\,(\mathrm{Fin}\,2)$.
3. **Extremal poset function $\mathrm{ex}(n, P)$ and asymptotic density $\pi(P)$**:
   `Finset.posetEx n P` is the maximum cardinality of a $P$-free family in $\mathcal{B}_n$,
   evaluated exactly for $Q_1 = \mathrm{Finset}\,(\mathrm{Fin}\,1)$ via Sperner's theorem and for
   chains $\mathrm{Fin}\,(k + 1)$ via Erdős's $k$-Sperner theorem.
   `Finset.HasPosetAsymptoticDensity` captures convergence of
   $\mathrm{ex}(n, P) / \binom{n}{\lfloor n / 2 \rfloor}$ to $L \in \mathbb{R}$ and bridges to
   `Asymptotics.IsLittleO`.
4. **Near-central Boolean tail bounds**: combining the elementary bound
   $2^n \le (n + 1)\binom{n}{\lfloor n / 2 \rfloor}$ with exponential tilting via
   $\cosh(t/2) \le e^{t^2 / 8}$ yields the explicit Hoeffding tail bound
   $|\{X \subseteq [n] : \big||X| - n/2\big| \ge \delta\}| \le 2 \cdot 2^n e^{-2\delta^2 / n}$ and
   shows that for every $c > 0$ and $\theta > 1/2$, the layers with
   $\big||X| - n/2\big| \ge c n^\theta$ (or $> c n^\theta$) contribute
   $o\!\left(\binom{n}{\lfloor n / 2 \rfloor}\right)$ sets.

## Main declarations

- `Order.IsWeakSubposet`, `Order.isWeakSubposet_def`, `Order.isWeakSubposet_iff`,
  `Order.IsWeakSubposet.refl`, `Order.IsWeakSubposet.trans`, `Order.isWeakSubposet_congr`,
  `Order.isWeakSubposet_dual_iff`, `Order.IsWeakSubposet.card_le`,
  `Order.IsWeakSubposet.of_isEmpty`, `Order.isWeakSubposet_fin_two_finset_and_not`:
  weak subposet relation API and nontrivial witnesses.
- `Set.IsPosetFree`, `Set.isPosetFree_def`, `Set.isPosetFree_iff`, `Set.isPosetFree_empty`,
  `Set.not_isPosetFree_of_isEmpty`, `Set.IsPosetFree.anti`, `Set.IsPosetFree.mono_poset`,
  `Set.isPosetFree_congr_poset`, `Set.isPosetFree_image_orderEmbedding`,
  `Set.isPosetFree_image_orderIso`, `Finset.isPosetFree_of_card_lt`,
  `Finset.isPosetFree_compls_iff`, `Finset.isPosetFree_compls_finset_iff`:
  $P$-free predicate API, cardinality threshold, and complementation duality.
- `Set.isPosetFree_fin_succ_iff_isChainFree`, `Set.isPosetFree_finset_fin_one_iff_isAntichain`,
  `Set.isPosetFree_finset_fin_two_iff`, `Finset.isPosetFree_finset_fin_two_iff`,
  `Set.exists_isPosetFree_and_not_isPosetFree_finset_fin_two`:
  characterizations for chains, antichains, and the Boolean diamond $Q_2$.
- `Finset.posetEx`, `Finset.posetEx_def`, `Finset.bddAbove_image_card_isPosetFree`,
  `Finset.nonempty_image_card_isPosetFree`, `Finset.posetEx_of_isEmpty`, `Finset.posetEx_zero`,
  `Finset.exists_isPosetFree_card_eq_posetEx`, `Finset.card_le_posetEx`, `Finset.posetEx_le`,
  `Finset.posetEx_congr`, `Finset.posetEx_mono_poset`, `Finset.posetEx_dual`:
  extremal function $\mathrm{ex}(n, P)$ API.
- `Finset.posetEx_fin_one`, `Finset.posetEx_fin_succ`:
  exact Sperner and Erdős $k$-Sperner evaluations of $\mathrm{ex}(n, P)$.
- `Finset.HasPosetAsymptoticDensity`, `Finset.hasPosetAsymptoticDensity_def`,
  `Finset.hasPosetAsymptoticDensity_iff`, `Finset.HasPosetAsymptoticDensity.unique`,
  `Finset.HasPosetAsymptoticDensity.nonneg`, `Finset.hasPosetAsymptoticDensity_congr`,
  `Finset.hasPosetAsymptoticDensity_dual`, `Finset.HasPosetAsymptoticDensity.le_of_isWeakSubposet`,
  `Finset.hasPosetAsymptoticDensity_iff_isLittleO`, `Finset.hasPosetAsymptoticDensity_fin_one`,
  `Finset.not_hasPosetAsymptoticDensity_fin_one_two`,
  `Finset.exists_hasPosetAsymptoticDensity_and_not_hasPosetAsymptoticDensity`:
  asymptotic poset density $\pi(P)$ API and witnesses.
- `Finset.two_pow_le_succ_mul_choose_half`, `Finset.card_filter_le_abs_sub_le_two_mul_pow_mul_exp`,
  `Finset.tendsto_card_filter_rpow_le_abs_sub_div_choose_half`,
  `Finset.tendsto_card_filter_rpow_lt_abs_sub_div_choose_half`:
  near-central Boolean cube Hoeffding tail bounds and $o(\binom{n}{\lfloor n / 2 \rfloor})$ limits.

## References

* Boris Bukh, *Set families with a forbidden subposet*, arXiv:0803.3840 (2008) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

open Finset Filter
open scoped Asymptotics FinsetFamily Topology

namespace Order

section WeakSubposet

/-- A preorder $P$ is a weak subposet of a preorder $Q$ if there exists an injective monotone map
$f : P \to Q$. -/
def IsWeakSubposet (P Q : Type*) [Preorder P] [Preorder Q] : Prop :=
  ∃ f : P → Q, Function.Injective f ∧ Monotone f

/-- Definitional unfolding of `Order.IsWeakSubposet`. -/
theorem isWeakSubposet_def (P Q : Type*) [Preorder P] [Preorder Q] :
    IsWeakSubposet P Q = ∃ f : P → Q, Function.Injective f ∧ Monotone f :=
  rfl

/-- Characterization of `Order.IsWeakSubposet` as the existence of an injective monotone map. -/
@[simp, grind =]
lemma isWeakSubposet_iff (P Q : Type*) [Preorder P] [Preorder Q] :
    IsWeakSubposet P Q ↔ ∃ f : P → Q, Function.Injective f ∧ Monotone f :=
  Iff.rfl

/-- Every preorder is a weak subposet of itself via the identity map. -/
theorem IsWeakSubposet.refl (P : Type*) [Preorder P] : IsWeakSubposet P P :=
  ⟨id, Function.injective_id, monotone_id⟩

/-- Transitivity of the weak subposet relation via composition of injective monotone maps. -/
theorem IsWeakSubposet.trans {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (hPQ : IsWeakSubposet P Q) (hQR : IsWeakSubposet Q R) : IsWeakSubposet P R := by
  obtain ⟨f, hf_inj, hf_mono⟩ := hPQ
  obtain ⟨g, hg_inj, hg_mono⟩ := hQR
  exact ⟨g ∘ f, hg_inj.comp hf_inj, hg_mono.comp hf_mono⟩

/-- Invariance of `Order.IsWeakSubposet` under order isomorphisms on either argument. -/
theorem isWeakSubposet_congr {P₁ P₂ Q₁ Q₂ : Type*}
    [Preorder P₁] [Preorder P₂] [Preorder Q₁] [Preorder Q₂]
    (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) :
    IsWeakSubposet P₁ Q₁ ↔ IsWeakSubposet P₂ Q₂ := by
  refine ⟨fun ⟨f, hf_inj, hf_mono⟩ ↦
    ⟨eQ ∘ f ∘ eP.symm, eQ.injective.comp (hf_inj.comp eP.symm.injective),
      eQ.monotone.comp (hf_mono.comp eP.symm.monotone)⟩,
    fun ⟨g, hg_inj, hg_mono⟩ ↦
    ⟨eQ.symm ∘ g ∘ eP, eQ.symm.injective.comp (hg_inj.comp eP.injective),
      eQ.symm.monotone.comp (hg_mono.comp eP.monotone)⟩⟩

/-- Order-duality invariance of `Order.IsWeakSubposet`: $P^{\mathrm{op}}$ is a weak subposet of
$Q^{\mathrm{op}}$ if and only if $P$ is a weak subposet of $Q$. -/
theorem isWeakSubposet_dual_iff (P Q : Type*) [Preorder P] [Preorder Q] :
    IsWeakSubposet Pᵒᵈ Qᵒᵈ ↔ IsWeakSubposet P Q := by
  refine ⟨fun ⟨f, hf_inj, hf_mono⟩ ↦
    ⟨OrderDual.ofDual ∘ f ∘ OrderDual.toDual,
      OrderDual.ofDual.injective.comp (hf_inj.comp OrderDual.toDual.injective),
      fun a b hab ↦ hf_mono (OrderDual.toDual_le_toDual.mpr hab)⟩,
    fun ⟨f, hf_inj, hf_mono⟩ ↦
    ⟨OrderDual.toDual ∘ f ∘ OrderDual.ofDual,
      OrderDual.toDual.injective.comp (hf_inj.comp OrderDual.ofDual.injective),
      hf_mono.dual⟩⟩

/-- Cardinality bound for finite weak subposets: if $P$ is a weak subposet of $Q$, then
$|P| \le |Q|$. -/
theorem IsWeakSubposet.card_le {P Q : Type*} [Preorder P] [Preorder Q] [Fintype P] [Fintype Q]
    (h : IsWeakSubposet P Q) : Fintype.card P ≤ Fintype.card Q := by
  obtain ⟨f, hf_inj, _⟩ := h
  exact Fintype.card_le_of_injective f hf_inj

/-- Any empty preorder is a weak subposet of every preorder. -/
theorem IsWeakSubposet.of_isEmpty (P Q : Type*) [Preorder P] [Preorder Q] [IsEmpty P] :
    IsWeakSubposet P Q :=
  ⟨isEmptyElim, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩

/-- Nontrivial positive and negative witnesses for `Order.IsWeakSubposet`: the $2$-chain `Fin 2`
embeds weakly into the $2$-cube `Finset (Fin 2)`, while `Finset (Fin 2)` does not embed weakly into
`Fin 2`. -/
theorem isWeakSubposet_fin_two_finset_and_not :
    IsWeakSubposet (Fin 2) (Finset (Fin 2)) ∧ ¬ IsWeakSubposet (Finset (Fin 2)) (Fin 2) := by
  refine ⟨⟨fun i ↦ if i = 0 then ∅ else {0}, ?_, ?_⟩, fun h ↦ ?_⟩
  · decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have hle := h.card_le
    simp at hle

end WeakSubposet

end Order

namespace Set

section PosetFree

/-- A subset $s$ of a preorder $\alpha$ is $P$-free if $P$ is not a weak subposet of $s$ (equipped
with the induced order). -/
def IsPosetFree (P : Type*) [Preorder P] {α : Type*} [Preorder α] (s : Set α) : Prop :=
  ¬ Order.IsWeakSubposet P s

/-- Definitional unfolding of `Set.IsPosetFree`. -/
theorem isPosetFree_def (P : Type*) [Preorder P] {α : Type*} [Preorder α] (s : Set α) :
    s.IsPosetFree P = ¬ Order.IsWeakSubposet P s :=
  rfl

/-- Universal characterization of `Set.IsPosetFree` in terms of ambient maps $P \to \alpha$. -/
@[simp, grind =]
lemma isPosetFree_iff {P : Type*} [Preorder P] {α : Type*} [Preorder α] {s : Set α} :
    s.IsPosetFree P ↔ ∀ f : P → α, Function.Injective f → Monotone f → ∃ x, f x ∉ s := by
  rw [IsPosetFree, Order.isWeakSubposet_iff]
  constructor
  · intro h f hf_inj hf_mono
    by_contra hmem
    push Not at hmem
    exact h ⟨fun x ↦ ⟨f x, hmem x⟩, fun x y hxy ↦ hf_inj (congrArg Subtype.val hxy),
      fun x y hxy ↦ hf_mono hxy⟩
  · rintro h ⟨g, hg_inj, hg_mono⟩
    obtain ⟨x, hx⟩ := h (Subtype.val ∘ g) (Subtype.val_injective.comp hg_inj) hg_mono
    exact hx (g x).property

/-- The empty subset of any preorder is $P$-free whenever $P$ is nonempty. -/
lemma isPosetFree_empty (P : Type*) [Preorder P] [Nonempty P] {α : Type*} [Preorder α] :
    (∅ : Set α).IsPosetFree P := by
  rw [isPosetFree_iff]
  intro f _ _
  exact ⟨Classical.arbitrary P, notMem_empty _⟩

/-- No subset of a preorder is $P$-free when $P$ is empty. -/
lemma not_isPosetFree_of_isEmpty (P : Type*) [Preorder P] [IsEmpty P] {α : Type*} [Preorder α]
    (s : Set α) : ¬ s.IsPosetFree P :=
  not_not.mpr (Order.IsWeakSubposet.of_isEmpty P s)

variable {P : Type*} [Preorder P] {α : Type*} [Preorder α]

/-- Contravariance of `Set.IsPosetFree` in the subset: if $s \subseteq t$ and $t$ is $P$-free, then
$s$ is $P$-free. -/
theorem IsPosetFree.anti {s t : Set α} (hst : s ⊆ t) (ht : t.IsPosetFree P) : s.IsPosetFree P := by
  rw [isPosetFree_iff] at ht ⊢
  intro f hf_inj hf_mono
  obtain ⟨x, hx⟩ := ht f hf_inj hf_mono
  exact ⟨x, fun hxs ↦ hx (hst hxs)⟩

/-- Covariance of `Set.IsPosetFree` in the forbidden poset: if $P_1$ is a weak subposet of $P_2$
and $s$ is $P_1$-free, then $s$ is $P_2$-free. -/
theorem IsPosetFree.mono_poset {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] {s : Set α}
    (hP : Order.IsWeakSubposet P₁ P₂) (hs : s.IsPosetFree P₁) : s.IsPosetFree P₂ :=
  fun h₂ ↦ hs (hP.trans h₂)

/-- Invariance of `Set.IsPosetFree` under order isomorphisms of the forbidden poset. -/
theorem isPosetFree_congr_poset {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] {s : Set α}
    (e : P₁ ≃o P₂) : s.IsPosetFree P₁ ↔ s.IsPosetFree P₂ :=
  not_congr (Order.isWeakSubposet_congr e (OrderIso.refl s))

/-- Invariance of `Set.IsPosetFree` under images by an order embedding $e : \alpha \hookrightarrow_o
\beta$. -/
theorem isPosetFree_image_orderEmbedding {β : Type*} [Preorder β] (e : α ↪o β) (s : Set α) :
    (e '' s).IsPosetFree P ↔ s.IsPosetFree P := by
  have h_iso : s ≃o (e '' s : Set β) :=
    { toFun := fun x ↦ ⟨e x.val, mem_image_of_mem e x.property⟩
      invFun := fun y ↦ ⟨y.property.choose, y.property.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (e.injective (mem_image_of_mem e x.property).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext y.property.choose_spec.2
      map_rel_iff' := fun {x y} ↦ e.le_iff_le }
  exact not_congr (Order.isWeakSubposet_congr (OrderIso.refl P) h_iso.symm)

/-- Invariance of `Set.IsPosetFree` under images by an order isomorphism $e : \alpha \simeq_o
\beta$. -/
theorem isPosetFree_image_orderIso {β : Type*} [Preorder β] (e : α ≃o β) (s : Set α) :
    (e '' s).IsPosetFree P ↔ s.IsPosetFree P :=
  isPosetFree_image_orderEmbedding e.toOrderEmbedding s

end PosetFree

section PosetFreeCharacterizations

private def finsetFinOneOrderIsoFinTwo : Finset (Fin 1) ≃o Fin 2 where
  toFun A := if (0 : Fin 1) ∈ A then 1 else 0
  invFun i := if i = 0 then ∅ else {0}
  left_inv A := by
    ext x
    fin_cases x
    by_cases h : (0 : Fin 1) ∈ A <;> simp [h]
  right_inv i := by
    fin_cases i <;> simp
  map_rel_iff' {A B} := by
    change (if (0 : Fin 1) ∈ A then (1 : Fin 2) else 0) ≤
      (if (0 : Fin 1) ∈ B then 1 else 0) ↔ A ⊆ B
    by_cases hA : (0 : Fin 1) ∈ A <;> by_cases hB : (0 : Fin 1) ∈ B
    · simp only [hA, hB, ↓reduceIte, le_refl, true_iff]
      intro x _
      fin_cases x
      exact hB
    · simp only [hA, hB, ↓reduceIte, show ¬ ((1 : Fin 2) ≤ 0) by decide, false_iff]
      intro hsub
      exact hB (hsub hA)
    · simp only [hA, hB, ↓reduceIte, show (0 : Fin 2) ≤ 1 by decide, true_iff]
      intro x hx
      fin_cases x
      exact absurd hx hA
    · simp only [hA, hB, ↓reduceIte, le_refl, true_iff]
      intro x hx
      fin_cases x
      exact absurd hx hA

/-- In a partial order, forbidding the $(k + 1)$-element chain `Fin (k + 1)` as a weak subposet is
equivalent to being $k$-chain-free (`Set.IsChainFree k`). -/
theorem isPosetFree_fin_succ_iff_isChainFree {α : Type*} [PartialOrder α] {k : ℕ} {s : Set α} :
    s.IsPosetFree (Fin (k + 1)) ↔ s.IsChainFree k := by
  rw [isPosetFree_iff, isChainFree_iff]
  refine ⟨fun h f hstrict ↦ h f hstrict.injective hstrict.monotone,
    fun h f hf_inj hf_mono ↦ h f fun i j hij ↦ lt_of_le_of_ne (hf_mono hij.le) (hf_inj.ne hij.ne)⟩

/-- In a partial order, forbidding the $1$-cube `Finset (Fin 1)` as a weak subposet is equivalent
to being an antichain under $\le$. -/
theorem isPosetFree_finset_fin_one_iff_isAntichain {α : Type*} [PartialOrder α] {s : Set α} :
    s.IsPosetFree (Finset (Fin 1)) ↔ IsAntichain (· ≤ ·) s := by
  rw [isPosetFree_congr_poset finsetFinOneOrderIsoFinTwo,
    isPosetFree_fin_succ_iff_isChainFree, isChainFree_one_iff_isAntichain]

/-- Diamond ($Q_2$) characterization: in a partial order, a subset $s$ is
`Finset (Fin 2)`-free if and only if it contains no four elements $a, b, c, d \in s$ with
$b \ne c$, $a < b$, $a < c$, $b < d$, and $c < d$. -/
theorem isPosetFree_finset_fin_two_iff {α : Type*} [PartialOrder α] {s : Set α} :
    s.IsPosetFree (Finset (Fin 2)) ↔
      ¬ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s, b ≠ c ∧ a < b ∧ a < c ∧ b < d ∧ c < d := by
  rw [isPosetFree_iff]
  constructor
  · rintro h ⟨a, ha, b, hb, c, hc, d, hd, hbc, hab, hac, hbd, hcd⟩
    let f : Finset (Fin 2) → α := fun S ↦
      if (0 : Fin 2) ∈ S then
        if (1 : Fin 2) ∈ S then d else b
      else
        if (1 : Fin 2) ∈ S then c else a
    have had : a < d := hab.trans hbd
    have hf_inj : Function.Injective f := by
      intro S T hST
      have h0 : ((0 : Fin 2) ∈ S ↔ (0 : Fin 2) ∈ T) ∧ ((1 : Fin 2) ∈ S ↔ (1 : Fin 2) ∈ T) := by
        by_cases hS0 : (0 : Fin 2) ∈ S <;> by_cases hS1 : (1 : Fin 2) ∈ S <;>
          by_cases hT0 : (0 : Fin 2) ∈ T <;> by_cases hT1 : (1 : Fin 2) ∈ T <;>
          simp only [f, hS0, hS1, hT0, hT1, ↓reduceIte] at hST
        all_goals first
          | exact ⟨iff_of_true hS0 hT0, iff_of_true hS1 hT1⟩
          | exact ⟨iff_of_true hS0 hT0, iff_of_false hS1 hT1⟩
          | exact ⟨iff_of_false hS0 hT0, iff_of_true hS1 hT1⟩
          | exact ⟨iff_of_false hS0 hT0, iff_of_false hS1 hT1⟩
          | exact absurd hST hbd.ne'
          | exact absurd hST hcd.ne'
          | exact absurd hST had.ne'
          | exact absurd hST hbd.ne
          | exact absurd hST hbc
          | exact absurd hST hab.ne'
          | exact absurd hST hcd.ne
          | exact absurd hST hbc.symm
          | exact absurd hST hac.ne'
          | exact absurd hST had.ne
          | exact absurd hST hab.ne
          | exact absurd hST hac.ne
      ext x
      fin_cases x
      · exact h0.1
      · exact h0.2
    have hf_mono : Monotone f := by
      intro S T hST
      by_cases hS0 : (0 : Fin 2) ∈ S <;> by_cases hS1 : (1 : Fin 2) ∈ S
      · have hT0 : (0 : Fin 2) ∈ T := hST hS0
        have hT1 : (1 : Fin 2) ∈ T := hST hS1
        simp [f, hS0, hS1, hT0, hT1]
      · have hT0 : (0 : Fin 2) ∈ T := hST hS0
        by_cases hT1 : (1 : Fin 2) ∈ T <;> simp [f, hS0, hS1, hT0, hT1, hbd.le]
      · have hT1 : (1 : Fin 2) ∈ T := hST hS1
        by_cases hT0 : (0 : Fin 2) ∈ T <;> simp [f, hS0, hS1, hT0, hT1, hcd.le]
      · by_cases hT0 : (0 : Fin 2) ∈ T <;> by_cases hT1 : (1 : Fin 2) ∈ T <;>
          simp [f, hS0, hS1, hT0, hT1, hab.le, hac.le, had.le]
    obtain ⟨S, hS⟩ := h f hf_inj hf_mono
    by_cases hS0 : (0 : Fin 2) ∈ S <;> by_cases hS1 : (1 : Fin 2) ∈ S <;>
      simp [f, hS0, hS1, ha, hb, hc, hd] at hS
  · intro h f hf_inj hf_mono
    by_contra hmem
    push Not at hmem
    refine h ⟨f ∅, hmem ∅, f {0}, hmem {0}, f {1}, hmem {1}, f {0, 1}, hmem {0, 1}, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact hf_inj.ne (by decide)
    · exact lt_of_le_of_ne (hf_mono (Finset.empty_subset _)) (hf_inj.ne (by decide))
    · exact lt_of_le_of_ne (hf_mono (Finset.empty_subset _)) (hf_inj.ne (by decide))
    · exact lt_of_le_of_ne (hf_mono (by decide)) (hf_inj.ne (by decide))
    · exact lt_of_le_of_ne (hf_mono (by decide)) (hf_inj.ne (by decide))

/-- Nontrivial positive and negative witnesses for `Set.IsPosetFree (Finset (Fin 2))` on the
$2$-cube `Finset (Fin 2)`: the middle layer $\{\{0\}, \{1\}\}$ is nonempty and diamond-free, while
the full $2$-cube is not diamond-free. -/
theorem exists_isPosetFree_and_not_isPosetFree_finset_fin_two :
    (∃ s : Set (Finset (Fin 2)), s.Nonempty ∧ s.IsPosetFree (Finset (Fin 2))) ∧
      ∃ t : Set (Finset (Fin 2)), ¬ t.IsPosetFree (Finset (Fin 2)) := by
  refine ⟨⟨{A : Finset (Fin 2) | #A = 1}, ⟨{0}, by simp⟩, ?_⟩, ⟨Set.univ, ?_⟩⟩
  · rw [isPosetFree_finset_fin_two_iff]
    rintro ⟨a, ha, b, hb, _, _, _, _, _, hab, _, _, _⟩
    have hlt : #a < #b := Finset.card_lt_card hab
    have hca : #a = 1 := ha
    have hcb : #b = 1 := hb
    omega
  · rw [isPosetFree_finset_fin_two_iff, not_not]
    exact ⟨∅, trivial, {0}, trivial, {1}, trivial, {0, 1}, trivial,
      by decide, by decide, by decide, by decide, by decide⟩

end PosetFreeCharacterizations

end Set

namespace Finset

section PosetFreeFinset

/-- Any finite family strictly smaller than a finite preorder $P$ is automatically $P$-free. -/
theorem isPosetFree_of_card_lt {P : Type*} [Preorder P] [Fintype P] {α : Type*} [Preorder α]
    {ℱ : Finset α} (hcard : #ℱ < Fintype.card P) : (ℱ : Set α).IsPosetFree P := by
  intro h
  have hle : Fintype.card P ≤ Fintype.card (ℱ : Set α) := h.card_le
  simp only [coe_sort_coe, Fintype.card_coe] at hle
  omega

/-- Complementation duality for $P$-free families in any Boolean algebra: $\mathcal{F}^{\mathrm{c}}$
is $P$-free if and only if $\mathcal{F}$ is $P^{\mathrm{op}}$-free. -/
theorem isPosetFree_compls_iff {P : Type*} [Preorder P] {α : Type*} [BooleanAlgebra α]
    (ℱ : Finset α) :
    (ℱᶜˢ : Set α).IsPosetFree P ↔ (ℱ : Set α).IsPosetFree Pᵒᵈ := by
  rw [Set.isPosetFree_iff, Set.isPosetFree_iff]
  constructor
  · intro h f hf_inj hf_mono
    let g : P → α := fun x ↦ (f (OrderDual.toDual x))ᶜ
    have hg_inj : Function.Injective g :=
      compl_injective.comp (hf_inj.comp OrderDual.toDual.injective)
    have hg_mono : Monotone g := fun a b hab ↦
      compl_le_compl (hf_mono (OrderDual.toDual_le_toDual.mpr hab))
    obtain ⟨x, hx⟩ := h g hg_inj hg_mono
    refine ⟨OrderDual.toDual x, fun hmem ↦ hx ?_⟩
    rw [mem_coe, mem_compls]
    simpa [g] using hmem
  · intro h f hf_inj hf_mono
    let g : Pᵒᵈ → α := fun x ↦ (f (OrderDual.ofDual x))ᶜ
    have hg_inj : Function.Injective g :=
      compl_injective.comp (hf_inj.comp OrderDual.ofDual.injective)
    have hg_mono : Monotone g := fun a b hab ↦
      compl_le_compl (hf_mono (OrderDual.ofDual_le_ofDual.mpr hab))
    obtain ⟨x, hx⟩ := h g hg_inj hg_mono
    refine ⟨OrderDual.ofDual x, fun hmem ↦ hx ?_⟩
    rw [mem_coe, mem_compls] at hmem
    simpa [g] using hmem

/-- Self-dual complementation invariance for forbidding a finite Boolean cube `Finset β`:
$\mathcal{F}^{\mathrm{c}}$ is `Finset β`-free if and only if $\mathcal{F}$ is `Finset β`-free. -/
theorem isPosetFree_compls_finset_iff {α β : Type*} [DecidableEq α] [Fintype α] [Finite β]
    (ℱ : Finset (Finset α)) :
    (ℱᶜˢ : Set (Finset α)).IsPosetFree (Finset β) ↔
      (ℱ : Set (Finset α)).IsPosetFree (Finset β) := by
  classical
  let _ := Fintype.ofFinite β
  rw [isPosetFree_compls_iff, ← Set.isPosetFree_congr_poset (OrderIso.compl (Finset β))]

/-- Set-family diamond ($Q_2$) characterization: a finite family $\mathcal{F}$ of finite sets is
`Finset (Fin 2)`-free if and only if it contains no four sets $A, B, C, D \in \mathcal{F}$ with
$B \ne C$, $A \subset B$, $A \subset C$, $B \subset D$, and $C \subset D$. -/
theorem isPosetFree_finset_fin_two_iff {α : Type*} {ℱ : Finset (Finset α)} :
    (ℱ : Set (Finset α)).IsPosetFree (Finset (Fin 2)) ↔
      ¬ ∃ A ∈ ℱ, ∃ B ∈ ℱ, ∃ C ∈ ℱ, ∃ D ∈ ℱ, B ≠ C ∧ A ⊂ B ∧ A ⊂ C ∧ B ⊂ D ∧ C ⊂ D := by
  simpa [Finset.mem_coe] using
    (Set.isPosetFree_finset_fin_two_iff (s := (ℱ : Set (Finset α))))

end PosetFreeFinset

section PosetEx

/-- The extremal poset function $\mathrm{ex}(n, P)$: the maximum cardinality of a $P$-free family
of subsets of $\mathrm{Fin}\,n$. -/
noncomputable def posetEx (n : ℕ) (P : Type*) [Preorder P] : ℕ :=
  sSup (Finset.card ''
    {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsPosetFree P})

/-- Definitional unfolding of `Finset.posetEx`. -/
theorem posetEx_def (n : ℕ) (P : Type*) [Preorder P] :
    posetEx n P = sSup (Finset.card ''
      {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsPosetFree P}) :=
  rfl

/-- The set of cardinalities of $P$-free families in $\mathcal{B}_n$ is bounded above (by $2^n$). -/
theorem bddAbove_image_card_isPosetFree (n : ℕ) (P : Type*) [Preorder P] :
    BddAbove (Finset.card ''
      {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsPosetFree P}) := by
  refine ⟨2 ^ n, ?_⟩
  rintro _ ⟨ℱ, _, rfl⟩
  exact (card_le_univ ℱ).trans_eq (by simp)

/-- When $P$ is nonempty, the empty family witnesses that the set of cardinalities of $P$-free
families in $\mathcal{B}_n$ is nonempty. -/
theorem nonempty_image_card_isPosetFree (n : ℕ) (P : Type*) [Preorder P] [Nonempty P] :
    (Finset.card ''
      {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsPosetFree P}).Nonempty :=
  ⟨0, ∅, by simp, card_empty⟩

/-- When $P$ is empty, no family is $P$-free and $\mathrm{ex}(n, P) = 0$. -/
@[simp, grind =]
theorem posetEx_of_isEmpty (n : ℕ) (P : Type*) [Preorder P] [IsEmpty P] :
    posetEx n P = 0 := by
  have hempty :
      Finset.card ''
        {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsPosetFree P} = ∅ := by
    ext m
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro ℱ hℱ _
    exact Set.not_isPosetFree_of_isEmpty P (ℱ : Set (Finset (Fin n))) hℱ
  rw [posetEx, hempty, sSup_empty, Nat.bot_eq_zero]

/-- Upper-bound attainment for $\mathrm{ex}(n, P)$: whenever $P$ is nonempty, there exists a
$P$-free family $\mathcal{F} \subseteq \mathcal{B}_n$ with $|\mathcal{F}| = \mathrm{ex}(n, P)$. -/
theorem exists_isPosetFree_card_eq_posetEx (n : ℕ) (P : Type*) [Preorder P] [Nonempty P] :
    ∃ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).IsPosetFree P ∧ #ℱ = posetEx n P :=
  Nat.sSup_mem (nonempty_image_card_isPosetFree n P) (bddAbove_image_card_isPosetFree n P)

/-- Every $P$-free family $\mathcal{F} \subseteq \mathcal{B}_n$ has cardinality at most
$\mathrm{ex}(n, P)$. -/
theorem card_le_posetEx {n : ℕ} {P : Type*} [Preorder P] {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).IsPosetFree P) : #ℱ ≤ posetEx n P :=
  le_csSup (bddAbove_image_card_isPosetFree n P) ⟨ℱ, hℱ, rfl⟩

/-- Universal upper-bound principle for $\mathrm{ex}(n, P)$: if every $P$-free family in
$\mathcal{B}_n$ has size at most $m$, then $\mathrm{ex}(n, P) \le m$. -/
theorem posetEx_le {n m : ℕ} {P : Type*} [Preorder P]
    (h : ∀ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).IsPosetFree P → #ℱ ≤ m) :
    posetEx n P ≤ m := by
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [posetEx_of_isEmpty]
    exact Nat.zero_le m
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_isPosetFree_card_eq_posetEx n P
    exact hcard ▸ h ℱ hℱ

/-- Base case $n = 0$: for any finite preorder $P$ with $|P| > 1$, $\mathrm{ex}(0, P) = 1$. -/
@[simp, grind =]
theorem posetEx_zero (P : Type*) [Preorder P] [Fintype P] (hP : 1 < Fintype.card P) :
    posetEx 0 P = 1 := by
  refine le_antisymm (posetEx_le fun ℱ _ ↦ (card_le_univ ℱ).trans_eq (by simp)) ?_
  have huniv : ((univ : Finset (Finset (Fin 0))) : Set (Finset (Fin 0))).IsPosetFree P :=
    isPosetFree_of_card_lt (by simpa using hP)
  have hle := card_le_posetEx huniv
  simpa using hle

/-- Invariance of $\mathrm{ex}(n, P)$ under order isomorphisms of $P$. -/
theorem posetEx_congr (n : ℕ) {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] (e : P₁ ≃o P₂) :
    posetEx n P₁ = posetEx n P₂ := by
  simp only [posetEx, Set.isPosetFree_congr_poset e]

/-- Monotonicity of $\mathrm{ex}(n, P)$ in the forbidden poset: if $P_1$ is a weak subposet of
$P_2$, then $\mathrm{ex}(n, P_1) \le \mathrm{ex}(n, P_2)$. -/
theorem posetEx_mono_poset (n : ℕ) {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂]
    (hP : Order.IsWeakSubposet P₁ P₂) : posetEx n P₁ ≤ posetEx n P₂ :=
  posetEx_le fun _ hℱ ↦ card_le_posetEx (hℱ.mono_poset hP)

/-- Order-duality invariance of $\mathrm{ex}(n, P)$: $\mathrm{ex}(n, P^{\mathrm{op}}) =
\mathrm{ex}(n, P)$. -/
theorem posetEx_dual (n : ℕ) (P : Type*) [Preorder P] : posetEx n Pᵒᵈ = posetEx n P := by
  refine le_antisymm (posetEx_le fun ℱ hℱ ↦ ?_) (posetEx_le fun ℱ hℱ ↦ ?_)
  · have hcompl : (ℱᶜˢ : Set (Finset (Fin n))).IsPosetFree P := (isPosetFree_compls_iff ℱ).mpr hℱ
    simpa using card_le_posetEx hcompl
  · have hcompl : (ℱᶜˢ : Set (Finset (Fin n))).IsPosetFree Pᵒᵈ := by
      rw [← isPosetFree_compls_iff, compls_compls]
      exact hℱ
    simpa using card_le_posetEx hcompl

/-- Sperner's theorem in extremal poset notation:
$\mathrm{ex}(n, \mathrm{Finset}\,(\mathrm{Fin}\,1)) = \binom{n}{\lfloor n / 2 \rfloor}$. -/
theorem posetEx_fin_one (n : ℕ) : posetEx n (Finset (Fin 1)) = n.choose (n / 2) := by
  refine le_antisymm (posetEx_le fun ℱ hℱ ↦ ?_) ?_
  · have hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) :=
      Set.isPosetFree_finset_fin_one_iff_isAntichain.mp hℱ
    simpa using hanti.sperner
  · let 𝒜 : Finset (Finset (Fin n)) := powersetCard (n / 2) univ
    have hanti : IsAntichain (· ≤ ·) (𝒜 : Set (Finset (Fin n))) := by
      intro s hs t ht hne hsub
      rw [mem_coe, mem_powersetCard_univ] at hs ht
      exact hne (eq_of_subset_of_card_le hsub (by omega))
    have hfree : (𝒜 : Set (Finset (Fin n))).IsPosetFree (Finset (Fin 1)) :=
      Set.isPosetFree_finset_fin_one_iff_isAntichain.mpr hanti
    have hle := card_le_posetEx hfree
    simpa [𝒜] using hle

/-- Erdős's $k$-Sperner theorem in extremal poset notation:
$\mathrm{ex}(n, \mathrm{Fin}\,(k + 1)) = \sum_{r \in M(n, k)} \binom{n}{r}$. -/
theorem posetEx_fin_succ (n k : ℕ) :
    posetEx n (Fin (k + 1)) = ∑ r ∈ middleLayerIndices n k, n.choose r := by
  refine le_antisymm (posetEx_le fun ℱ hℱ ↦ ?_) ?_
  · have hcf : (ℱ : Set (Finset (Fin n))).IsChainFree k :=
      Set.isPosetFree_fin_succ_iff_isChainFree.mp hℱ
    simpa using card_le_sum_choose_middleLayerIndices_of_isChainFree hcf
  · have hfree :
        (middleLayers k (univ : Finset (Fin n)) : Set (Finset (Fin n))).IsPosetFree (Fin (k + 1)) :=
      Set.isPosetFree_fin_succ_iff_isChainFree.mpr (isChainFree_middleLayers k univ)
    have hle := card_le_posetEx hfree
    simpa [card_middleLayers_univ] using hle

end PosetEx

section PosetAsymptoticDensity

/-- A preorder $P$ has asymptotic poset density $L \in \mathbb{R}$ if
$\mathrm{ex}(n, P) / \binom{n}{\lfloor n / 2 \rfloor} \to L$ as $n \to \infty$. -/
def HasPosetAsymptoticDensity (P : Type*) [Preorder P] (L : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (posetEx n P : ℝ) / (n.choose (n / 2) : ℝ)) atTop (𝓝 L)

/-- Definitional unfolding of `Finset.HasPosetAsymptoticDensity`. -/
theorem hasPosetAsymptoticDensity_def (P : Type*) [Preorder P] (L : ℝ) :
    HasPosetAsymptoticDensity P L =
      Tendsto (fun n : ℕ ↦ (posetEx n P : ℝ) / (n.choose (n / 2) : ℝ)) atTop (𝓝 L) :=
  rfl

/-- Characterization of `Finset.HasPosetAsymptoticDensity` as a `Filter.Tendsto` limit. -/
@[simp, grind =]
lemma hasPosetAsymptoticDensity_iff (P : Type*) [Preorder P] (L : ℝ) :
    HasPosetAsymptoticDensity P L ↔
      Tendsto (fun n : ℕ ↦ (posetEx n P : ℝ) / (n.choose (n / 2) : ℝ)) atTop (𝓝 L) :=
  Iff.rfl

/-- Uniqueness of the asymptotic poset density $\pi(P)$ when it exists. -/
theorem HasPosetAsymptoticDensity.unique {P : Type*} [Preorder P] {L₁ L₂ : ℝ}
    (h₁ : HasPosetAsymptoticDensity P L₁) (h₂ : HasPosetAsymptoticDensity P L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every asymptotic poset density is nonnegative. -/
theorem HasPosetAsymptoticDensity.nonneg {P : Type*} [Preorder P] {L : ℝ}
    (h : HasPosetAsymptoticDensity P L) : 0 ≤ L :=
  ge_of_tendsto' h fun _ ↦ by positivity

/-- Invariance of `Finset.HasPosetAsymptoticDensity` under order isomorphisms of $P$. -/
theorem hasPosetAsymptoticDensity_congr {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂]
    (e : P₁ ≃o P₂) {L : ℝ} :
    HasPosetAsymptoticDensity P₁ L ↔ HasPosetAsymptoticDensity P₂ L := by
  simp only [HasPosetAsymptoticDensity, posetEx_congr _ e]

/-- Order-duality invariance of `Finset.HasPosetAsymptoticDensity`. -/
theorem hasPosetAsymptoticDensity_dual (P : Type*) [Preorder P] (L : ℝ) :
    HasPosetAsymptoticDensity Pᵒᵈ L ↔ HasPosetAsymptoticDensity P L := by
  simp only [HasPosetAsymptoticDensity, posetEx_dual]

/-- Monotonicity of asymptotic poset densities under weak subposet inclusion. -/
theorem HasPosetAsymptoticDensity.le_of_isWeakSubposet {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂]
    {L₁ L₂ : ℝ} (h₁ : HasPosetAsymptoticDensity P₁ L₁) (h₂ : HasPosetAsymptoticDensity P₂ L₂)
    (hP : Order.IsWeakSubposet P₁ P₂) : L₁ ≤ L₂ := by
  refine le_of_tendsto_of_tendsto' h₁ h₂ fun n ↦ ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (posetEx_mono_poset n hP)) (Nat.cast_nonneg _)

/-- Asymptotic-notation equivalence: $\pi(P) = L$ holds if and only if
$\mathrm{ex}(n, P) - L \binom{n}{\lfloor n / 2 \rfloor} = o(\binom{n}{\lfloor n / 2 \rfloor})$ as
$n \to \infty$. -/
theorem hasPosetAsymptoticDensity_iff_isLittleO (P : Type*) [Preorder P] (L : ℝ) :
    HasPosetAsymptoticDensity P L ↔
      (fun n : ℕ ↦ (posetEx n P : ℝ) - L * (n.choose (n / 2) : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n.choose (n / 2) : ℝ)) := by
  have hne : ∀ n : ℕ, (n.choose (n / 2) : ℝ) ≠ 0 := fun n ↦
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.div_le_self n 2)).ne'
  rw [Asymptotics.isLittleO_iff_tendsto fun n hn ↦ absurd hn (hne n)]
  have hfun : (fun n : ℕ ↦ ((posetEx n P : ℝ) - L * (n.choose (n / 2) : ℝ)) /
        (n.choose (n / 2) : ℝ)) =
      fun n : ℕ ↦ (posetEx n P : ℝ) / (n.choose (n / 2) : ℝ) - L := by
    ext n
    rw [sub_div, mul_div_cancel_right₀ L (hne n)]
  rw [hfun, tendsto_sub_nhds_zero_iff, hasPosetAsymptoticDensity_iff]

/-- The $1$-cube `Finset (Fin 1)` has asymptotic poset density $1$. -/
theorem hasPosetAsymptoticDensity_fin_one :
    HasPosetAsymptoticDensity (Finset (Fin 1)) 1 := by
  rw [hasPosetAsymptoticDensity_iff]
  have hconst :
      (fun n : ℕ ↦ (posetEx n (Finset (Fin 1)) : ℝ) / (n.choose (n / 2) : ℝ)) = fun _ ↦ 1 := by
    ext n
    have hpos : (n.choose (n / 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.div_le_self n 2)).ne'
    rw [posetEx_fin_one, div_self hpos]
  rw [hconst]
  exact tendsto_const_nhds

/-- The $1$-cube `Finset (Fin 1)` does not have asymptotic poset density $2$. -/
theorem not_hasPosetAsymptoticDensity_fin_one_two :
    ¬ HasPosetAsymptoticDensity (Finset (Fin 1)) 2 := fun h ↦ by
  have heq := hasPosetAsymptoticDensity_fin_one.unique h
  norm_num at heq

/-- Nontrivial existential positive and negative witnesses for `Finset.HasPosetAsymptoticDensity`
on the nontrivial poset `Finset (Fin 1)`. -/
theorem exists_hasPosetAsymptoticDensity_and_not_hasPosetAsymptoticDensity :
    (∃ L : ℝ, HasPosetAsymptoticDensity (Finset (Fin 1)) L) ∧
      ∃ L : ℝ, ¬ HasPosetAsymptoticDensity (Finset (Fin 1)) L :=
  ⟨⟨1, hasPosetAsymptoticDensity_fin_one⟩, ⟨2, not_hasPosetAsymptoticDensity_fin_one_two⟩⟩

end PosetAsymptoticDensity

section BooleanTailBounds

/-- Elementary comparison between the full Boolean cube and its central layer:
$2^n \le (n + 1)\binom{n}{\lfloor n / 2 \rfloor}$ for all $n \in \mathbb{N}$. -/
theorem two_pow_le_succ_mul_choose_half (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  calc 2 ^ n
      = ∑ k ∈ range (n + 1), n.choose k := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _k ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum fun k _ ↦ Nat.choose_le_middle k n
    _ = (n + 1) * n.choose (n / 2) := by rw [sum_const, card_range, smul_eq_mul]

private lemma sum_exp_card_sub_half (n : ℕ) (t : ℝ) :
    ∑ X : Finset (Fin n), Real.exp (t * ((X.card : ℝ) - (n : ℝ) / 2)) =
      (2 : ℝ) ^ n * (Real.cosh (t / 2)) ^ n := by
  calc ∑ X : Finset (Fin n), Real.exp (t * ((X.card : ℝ) - (n : ℝ) / 2))
      = ∑ k ∈ range (n + 1), ∑ X ∈ (univ : Finset (Finset (Fin n))) with X.card = k,
          Real.exp (t * ((k : ℝ) - (n : ℝ) / 2)) := by
        symm
        rw [sum_fiberwise_of_maps_to']
        intro X _
        exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using X.card_le_univ))
    _ = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * Real.exp (t * ((k : ℝ) - (n : ℝ) / 2)) := by
        refine sum_congr rfl fun k _ ↦ ?_
        have hfilt :
            ((univ : Finset (Finset (Fin n))).filter fun X ↦ X.card = k) =
              powersetCard k (univ : Finset (Fin n)) := by
          ext X
          simp
        rw [sum_const, hfilt, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ k ∈ range (n + 1),
          (Real.exp (t / 2)) ^ k * (Real.exp (-(t / 2))) ^ (n - k) * (n.choose k : ℝ) := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, mul_comm _
            (n.choose k : ℝ)]
        congr 2
        rw [Nat.cast_sub hkn]
        ring
    _ = (Real.exp (t / 2) + Real.exp (-(t / 2))) ^ n :=
        (add_pow (Real.exp (t / 2)) (Real.exp (-(t / 2))) n).symm
    _ = (2 * Real.cosh (t / 2)) ^ n := by
        rw [Real.cosh_eq]
        congr 1
        ring
    _ = (2 : ℝ) ^ n * (Real.cosh (t / 2)) ^ n := mul_pow 2 (Real.cosh (t / 2)) n

private lemma sum_exp_card_sub_half_le (n : ℕ) (t : ℝ) :
    ∑ X : Finset (Fin n), Real.exp (t * ((X.card : ℝ) - (n : ℝ) / 2)) ≤
      (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
  rw [sum_exp_card_sub_half]
  have hcosh : Real.cosh (t / 2) ≤ Real.exp ((t / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq (t / 2)
  have hpow : (Real.cosh (t / 2)) ^ n ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ n :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hcosh n
  calc (2 : ℝ) ^ n * (Real.cosh (t / 2)) ^ n
      ≤ (2 : ℝ) ^ n * (Real.exp ((t / 2) ^ 2 / 2)) ^ n :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
        rw [← Real.exp_natCast_mul]
        congr 2
        ring

private lemma card_filter_le_sub_half_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (((univ : Finset (Finset (Fin n))).filter fun X ↦ δ ≤ (X.card : ℝ) - (n : ℝ) / 2).card : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
  let S : Finset (Finset (Fin n)) :=
    (univ : Finset (Finset (Fin n))).filter fun X ↦ δ ≤ (X.card : ℝ) - (n : ℝ) / 2
  let t : ℝ := 4 * δ / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have ht : 0 ≤ t := by positivity
  have h1 : (#S : ℝ) * Real.exp (t * δ) ≤
      ∑ X ∈ S, Real.exp (t * ((X.card : ℝ) - (n : ℝ) / 2)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun X hX ↦ Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hX).2 ht
  have h2 : ∑ X ∈ S, Real.exp (t * ((X.card : ℝ) - (n : ℝ) / 2)) ≤
      ∑ X : Finset (Fin n), Real.exp (t * ((X.card : ℝ) - (n : ℝ) / 2)) :=
    sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have h3 : (#S : ℝ) * Real.exp (t * δ) ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) :=
    h1.trans (h2.trans (sum_exp_card_sub_half_le n t))
  calc (#S : ℝ)
      = (#S : ℝ) * Real.exp (t * δ) * Real.exp (-(t * δ)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) * Real.exp (-(t * δ)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [t]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring

/-- Exponential-tilting Hoeffding tail bound on the Boolean cube: for every $n \ge 1$ and
$\delta \ge 0$,
$$|\{X \subseteq \mathrm{Fin}\,n : \big||X| - n / 2\big| \ge \delta\}|
  \le 2 \cdot 2^n \exp(-2\delta^2 / n).$$ -/
theorem card_filter_le_abs_sub_le_two_mul_pow_mul_exp {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (((univ : Finset (Finset (Fin n))).filter
        fun X ↦ δ ≤ |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) ≤
      2 * (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
  let Spos : Finset (Finset (Fin n)) :=
    (univ : Finset (Finset (Fin n))).filter fun X ↦ δ ≤ (X.card : ℝ) - (n : ℝ) / 2
  let Sneg : Finset (Finset (Fin n)) :=
    (univ : Finset (Finset (Fin n))).filter fun X ↦ δ ≤ (n : ℝ) / 2 - (X.card : ℝ)
  have hcompl : Sneg = Sposᶜˢ := by
    ext X
    simp only [Sneg, Spos, mem_filter, mem_univ, true_and, mem_compls, card_compl, Fintype.card_fin]
    have hle : X.card ≤ n := by simpa using X.card_le_univ
    rw [Nat.cast_sub hle]
    constructor <;> intro h <;> linarith
  have hsub :
      ((univ : Finset (Finset (Fin n))).filter
        fun X ↦ δ ≤ |(X.card : ℝ) - (n : ℝ) / 2|) ⊆ Spos ∪ Sneg := by
    intro X hX
    simp only [Spos, Sneg, mem_union, mem_filter, mem_univ, true_and] at hX ⊢
    rcases le_abs.mp hX with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hcard_le :
      (((univ : Finset (Finset (Fin n))).filter
          fun X ↦ δ ≤ |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) ≤ 2 * (#Spos : ℝ) := by
    have hnat :
        ((univ : Finset (Finset (Fin n))).filter
            fun X ↦ δ ≤ |(X.card : ℝ) - (n : ℝ) / 2|).card ≤ 2 * #Spos := by
      calc ((univ : Finset (Finset (Fin n))).filter
              fun X ↦ δ ≤ |(X.card : ℝ) - (n : ℝ) / 2|).card
          ≤ #(Spos ∪ Sneg) := card_le_card hsub
        _ ≤ #Spos + #Sneg := card_union_le Spos Sneg
        _ = 2 * #Spos := by rw [hcompl, card_compls, two_mul]
    exact_mod_cast hnat
  calc (((univ : Finset (Finset (Fin n))).filter
          fun X ↦ δ ≤ |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ)
      ≤ 2 * (#Spos : ℝ) := hcard_le
    _ ≤ 2 * ((2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (card_filter_le_sub_half_le hn hδ) (by positivity)
    _ = 2 * (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by ring

/-- Asymptotic concentration of the Boolean cube around the central layer (closed threshold):
for every $c > 0$ and $\theta > 1/2$, the number of subsets $X \subseteq \mathrm{Fin}\,n$ with
$\big||X| - n / 2\big| \ge c n^\theta$ is $o\!\left(\binom{n}{\lfloor n / 2 \rfloor}\right)$ as
$n \to \infty$. -/
theorem tendsto_card_filter_rpow_le_abs_sub_div_choose_half {c θ : ℝ} (hc : 0 < c)
    (hθ : (1 : ℝ) / 2 < θ) :
    Tendsto
      (fun n : ℕ ↦
        (((univ : Finset (Finset (Fin n))).filter
            fun X ↦ c * (n : ℝ) ^ θ ≤ |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) /
          (n.choose (n / 2) : ℝ))
      atTop (𝓝 0) := by
  let α : ℝ := 2 * θ - 1
  let b : ℝ := 2 * c ^ 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hb : 0 < b := by positivity
  let g : ℕ → ℝ := fun n ↦ 4 * (((n : ℝ) ^ α) ^ (1 / α) * Real.exp (-b * (n : ℝ) ^ α))
  have hg : Tendsto g atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun x : ℝ ↦ x ^ (1 / α) * Real.exp (-b * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / α) b hb
    simpa [g, mul_zero] using (hlim.comp hu).const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hg
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hδ : 0 ≤ c * (n : ℝ) ^ θ := by positivity
  have htail := card_filter_le_abs_sub_le_two_mul_pow_mul_exp hn hδ
  have hpow : (2 : ℝ) ^ n / (n.choose (n / 2) : ℝ) ≤ (n : ℝ) + 1 := by
    rw [div_le_iff₀ hch_pos]
    exact_mod_cast two_pow_le_succ_mul_choose_half n
  have hexp : -2 * (c * (n : ℝ) ^ θ) ^ 2 / (n : ℝ) = -b * (n : ℝ) ^ α := by
    have hrpow : ((n : ℝ) ^ θ) ^ 2 / (n : ℝ) = (n : ℝ) ^ α := by
      calc ((n : ℝ) ^ θ) ^ 2 / (n : ℝ)
          = (n : ℝ) ^ (θ * (2 : ℕ)) / (n : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ θ) 2, ← Real.rpow_mul hn_pos.le, Real.rpow_one]
        _ = (n : ℝ) ^ (θ * (2 : ℕ) - 1) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ α := by
            congr 1
            dsimp [α]
            ring
    dsimp [b]
    calc -2 * (c * (n : ℝ) ^ θ) ^ 2 / (n : ℝ)
        = -(2 * c ^ 2) * (((n : ℝ) ^ θ) ^ 2 / (n : ℝ)) := by ring
      _ = -(2 * c ^ 2) * (n : ℝ) ^ α := by rw [hrpow]
  have hinv : ((n : ℝ) ^ α) ^ (1 / α) = (n : ℝ) := by
    rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one]
  have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc (((univ : Finset (Finset (Fin n))).filter
          fun X ↦ c * (n : ℝ) ^ θ ≤ |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) /
        (n.choose (n / 2) : ℝ)
      ≤ (2 * (2 : ℝ) ^ n * Real.exp (-2 * (c * (n : ℝ) ^ θ) ^ 2 / (n : ℝ))) /
          (n.choose (n / 2) : ℝ) :=
        div_le_div_of_nonneg_right htail hch_pos.le
    _ = 2 * ((2 : ℝ) ^ n / (n.choose (n / 2) : ℝ)) * Real.exp (-b * (n : ℝ) ^ α) := by
        rw [hexp]
        ring
    _ ≤ 2 * ((n : ℝ) + 1) * Real.exp (-b * (n : ℝ) ^ α) := by
        gcongr
    _ ≤ 2 * (2 * (n : ℝ)) * Real.exp (-b * (n : ℝ) ^ α) := by
        gcongr
    _ = g n := by
        dsimp [g]
        rw [hinv]
        ring

/-- Asymptotic concentration of the Boolean cube around the central layer (strict threshold):
for every $c > 0$ and $\theta > 1/2$, the number of subsets $X \subseteq \mathrm{Fin}\,n$ with
$\big||X| - n / 2\big| > c n^\theta$ is $o\!\left(\binom{n}{\lfloor n / 2 \rfloor}\right)$ as
$n \to \infty$. -/
theorem tendsto_card_filter_rpow_lt_abs_sub_div_choose_half {c θ : ℝ} (hc : 0 < c)
    (hθ : (1 : ℝ) / 2 < θ) :
    Tendsto
      (fun n : ℕ ↦
        (((univ : Finset (Finset (Fin n))).filter
            fun X ↦ c * (n : ℝ) ^ θ < |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) /
          (n.choose (n / 2) : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
    (tendsto_card_filter_rpow_le_abs_sub_div_choose_half hc hθ)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun X hX ↦ by
    simp only [mem_filter, mem_univ, true_and] at hX ⊢
    exact hX.le

end BooleanTailBounds

end Finset
