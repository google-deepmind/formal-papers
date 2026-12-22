module

public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Fintype.Perm

import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Extremal Theory of $r$-Fork-Free Set Families

This module develops the extremal poset theory of $r$-fork-free set families in the Boolean lattice
$\mathcal{B}_n = \mathrm{Finset}\,(\mathrm{Fin}\,n)$, establishing maximal-chain double-counting
upper bounds (Katona–Tarján and De Bonis–Katona) and modular two-layer lower-bound constructions
(Graham–Sloane and Thanh):

1. **The $r$-fork poset $V_r$ and $r$-fork-free families**: `Order.RFork r` is the
   $(r + 1)$-element partial order with minimum `stem` and $r$ incomparable leaves `leaf i`.
   `Set.IsForkFree r s` is equivalent to `Set.IsPosetFree (Order.RFork r) s`, specializes at
   $r = 1$ to `IsAntichain (· ≤ ·) s`, and on adjacent Boolean layers $\{h - 1, h\}$ reduces to
   bounding single-element extensions $A \cup \{x\} \in \mathcal{F}$ by $r - 1$.
2. **Extremal function $\mathrm{La}(n, V_r)$**: `Finset.forkFreeEx n r` equals
   `Finset.posetEx n (Order.RFork r)`, is attained for all $n, r \in \mathbb{N}$, evaluates to
   $0$ at $r = 0$ and $\binom{n}{\lfloor n / 2 \rfloor}$ at $r = 1$, and is monotone in $r$.
3. **Maximal-chain double counting and upper bounds**: counting permutations $\sigma$ whose prefix
   chain `Finset.permChain σ` contains $A$ or $A \subset B$ proves
   $n|\mathcal{F}| \le n\binom{n}{\lfloor n / 2 \rfloor} + 2|\mathrm{strictPairs}\,\mathcal{F}|$ for
   $\emptyset \notin \mathcal{F}$, yielding the Katona–Tarján bound
   $|\mathcal{F}| \le \binom{n}{\lfloor n / 2 \rfloor}(1 + 2/n)$ ($r = 2$), the De Bonis–Katona
   bound $|\mathcal{F}| \le \binom{n}{\lfloor n / 2 \rfloor}(1 + \frac{2(r - 1)}{n - 2(r - 1)})$
   ($r \ge 2$, $n > 2(r - 1)$), and asymptotic density $\pi(V_r) = 1$ ($r \ge 1$).
4. **Graham–Sloane and Thanh modular lower bounds**: `Finset.grahamSloaneFamily` and
   `Finset.thanhFamily` give explicit $2$-fork-free and $r$-fork-free two-layer families proving
   $\mathrm{La}(n, V_2) \ge \binom{n}{\lfloor n / 2 \rfloor}(1 + \frac{1}{n} - \frac{2}{n^2})$ and
   $\mathrm{La}(n, V_r) \ge \binom{n}{\lfloor n / 2 \rfloor}(1 + \frac{r - 1}{n} -
   \frac{r(r - 1)}{n^2})$.

## Main declarations

- `Order.RFork`, `Order.RFork.card_eq`, `Order.RFork.stem_le`,
  `Order.RFork.leaf_le_leaf_iff`, `Order.RFork.not_leaf_le_stem`,
  `Order.RFork.le_iff`, `Order.RFork.lt_iff`, `Order.RFork.isWeakSubposet_of_le`:
  the $(r + 1)$-element $r$-fork poset $V_r$.
- `Set.IsForkFree`, `Set.isForkFree_iff_isPosetFree`, `Set.isForkFree_one_iff_isAntichain`,
  `Finset.isForkFree_iff`, `Finset.isForkFree_ssubset_iff`, `Finset.isForkFree_two_layers_iff`:
  $r$-fork-free characterizations and two-layer extension criterion.
- `Finset.forkFreeEx`, `Finset.exists_isForkFree_card_eq_forkFreeEx`, `Finset.forkFreeEx_one_right`,
  `Finset.forkFreeEx_mono_right`, `Finset.choose_half_le_forkFreeEx`:
  extremal $r$-fork-free function $\mathrm{La}(n, V_r)$.
- `Finset.permChainSet`, `Finset.permChain`, `Finset.strictPairs`,
  `Finset.card_filter_mem_permChain`, `Finset.card_filter_mem_permChain_pair`,
  `Finset.card_le_choose_half_add_two_div_mul_card_strictPairs`,
  `Finset.card_le_katonaTarjan_of_isForkFree_two`, `Finset.forkFreeEx_two_le`,
  `Finset.card_le_deBonisKatona_of_isForkFree`, `Finset.forkFreeEx_le_deBonisKatona`,
  `Finset.hasPosetAsymptoticDensity_rFork`:
  maximal-chain double counting and Katona–Tarján / De Bonis–Katona upper bounds.
- `Finset.grahamSloaneFamily`, `Finset.isForkFree_grahamSloaneFamily`,
  `Finset.exists_grahamSloaneFamily_card_ge`, `Finset.katonaTarjan_lower_le_forkFreeEx_two`,
  `Finset.thanhFamily`, `Finset.isForkFree_thanhFamily`, `Finset.exists_thanhFamily_card_ge`,
  `Finset.thanh_lower_le_forkFreeEx`,
  `Finset.exists_isForkFree_two_not_isAntichain_and_not_isForkFree_fin_three`:
  Graham–Sloane and Thanh lower bounds and `Fin 3` witnesses.

## References

* Yiyan Zhan, Mei Lu, Xiamiao Zhao, *The second-order term for the largest $r$-fork-free
  families*, arXiv:2609.30336 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter
open scoped FinsetFamily Topology

namespace Order

section RFork

/-- The $(r + 1)$-element $r$-fork poset $V_r$, consisting of a unique minimum element `stem` and
$r$ pairwise incomparable maximal elements `leaf i` ($i \in \mathrm{Fin}\,r$). -/
inductive RFork (r : ℕ) : Type
  /-- The unique minimum stem element of $V_r$. -/
  | stem : RFork r
  /-- The $i$-th maximal leaf element of $V_r$. -/
  | leaf : Fin r → RFork r
  deriving DecidableEq

namespace RFork

/-- The partial order on `Order.RFork r` in which `stem` lies below every element and the
leaves `leaf i` are pairwise incomparable. -/
instance instPartialOrder (r : ℕ) : PartialOrder (RFork r) where
  le x y := match x, y with
    | .stem, _ => True
    | .leaf i, .leaf j => i = j
    | .leaf _, .stem => False
  le_refl x := by cases x <;> simp
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all

/-- Decidability of `≤` on `Order.RFork r`. -/
instance instDecidableLE (r : ℕ) : DecidableLE (RFork r)
  | .stem, _ => isTrue trivial
  | .leaf i, .leaf j => decidable_of_iff (i = j) Iff.rfl
  | .leaf _, .stem => isFalse not_false

/-- Decidability of `<` on `Order.RFork r`. -/
instance instDecidableLT (r : ℕ) : DecidableLT (RFork r) :=
  decidableLTOfDecidableLE

/-- `Order.RFork r` is nonempty for every $r \in \mathbb{N}$, witnessed by `RFork.stem`. -/
instance instNonempty (r : ℕ) : Nonempty (RFork r) := ⟨.stem⟩

/-- Finite enumeration of `Order.RFork r` of cardinality $r + 1$. -/
instance instFintype (r : ℕ) : Fintype (RFork r) where
  elems := insert .stem (univ.map ⟨.leaf, fun _ _ h ↦ leaf.inj h⟩)
  complete x := by
    cases x with
    | stem => exact mem_insert_self _ _
    | leaf i => exact mem_insert_of_mem (mem_map.mpr ⟨i, mem_univ i, rfl⟩)

/-- The cardinality of `Order.RFork r` is $r + 1$. -/
@[simp, grind =]
theorem card_eq (r : ℕ) : Fintype.card (RFork r) = r + 1 := by
  change #(insert RFork.stem (univ.map ⟨RFork.leaf, fun _ _ h ↦ RFork.leaf.inj h⟩)) =
    r + 1
  rw [card_insert_of_notMem (by simp), card_map, card_fin, add_comm]

/-- The stem element is less than or equal to every element of `Order.RFork r`. -/
@[simp, grind ←]
lemma stem_le {r : ℕ} (x : RFork r) : .stem ≤ x := trivial

/-- Two leaves in `Order.RFork r` satisfy `leaf i ≤ leaf j` if and only if `i = j`. -/
@[simp, grind =]
lemma leaf_le_leaf_iff {r : ℕ} (i j : Fin r) : (.leaf i : RFork r) ≤ .leaf j ↔ i = j :=
  Iff.rfl

/-- No leaf of `Order.RFork r` is less than or equal to `stem`. -/
@[simp]
lemma not_leaf_le_stem {r : ℕ} (i : Fin r) : ¬ ((.leaf i : RFork r) ≤ .stem) := not_false

/-- The stem element is strictly less than every leaf of `Order.RFork r`. -/
@[simp, grind ←]
lemma stem_lt_leaf {r : ℕ} (i : Fin r) : (.stem : RFork r) < .leaf i :=
  lt_of_le_of_ne (stem_le _) (by simp)

/-- No element of `Order.RFork r` is strictly less than `stem`. -/
@[simp]
lemma not_lt_stem {r : ℕ} (x : RFork r) : ¬ (x < .stem) := by
  cases x <;> simp [lt_iff_le_not_ge]

/-- Leaves of `Order.RFork r` are pairwise strictly incomparable. -/
@[simp]
lemma not_leaf_lt_leaf {r : ℕ} (i j : Fin r) : ¬ ((.leaf i : RFork r) < .leaf j) := by
  simp [lt_iff_le_not_ge, eq_comm]

/-- Explicit characterization of `x ≤ y` in `Order.RFork r`. -/
theorem le_iff {r : ℕ} {x y : RFork r} :
    x ≤ y ↔ x = .stem ∨ ∃ i, x = .leaf i ∧ y = .leaf i := by
  cases x <;> cases y <;> simp [eq_comm]

/-- Explicit characterization of `x < y` in `Order.RFork r`. -/
theorem lt_iff {r : ℕ} {x y : RFork r} :
    x < y ↔ x = .stem ∧ ∃ i, y = .leaf i := by
  cases x <;> cases y <;> simp

/-- Monotonicity of `Order.RFork r` under weak subposet inclusion for $r_1 \le r_2$. -/
theorem isWeakSubposet_of_le {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    IsWeakSubposet (RFork r₁) (RFork r₂) := by
  rw [isWeakSubposet_iff]
  refine ⟨fun x ↦ match x with | .stem => .stem | .leaf i => .leaf (Fin.castLE hr i), ?_, ?_⟩
  · intro x y hxy; cases x <;> cases y <;> simp_all
  · intro x y hxy; cases x <;> cases y <;> simp_all

end RFork

end RFork

end Order

namespace Set

section IsForkFree

/-- A subset $s$ of a preorder $\alpha$ is $r$-fork-free if no $F \in s$ lies below $r$ pairwise
distinct elements of $s$ all distinct from $F$. -/
def IsForkFree (r : ℕ) {α : Type*} [Preorder α] (s : Set α) : Prop :=
  ¬ ∃ (F : α) (f : Fin r → α),
    F ∈ s ∧ (∀ i, f i ∈ s) ∧ Function.Injective f ∧ ∀ i, F ≠ f i ∧ F ≤ f i

/-- Definitional unfolding of `Set.IsForkFree`. -/
theorem isForkFree_def (r : ℕ) {α : Type*} [Preorder α] (s : Set α) :
    s.IsForkFree r = ¬ ∃ (F : α) (f : Fin r → α),
      F ∈ s ∧ (∀ i, f i ∈ s) ∧ Function.Injective f ∧ ∀ i, F ≠ f i ∧ F ≤ f i := by
  rw [IsForkFree]

/-- Characterization of `Set.IsForkFree` via nonexistence of an $r$-fork in $s$. -/
lemma isForkFree_iff {r : ℕ} {α : Type*} [Preorder α] {s : Set α} :
    s.IsForkFree r ↔ ¬ ∃ (F : α) (f : Fin r → α),
      F ∈ s ∧ (∀ i, f i ∈ s) ∧ Function.Injective f ∧ ∀ i, F ≠ f i ∧ F ≤ f i := by
  rw [isForkFree_def]

/-- The empty subset of any preorder is $r$-fork-free for every $r \in \mathbb{N}$. -/
@[simp]
theorem isForkFree_empty (r : ℕ) {α : Type*} [Preorder α] : (∅ : Set α).IsForkFree r := by
  rw [isForkFree_iff]
  simp

/-- A subset of a preorder is $0$-fork-free if and only if it is empty. -/
theorem isForkFree_zero_iff {α : Type*} [Preorder α] {s : Set α} :
    s.IsForkFree 0 ↔ s = ∅ := by
  rw [isForkFree_iff, eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx ↦ h ⟨x, Fin.elim0, hx, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
    fun h ⟨F, _, hF, _⟩ ↦ h F hF⟩

/-- Contravariance of `Set.IsForkFree` under subset inclusion. -/
theorem IsForkFree.anti {r : ℕ} {α : Type*} [Preorder α] {s t : Set α}
    (hst : s ⊆ t) (ht : t.IsForkFree r) : s.IsForkFree r := by
  rw [isForkFree_iff] at ht ⊢
  exact fun ⟨F, f, hF, hfm, hfi, hfl⟩ ↦ ht ⟨F, f, hst hF, fun i ↦ hst (hfm i), hfi, hfl⟩

/-- Monotonicity of `Set.IsForkFree` in the fork width $r$. -/
theorem IsForkFree.mono_left {r₁ r₂ : ℕ} {α : Type*} [Preorder α] {s : Set α}
    (hr : r₁ ≤ r₂) (hs : s.IsForkFree r₁) : s.IsForkFree r₂ := by
  rw [isForkFree_iff] at hs ⊢
  exact fun ⟨F, f, hF, hfm, hfi, hfl⟩ ↦ hs ⟨F, f ∘ Fin.castLE hr, hF,
    fun i ↦ hfm (Fin.castLE hr i), hfi.comp (Fin.castLE_injective hr),
    fun i ↦ hfl (Fin.castLE hr i)⟩

/-- Equivalence between `Set.IsForkFree r` and `Set.IsPosetFree (Order.RFork r)`. -/
theorem isForkFree_iff_isPosetFree {r : ℕ} {α : Type*} [Preorder α] {s : Set α} :
    s.IsForkFree r ↔ s.IsPosetFree (Order.RFork r) := by
  rw [isForkFree_iff, isPosetFree_iff]
  constructor
  · intro h g hg_inj hg_mono
    by_contra hmem
    push Not at hmem
    refine h ⟨g .stem, fun i ↦ g (.leaf i), hmem .stem, fun i ↦ hmem (.leaf i),
      fun i j hij ↦ Order.RFork.leaf.inj (hg_inj hij),
      fun i ↦ ⟨fun heq ↦ absurd (hg_inj heq) (by simp),
        hg_mono (Order.RFork.stem_le (.leaf i))⟩⟩
  · rintro h ⟨F, f, hF, hf_mem, hf_inj, hf_le⟩
    let g : Order.RFork r → α := fun x ↦ match x with | .stem => F | .leaf i => f i
    have hg_inj : Function.Injective g := by
      intro x y hxy
      cases x <;> cases y <;> simp only [g] at hxy
      · rfl
      · exact absurd hxy (hf_le _).1
      · exact absurd hxy.symm (hf_le _).1
      · exact congrArg Order.RFork.leaf (hf_inj hxy)
    have hg_mono : Monotone g := by
      intro x y hxy
      cases x <;> cases y <;> simp only [g]
      · exact le_rfl
      · exact (hf_le _).2
      · exact absurd hxy (Order.RFork.not_leaf_le_stem _)
      · rw [(Order.RFork.leaf_le_leaf_iff _ _).mp hxy]
    obtain ⟨x, hx⟩ := h g hg_inj hg_mono
    cases x with
    | stem => exact hx hF
    | leaf i => exact hx (hf_mem i)

/-- In any partial order, a subset is $1$-fork-free if and only if it is an antichain. -/
theorem isForkFree_one_iff_isAntichain {α : Type*} [PartialOrder α] {s : Set α} :
    s.IsForkFree 1 ↔ IsAntichain (· ≤ ·) s := by
  rw [isForkFree_iff]
  exact ⟨fun h x hx y hy hne hle ↦ h ⟨x, fun _ ↦ y, hx, fun _ ↦ hy,
    fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ ⟨hne, hle⟩⟩,
    fun h ⟨F, f, hF, hfm, _, hfl⟩ ↦ h hF (hfm 0) (hfl 0).1 (hfl 0).2⟩

/-- Set-family characterization of `Set.IsForkFree` via strict subset inclusions `F ⊂ f i`. -/
theorem isForkFree_ssubset_iff {r : ℕ} {α : Type*} {s : Set (Finset α)} :
    s.IsForkFree r ↔ ¬ ∃ (F : Finset α) (f : Fin r → Finset α),
      F ∈ s ∧ (∀ i, f i ∈ s) ∧ Function.Injective f ∧ ∀ i, F ⊂ f i := by
  rw [isForkFree_iff]
  exact not_congr ⟨fun ⟨F, f, hF, hfm, hfi, hfl⟩ ↦
    ⟨F, f, hF, hfm, hfi, fun i ↦ lt_of_le_of_ne (hfl i).2 (hfl i).1⟩,
    fun ⟨F, f, hF, hfm, hfi, hflt⟩ ↦
    ⟨F, f, hF, hfm, hfi, fun i ↦ ⟨(hflt i).ne, (hflt i).le⟩⟩⟩

end IsForkFree

end Set

namespace Finset

section IsForkFreeFinset

/-- Any finite family of cardinality strictly less than $r + 1$ is automatically $r$-fork-free. -/
theorem isForkFree_of_card_lt {r : ℕ} {α : Type*} [Preorder α] {ℱ : Finset α}
    (hcard : #ℱ < r + 1) : (ℱ : Set α).IsForkFree r := by
  rw [Set.isForkFree_iff_isPosetFree]
  exact isPosetFree_of_card_lt (by simpa using hcard)

/-- Upper-degree characterization of `Set.IsForkFree` on finite subsets of a partial order:
$\mathcal{F}$ is $r$-fork-free if and only if `#(ℱ.filter (F < ·)) < r` for every $F \in
\mathcal{F}$. -/
theorem isForkFree_iff {r : ℕ} {α : Type*} [PartialOrder α] [DecidableLT α] {ℱ : Finset α} :
    (ℱ : Set α).IsForkFree r ↔ ∀ F ∈ ℱ, #(ℱ.filter (F < ·)) < r := by
  rw [Set.isForkFree_iff]
  constructor
  · intro h F hF
    by_contra hge
    have hle : r ≤ #(ℱ.filter (F < ·)) := Nat.le_of_not_lt hge
    let e := (ℱ.filter (F < ·)).equivFin.symm
    let f : Fin r → α := fun i ↦ (e (Fin.castLE hle i)).val
    have hf_inj : Function.Injective f :=
      Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective hle))
    refine h ⟨F, f, hF, fun i ↦ (mem_filter.mp (e
        (Fin.castLE hle i)).property).1, hf_inj, fun i ↦ ?_⟩
    have hlt : F < f i := (mem_filter.mp (e (Fin.castLE hle i)).property).2
    exact ⟨hlt.ne, hlt.le⟩
  · rintro h ⟨F, f, hF, hf_mem, hf_inj, hf_le⟩
    have hsub : univ.map ⟨f, hf_inj⟩ ⊆ ℱ.filter (F < ·) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨hf_mem i, lt_of_le_of_ne (hf_le i).2 (hf_le i).1⟩
    have hcard : r ≤ #(ℱ.filter (F < ·)) := by
      simpa using card_le_card hsub
    exact (h F hF).not_ge hcard

/-- Strict-superset counting characterization of `Set.IsForkFree` for finite set families. -/
theorem isForkFree_ssubset_iff {r : ℕ} {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} :
    (ℱ : Set (Finset α)).IsForkFree r ↔ ∀ F ∈ ℱ, #(ℱ.filter (F ⊂ ·)) < r :=
  isForkFree_iff

/-- Two-layer extension characterization of $r$-fork-free set families: for $r \ge 1$ and $h \ge 1$,
a family $\mathcal{F} \subseteq \binom{\alpha}{h - 1} \cup \binom{\alpha}{h}$ is $r$-fork-free if
and only if every $(h - 1)$-subset $A \in \mathcal{F}$ admits fewer than $r$ elements $x \notin A$
with $A \cup \{x\} \in \mathcal{F}$. -/
theorem isForkFree_two_layers_iff {r h : ℕ} {α : Type*} [DecidableEq α] [Fintype α]
    {ℱ : Finset (Finset α)} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hlayers : ∀ A ∈ ℱ, #A = h - 1 ∨ #A = h) :
    (ℱ : Set (Finset α)).IsForkFree r ↔
      ∀ A ∈ ℱ, #A = h - 1 → #(univ.filter fun x ↦ x ∉ A ∧ insert x A ∈ ℱ) < r := by
  rw [isForkFree_ssubset_iff]
  have hbij : ∀ A ∈ ℱ, #A = h - 1 →
      #(ℱ.filter (A ⊂ ·)) = #(univ.filter fun x ↦ x ∉ A ∧ insert x A ∈ ℱ) := by
    intro A _ hA
    let S := univ.filter fun x : α ↦ x ∉ A ∧ insert x A ∈ ℱ
    have himg : ℱ.filter (A ⊂ ·) = S.image (fun x ↦ insert x A) := by
      ext B
      simp only [mem_filter, mem_image, mem_univ, true_and, S]
      refine ⟨fun ⟨hB, hAB⟩ ↦ ?_, fun ⟨x, ⟨hxA, hins⟩, hEq⟩ ↦ hEq ▸ ⟨hins, ssubset_insert hxA⟩⟩
      have hlt : #A < #B := card_lt_card hAB
      have hcardB : #B = h := (hlayers B hB).resolve_left (by omega)
      obtain ⟨x, hxA, rfl⟩ := exists_eq_insert_iff.mpr ⟨hAB.subset, by omega⟩
      exact ⟨x, ⟨hxA, hB⟩, rfl⟩
    have hinj : Set.InjOn (fun x : α ↦ insert x A) S := by
      intro x hx y _ hxy
      dsimp only at hxy
      have hmem : x ∈ insert y A := hxy ▸ mem_insert_self x A
      exact (mem_insert.mp hmem).resolve_right (mem_filter.mp hx).2.1
    rw [himg, card_image_of_injOn hinj]
  refine ⟨fun h A hA hc ↦ (hbij A hA hc).symm.trans_lt (h A hA), fun h A hA ↦ ?_⟩
  rcases hlayers A hA with hc | hc
  · exact (hbij A hA hc).trans_lt (h A hA hc)
  · have hempty : ℱ.filter (A ⊂ ·) = ∅ := filter_eq_empty_iff.mpr fun B hB hAB ↦ by
      have hlt := card_lt_card hAB; rcases hlayers B hB with h1 | h2 <;> omega
    rw [hempty, card_empty]; omega

end IsForkFreeFinset

section ForkFreeEx

/-- The extremal $r$-fork-free function $\mathrm{La}(n, V_r)$: the maximum cardinality of an
$r$-fork-free family of subsets of $\mathrm{Fin}\,n$. -/
noncomputable def forkFreeEx (n r : ℕ) : ℕ :=
  posetEx n (Order.RFork r)

/-- Identification of `Finset.forkFreeEx n r` with `Finset.posetEx n (Order.RFork r)`. -/
theorem forkFreeEx_eq_posetEx (n r : ℕ) : forkFreeEx n r = posetEx n (Order.RFork r) := by
  rw [forkFreeEx]

/-- Characterization of `Finset.forkFreeEx n r` as the supremum of $r$-fork-free family sizes. -/
theorem forkFreeEx_def (n r : ℕ) :
    forkFreeEx n r = sSup (Finset.card ''
      {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsForkFree r}) := by
  simp only [forkFreeEx_eq_posetEx, posetEx_def, Set.isForkFree_iff_isPosetFree]

/-- Upper-bound attainment for $\mathrm{La}(n, V_r)$: there exists an $r$-fork-free family
$\mathcal{F} \subseteq \mathcal{B}_n$ of cardinality `forkFreeEx n r`. -/
theorem exists_isForkFree_card_eq_forkFreeEx (n r : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).IsForkFree r ∧ #ℱ = forkFreeEx n r := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isPosetFree_card_eq_posetEx n (Order.RFork r)
  exact ⟨ℱ, Set.isForkFree_iff_isPosetFree.mpr hℱ, hcard⟩

/-- Every $r$-fork-free family $\mathcal{F} \subseteq \mathcal{B}_n$ has size at most
`forkFreeEx n r`. -/
theorem card_le_forkFreeEx {n r : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).IsForkFree r) : #ℱ ≤ forkFreeEx n r :=
  card_le_posetEx (Set.isForkFree_iff_isPosetFree.mp hℱ)

/-- Universal upper-bound principle for `Finset.forkFreeEx`. -/
theorem forkFreeEx_le {n r m : ℕ}
    (h : ∀ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).IsForkFree r → #ℱ ≤ m) :
    forkFreeEx n r ≤ m :=
  posetEx_le fun ℱ hℱ ↦ h ℱ (Set.isForkFree_iff_isPosetFree.mpr hℱ)

/-- At $r = 0$, only the empty family is $0$-fork-free and $\mathrm{La}(n, V_0) = 0$. -/
@[simp, grind =]
theorem forkFreeEx_zero_right (n : ℕ) : forkFreeEx n 0 = 0 := by
  refine le_antisymm (forkFreeEx_le fun ℱ hℱ ↦ ?_) (Nat.zero_le _)
  simp [coe_eq_empty.mp (Set.isForkFree_zero_iff.mp hℱ)]

/-- At $n = 0$ and $r \ge 1$, $\mathrm{La}(0, V_r) = 1$. -/
@[simp, grind =]
theorem forkFreeEx_zero_left {r : ℕ} (hr : 1 ≤ r) : forkFreeEx 0 r = 1 :=
  posetEx_zero (Order.RFork r) (by simp; omega)

/-- Sperner's theorem for $1$-fork-free families: $\mathrm{La}(n, V_1) =
\binom{n}{\lfloor n / 2 \rfloor}$. -/
@[simp, grind =]
theorem forkFreeEx_one_right (n : ℕ) : forkFreeEx n 1 = n.choose (n / 2) := by
  refine le_antisymm (forkFreeEx_le fun ℱ hℱ ↦ ?_) ?_
  · have hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) :=
      Set.isForkFree_one_iff_isAntichain.mp hℱ
    simpa using hanti.sperner
  · let 𝒜 : Finset (Finset (Fin n)) := powersetCard (n / 2) univ
    have hanti : IsAntichain (· ≤ ·) (𝒜 : Set (Finset (Fin n))) := fun s hs t ht hne hsub ↦ by
      rw [mem_coe, mem_powersetCard_univ] at hs ht
      exact hne (eq_of_subset_of_card_le hsub (by omega))
    simpa [𝒜] using card_le_forkFreeEx (Set.isForkFree_one_iff_isAntichain.mpr hanti)

/-- Monotonicity of `Finset.forkFreeEx` in $r$: for $r_1 \le r_2$, $\mathrm{La}(n, V_{r_1}) \le
\mathrm{La}(n, V_{r_2})$. -/
theorem forkFreeEx_mono_right (n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    forkFreeEx n r₁ ≤ forkFreeEx n r₂ :=
  forkFreeEx_le fun _ hℱ ↦ card_le_forkFreeEx (hℱ.mono_left hr)

/-- Central binomial lower bound: for $r \ge 1$, $\binom{n}{\lfloor n / 2 \rfloor} \le
\mathrm{La}(n, V_r)$. -/
theorem choose_half_le_forkFreeEx (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    n.choose (n / 2) ≤ forkFreeEx n r :=
  (forkFreeEx_one_right n).symm.trans_le (forkFreeEx_mono_right n hr)

end ForkFreeEx

section MaximalChainDoubleCounting

/-- The $k$-th prefix set $\{\sigma(i) : i \in \mathrm{Fin}\,n,\ i < k\}$ along the maximal chain
in $\mathcal{B}_n$ determined by $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
def permChainSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (univ.filter fun i : Fin n ↦ i.val < k).image σ

/-- Definitional unfolding of `Finset.permChainSet`. -/
theorem permChainSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    permChainSet σ k = (univ.filter fun i : Fin n ↦ i.val < k).image σ := by
  rw [permChainSet]

/-- Membership characterization for `Finset.permChainSet`. -/
@[simp, grind =]
lemma mem_permChainSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {k : ℕ} {x : Fin n} :
    x ∈ permChainSet σ k ↔ (σ.symm x).val < k := by
  simp only [permChainSet, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hσ⟩ ↦ hσ ▸ by simpa using hi, fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩

/-- Prefix monotonicity of `Finset.permChainSet` for $k \le \ell$. -/
theorem permChainSet_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) {k l : ℕ} (hkl : k ≤ l) :
    permChainSet σ k ⊆ permChainSet σ l := fun _ hx ↦
  mem_permChainSet_iff.mpr ((mem_permChainSet_iff.mp hx).trans_le hkl)

/-- For $0 \le k \le n$, the prefix set $C_k(\sigma)$ has cardinality $k$. -/
@[simp, grind =]
theorem card_permChainSet {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    #(permChainSet σ k) = k := by
  rw [permChainSet, card_image_of_injective _ σ.injective]
  have hmap : (univ.filter fun i : Fin n ↦ i.val < k) = univ.map (Fin.castLEEmb hk) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, card_map, card_fin]

private lemma permChainSet_mul {n : ℕ} (π σ : Equiv.Perm (Fin n)) (k : ℕ) :
    permChainSet (π * σ) k = (permChainSet σ k).image π := by
  simp [permChainSet, image_image]

/-- The maximal chain $\{C_0(\sigma), C_1(\sigma), \dots, C_n(\sigma)\}$ in $\mathcal{B}_n$
determined by $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
def permChain {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  (range (n + 1)).image (permChainSet σ)

/-- Definitional unfolding of `Finset.permChain`. -/
theorem permChain_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permChain σ = (range (n + 1)).image (permChainSet σ) := by
  rw [permChain]

/-- A subset $A \subseteq \mathrm{Fin}\,n$ belongs to `Finset.permChain σ` if and only if
$C_{|A|}(\sigma) = A$. -/
@[simp, grind =]
theorem mem_permChain_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} :
    A ∈ permChain σ ↔ permChainSet σ #A = A := by
  simp only [permChain, mem_image, mem_range]
  refine ⟨fun ⟨k, hk, hEq⟩ ↦ ?_, fun hA ↦
    ⟨#A, Nat.lt_succ_of_le (by simpa using A.card_le_univ), hA⟩⟩
  subst hEq; rw [card_permChainSet σ (Nat.lt_succ_iff.mp hk)]

/-- Every `Finset.permChain σ` has cardinality $n + 1$. -/
@[simp, grind =]
theorem card_permChain {n : ℕ} (σ : Equiv.Perm (Fin n)) : #(permChain σ) = n + 1 := by
  rw [permChain, card_image_of_injOn, card_range]
  intro k hk l hl hkl
  have hcard := congrArg Finset.card hkl
  rwa [card_permChainSet σ (Nat.lt_succ_iff.mp (mem_range.mp hk)),
    card_permChainSet σ (Nat.lt_succ_iff.mp (mem_range.mp hl))] at hcard

/-- Every `Finset.permChain σ` is a chain under subset inclusion. -/
theorem isChain_permChain {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsChain (· ⊆ ·) (permChain σ : Set (Finset (Fin n))) := by
  intro A hA B hB _
  rw [mem_coe, mem_permChain_iff] at hA hB
  rcases le_total #A #B with hle | hle
  · exact Or.inl (hA ▸ hB ▸ permChainSet_mono σ hle)
  · exact Or.inr (hA ▸ hB ▸ permChainSet_mono σ hle)

private lemma exists_equiv_image_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β) (A : Finset α) (B : Finset β) (hAB : #A = #B) :
    ∃ e : α ≃ β, A.image e = B := by
  classical
  have hsubA : Fintype.card {x // x ∈ A} = Fintype.card {y // y ∈ B} := by
    simp [Fintype.card_coe, hAB]
  have hsubAc : Fintype.card {x // x ∉ A} = Fintype.card {y // y ∉ B} := by
    have h1 := Fintype.card_subtype_compl (· ∈ A)
    have h2 := Fintype.card_subtype_compl (· ∈ B)
    omega
  let e₁ := Fintype.equivOfCardEq hsubA
  let e₂ := Fintype.equivOfCardEq hsubAc
  let e : α ≃ β :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨e, eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [card_image_of_injective A e.injective, hAB])⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have heq : e x = (e₁ ⟨x, hx⟩).val := by simp [e, hx]
  exact heq ▸ (e₁ ⟨x, hx⟩).property

private lemma exists_perm_image_pair_eq {n : ℕ} {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hsub₁ : A₁ ⊆ B₁) (hsub₂ : A₂ ⊆ B₂) (hA : #A₁ = #A₂) (hB : #B₁ = #B₂) :
    ∃ π : Equiv.Perm (Fin n), A₁.image π = A₂ ∧ B₁.image π = B₂ := by
  let S₁ : Finset {x // x ∈ B₁} := univ.filter fun x ↦ x.val ∈ A₁
  let S₂ : Finset {y // y ∈ B₂} := univ.filter fun y ↦ y.val ∈ A₂
  have hS₁ : #S₁ = #A₁ := by
    have himg : S₁.image Subtype.val = A₁ := by
      ext x; simp only [S₁, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨a, _, haA, heq⟩ ↦ heq ▸ haA, fun hx ↦ ⟨x, hsub₁ hx, hx, rfl⟩⟩
    rw [← himg, card_image_of_injective _ Subtype.val_injective]
  have hS₂ : #S₂ = #A₂ := by
    have himg : S₂.image Subtype.val = A₂ := by
      ext y; simp only [S₂, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨a, _, haA, heq⟩ ↦ heq ▸ haA, fun hy ↦ ⟨y, hsub₂ hy, hy, rfl⟩⟩
    rw [← himg, card_image_of_injective _ Subtype.val_injective]
  have hcardB : Fintype.card {x // x ∈ B₁} = Fintype.card {y // y ∈ B₂} := by
    simp [Fintype.card_coe, hB]
  obtain ⟨eB, heB⟩ := exists_equiv_image_eq hcardB S₁ S₂ (by omega)
  have hcardBc : Fintype.card {x // x ∉ B₁} = Fintype.card {y // y ∉ B₂} := by
    have h1 := Fintype.card_subtype_compl (· ∈ B₁)
    have h2 := Fintype.card_subtype_compl (· ∈ B₂)
    omega
  let eBc := Fintype.equivOfCardEq hcardBc
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ B₁)).symm.trans ((eB.sumCongr eBc).trans (Equiv.sumCompl (· ∈ B₂)))
  refine ⟨π, eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ π.injective, hA]),
    eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ π.injective, hB])⟩
  · intro y hy
    obtain ⟨x, hxA, rfl⟩ := mem_image.mp hy
    have hxB : x ∈ B₁ := hsub₁ hxA
    have hyS : eB ⟨x, hxB⟩ ∈ S₂ := heB ▸ mem_image_of_mem eB (mem_filter.mpr ⟨mem_univ _, hxA⟩)
    have heq : π x = (eB ⟨x, hxB⟩).val := by simp [π, hxB]
    exact heq ▸ (mem_filter.mp hyS).2
  · intro y hy
    obtain ⟨x, hxB, rfl⟩ := mem_image.mp hy
    have heq : π x = (eB ⟨x, hxB⟩).val := by simp [π, hxB]
    exact heq ▸ (eB ⟨x, hxB⟩).property

/-- Orbit-stabilizer identity for maximal chains containing $A \subseteq \mathrm{Fin}\,n$:
$|\{\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n) : A \in C(\sigma)\}| \cdot \binom{n}{|A|} = n!$. -/
theorem card_filter_mem_permChain_mul_choose {n : ℕ} (A : Finset (Fin n)) :
    #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ A ∈ permChain σ) * n.choose #A =
      n.factorial := by
  have ha : #A ≤ n := by simpa using A.card_le_univ
  let fib : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun X ↦ univ.filter fun σ ↦ permChainSet σ #A = X
  have hfib_eq : ∀ X ∈ powersetCard #A (univ : Finset (Fin n)), #(fib X) = #(fib A) := by
    intro X hX
    obtain ⟨π, hπ⟩ := exists_equiv_image_eq rfl A X (mem_powersetCard_univ.mp hX).symm
    refine card_bij (fun σ _ ↦ π.symm * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro σ hσ
      simp only [fib, mem_filter, mem_univ, true_and] at hσ ⊢
      rw [permChainSet_mul, hσ, ← hπ]
      ext z; simp
    · intro σ hσ
      refine ⟨π * σ, ?_, Equiv.ext fun i ↦ π.symm_apply_apply (σ i)⟩
      simp only [fib, mem_filter, mem_univ, true_and] at hσ ⊢
      rw [permChainSet_mul, hσ, hπ]
  have hsum : ∑ X ∈ powersetCard #A (univ : Finset (Fin n)), #(fib X) = n.factorial := by
    have hperm : #(univ : Finset (Equiv.Perm (Fin n))) = n.factorial := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hperm]; symm
    exact card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦ permChainSet σ #A)
      fun σ _ ↦ mem_powersetCard_univ.mpr (card_permChainSet σ ha)
  rw [sum_congr rfl hfib_eq, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hsum
  have hA_eq : ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ A ∈ permChain σ) = fib A := by
    ext σ; simp [fib]
  rwa [hA_eq]

/-- Exact factorial count of maximal chains containing $A \subseteq \mathrm{Fin}\,n$:
$|\{\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n) : A \in C(\sigma)\}| = |A|!\,(n - |A|)!$. -/
theorem card_filter_mem_permChain {n : ℕ} (A : Finset (Fin n)) :
    #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ A ∈ permChain σ) =
      (#A).factorial * (n - #A).factorial := by
  have ha : #A ≤ n := by simpa using A.card_le_univ
  apply Nat.eq_of_mul_eq_mul_right (Nat.choose_pos ha)
  rw [card_filter_mem_permChain_mul_choose A, mul_comm _ (n.choose #A), ← mul_assoc,
    Nat.choose_mul_factorial_mul_factorial ha]

/-- Orbit-stabilizer identity for maximal chains containing a strict inclusion pair $A \subset B$:
$|\{\sigma : A \in C(\sigma) \land B \in C(\sigma)\}| \cdot \binom{n}{|B|}\binom{|B|}{|A|} = n!$. -/
theorem card_filter_mem_permChain_pair_mul_choose {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊂ B) :
    #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ A ∈ permChain σ ∧ B ∈ permChain σ) *
      (n.choose #B * (#B).choose #A) = n.factorial := by
  have hb : #B ≤ n := by simpa using B.card_le_univ
  have hab : #A < #B := card_lt_card hAB
  let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (powersetCard #B (univ : Finset (Fin n))).biUnion fun Y ↦
      (powersetCard #A Y).image fun X ↦ (X, Y)
  have hcardP : #P = n.choose #B * (#B).choose #A := by
    rw [card_biUnion]
    · have hinner : ∀ Y ∈ powersetCard #B (univ : Finset (Fin n)),
          #((powersetCard #A Y).image fun X ↦ (X, Y)) = (#B).choose #A := fun Y hY ↦ by
        rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_powersetCard,
          mem_powersetCard_univ.mp hY]
      rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro Y₁ _ Y₂ _ hne
      refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).2.symm
  let fib : Finset (Fin n) × Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun p ↦ univ.filter fun σ ↦ permChainSet σ #A = p.1 ∧ permChainSet σ #B = p.2
  have hfib_eq : ∀ p ∈ P, #(fib p) = #(fib (A, B)) := by
    intro p hp
    obtain ⟨Y, hY, hpY⟩ := mem_biUnion.mp hp
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hpY
    obtain ⟨hXY, hcardX⟩ := mem_powersetCard.mp hX
    obtain ⟨π, hπA, hπB⟩ := exists_perm_image_pair_eq hAB.subset hXY hcardX.symm
      (mem_powersetCard_univ.mp hY).symm
    refine card_bij (fun σ _ ↦ π.symm * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro σ hσ
      simp only [fib, mem_filter, mem_univ, true_and] at hσ ⊢
      rw [permChainSet_mul, permChainSet_mul, hσ.1, hσ.2, ← hπA, ← hπB]
      exact ⟨by ext z; simp, by ext z; simp⟩
    · intro σ hσ
      refine ⟨π * σ, ?_, Equiv.ext fun i ↦ π.symm_apply_apply (σ i)⟩
      simp only [fib, mem_filter, mem_univ, true_and] at hσ ⊢
      rw [permChainSet_mul, permChainSet_mul, hσ.1, hσ.2, hπA, hπB]
      exact ⟨rfl, rfl⟩
  have hsum : ∑ p ∈ P, #(fib p) = n.factorial := by
    have hperm : #(univ : Finset (Equiv.Perm (Fin n))) = n.factorial := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hperm]; symm
    have heq_fib : ∀ p ∈ P,
        (univ.filter fun σ : Equiv.Perm (Fin n) ↦ (permChainSet σ #A, permChainSet σ #B) = p) =
          fib p := fun p _ ↦ by ext σ; simp [fib, Prod.ext_iff]
    rw [sum_congr rfl fun p hp ↦ congrArg Finset.card (heq_fib p hp).symm]
    exact card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin n) ↦ (permChainSet σ #A, permChainSet σ #B)) fun σ _ ↦
      mem_biUnion.mpr ⟨permChainSet σ #B, mem_powersetCard_univ.mpr (card_permChainSet σ hb),
        mem_image_of_mem _ (mem_powersetCard.mpr
          ⟨permChainSet_mono σ hab.le, card_permChainSet σ (hab.le.trans hb)⟩)⟩
  rw [sum_congr rfl hfib_eq, sum_const, hcardP, smul_eq_mul, mul_comm] at hsum
  have hAB_eq :
      ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ A ∈ permChain σ ∧ B ∈ permChain σ) =
        fib (A, B) := by ext σ; simp [fib]
  rwa [hAB_eq]

/-- Exact factorial count of maximal chains containing a strict inclusion pair $A \subset B$:
$|\{\sigma : A \in C(\sigma) \land B \in C(\sigma)\}| = |A|!\,(|B| - |A|)!\,(n - |B|)!$. -/
theorem card_filter_mem_permChain_pair {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊂ B) :
    #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ A ∈ permChain σ ∧ B ∈ permChain σ) =
      (#A).factorial * (#B - #A).factorial * (n - #B).factorial := by
  have hb : #B ≤ n := by simpa using B.card_le_univ
  have hab : #A ≤ #B := (card_lt_card hAB).le
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.choose_pos hb) (Nat.choose_pos hab))
  rw [card_filter_mem_permChain_pair_mul_choose hAB]
  symm
  have h1 := Nat.choose_mul_factorial_mul_factorial hb
  have h2 := Nat.choose_mul_factorial_mul_factorial hab
  calc (#A).factorial * (#B - #A).factorial * (n - #B).factorial * (n.choose #B * (#B).choose #A)
      = ((#B).choose #A * (#A).factorial * (#B - #A).factorial) *
          (n.choose #B * (n - #B).factorial) := by ring
    _ = (#B).factorial * (n.choose #B * (n - #B).factorial) := by rw [h2]
    _ = n.choose #B * (#B).factorial * (n - #B).factorial := by ring
    _ = n.factorial := h1

/-- The set of strict inclusion pairs $\{(A, B) \in \mathcal{F} \times \mathcal{F} : A \subset B\}$
in a finite set family $\mathcal{F}$. -/
def strictPairs {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    Finset (Finset α × Finset α) :=
  (ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2

/-- Definitional unfolding of `Finset.strictPairs`. -/
theorem strictPairs_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    strictPairs ℱ = (ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2 := by
  rw [strictPairs]

/-- Membership characterization for `Finset.strictPairs`. -/
@[simp, grind =]
lemma mem_strictPairs_iff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    {p : Finset α × Finset α} :
    p ∈ strictPairs ℱ ↔ p.1 ∈ ℱ ∧ p.2 ∈ ℱ ∧ p.1 ⊂ p.2 := by
  simp [strictPairs, and_assoc]

private lemma le_choose_of_one_le_of_lt {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    m ≤ m.choose k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with rfl | hkm'
      · simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.choose_succ_succ m j]
        have h1 : m ≤ m.choose j := ih (by omega : 1 ≤ j) (by omega : j < m)
        have h2 : m ≤ m.choose j.succ := ih (by omega : 1 ≤ j.succ) hkm'
        omega

private lemma min_mul_choose_le_two_mul_choose_mul {n a b : ℕ}
    (ha1 : 1 ≤ a) (hab : a < b) (hbn : b ≤ n) :
    min (n * n.choose a) (n * n.choose b) ≤ 2 * (n.choose b * b.choose a) := by
  have htrinom : n.choose b * b.choose a = n.choose a * (n - a).choose (b - a) :=
    Nat.choose_mul hab.le
  rcases eq_or_lt_of_le hbn with rfl | hbn_lt
  · have hch : b ≤ b.choose a := le_choose_of_one_le_of_lt ha1 hab
    calc min (b * b.choose a) (b * b.choose b) ≤ b * b.choose b := min_le_right _ _
      _ = b := by simp
      _ ≤ 2 * (b.choose b * b.choose a) := by simp; omega
  · by_cases ha_half : a ≤ n / 2
    · have hch : n - a ≤ (n - a).choose (b - a) := le_choose_of_one_le_of_lt (by omega) (by omega)
      calc min (n * n.choose a) (n * n.choose b) ≤ n * n.choose a := min_le_left _ _
        _ ≤ 2 * (n - a) * n.choose a := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 * (n - a).choose (b - a) * n.choose a :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hch)
        _ = 2 * (n.choose b * b.choose a) := by rw [htrinom]; ring
    · have hch : b ≤ b.choose a := le_choose_of_one_le_of_lt ha1 hab
      calc min (n * n.choose a) (n * n.choose b) ≤ n * n.choose b := min_le_right _ _
        _ ≤ 2 * b * n.choose b := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 * b.choose a * n.choose b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hch)
        _ = 2 * (n.choose b * b.choose a) := by ring

private lemma sum_permChain_weight_le {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hempty : ∅ ∉ ℱ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ X ∈ ℱ.filter (· ∈ permChain σ), n * n.choose #X ≤
      n * n.choose (n / 2) + ∑ p ∈ (strictPairs ℱ).filter
        (fun p ↦ p.1 ∈ permChain σ ∧ p.2 ∈ permChain σ),
          2 * (n.choose #p.2 * (#p.2).choose #p.1) := by
  let W : Finset (Fin n) → ℕ := fun X ↦ n * n.choose #X
  let K : Finset (Fin n) × Finset (Fin n) → ℕ := fun p ↦ 2 * (n.choose #p.2 * (#p.2).choose #p.1)
  set 𝒞 := ℱ.filter (· ∈ permChain σ)
  by_cases h𝒞 : 𝒞.Nonempty
  · obtain ⟨X₀, hX₀, hmax⟩ := exists_max_image 𝒞 W h𝒞
    rw [show (∑ X ∈ 𝒞, n * n.choose #X) = W X₀ + ∑ X ∈ 𝒞.erase X₀, W X from
      (add_sum_erase 𝒞 W hX₀).symm]
    have hW₀ : W X₀ ≤ n * n.choose (n / 2) := Nat.mul_le_mul_left n (Nat.choose_le_middle #X₀ n)
    let g : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) :=
      fun X ↦ if #X < #X₀ then (X, X₀) else (X₀, X)
    have hg_mem : ∀ X ∈ 𝒞.erase X₀,
        g X ∈ (strictPairs ℱ).filter (fun p ↦ p.1 ∈ permChain σ ∧ p.2 ∈ permChain σ) := by
      intro X hX
      obtain ⟨hne, hX𝒞⟩ := mem_erase.mp hX
      obtain ⟨hXℱ, hXchain⟩ := mem_filter.mp hX𝒞
      obtain ⟨hX₀ℱ, hX₀chain⟩ := mem_filter.mp hX₀
      have hcard_ne : #X ≠ #X₀ := fun hce ↦
        hne (by rw [← mem_permChain_iff.mp hXchain, hce, mem_permChain_iff.mp hX₀chain])
      by_cases hlt : #X < #X₀
      · have hsub : X ⊆ X₀ := by
          rw [← mem_permChain_iff.mp hXchain, ← mem_permChain_iff.mp hX₀chain]
          exact permChainSet_mono σ hlt.le
        have hssub : X ⊂ X₀ := ssubset_of_subset_of_ne hsub hne
        simp only [g, hlt, ↓reduceIte]
        exact mem_filter.mpr ⟨mem_strictPairs_iff.mpr ⟨hXℱ, hX₀ℱ, hssub⟩, hXchain, hX₀chain⟩
      · have hlt' : #X₀ < #X := by omega
        have hsub : X₀ ⊆ X := by
          rw [← mem_permChain_iff.mp hXchain, ← mem_permChain_iff.mp hX₀chain]
          exact permChainSet_mono σ hlt'.le
        have hssub : X₀ ⊂ X := ssubset_of_subset_of_ne hsub hne.symm
        simp only [g, hlt, ↓reduceIte]
        exact mem_filter.mpr ⟨mem_strictPairs_iff.mpr ⟨hX₀ℱ, hXℱ, hssub⟩, hX₀chain, hXchain⟩
    have hg_inj : Set.InjOn g (𝒞.erase X₀) := by
      intro X hX Y _ hXY
      have hXne : X ≠ X₀ := (mem_erase.mp hX).1
      by_cases hltX : #X < #X₀ <;> by_cases hltY : #Y < #X₀ <;>
        simp only [g, hltX, hltY, ↓reduceIte, Prod.mk.injEq] at hXY
      · exact hXY.1
      · exact absurd hXY.1 hXne
      · exact absurd hXY.2 hXne
      · exact hXY.2
    have hg_le : ∀ X ∈ 𝒞.erase X₀, W X ≤ K (g X) := by
      intro X hX
      obtain ⟨hne, hX𝒞⟩ := mem_erase.mp hX
      obtain ⟨hXℱ, hXchain⟩ := mem_filter.mp hX𝒞
      obtain ⟨hX₀ℱ, hX₀chain⟩ := mem_filter.mp hX₀
      have hWX : W X ≤ W X₀ := hmax X hX𝒞
      have hX_pos : 1 ≤ #X := card_pos.mpr (ne_empty_iff_nonempty.mp fun h ↦ hempty (h ▸ hXℱ))
      have hX₀_pos : 1 ≤ #X₀ := card_pos.mpr (ne_empty_iff_nonempty.mp fun h ↦ hempty (h ▸ hX₀ℱ))
      have hcard_ne : #X ≠ #X₀ := fun hce ↦
        hne (by rw [← mem_permChain_iff.mp hXchain, hce, mem_permChain_iff.mp hX₀chain])
      by_cases hlt : #X < #X₀
      · have hmin :=
          min_mul_choose_le_two_mul_choose_mul hX_pos hlt (by simpa using X₀.card_le_univ)
        simpa [g, hlt, W, K, min_eq_left hWX] using hmin
      · have hlt' : #X₀ < #X := by omega
        have hmin :=
          min_mul_choose_le_two_mul_choose_mul hX₀_pos hlt' (by simpa using X.card_le_univ)
        have hmin_eq : min (W X₀) (W X) = W X := (min_comm (W X₀) (W X)).trans (min_eq_left hWX)
        simpa [g, hlt, W, K, hmin_eq] using hmin
    refine Nat.add_le_add hW₀ ((sum_le_sum hg_le).trans ?_)
    rw [← sum_image hg_inj]
    exact sum_le_sum_of_subset fun p hp ↦ by
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hp; exact hg_mem X hX
  · rw [not_nonempty_iff_eq_empty.mp h𝒞, sum_empty]; exact Nat.zero_le _

/-- Multiplicative strict-pair chain weight inequality: for every $n \in \mathbb{N}$ and every
family $\mathcal{F} \subseteq \mathcal{B}_n$ avoiding $\emptyset$,
$n|\mathcal{F}| \le n\binom{n}{\lfloor n / 2 \rfloor} + 2|\mathrm{strictPairs}\,\mathcal{F}|$. -/
theorem mul_card_le_mul_choose_half_add_two_mul_card_strictPairs {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hempty : ∅ ∉ ℱ) :
    n * #ℱ ≤ n * n.choose (n / 2) + 2 * #(strictPairs ℱ) := by
  let W : Finset (Fin n) → ℕ := fun X ↦ n * n.choose #X
  let K : Finset (Fin n) × Finset (Fin n) → ℕ := fun p ↦ 2 * (n.choose #p.2 * (#p.2).choose #p.1)
  have hsum_all := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n))))
    fun σ _ ↦ sum_permChain_weight_le hempty σ
  have hlhs : (∑ σ : Equiv.Perm (Fin n), ∑ X ∈ ℱ.filter (· ∈ permChain σ), W X) =
      n * #ℱ * n.factorial := by
    calc ∑ σ : Equiv.Perm (Fin n), ∑ X ∈ ℱ.filter (· ∈ permChain σ), W X
        = ∑ σ : Equiv.Perm (Fin n), ∑ X ∈ ℱ, if X ∈ permChain σ then W X else 0 :=
          sum_congr rfl fun σ _ ↦ by rw [sum_filter]
      _ = ∑ X ∈ ℱ, ∑ σ : Equiv.Perm (Fin n), if X ∈ permChain σ then W X else 0 := sum_comm
      _ = ∑ X ∈ ℱ,
            #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ X ∈ permChain σ) * W X :=
          sum_congr rfl fun X _ ↦ by rw [← sum_filter, sum_const, smul_eq_mul]
      _ = ∑ _X ∈ ℱ, n * n.factorial := sum_congr rfl fun X _ ↦ by
          dsimp [W]
          rw [← mul_assoc, mul_comm _ n, mul_assoc, card_filter_mem_permChain_mul_choose X]
      _ = n * #ℱ * n.factorial := by rw [sum_const, smul_eq_mul]; ring
  have hpairs : (∑ σ : Equiv.Perm (Fin n),
        ∑ p ∈ (strictPairs ℱ).filter (fun p ↦ p.1 ∈ permChain σ ∧ p.2 ∈ permChain σ), K p) =
      2 * #(strictPairs ℱ) * n.factorial := by
    calc ∑ σ : Equiv.Perm (Fin n),
            ∑ p ∈ (strictPairs ℱ).filter (fun p ↦ p.1 ∈ permChain σ ∧ p.2 ∈ permChain σ), K p
        = ∑ σ : Equiv.Perm (Fin n), ∑ p ∈ strictPairs ℱ,
            if p.1 ∈ permChain σ ∧ p.2 ∈ permChain σ then K p else 0 :=
          sum_congr rfl fun σ _ ↦ by rw [sum_filter]
      _ = ∑ p ∈ strictPairs ℱ, ∑ σ : Equiv.Perm (Fin n),
            if p.1 ∈ permChain σ ∧ p.2 ∈ permChain σ then K p else 0 := sum_comm
      _ = ∑ p ∈ strictPairs ℱ,
            #((univ : Finset (Equiv.Perm (Fin n))).filter
              fun σ ↦ p.1 ∈ permChain σ ∧ p.2 ∈ permChain σ) * K p :=
          sum_congr rfl fun p _ ↦ by rw [← sum_filter, sum_const, smul_eq_mul]
      _ = ∑ _p ∈ strictPairs ℱ, 2 * n.factorial := sum_congr rfl fun p hp ↦ by
          dsimp [K]
          rw [← mul_assoc, mul_comm _ 2, mul_assoc,
            card_filter_mem_permChain_pair_mul_choose (mem_strictPairs_iff.mp hp).2.2]
      _ = 2 * #(strictPairs ℱ) * n.factorial := by rw [sum_const, smul_eq_mul]; ring
  have hrhs : (∑ σ : Equiv.Perm (Fin n), (n * n.choose (n / 2) +
        ∑ p ∈ (strictPairs ℱ).filter (fun p ↦ p.1 ∈ permChain σ ∧ p.2 ∈ permChain σ), K p)) =
      (n * n.choose (n / 2) + 2 * #(strictPairs ℱ)) * n.factorial := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
      hpairs]
    ring
  change (∑ σ : Equiv.Perm (Fin n), ∑ X ∈ ℱ.filter (· ∈ permChain σ), W X) ≤ _ at hsum_all
  rw [hlhs, hrhs] at hsum_all
  exact Nat.le_of_mul_le_mul_right hsum_all (Nat.factorial_pos n)

/-- Real-valued strict-pair chain weight bound: for $n \ge 1$ and $\emptyset \notin \mathcal{F}$,
$|\mathcal{F}| \le \binom{n}{\lfloor n / 2 \rfloor} + \frac{2}{n}|\mathrm{strictPairs}\,
\mathcal{F}|$. -/
theorem card_le_choose_half_add_two_div_mul_card_strictPairs {n : ℕ} (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hempty : ∅ ∉ ℱ) :
    (#ℱ : ℝ) ≤ (n.choose (n / 2) : ℝ) + 2 / (n : ℝ) * (#(strictPairs ℱ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul : (n : ℝ) * (#ℱ : ℝ) ≤
      (n : ℝ) * (n.choose (n / 2) : ℝ) + 2 * (#(strictPairs ℱ) : ℝ) := by
    exact_mod_cast mul_card_le_mul_choose_half_add_two_mul_card_strictPairs hempty
  calc (#ℱ : ℝ) ≤ ((n : ℝ) * (n.choose (n / 2) : ℝ) + 2 * (#(strictPairs ℱ) : ℝ)) / (n : ℝ) :=
        (le_div_iff₀' hn_pos).mpr hmul
    _ = (n.choose (n / 2) : ℝ) + 2 / (n : ℝ) * (#(strictPairs ℱ) : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp

private lemma card_strictPairs_eq_sum {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    #(strictPairs ℱ) = ∑ A ∈ ℱ, #(ℱ.filter (A ⊂ ·)) := by
  have hbiU : strictPairs ℱ = ℱ.biUnion fun A ↦ (ℱ.filter (A ⊂ ·)).image fun B ↦ (A, B) := by
    ext ⟨A, B⟩; simp [strictPairs, and_assoc]
  rw [hbiU, card_biUnion]
  · exact sum_congr rfl fun A _ ↦ card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  · intro A₁ _ A₂ _ hne
    refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
    obtain ⟨_, _, heq⟩ := mem_image.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm

private lemma card_le_of_empty_mem_of_isForkFree {r : ℕ} {α : Type*}
    {ℱ : Finset (Finset α)} (hempty : ∅ ∈ ℱ) (hℱ : (ℱ : Set (Finset α)).IsForkFree r) :
    #ℱ ≤ r := by
  classical
  have hlt : #(ℱ.filter (∅ ⊂ ·)) < r := (isForkFree_ssubset_iff.mp hℱ) ∅ hempty
  have herase : ℱ.erase ∅ = ℱ.filter (∅ ⊂ ·) := by
    ext A; simp [ssubset_iff_subset_ne, eq_comm, and_comm]
  have hcard : #(ℱ.erase ∅) < r := herase ▸ hlt
  have hadd := card_erase_add_one hempty
  omega

/-- Katona–Tarján (1983) upper bound: for every $n \ge 1$ and every $2$-fork-free family
$\mathcal{F} \subseteq \mathcal{B}_n$, $|\mathcal{F}| \le \binom{n}{\lfloor n / 2 \rfloor}
(1 + 2 / n)$. -/
theorem card_le_katonaTarjan_of_isForkFree_two {n : ℕ} (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsForkFree 2) :
    (#ℱ : ℝ) ≤ (n.choose (n / 2) : ℝ) * (1 + 2 / (n : ℝ)) := by
  by_cases hempty : ∅ ∈ ℱ
  · have hle2 : #ℱ ≤ 2 := card_le_of_empty_mem_of_isForkFree hempty hℱ
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num; exact_mod_cast hle2.trans (by omega : 2 ≤ 3)
    · have hmid : 2 ≤ n.choose (n / 2) :=
        (by omega : 2 ≤ n).trans (le_choose_of_one_le_of_lt (by omega) (by omega))
      have hcast2 : (#ℱ : ℝ) ≤ (n.choose (n / 2) : ℝ) := by exact_mod_cast hle2.trans hmid
      have hpos : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
      exact hcast2.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · let ℱ₁ : Finset (Finset (Fin n)) := ℱ.filter fun A ↦ (ℱ.filter (A ⊂ ·)).Nonempty
    have hanti : IsAntichain (· ⊆ ·) (ℱ₁ : Set (Finset (Fin n))) := by
      intro A hA B hB hne hsub
      rw [mem_coe, mem_filter] at hA hB
      have hAB : A ⊂ B := ssubset_of_subset_of_ne hsub hne
      obtain ⟨C, hC⟩ := hB.2
      obtain ⟨hCℱ, hBC⟩ := mem_filter.mp hC
      have hcard_lt : #(ℱ.filter (A ⊂ ·)) < 2 := (isForkFree_ssubset_iff.mp hℱ) A hA.1
      have hpair_sub : ({B, C} : Finset (Finset (Fin n))) ⊆ ℱ.filter (A ⊂ ·) := by
        intro X hX
        rcases mem_insert.mp hX with rfl | hXC
        · exact mem_filter.mpr ⟨hB.1, hAB⟩
        · rw [mem_singleton.mp hXC]; exact mem_filter.mpr ⟨hCℱ, hAB.trans hBC⟩
      have h2le : 2 ≤ #(ℱ.filter (A ⊂ ·)) :=
        (card_pair hBC.ne).symm.trans_le (card_le_card hpair_sub)
      omega
    have hsperner : #ℱ₁ ≤ n.choose (n / 2) := by simpa using hanti.sperner
    have hsp_le : #(strictPairs ℱ) ≤ #ℱ₁ := by
      rw [card_strictPairs_eq_sum ℱ,
        ← sum_filter_add_sum_filter_not ℱ (fun A ↦ (ℱ.filter (A ⊂ ·)).Nonempty)]
      have hzero : ∑ A ∈ ℱ.filter (fun A ↦ ¬ (ℱ.filter (A ⊂ ·)).Nonempty),
          #(ℱ.filter (A ⊂ ·)) = 0 := sum_eq_zero fun A hA ↦ by
        have hnot := (mem_filter.mp hA).2; rw [not_nonempty_iff_eq_empty] at hnot; simp [hnot]
      rw [hzero, add_zero]
      refine (sum_le_sum fun A hA ↦ ?_).trans_eq (by rw [sum_const, smul_eq_mul, mul_one])
      have hlt := (isForkFree_ssubset_iff.mp hℱ) A (mem_filter.mp hA).1; omega
    have hsp_mid : (#(strictPairs ℱ) : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
      exact_mod_cast hsp_le.trans hsperner
    have hbase := card_le_choose_half_add_two_div_mul_card_strictPairs hn hempty
    have hstep := mul_le_mul_of_nonneg_left hsp_mid (show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity)
    linarith

/-- Katona–Tarján (1983) upper bound on $\mathrm{La}(n, V_2)$ for $n \ge 1$. -/
theorem forkFreeEx_two_le {n : ℕ} (hn : 1 ≤ n) :
    (forkFreeEx n 2 : ℝ) ≤ (n.choose (n / 2) : ℝ) * (1 + 2 / (n : ℝ)) := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isForkFree_card_eq_forkFreeEx n 2
  exact hcard ▸ card_le_katonaTarjan_of_isForkFree_two hn hℱ

/-- Multiplicative De Bonis–Katona inequality: for $r \ge 2$ and any $r$-fork-free family
$\mathcal{F} \subseteq \mathcal{B}_n$, $(n - 2(r - 1))|\mathcal{F}| \le
n\binom{n}{\lfloor n / 2 \rfloor}$. -/
theorem sub_mul_card_le_mul_choose_half_of_isForkFree {n r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsForkFree r) :
    (n - 2 * (r - 1)) * #ℱ ≤ n * n.choose (n / 2) := by
  by_cases hgt : 2 * (r - 1) < n
  · by_cases hempty : ∅ ∈ ℱ
    · have hler : #ℱ ≤ r := card_le_of_empty_mem_of_isForkFree hempty hℱ
      have hmid : r ≤ n.choose (n / 2) :=
        (by omega : r ≤ n).trans (le_choose_of_one_le_of_lt (by omega) (by omega))
      exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
        (Nat.mul_le_mul_left n (hler.trans hmid))
    · have hsp : #(strictPairs ℱ) ≤ (r - 1) * #ℱ := by
        rw [card_strictPairs_eq_sum ℱ]
        calc ∑ A ∈ ℱ, #(ℱ.filter (A ⊂ ·))
            ≤ ∑ _A ∈ ℱ, (r - 1) := sum_le_sum fun A hA ↦ by
              have hlt := (isForkFree_ssubset_iff.mp hℱ) A hA; omega
          _ = (r - 1) * #ℱ := by rw [sum_const, smul_eq_mul, mul_comm]
      have hbase := mul_card_le_mul_choose_half_add_two_mul_card_strictPairs hempty
      have h2sp : 2 * #(strictPairs ℱ) ≤ 2 * (r - 1) * #ℱ := by
        simpa [mul_assoc] using Nat.mul_le_mul_left 2 hsp
      have hcomb := hbase.trans (Nat.add_le_add_left h2sp _)
      have hsplit : (n - 2 * (r - 1)) * #ℱ + 2 * (r - 1) * #ℱ = n * #ℱ := by
        rw [← add_mul, Nat.sub_add_cancel hgt.le]
      omega
  · rw [show n - 2 * (r - 1) = 0 by omega, zero_mul]; exact Nat.zero_le _

/-- De Bonis–Katona (2007) upper bound: for $r \ge 2$ and $n > 2(r - 1)$, every $r$-fork-free
family $\mathcal{F} \subseteq \mathcal{B}_n$ satisfies
$|\mathcal{F}| \le \binom{n}{\lfloor n / 2 \rfloor}
(1 + \frac{2(r - 1)}{n - 2(r - 1)})$. -/
theorem card_le_deBonisKatona_of_isForkFree {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * (r - 1) < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsForkFree r) :
    (#ℱ : ℝ) ≤ (n.choose (n / 2) : ℝ) *
      (1 + 2 * ((r : ℝ) - 1) / ((n : ℝ) - 2 * ((r : ℝ) - 1))) := by
  have hmul := sub_mul_card_le_mul_choose_half_of_isForkFree hr hℱ
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hsub_eq : ((n - 2 * (r - 1) : ℕ) : ℝ) = (n : ℝ) - 2 * ((r : ℝ) - 1) := by
    rw [Nat.cast_sub hn.le, Nat.cast_mul, Nat.cast_ofNat, hr1]
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 2 * ((r : ℝ) - 1) := by
    rw [← hsub_eq]; exact Nat.cast_pos.mpr (by omega)
  have hcast : ((n : ℝ) - 2 * ((r : ℝ) - 1)) * (#ℱ : ℝ) ≤ (n : ℝ) * (n.choose (n / 2) : ℝ) := by
    have hnat : (((n - 2 * (r - 1)) * #ℱ : ℕ) : ℝ) ≤ ((n * n.choose (n / 2) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmul
    simpa [Nat.cast_mul, hsub_eq] using hnat
  refine ((le_div_iff₀' hsub_pos).mpr hcast).trans_eq ?_
  have hne : (n : ℝ) - 2 * ((r : ℝ) - 1) ≠ 0 := hsub_pos.ne'
  field_simp; ring

/-- De Bonis–Katona (2007) upper bound on $\mathrm{La}(n, V_r)$ for $r \ge 2$ and $n > 2(r - 1)$. -/
theorem forkFreeEx_le_deBonisKatona {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * (r - 1) < n) :
    (forkFreeEx n r : ℝ) ≤ (n.choose (n / 2) : ℝ) *
      (1 + 2 * ((r : ℝ) - 1) / ((n : ℝ) - 2 * ((r : ℝ) - 1))) := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isForkFree_card_eq_forkFreeEx n r
  exact hcard ▸ card_le_deBonisKatona_of_isForkFree hr hn hℱ

/-- For every $r \ge 1$, the $r$-fork poset $V_r$ has asymptotic poset density $\pi(V_r) = 1$. -/
theorem hasPosetAsymptoticDensity_rFork {r : ℕ} (hr : 1 ≤ r) :
    HasPosetAsymptoticDensity (Order.RFork r) 1 := by
  rw [hasPosetAsymptoticDensity_iff]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hconst :
        (fun n : ℕ ↦ (posetEx n (Order.RFork 1) : ℝ) / (n.choose (n / 2) : ℝ)) =
          fun _ ↦ 1 := by
      ext n
      have hne : (n.choose (n / 2) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.div_le_self n 2)).ne'
      rw [← forkFreeEx_eq_posetEx, forkFreeEx_one_right, div_self hne]
    rw [hconst]; exact tendsto_const_nhds
  · have htend_zero :
        Tendsto (fun n : ℕ ↦ 2 * ((r : ℝ) - 1) / ((n : ℝ) - 2 * ((r : ℝ) - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_upper :
        Tendsto (fun n : ℕ ↦ 1 + 2 * ((r : ℝ) - 1) / ((n : ℝ) - 2 * ((r : ℝ) - 1)))
          atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add htend_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper ?_ ?_
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      have hpos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
      rw [← forkFreeEx_eq_posetEx, one_le_div hpos]
      exact Nat.cast_le.mpr (choose_half_le_forkFreeEx n hr)
    · filter_upwards [eventually_gt_atTop (2 * (r - 1))] with n hn
      have hpos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
      rw [← forkFreeEx_eq_posetEx, div_le_iff₀' hpos]
      exact forkFreeEx_le_deBonisKatona hr2 hn

end MaximalChainDoubleCounting

section GrahamSloaneAndThanh

/-- The Graham–Sloane (1980) two-layer family over a finite abelian group $G$ at target sum
$a \in G$ and layer height $h \in \mathbb{N}$. -/
def grahamSloaneFamily {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) (h : ℕ) : Finset (Finset G) :=
  powersetCard (h - 1) univ ∪ (powersetCard h univ).filter fun A ↦ ∑ x ∈ A, x = a

/-- Definitional unfolding of `Finset.grahamSloaneFamily`. -/
theorem grahamSloaneFamily_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) (h : ℕ) :
    grahamSloaneFamily a h =
      powersetCard (h - 1) univ ∪ (powersetCard h univ).filter fun A ↦ ∑ x ∈ A, x = a := by
  rw [grahamSloaneFamily]

/-- Membership characterization for `Finset.grahamSloaneFamily`. -/
@[simp, grind =]
lemma mem_grahamSloaneFamily_iff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a : G} {h : ℕ} {A : Finset G} :
    A ∈ grahamSloaneFamily a h ↔ #A = h - 1 ∨ (#A = h ∧ ∑ x ∈ A, x = a) := by
  simp [grahamSloaneFamily]

/-- Every `Finset.grahamSloaneFamily a h` is $2$-fork-free. -/
theorem isForkFree_grahamSloaneFamily {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) (h : ℕ) : (grahamSloaneFamily a h : Set (Finset G)).IsForkFree 2 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · refine isForkFree_of_card_lt ((card_le_card (t := ({∅} : Finset (Finset G))) ?_).trans_lt
      (by simp))
    intro A hA
    rcases mem_grahamSloaneFamily_iff.mp hA with h0 | ⟨h0, _⟩ <;> simp [card_eq_zero.mp h0]
  · rw [isForkFree_two_layers_iff (by omega) hh]
    · intro A _ hcardA
      have hsub : (univ.filter fun x : G ↦ x ∉ A ∧ insert x A ∈ grahamSloaneFamily a h) ⊆
          {a - ∑ y ∈ A, y} := by
        intro x hx
        obtain ⟨hxA, hins⟩ := (mem_filter.mp hx).2
        have hcard_ins : #(insert x A) = h := by rw [card_insert_of_notMem hxA, hcardA]; omega
        rcases mem_grahamSloaneFamily_iff.mp hins with hbad | ⟨_, hsum⟩
        · omega
        · rw [sum_insert hxA] at hsum; exact mem_singleton.mpr (eq_sub_of_add_eq hsum)
      exact (card_le_card hsub).trans_lt (by simp)
    · intro A hA
      exact (mem_grahamSloaneFamily_iff.mp hA).imp_right And.left

/-- Pigeonhole lower bound for `Finset.grahamSloaneFamily` for $h \ge 1$. -/
theorem exists_grahamSloaneFamily_card_ge (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    {h : ℕ} (hh : 1 ≤ h) :
    ∃ a : G, ((Fintype.card G).choose (h - 1) : ℝ) +
      ((Fintype.card G).choose h : ℝ) / (Fintype.card G : ℝ) ≤ #(grahamSloaneFamily a h) := by
  let fib : G → Finset (Finset G) :=
    fun a ↦ (powersetCard h (univ : Finset G)).filter fun A ↦ ∑ x ∈ A, x = a
  have hsum : ∑ a : G, #(fib a) = (Fintype.card G).choose h := by
    rw [← card_univ (α := G), ← card_powersetCard h]; symm
    exact card_eq_sum_card_fiberwise (f := fun A : Finset G ↦ ∑ x ∈ A, x) fun _ _ ↦ mem_univ _
  obtain ⟨a₀, _, ha₀⟩ := exists_max_image (univ : Finset G) (fun a ↦ #(fib a)) ⟨0, mem_univ 0⟩
  have hmul : (Fintype.card G).choose h ≤ Fintype.card G * #(fib a₀) := by
    calc (Fintype.card G).choose h = ∑ a : G, #(fib a) := hsum.symm
      _ ≤ ∑ _a : G, #(fib a₀) := sum_le_sum fun a _ ↦ ha₀ a (mem_univ a)
      _ = Fintype.card G * #(fib a₀) := by rw [sum_const, card_univ, smul_eq_mul]
  have hdisj : Disjoint (powersetCard (h - 1) (univ : Finset G)) (fib a₀) :=
    disjoint_left.mpr fun A hA₁ hA₂ ↦ by
      have hc₁ := mem_powersetCard_univ.mp hA₁
      have hc₂ := mem_powersetCard_univ.mp (mem_filter.mp hA₂).1; omega
  refine ⟨a₀, ?_⟩
  rw [grahamSloaneFamily, card_union_of_disjoint hdisj, card_powersetCard, card_univ, Nat.cast_add]
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : ((Fintype.card G).choose h : ℝ) / (Fintype.card G : ℝ) ≤ (#(fib a₀) : ℝ) := by
    rw [div_le_iff₀' hpos]; exact_mod_cast hmul
  linarith

private lemma choose_half_succ_ge {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) * (1 - 2 / (n : ℝ)) ≤ (n.choose (n / 2 + 1) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmid_pos : (0 : ℝ) < ((n / 2 + 1 : ℕ) : ℝ) := by positivity
  have habs : (n.choose (n / 2 + 1) : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) =
      (n.choose (n / 2) : ℝ) * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n (n / 2)
  have hnat_ineq : (n / 2 + 1) * n ≤ (n - n / 2) * n + 2 * (n / 2 + 1) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega]; nlinarith
    · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega]; nlinarith
  have hreal_ineq :
      ((n / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) - 2) ≤ ((n - n / 2 : ℕ) : ℝ) * (n : ℝ) := by
    have hcast : (((n / 2 + 1) * n : ℕ) : ℝ) ≤
        (((n - n / 2) * n + 2 * (n / 2 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat_ineq
    push_cast at hcast ⊢; linarith
  have hkey : (n.choose (n / 2) : ℝ) * ((n : ℝ) - 2) * ((n / 2 + 1 : ℕ) : ℝ) ≤
      (n.choose (n / 2 + 1) : ℝ) * (n : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) := by
    calc (n.choose (n / 2) : ℝ) * ((n : ℝ) - 2) * ((n / 2 + 1 : ℕ) : ℝ)
        = (n.choose (n / 2) : ℝ) * (((n / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) - 2)) := by ring
      _ ≤ (n.choose (n / 2) : ℝ) * (((n - n / 2 : ℕ) : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal_ineq (Nat.cast_nonneg _)
      _ = ((n.choose (n / 2) : ℝ) * ((n - n / 2 : ℕ) : ℝ)) * (n : ℝ) := by ring
      _ = (n.choose (n / 2 + 1) : ℝ) * (n : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) := by
          rw [← habs]; ring
  have hcancel := le_of_mul_le_mul_right hkey hmid_pos
  rw [show 1 - 2 / (n : ℝ) = ((n : ℝ) - 2) / (n : ℝ) by
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp, ← mul_div_assoc, div_le_iff₀ hn_pos]
  exact hcancel

/-- Exact Graham–Sloane lower bound on $\mathrm{La}(n, V_2)$ for $n \ge 1$. -/
theorem choose_half_add_div_le_forkFreeEx_two {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) + (n.choose (n / 2 + 1) : ℝ) / (n : ℝ) ≤ (forkFreeEx n 2 : ℝ) := by
  let instNe : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha⟩ := exists_grahamSloaneFamily_card_ge (Fin n) (h := n / 2 + 1) (by omega)
  have hle := card_le_forkFreeEx (isForkFree_grahamSloaneFamily a (n / 2 + 1))
  simpa using ha.trans (Nat.cast_le.mpr hle)

/-- Second-order Graham–Sloane / Katona–Tarján lower bound on $\mathrm{La}(n, V_2)$ for
$n \ge 1$. -/
theorem katonaTarjan_lower_le_forkFreeEx_two {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) * (1 + 1 / (n : ℝ) - 2 / (n : ℝ) ^ 2) ≤ (forkFreeEx n 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv := div_le_div_of_nonneg_right (choose_half_succ_ge hn) hn_pos.le
  have heq : (n.choose (n / 2) : ℝ) * (1 + 1 / (n : ℝ) - 2 / (n : ℝ) ^ 2) =
      (n.choose (n / 2) : ℝ) + (n.choose (n / 2) : ℝ) * (1 - 2 / (n : ℝ)) / (n : ℝ) := by
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring
  have hgs := choose_half_add_div_le_forkFreeEx_two hn
  linarith

/-- Thanh's (1998) two-layer $r$-fork-free family on $\mathrm{Fin}\,n$ at residue $a$ and layer
height $h$, with modulus $q = \lceil n / (r - 1) \rceil$. -/
def thanhFamily (n r a h : ℕ) : Finset (Finset (Fin n)) :=
  powersetCard (h - 1) univ ∪
    (powersetCard h univ).filter fun A ↦
      (∑ x ∈ A, x.val) % (n ⌈/⌉ (r - 1)) = a % (n ⌈/⌉ (r - 1))

/-- Definitional unfolding of `Finset.thanhFamily`. -/
theorem thanhFamily_def (n r a h : ℕ) :
    thanhFamily n r a h = powersetCard (h - 1) univ ∪
      (powersetCard h univ).filter fun A ↦
        (∑ x ∈ A, x.val) % (n ⌈/⌉ (r - 1)) = a % (n ⌈/⌉ (r - 1)) := by
  rw [thanhFamily]

/-- Membership characterization for `Finset.thanhFamily`. -/
@[simp, grind =]
lemma mem_thanhFamily_iff {n r a h : ℕ} {A : Finset (Fin n)} :
    A ∈ thanhFamily n r a h ↔
      #A = h - 1 ∨ (#A = h ∧ (∑ x ∈ A, x.val) % (n ⌈/⌉ (r - 1)) = a % (n ⌈/⌉ (r - 1))) := by
  simp [thanhFamily]

/-- For every $r \ge 2$ and all $n, a, h \in \mathbb{N}$, `Finset.thanhFamily n r a h` is
$r$-fork-free. -/
theorem isForkFree_thanhFamily (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (a h : ℕ) :
    (thanhFamily n r a h : Set (Finset (Fin n))).IsForkFree r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isForkFree_of_card_lt ((card_le_univ _).trans_lt (by simp; omega))
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · refine isForkFree_of_card_lt ((card_le_card (t := ({∅} : Finset (Finset (Fin n))))
        ?_).trans_lt (by simp; omega))
      intro A hA
      rcases mem_thanhFamily_iff.mp hA with h0 | ⟨h0, _⟩ <;> simp [card_eq_zero.mp h0]
    · rw [isForkFree_two_layers_iff (by omega) hh]
      · intro A _ hcardA
        let q := n ⌈/⌉ (r - 1)
        have hq_def : q = (n + (r - 1) - 1) / (r - 1) := Nat.ceilDiv_eq_add_pred_div n (r - 1)
        have hn_le : n ≤ q * (r - 1) := by
          rw [mul_comm, hq_def]
          have hdiv := Nat.div_add_mod (n + (r - 1) - 1) (r - 1)
          have hmod := Nat.mod_lt (n + (r - 1) - 1) (by omega : 0 < r - 1); omega
        set S := univ.filter fun x : Fin n ↦ x ∉ A ∧ insert x A ∈ thanhFamily n r a h
        by_cases hS : S.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hS
          have hmod_eq : ∀ x ∈ S, x.val % q = x₀.val % q := by
            intro x hx
            obtain ⟨hxA, hins⟩ := (mem_filter.mp hx).2
            obtain ⟨hx₀A, hins₀⟩ := (mem_filter.mp hx₀).2
            have hcard_x : #(insert x A) = h := by rw [card_insert_of_notMem hxA, hcardA]; omega
            have hcard_x₀ : #(insert x₀ A) = h := by rw [card_insert_of_notMem hx₀A, hcardA]; omega
            have hsum_x : (x.val + ∑ y ∈ A, y.val) % q = a % q := by
              rcases mem_thanhFamily_iff.mp hins with hbad | ⟨_, hs⟩
              · omega
              · rwa [sum_insert hxA] at hs
            have hsum_x₀ : (x₀.val + ∑ y ∈ A, y.val) % q = a % q := by
              rcases mem_thanhFamily_iff.mp hins₀ with hbad | ⟨_, hs⟩
              · omega
              · rwa [sum_insert hx₀A] at hs
            exact (Nat.ModEq.trans hsum_x hsum_x₀.symm).add_right_cancel' _
          let quotMap : {x // x ∈ S} → Fin (r - 1) := fun x ↦
            ⟨x.val.val / q, Nat.div_lt_of_lt_mul (x.val.isLt.trans_le hn_le)⟩
          have hquot_inj : Function.Injective quotMap := by
            intro x y hxy
            have hdiv_eq : x.val.val / q = y.val.val / q := congrArg Fin.val hxy
            have hm_eq : x.val.val % q = y.val.val % q :=
              (hmod_eq x.val x.property).trans (hmod_eq y.val y.property).symm
            apply Subtype.ext; apply Fin.ext
            rw [← Nat.div_add_mod x.val.val q, ← Nat.div_add_mod y.val.val q, hdiv_eq, hm_eq]
          have hcardS : #S ≤ r - 1 := by
            simpa [Fintype.card_coe] using Fintype.card_le_of_injective quotMap hquot_inj
          omega
        · rw [not_nonempty_iff_eq_empty.mp hS, card_empty]; omega
      · intro A hA
        exact (mem_thanhFamily_iff.mp hA).imp_right And.left

/-- Pigeonhole lower bound for `Finset.thanhFamily` for $r \ge 2$, $n \ge 1$, and $h \ge 1$. -/
theorem exists_thanhFamily_card_ge {n r h : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (hh : 1 ≤ h) :
    ∃ a < n ⌈/⌉ (r - 1),
      (n.choose (h - 1) : ℝ) + (n.choose h : ℝ) / ((n ⌈/⌉ (r - 1) : ℕ) : ℝ) ≤
        #(thanhFamily n r a h) := by
  let q := n ⌈/⌉ (r - 1)
  have hq_pos : 0 < q := by
    change 0 < (n + (r - 1) - 1) / (r - 1)
    exact Nat.div_pos (by omega) (by omega)
  let fib : ℕ → Finset (Finset (Fin n)) :=
    fun a ↦ (powersetCard h (univ : Finset (Fin n))).filter fun A ↦ (∑ x ∈ A, x.val) % q = a
  have hsum : ∑ a ∈ range q, #(fib a) = n.choose h := by
    have hcard : #(powersetCard h (univ : Finset (Fin n))) = n.choose h := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    rw [← hcard]; symm
    exact card_eq_sum_card_fiberwise (f := fun A : Finset (Fin n) ↦ (∑ x ∈ A, x.val) % q)
      fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hq_pos)
  obtain ⟨a₀, ha₀_mem, ha₀⟩ :=
    exists_max_image (range q) (fun a ↦ #(fib a)) ⟨0, mem_range.mpr hq_pos⟩
  have ha₀_lt : a₀ < q := mem_range.mp ha₀_mem
  have hmul : n.choose h ≤ q * #(fib a₀) := by
    calc n.choose h = ∑ a ∈ range q, #(fib a) := hsum.symm
      _ ≤ ∑ _a ∈ range q, #(fib a₀) := sum_le_sum ha₀
      _ = q * #(fib a₀) := by rw [sum_const, card_range, smul_eq_mul]
  have hfib_eq : ((powersetCard h (univ : Finset (Fin n))).filter fun A ↦
      (∑ x ∈ A, x.val) % q = a₀ % q) = fib a₀ := by simp [fib, Nat.mod_eq_of_lt ha₀_lt]
  have hdisj : Disjoint (powersetCard (h - 1) (univ : Finset (Fin n))) (fib a₀) :=
    disjoint_left.mpr fun A hA₁ hA₂ ↦ by
      have hc₁ := mem_powersetCard_univ.mp hA₁
      have hc₂ := mem_powersetCard_univ.mp (mem_filter.mp hA₂).1; omega
  refine ⟨a₀, ha₀_lt, ?_⟩
  have hcard_union : #(thanhFamily n r a₀ h) = n.choose (h - 1) + #(fib a₀) := by
    rw [thanhFamily, show n ⌈/⌉ (r - 1) = q from rfl, hfib_eq, card_union_of_disjoint hdisj,
      card_powersetCard, card_univ, Fintype.card_fin]
  rw [hcard_union, Nat.cast_add]
  have hdiv : (n.choose h : ℝ) / (q : ℝ) ≤ (#(fib a₀) : ℝ) := by
    rw [div_le_iff₀' (Nat.cast_pos.mpr hq_pos)]; exact_mod_cast hmul
  linarith

/-- Exact Thanh (1998) lower bound on $\mathrm{La}(n, V_r)$ for $n \ge 1$ and $r \ge 2$. -/
theorem choose_half_add_div_ceilDiv_le_forkFreeEx {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    (n.choose (n / 2) : ℝ) + (n.choose (n / 2 + 1) : ℝ) / ((n ⌈/⌉ (r - 1) : ℕ) : ℝ) ≤
      (forkFreeEx n r : ℝ) := by
  obtain ⟨a, _, ha⟩ := exists_thanhFamily_card_ge hn hr (h := n / 2 + 1) (by omega)
  have hle := card_le_forkFreeEx (isForkFree_thanhFamily n hr a (n / 2 + 1))
  simpa using ha.trans (Nat.cast_le.mpr hle)

/-- Second-order Thanh (1998) lower bound on $\mathrm{La}(n, V_r)$ for $n \ge 1$ and $r \ge 2$. -/
theorem thanh_lower_le_forkFreeEx {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    (n.choose (n / 2) : ℝ) *
      (1 + ((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) ≤
      (forkFreeEx n r : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
  by_cases hnr : n < r
  · have hnr_real : (n : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hnr
    have hneg : ((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 0 := by
      have hident : ((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2 =
          ((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ)) / (n : ℝ) ^ 2 := by
        have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
      rw [hident]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _)
    have hstep : (n.choose (n / 2) : ℝ) *
        (1 + ((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) ≤
        (n.choose (n / 2) : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans_eq (mul_one _)
    exact hstep.trans (Nat.cast_le.mpr (choose_half_le_forkFreeEx n (by omega)))
  · have hrn : r ≤ n := Nat.le_of_not_lt hnr
    have hrn_real : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn
    let q := n ⌈/⌉ (r - 1)
    have hq_pos : 0 < q := by
      change 0 < (n + (r - 1) - 1) / (r - 1); exact Nat.div_pos (by omega) (by omega)
    have hq_mul : (r - 1) * q ≤ n + r - 2 := by
      change (r - 1) * ((n + (r - 1) - 1) / (r - 1)) ≤ n + r - 2
      have hle := Nat.mul_div_le (n + (r - 1) - 1) (r - 1); omega
    have hq_real : ((r : ℝ) - 1) * (q : ℝ) ≤ (n : ℝ) + (r : ℝ) - 2 := by
      have hcast : (((r - 1) * q : ℕ) : ℝ) ≤ ((n + r - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hq_mul
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hnr2 : ((n + r - 2 : ℕ) : ℝ) = (n : ℝ) + (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n + r), Nat.cast_add, Nat.cast_ofNat]
      simpa [Nat.cast_mul, hr1, hnr2] using hcast
    have hinv_q : ((r : ℝ) - 1) / (n : ℝ) * (1 - ((r : ℝ) - 2) / (n : ℝ)) ≤ 1 / (q : ℝ) := by
      have h1 : ((r : ℝ) - 1) / ((n : ℝ) + (r : ℝ) - 2) ≤ 1 / (q : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (Nat.cast_pos.mpr hq_pos)]; linarith
      have h2 : ((r : ℝ) - 1) / (n : ℝ) * (1 - ((r : ℝ) - 2) / (n : ℝ)) ≤
          ((r : ℝ) - 1) / ((n : ℝ) + (r : ℝ) - 2) := by
        have hrew : ((r : ℝ) - 1) / (n : ℝ) * (1 - ((r : ℝ) - 2) / (n : ℝ)) =
            ((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) + 2) / (n : ℝ) ^ 2 := by
          have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring
        rw [hrew, div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by linarith)]
        have hdiff : ((r : ℝ) - 1) * (n : ℝ) ^ 2 -
            ((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) + 2) * ((n : ℝ) + (r : ℝ) - 2) =
            ((r : ℝ) - 1) * ((r : ℝ) - 2) ^ 2 := by ring
        have hnonneg : 0 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      exact h2.trans h1
    have hprod : (n.choose (n / 2) : ℝ) * (1 - 2 / (n : ℝ)) *
        (((r : ℝ) - 1) / (n : ℝ) * (1 - ((r : ℝ) - 2) / (n : ℝ))) ≤
        (n.choose (n / 2 + 1) : ℝ) / (q : ℝ) := by
      rw [div_eq_mul_one_div (n.choose (n / 2 + 1) : ℝ)]
      refine mul_le_mul (choose_half_succ_ge hn) hinv_q ?_ (Nat.cast_nonneg _)
      exact mul_nonneg (div_nonneg (by linarith) hn_pos.le)
        (by rw [sub_nonneg, div_le_one hn_pos]; linarith)
    have hquad : (n.choose (n / 2) : ℝ) *
        (((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) ≤
        (n.choose (n / 2) : ℝ) * (1 - 2 / (n : ℝ)) *
          (((r : ℝ) - 1) / (n : ℝ) * (1 - ((r : ℝ) - 2) / (n : ℝ))) := by
      have hextra : (n.choose (n / 2) : ℝ) * (1 - 2 / (n : ℝ)) *
          (((r : ℝ) - 1) / (n : ℝ) * (1 - ((r : ℝ) - 2) / (n : ℝ))) -
          (n.choose (n / 2) : ℝ) *
            (((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) =
          (n.choose (n / 2) : ℝ) * (2 * ((r : ℝ) - 1) * ((r : ℝ) - 2) / (n : ℝ) ^ 3) := by
        have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring
      have hpos_extra :
          0 ≤ (n.choose (n / 2) : ℝ) * (2 * ((r : ℝ) - 1) * ((r : ℝ) - 2) / (n : ℝ) ^ 3) :=
        mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith))
            (pow_nonneg hn_pos.le 3))
      linarith
    have hbase : (n.choose (n / 2) : ℝ) + (n.choose (n / 2 + 1) : ℝ) / (q : ℝ) ≤
        (forkFreeEx n r : ℝ) := choose_half_add_div_ceilDiv_le_forkFreeEx hn hr
    have hsplit : (n.choose (n / 2) : ℝ) *
        (1 + ((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) =
        (n.choose (n / 2) : ℝ) + (n.choose (n / 2) : ℝ) *
          (((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) := by ring
    linarith

end GrahamSloaneAndThanh

section Witnesses

/-- Nontrivial positive and negative witnesses on `Fin 3`: the four-set family
$\{\{0\}, \{1\}, \{2\}, \{0, 1\}\}$ is $2$-fork-free of cardinality $4 > \binom{3}{1}$ and hence
not an antichain, whereas $\{\{0\}, \{0, 1\}, \{0, 2\}\}$ contains a $2$-fork and is not
$2$-fork-free. -/
theorem exists_isForkFree_two_not_isAntichain_and_not_isForkFree_fin_three :
    (∃ ℱ : Finset (Finset (Fin 3)),
      (ℱ : Set (Finset (Fin 3))).IsForkFree 2 ∧
        ¬ IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin 3))) ∧ #ℱ = 4) ∧
      ∃ 𝒢 : Finset (Finset (Fin 3)), ¬ (𝒢 : Set (Finset (Fin 3))).IsForkFree 2 := by
  refine ⟨⟨{{0}, {1}, {2}, {0, 1}}, ?_, ?_, by decide⟩, ⟨{{0}, {0, 1}, {0, 2}}, ?_⟩⟩
  · rw [isForkFree_ssubset_iff]; decide
  · intro hanti
    have hle := hanti.sperner
    have hbad : ¬ (#({{0}, {1}, {2}, {0, 1}} : Finset (Finset (Fin 3))) ≤
        (Fintype.card (Fin 3)).choose (Fintype.card (Fin 3) / 2)) := by decide
    exact hbad hle
  · rw [isForkFree_ssubset_iff]; decide

end Witnesses

end Finset
