module

public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra

import Mathlib.Data.Finset.Sort

/-!
# Endpoint-Inclusive Strict Chains, Auxiliary-Function Möbius Recurrence, and Ziegler's Bound

This module develops endpoint-inclusive finite strict chains and maximal chains in closed intervals
of locally finite partial orders, alternating chain-set weights with sign-reversing toggle
cancellation, an auxiliary-function Möbius recurrence, and Ziegler's maximal-chain upper bound on
the Möbius function:

- **Endpoint-inclusive strict chains and chain-set weights**: `PosetChain.strictChainFinsetsIcc a b`
  collects all finite strict chains $C \subseteq [a, b]$ containing both endpoints $a$ and $b$,
  together with its signed alternating weight `PosetChain.chainSetWeight R S`, general
  sign-reversing toggle cancellation (`PosetChain.chainSetWeight_eq_zero_of_toggle`), order-iso
  invariance (`OrderIso.card_strictChainFinsetsIcc_map`), and Philip Hall's endpoint-inclusive
  identity `IncidenceAlgebra.mu_eq_chainSetWeight_strictChainFinsetsIcc` (bridging to
  `IncidenceAlgebra.mu_apply_eq_alternating_sum_strictChains`).
- **Auxiliary-function Möbius recurrence**: for any ring-valued test function $f : \alpha \to R$
  with $f(b) = 1$ and $a \le b$,
  $\mu_R(a, b) = f(a) - \sum_{x \in [a, b)} \mu_R(a, x) \sum_{y \in [x, b]} f(y)$
  (`IncidenceAlgebra.mu_eq_sub_sum_Ico_mu_mul_sum_Icc`), together with its unconditional variant
  when $a \not\le b \implies f(a) = 0$.
- **Maximal chains and Ziegler's maximal-chain Möbius bound**: `PosetChain.IsMaximalChainIcc` and
  `PosetChain.maximalChainFinsetsIcc`, order-iso invariance
  (`OrderIso.card_maximalChainFinsetsIcc_map`), the atom recursion
  `PosetChain.card_maximalChainFinsetsIcc_eq_sum_covBy`, antichain maximal-chain packing
  (`PosetChain.sum_card_maximalChainFinsetsIcc_le_of_isAntichain`), and Ziegler's bound
  $|\mu_{\mathbb{Z}}(a, b)| \le |\mathcal{M}_{\max}(a, b)|$
  (`IncidenceAlgebra.natAbs_mu_le_card_maximalChainFinsetsIcc`).

## Main declarations

- `PosetChain.strictChainFinsetsIcc`, `PosetChain.chainSetWeight`,
  `PosetChain.chainSetWeight_eq_zero_of_toggle`.
- `IncidenceAlgebra.mu_eq_chainSetWeight_strictChainFinsetsIcc`,
  `IncidenceAlgebra.mu_eq_sum_strictChainFinsetsIcc`,
  `IncidenceAlgebra.natAbs_mu_le_card_strictChainFinsetsIcc`.
- `OrderIso.card_strictChainFinsetsIcc_map`, `OrderIso.card_maximalChainFinsetsIcc_map`.
- `IncidenceAlgebra.mu_eq_sub_sum_Ico_mu_mul_sum_Icc`,
  `IncidenceAlgebra.mu_eq_sub_sum_Ico_mu_mul_sum_Icc_of_not_le_imp`.
- `PosetChain.IsMaximalChainIcc`, `PosetChain.maximalChainFinsetsIcc`,
  `PosetChain.card_maximalChainFinsetsIcc_eq_sum_covBy`,
  `PosetChain.sum_card_maximalChainFinsetsIcc_le_of_isAntichain`.
- `IncidenceAlgebra.natAbs_mu_le_card_maximalChainFinsetsIcc`.
-/

@[expose] public section

open Finset

/-! ### 1. Endpoint-inclusive strict chains and chain-set weights -/

namespace PosetChain

/-- Computable decidability of `IsChain` on finite sets for decidable relations. -/
instance instDecidableIsChain {α : Type*} [DecidableEq α] {r : α → α → Prop} [DecidableRel r]
    {s : Finset α} : Decidable (IsChain r (s : Set α)) :=
  decidable_of_iff' (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r x y ∨ r y x) Iff.rfl

section StrictChains

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]

/-- The finite set of all endpoint-inclusive strict chains $C \subseteq [a, b]$ containing both
$a$ and $b$. -/
def strictChainFinsetsIcc (a b : α) : Finset (Finset α) :=
  (Icc a b).powerset.filter fun C : Finset α ↦ IsChain (· < ·) (C : Set α) ∧ a ∈ C ∧ b ∈ C

/-- Definitional expansion of `PosetChain.strictChainFinsetsIcc`. -/
theorem strictChainFinsetsIcc_def (a b : α) :
    strictChainFinsetsIcc a b =
      (Icc a b).powerset.filter fun C : Finset α ↦
        IsChain (· < ·) (C : Set α) ∧ a ∈ C ∧ b ∈ C := rfl

/-- Membership characterization for `PosetChain.strictChainFinsetsIcc`. -/
@[simp, grind =]
theorem mem_strictChainFinsetsIcc {a b : α} {C : Finset α} :
    C ∈ strictChainFinsetsIcc a b ↔ C ⊆ Icc a b ∧ IsChain (· < ·) (C : Set α) ∧ a ∈ C ∧ b ∈ C := by
  rw [strictChainFinsetsIcc_def, mem_filter, mem_powerset]

/-- When $a \not\le b$, there are no endpoint-inclusive strict chains from $a$ to $b$. -/
theorem strictChainFinsetsIcc_eq_empty_of_not_le {a b : α} (hab : ¬ a ≤ b) :
    strictChainFinsetsIcc a b = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro C hC
  rcases mem_strictChainFinsetsIcc.1 hC with ⟨hsub, _, ha, _⟩
  exact hab (mem_Icc.1 (hsub ha)).2

/-- On a singleton interval $[a, a]$, the unique endpoint-inclusive strict chain is $\{a\}$. -/
@[simp]
theorem strictChainFinsetsIcc_self (a : α) : strictChainFinsetsIcc a a = {{a}} := by
  ext C
  simp only [mem_strictChainFinsetsIcc, Icc_self, mem_singleton, and_self]
  constructor
  · rintro ⟨hsub, _, ha⟩; exact Subset.antisymm hsub (singleton_subset_iff.2 ha)
  · rintro rfl; exact ⟨Subset.rfl, by simp, mem_singleton_self a⟩

/-- Endpoint-inclusive strict-chain families with distinct lower endpoints $a_1 \ne a_2$ are
disjoint. -/
theorem disjoint_strictChainFinsetsIcc_left {a₁ a₂ b : α} (h : a₁ ≠ a₂) :
    Disjoint (strictChainFinsetsIcc a₁ b) (strictChainFinsetsIcc a₂ b) := by
  rw [disjoint_left]
  intro C h₁ h₂
  rcases mem_strictChainFinsetsIcc.1 h₁ with ⟨hsub₁, _, ha₁, _⟩
  rcases mem_strictChainFinsetsIcc.1 h₂ with ⟨hsub₂, _, ha₂, _⟩
  exact h (le_antisymm (mem_Icc.1 (hsub₁ ha₂)).1 (mem_Icc.1 (hsub₂ ha₁)).1)

/-- Every endpoint-inclusive strict chain $C \in \mathrm{strictChainFinsetsIcc}(a, b)$ has positive
cardinality. -/
theorem card_pos_of_mem_strictChainFinsetsIcc {a b : α} {C : Finset α}
    (hC : C ∈ strictChainFinsetsIcc a b) : 0 < #C :=
  card_pos.2 ⟨a, (mem_strictChainFinsetsIcc.1 hC).2.2.1⟩

end StrictChains

section ChainSetWeight

/-- The alternating signed weight $\sum_{C \in S} (-1)^{|C| - 1}$ of a finite family $S$ of finite
sets over a ring $R$. -/
def chainSetWeight (R : Type*) [Ring R] {α : Type*} (S : Finset (Finset α)) : R :=
  ∑ C ∈ S, (-1 : R) ^ (#C - 1)

/-- Definitional expansion of `PosetChain.chainSetWeight`. -/
theorem chainSetWeight_def (R : Type*) [Ring R] {α : Type*} (S : Finset (Finset α)) :
    chainSetWeight R S = ∑ C ∈ S, (-1 : R) ^ (#C - 1) := rfl

/-- The alternating weight of the empty chain family is $0$. -/
@[simp]
theorem chainSetWeight_empty (R : Type*) [Ring R] {α : Type*} :
    chainSetWeight R (∅ : Finset (Finset α)) = 0 :=
  sum_empty

/-- Additivity of `PosetChain.chainSetWeight` on disjoint unions. -/
theorem chainSetWeight_union_of_disjoint (R : Type*) [Ring R] {α : Type*} [DecidableEq α]
    {S T : Finset (Finset α)} (h : Disjoint S T) :
    chainSetWeight R (S ∪ T) = chainSetWeight R S + chainSetWeight R T :=
  sum_union h

/-- Additivity of `PosetChain.chainSetWeight` over pairwise disjoint finite indexed unions. -/
theorem chainSetWeight_biUnion (R : Type*) [Ring R] {α ι : Type*} [DecidableEq α]
    {s : Finset ι} {f : ι → Finset (Finset α)} (h : (s : Set ι).PairwiseDisjoint f) :
    chainSetWeight R (s.biUnion f) = ∑ i ∈ s, chainSetWeight R (f i) :=
  sum_biUnion h

/-- Subtractivity of `PosetChain.chainSetWeight` on set differences $S \setminus T$ for
$T \subseteq S$. -/
theorem chainSetWeight_sdiff_of_subset (R : Type*) [Ring R] {α : Type*} [DecidableEq α]
    {S T : Finset (Finset α)} (h : T ⊆ S) :
    chainSetWeight R (S \ T) = chainSetWeight R S - chainSetWeight R T := by
  rw [chainSetWeight_def, chainSetWeight_def, chainSetWeight_def, sum_sdiff_eq_sub h]

/-- **Sign-reversing toggle cancellation**: if $S$ is a finite family of finite sets invariant under
toggling a fixed element $x$ (via $C \mapsto C \setminus \{x\}$ when $x \in C$ and
$C \mapsto C \cup \{x\}$ when $x \notin C$) and every $C \in S$ remains nonempty after removing $x$,
then $\mathrm{chainSetWeight}_R(S) = 0$ over any ring $R$. -/
theorem chainSetWeight_eq_zero_of_toggle (R : Type*) [Ring R] {α : Type*} [DecidableEq α]
    (x : α) (S : Finset (Finset α))
    (hne : ∀ C ∈ S, (C.erase x).Nonempty)
    (htoggle : ∀ C ∈ S, (if x ∈ C then C.erase x else insert x C) ∈ S) :
    chainSetWeight R S = 0 := by
  let Sin := S.filter fun C ↦ x ∈ C
  let Sout := S.filter fun C ↦ x ∉ C
  have hunion : S = Sin ∪ Sout := (filter_union_filter_not_eq (fun C ↦ x ∈ C) S).symm
  have hdisj : Disjoint Sin Sout := disjoint_filter_filter_not S S (fun C ↦ x ∈ C)
  rw [hunion, chainSetWeight_union_of_disjoint R hdisj]
  have hneg : chainSetWeight R Sin = -chainSetWeight R Sout := by
    rw [chainSetWeight_def, chainSetWeight_def, ← sum_neg_distrib]
    refine sum_nbij' (fun C ↦ C.erase x) (fun C ↦ insert x C) ?_ ?_ ?_ ?_ ?_
    · intro C hC
      obtain ⟨hCS, hxC⟩ := mem_filter.1 hC
      have hmem := htoggle C hCS
      rw [ite_eq_left hxC] at hmem
      exact mem_filter.2 ⟨hmem, notMem_erase x C⟩
    · intro C hC
      obtain ⟨hCS, hxC⟩ := mem_filter.1 hC
      have hmem := htoggle C hCS
      rw [ite_eq_right hxC] at hmem
      exact mem_filter.2 ⟨hmem, mem_insert_self x C⟩
    · intro C hC; exact insert_erase (mem_filter.1 hC).2
    · intro C hC; exact erase_insert (mem_filter.1 hC).2
    · intro C hC
      obtain ⟨hCS, hxC⟩ := mem_filter.1 hC
      have hpos : 0 < #(C.erase x) := card_pos.2 (hne C hCS)
      have h1 : #(C.erase x) + 1 = #C := card_erase_add_one hxC
      have hcard : #C - 1 = #(C.erase x) - 1 + 1 := by omega
      rw [hcard, pow_succ, mul_neg_one]
  rw [hneg, neg_add_cancel]

end ChainSetWeight

end PosetChain

/-! ### 2. Philip Hall's endpoint-inclusive chain-weight theorem -/

namespace IncidenceAlgebra

private lemma strictMono_id_le_fin {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) (i : Fin m) :
    i ≤ f i := by
  induction hn : i.val generalizing i with
  | zero => exact Fin.le_def.2 (by omega)
  | succ k ih =>
    let j : Fin m := ⟨k, by omega⟩
    have hj : j < i := Fin.lt_def.2 (by dsimp [j]; omega)
    have h1 : k ≤ (f j).val := ih j rfl
    have h2 : (f j).val < (f i).val := hf hj
    exact Fin.le_def.2 (by omega)

private lemma strictMono_eq_of_image_eq {α : Type*} [PartialOrder α] [DecidableEq α] {m : ℕ}
    {x y : Fin m → α} (hx : StrictMono x) (hy : StrictMono y)
    (himg : univ.image x = univ.image y) : x = y := by
  have hmem₁ : ∀ i : Fin m, ∃ j : Fin m, y j = x i := fun i ↦ by
    rcases mem_image.1 (himg ▸ mem_image_of_mem x (mem_univ i)) with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  have hmem₂ : ∀ j : Fin m, ∃ i : Fin m, x i = y j := fun j ↦ by
    rcases mem_image.1 (himg.symm ▸ mem_image_of_mem y (mem_univ j)) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  choose f hf using hmem₁
  choose g hg using hmem₂
  have hf_mono : StrictMono f := fun _ _ h ↦ hy.lt_iff_lt.1 (by rw [hf, hf]; exact hx h)
  have hg_mono : StrictMono g := fun _ _ h ↦ hx.lt_iff_lt.1 (by rw [hg, hg]; exact hy h)
  ext i
  have hfg : f (g i) = i := hy.injective (by rw [hf, hg])
  have hle₁ : g i ≤ i := (strictMono_id_le_fin hf_mono (g i)).trans_eq hfg
  have hgi : g i = i := le_antisymm hle₁ (strictMono_id_le_fin hg_mono i)
  rw [← hg i, hgi]

private lemma card_strictChainFinsetsIcc_filter_card {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {a b : α} (hab : a < b) {k : ℕ}
    (hk : 1 ≤ k) :
    #((PosetChain.strictChainFinsetsIcc a b).filter fun C ↦ #C - 1 = k) =
      #(strictChains a b (k - 1)) := by
  symm
  refine card_bij (fun x _ ↦ insert a (insert b (univ.image x))) ?_ ?_ ?_
  · intro x hx
    rcases mem_strictChains.1 hx with ⟨_, hmem, hmono⟩
    have ha_not : a ∉ univ.image x := fun h ↦ by
      rcases mem_image.1 h with ⟨i, _, hi⟩; exact (mem_Ioo.1 (hmem i)).1.ne' hi
    have hb_not : b ∉ univ.image x := fun h ↦ by
      rcases mem_image.1 h with ⟨i, _, hi⟩; exact (mem_Ioo.1 (hmem i)).2.ne hi
    have hsub : insert a (insert b (univ.image x)) ⊆ Icc a b := by
      intro z hz
      simp only [mem_insert, mem_image, mem_univ, true_and] at hz
      rcases hz with rfl | rfl | ⟨i, rfl⟩
      · exact mem_Icc.2 ⟨le_rfl, hab.le⟩
      · exact mem_Icc.2 ⟨hab.le, le_rfl⟩
      · exact Ioo_subset_Icc_self (hmem i)
    have hchain : IsChain (· < ·) ((insert a (insert b (univ.image x)) : Finset α) : Set α) := by
      intro u hu v hv hne
      simp only [mem_coe, mem_insert, mem_image, mem_univ, true_and] at hu hv
      rcases hu with rfl | rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | rfl | ⟨j, rfl⟩
      · exact (hne rfl).elim
      · exact Or.inl hab
      · exact Or.inl (mem_Ioo.1 (hmem j)).1
      · exact Or.inr hab
      · exact (hne rfl).elim
      · exact Or.inr (mem_Ioo.1 (hmem j)).2
      · exact Or.inr (mem_Ioo.1 (hmem i)).1
      · exact Or.inl (mem_Ioo.1 (hmem i)).2
      · rcases lt_trichotomy i j with hij | rfl | hji
        · exact Or.inl (hmono hij)
        · exact (hne rfl).elim
        · exact Or.inr (hmono hji)
    have hcard : #(insert a (insert b (univ.image x))) - 1 = k := by
      rw [card_insert_of_notMem (by simp [hab.ne, ha_not]), card_insert_of_notMem hb_not,
        card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
      omega
    exact mem_filter.2 ⟨PosetChain.mem_strictChainFinsetsIcc.2
      ⟨hsub, hchain, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩, hcard⟩
  · intro x hx y hy heq
    rcases mem_strictChains.1 hx with ⟨_, hmemx, hmonox⟩
    rcases mem_strictChains.1 hy with ⟨_, hmemy, hmonoy⟩
    have hmem_of : ∀ {u v : Fin (k - 1) → α}, (∀ i, u i ∈ Ioo a b) →
        insert a (insert b (univ.image u)) = insert a (insert b (univ.image v)) →
        univ.image u ⊆ univ.image v := by
      intro u v hmu huv z hz
      rcases mem_image.1 hz with ⟨i, _, rfl⟩
      have hi := mem_Ioo.1 (hmu i)
      have hm : u i ∈ insert a (insert b (univ.image v)) :=
        huv ▸ mem_insert_of_mem (mem_insert_of_mem hz)
      rcases mem_insert.1 hm with h1 | hm
      · exact (hi.1.ne' h1).elim
      · rcases mem_insert.1 hm with h2 | h3
        · exact (hi.2.ne h2).elim
        · exact h3
    exact strictMono_eq_of_image_eq hmonox hmonoy
      (Subset.antisymm (hmem_of hmemx heq) (hmem_of hmemy heq.symm))
  · intro C hC
    classical
    rcases mem_filter.1 hC with ⟨hCmem, hCcard⟩
    rcases PosetChain.mem_strictChainFinsetsIcc.1 hCmem with ⟨hsub, hchain, haC, hbC⟩
    let C' : Finset α := (C.erase a).erase b
    have hC'_sub : C' ⊆ C := (erase_subset b _).trans (erase_subset a C)
    have hC'_card : #C' = k - 1 := by
      have h1 : #C' + 1 = #(C.erase a) := card_erase_add_one (mem_erase.2 ⟨hab.ne', hbC⟩)
      have h2 : #(C.erase a) + 1 = #C := card_erase_add_one haC
      omega
    have hC'_chain : IsChain (· < ·) (C' : Set α) := hchain.mono (coe_subset.2 hC'_sub)
    let _ : LinearOrder ↥C' := hC'_chain.linearOrder
    let e : Fin (k - 1) ≃o ↥C' :=
      Fintype.orderIsoFinOfCardEq (α := ↥C') (by rw [Fintype.card_coe, hC'_card])
    let x : Fin (k - 1) → α := fun i ↦ (e i).val
    have hx_mono : StrictMono x := fun _ _ hij ↦ e.strictMono hij
    have hx_mem : ∀ i, x i ∈ Ioo a b := fun i ↦ by
      have hi : x i ∈ C' := (e i).property
      have hIcc := mem_Icc.1 (hsub (hC'_sub hi))
      exact mem_Ioo.2 ⟨lt_of_le_of_ne hIcc.1 (mem_erase.1 (mem_erase.1 hi).2).1.symm,
        lt_of_le_of_ne hIcc.2 (mem_erase.1 hi).1⟩
    refine ⟨x, mem_strictChains.2 ⟨hab, hx_mem, hx_mono⟩, ?_⟩
    ext z
    simp only [mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · exact haC
      · exact hbC
      · exact hC'_sub (e i).property
    · intro hz
      by_cases hza : z = a
      · exact Or.inl hza
      · by_cases hzb : z = b
        · exact Or.inr (Or.inl hzb)
        · exact Or.inr (Or.inr ⟨e.symm ⟨z, mem_erase.2 ⟨hzb, mem_erase.2 ⟨hza, hz⟩⟩⟩,
            by simp [x]⟩)

/-- **Philip Hall's endpoint-inclusive chain-weight theorem**: over any associative unital ring $R$
and any locally finite partial order $\alpha$, $\mu_R(a, b)$ equals the alternating weight
`PosetChain.chainSetWeight R (PosetChain.strictChainFinsetsIcc a b)`. -/
theorem mu_eq_chainSetWeight_strictChainFinsetsIcc {R α : Type*} [Ring R]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] (a b : α) :
    mu R a b = PosetChain.chainSetWeight R (PosetChain.strictChainFinsetsIcc a b) := by
  by_cases hab : a ≤ b
  · obtain rfl | hlt := hab.eq_or_lt
    · simp [PosetChain.chainSetWeight_def]
    · rw [mu_apply_eq_alternating_sum_strictChains (N := #(Ioc a b) + 1) (Nat.lt_succ_self _),
        ite_eq_right hlt.ne, zero_add, PosetChain.chainSetWeight_def]
      have hpart :
          ∑ C ∈ PosetChain.strictChainFinsetsIcc a b, (-1 : R) ^ (#C - 1) =
            ∑ k ∈ Ico 1 (#(Ioc a b) + 1),
              ∑ C ∈ (PosetChain.strictChainFinsetsIcc a b).filter (fun C ↦ #C - 1 = k),
                (-1 : R) ^ (#C - 1) := by
        symm
        refine sum_fiberwise_of_maps_to (fun C hC ↦ ?_) _
        rcases PosetChain.mem_strictChainFinsetsIcc.1 hC with ⟨hsub, _, haC, hbC⟩
        have hge2 : 2 ≤ #C := by
          have hcard := card_le_card (insert_subset_iff.2 ⟨haC, singleton_subset_iff.2 hbC⟩)
          rwa [card_pair hlt.ne] at hcard
        have herase_sub : C.erase a ⊆ Ioc a b := fun x hx ↦ by
          rcases mem_erase.1 hx with ⟨hne, hxC⟩
          have hIcc := mem_Icc.1 (hsub hxC)
          exact mem_Ioc.2 ⟨lt_of_le_of_ne hIcc.1 hne.symm, hIcc.2⟩
        have h1 : #(C.erase a) + 1 = #C := card_erase_add_one haC
        have h2 : #(C.erase a) ≤ #(Ioc a b) := card_le_card herase_sub
        exact mem_Ico.2 ⟨by omega, by omega⟩
      rw [hpart]
      refine sum_congr rfl fun k hk ↦ ?_
      calc
        (-1 : ℤ) ^ k • (#(strictChains a b (k - 1)) : R)
          = (#(strictChains a b (k - 1)) : R) * (-1 : R) ^ k := by
              rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← Nat.cast_comm]
        _ = ∑ _C ∈ (PosetChain.strictChainFinsetsIcc a b).filter (fun C ↦ #C - 1 = k),
              (-1 : R) ^ k := by
              rw [sum_const, nsmul_eq_mul,
                card_strictChainFinsetsIcc_filter_card hlt (mem_Ico.1 hk).1]
        _ = ∑ C ∈ (PosetChain.strictChainFinsetsIcc a b).filter (fun C ↦ #C - 1 = k),
              (-1 : R) ^ (#C - 1) :=
              sum_congr rfl fun C hC ↦ by rw [(mem_filter.1 hC).2]
  · rw [apply_eq_zero_of_not_le hab, PosetChain.strictChainFinsetsIcc_eq_empty_of_not_le hab,
      PosetChain.chainSetWeight_empty]

/-- Explicit alternating-sum form of Philip Hall's theorem over endpoint-inclusive strict chains. -/
theorem mu_eq_sum_strictChainFinsetsIcc {R α : Type*} [Ring R]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] (a b : α) :
    mu R a b = ∑ C ∈ PosetChain.strictChainFinsetsIcc a b, (-1 : R) ^ (#C - 1) :=
  mu_eq_chainSetWeight_strictChainFinsetsIcc a b

/-- Crude strict-chain upper bound $|\mu_{\mathbb{Z}}(a, b)| \le |\mathcal{C}_{[a, b]}|$ obtained
by the triangle inequality from Philip Hall's formula. -/
theorem natAbs_mu_le_card_strictChainFinsetsIcc {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] (a b : α) :
    (mu ℤ a b).natAbs ≤ #(PosetChain.strictChainFinsetsIcc a b) := by
  rw [mu_eq_sum_strictChainFinsetsIcc]
  have hle : (∑ C ∈ PosetChain.strictChainFinsetsIcc a b, (-1 : ℤ) ^ (#C - 1)).natAbs ≤
      ∑ C ∈ PosetChain.strictChainFinsetsIcc a b, ((-1 : ℤ) ^ (#C - 1)).natAbs := by
    induction PosetChain.strictChainFinsetsIcc a b using Finset.induction with
    | empty => simp
    | insert C s hCs ih =>
      rw [sum_insert hCs, sum_insert hCs]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine hle.trans ?_
  have hone : ∀ C ∈ PosetChain.strictChainFinsetsIcc a b, ((-1 : ℤ) ^ (#C - 1)).natAbs = 1 :=
    fun C _ ↦ by simp [Int.natAbs_pow]
  rw [sum_congr rfl hone, sum_const, smul_eq_mul, mul_one]

end IncidenceAlgebra

/-! ### 3. Auxiliary-function Möbius recurrence -/

namespace IncidenceAlgebra

/-- **Auxiliary-function Möbius recurrence**: on any locally finite partial order and associative
unital ring $R$, for any $a \le b$ and any test function $f : \alpha \to R$ normalized by
$f(b) = 1$,
$\mu_R(a, b) = f(a) - \sum_{x \in [a, b)} \mu_R(a, x) \sum_{y \in [x, b]} f(y)$. -/
theorem mu_eq_sub_sum_Ico_mu_mul_sum_Icc {R α : Type*} [Ring R] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] {a b : α} (hab : a ≤ b) (f : α → R) (hf : f b = 1) :
    mu R a b = f a - ∑ x ∈ Ico a b, mu R a x * ∑ y ∈ Icc x b, f y := by
  have htotal : ∑ x ∈ Icc a b, mu R a x * ∑ y ∈ Icc x b, f y = f a := by
    simp_rw [mul_sum]
    rw [sum_comm' (t' := Icc a b) (s' := fun y ↦ Icc a y) fun x y ↦ by
      simp only [mem_Icc]
      exact ⟨fun ⟨⟨hax, _⟩, ⟨hxy, hyb⟩⟩ ↦ ⟨⟨hax, hxy⟩, ⟨hax.trans hxy, hyb⟩⟩,
        fun ⟨⟨hax, hxy⟩, ⟨_, hyb⟩⟩ ↦ ⟨⟨hax, hxy.trans hyb⟩, ⟨hxy, hyb⟩⟩⟩]
    simp_rw [← sum_mul, sum_Icc_mu_right]
    simp [hab]
  rw [Icc_eq_cons_Ico hab, sum_cons, Icc_self, sum_singleton, hf, mul_one] at htotal
  exact eq_sub_of_add_eq htotal

/-- Unconditional auxiliary-function Möbius recurrence when $f$ vanishes at $a$ whenever
$a \not\le b$. -/
theorem mu_eq_sub_sum_Ico_mu_mul_sum_Icc_of_not_le_imp {R α : Type*} [Ring R] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] {a b : α} (f : α → R) (hf : f b = 1)
    (h0 : ¬ a ≤ b → f a = 0) :
    mu R a b = f a - ∑ x ∈ Ico a b, mu R a x * ∑ y ∈ Icc x b, f y := by
  by_cases hab : a ≤ b
  · exact mu_eq_sub_sum_Ico_mu_mul_sum_Icc hab f hf
  · rw [apply_eq_zero_of_not_le hab, h0 hab, Ico_eq_empty (fun h ↦ hab h.le), sum_empty, sub_zero]

end IncidenceAlgebra

/-! ### 4. Maximal chains and Ziegler's maximal-chain Möbius bound -/

namespace PosetChain

private lemma exists_min_of_isChain {α : Type*} [PartialOrder α] {s : Finset α} (hs : s.Nonempty)
    (hc : IsChain (· < ·) (s : Set α)) : ∃ m ∈ s, ∀ y ∈ s, m ≤ y := by
  obtain ⟨m, hm, hmin⟩ := s.exists_minimal hs
  refine ⟨m, hm, fun y hy ↦ ?_⟩
  by_cases h : y = m
  · exact h.ge
  · rcases hc hy hm h with hlt | hgt
    · exact (hlt.not_ge (hmin hy hlt.le)).elim
    · exact hgt.le

section MaximalChains

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]

/-- A finite set $C$ is a *maximal chain* of the interval $[a, b]$ if it is an endpoint-inclusive
strict chain in $[a, b]$ that admits no proper strict-chain extension by any element of $[a, b]$. -/
def IsMaximalChainIcc (a b : α) (C : Finset α) : Prop :=
  C ∈ strictChainFinsetsIcc a b ∧
    ∀ x ∈ Icc a b, x ∉ C → ¬ IsChain (· < ·) ((insert x C : Finset α) : Set α)

/-- Unfolding characterization of `PosetChain.IsMaximalChainIcc`. -/
theorem isMaximalChainIcc_iff {a b : α} {C : Finset α} :
    IsMaximalChainIcc a b C ↔
      C ∈ strictChainFinsetsIcc a b ∧
        ∀ x ∈ Icc a b, x ∉ C → ¬ IsChain (· < ·) ((insert x C : Finset α) : Set α) :=
  Iff.rfl

/-- Computable decidability of `PosetChain.IsMaximalChainIcc`. -/
instance instDecidableIsMaximalChainIcc (a b : α) (C : Finset α) :
    Decidable (IsMaximalChainIcc a b C) :=
  decidable_of_iff'
    (C ∈ strictChainFinsetsIcc a b ∧
      ∀ x ∈ Icc a b, x ∉ C → ¬ IsChain (· < ·) ((insert x C : Finset α) : Set α))
    isMaximalChainIcc_iff

/-- The finite set of all maximal chains in the closed interval $[a, b]$. -/
def maximalChainFinsetsIcc (a b : α) : Finset (Finset α) :=
  (strictChainFinsetsIcc a b).filter (IsMaximalChainIcc a b)

/-- Definitional expansion of `PosetChain.maximalChainFinsetsIcc`. -/
theorem maximalChainFinsetsIcc_def (a b : α) :
    maximalChainFinsetsIcc a b = (strictChainFinsetsIcc a b).filter (IsMaximalChainIcc a b) := rfl

/-- Membership characterization for `PosetChain.maximalChainFinsetsIcc`. -/
@[simp, grind =]
theorem mem_maximalChainFinsetsIcc {a b : α} {C : Finset α} :
    C ∈ maximalChainFinsetsIcc a b ↔ IsMaximalChainIcc a b C := by
  rw [maximalChainFinsetsIcc_def, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every maximal chain in $[a, b]$ is an endpoint-inclusive strict chain in $[a, b]$. -/
theorem maximalChainFinsetsIcc_subset_strictChainFinsetsIcc (a b : α) :
    maximalChainFinsetsIcc a b ⊆ strictChainFinsetsIcc a b :=
  filter_subset _ _

/-- When $a \not\le b$, there are no maximal chains in $[a, b]$. -/
theorem maximalChainFinsetsIcc_eq_empty_of_not_le {a b : α} (hab : ¬ a ≤ b) :
    maximalChainFinsetsIcc a b = ∅ := by
  rw [maximalChainFinsetsIcc_def, strictChainFinsetsIcc_eq_empty_of_not_le hab, filter_empty]

/-- On a singleton interval $[a, a]$, the unique maximal chain is $\{a\}$. -/
@[simp]
theorem maximalChainFinsetsIcc_self (a : α) : maximalChainFinsetsIcc a a = {{a}} := by
  ext C
  simp only [mem_maximalChainFinsetsIcc, isMaximalChainIcc_iff, strictChainFinsetsIcc_self,
    mem_singleton, Icc_self]
  constructor
  · exact fun h ↦ h.1
  · rintro rfl; exact ⟨rfl, fun _ hx hnot ↦ (hnot (mem_singleton.2 hx)).elim⟩

/-- Whenever $a \lessdot b$ is a covering relation, the unique maximal chain in $[a, b]$ is
$\{a, b\}$. -/
theorem maximalChainFinsetsIcc_of_covBy {a b : α} (h : a ⋖ b) :
    maximalChainFinsetsIcc a b = {{a, b}} := by
  have hIcc : Icc a b = {a, b} := by
    ext x
    simp only [mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hax, hxb⟩
      by_cases ha : x = a
      · exact Or.inl ha
      · by_cases hb : x = b
        · exact Or.inr hb
        · exact (h.2 (lt_of_le_of_ne hax (Ne.symm ha)) (lt_of_le_of_ne hxb hb)).elim
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, h.le⟩
      · exact ⟨h.le, le_rfl⟩
  ext C
  simp only [mem_maximalChainFinsetsIcc, isMaximalChainIcc_iff, mem_strictChainFinsetsIcc,
    hIcc, mem_singleton]
  refine ⟨fun ⟨⟨hsub, _, haC, hbC⟩, _⟩ ↦
    Subset.antisymm hsub (insert_subset_iff.2 ⟨haC, singleton_subset_iff.2 hbC⟩), fun hC ↦ ?_⟩
  subst hC
  refine ⟨⟨Subset.rfl, by simpa only [coe_insert, coe_singleton] using IsChain.pair h.lt,
    mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩,
    fun _ hx hnot ↦ (hnot hx).elim⟩

/-- Every nonempty interval $[a, b]$ ($a \le b$) in a locally finite partial order admits at least
one maximal chain. -/
theorem maximalChainFinsetsIcc_nonempty_of_le {a b : α} (hab : a ≤ b) :
    (maximalChainFinsetsIcc a b).Nonempty := by
  have hne : (strictChainFinsetsIcc a b).Nonempty := by
    obtain rfl | hlt := hab.eq_or_lt
    · exact ⟨{a}, by simp⟩
    · refine ⟨{a, b}, mem_strictChainFinsetsIcc.2 ⟨?_,
        by simpa only [coe_insert, coe_singleton] using IsChain.pair hlt,
        mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩⟩
      exact insert_subset_iff.2 ⟨mem_Icc.2 ⟨le_rfl, hlt.le⟩,
        singleton_subset_iff.2 (mem_Icc.2 ⟨hlt.le, le_rfl⟩)⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image (strictChainFinsetsIcc a b) card hne
  refine ⟨C, mem_maximalChainFinsetsIcc.2 ⟨hC, fun x hx hnot hch ↦ ?_⟩⟩
  rcases mem_strictChainFinsetsIcc.1 hC with ⟨hsub, _, haC, hbC⟩
  have hle := hmax (insert x C) (mem_strictChainFinsetsIcc.2 ⟨insert_subset_iff.2 ⟨hx, hsub⟩,
    hch, mem_insert_of_mem haC, mem_insert_of_mem hbC⟩)
  rw [card_insert_of_notMem hnot] at hle
  omega

/-- **Atom recursion for maximal chains**: whenever $a < b$, the number of maximal chains in
$[a, b]$ equals the sum of the numbers of maximal chains in $[x, b]$ over all elements $x \le b$
covering $a$. -/
theorem card_maximalChainFinsetsIcc_eq_sum_covBy {a b : α} (hab : a < b)
    [DecidablePred (a ⋖ ·)] :
    #(maximalChainFinsetsIcc a b) =
      ∑ x ∈ (Ioc a b).filter (a ⋖ ·), #(maximalChainFinsetsIcc x b) := by
  rw [← card_sigma]
  symm
  refine card_bij (fun p _ ↦ insert a p.2) ?_ ?_ ?_
  · rintro ⟨x, D⟩ hp
    rcases mem_sigma.1 hp with ⟨hx, hD⟩
    have hcov := (mem_filter.1 hx).2
    rcases mem_maximalChainFinsetsIcc.1 hD with ⟨hDmem, hDmax⟩
    rcases mem_strictChainFinsetsIcc.1 hDmem with ⟨hDsub, hDchain, hxD, hbD⟩
    have hsub : insert a D ⊆ Icc a b := insert_subset_iff.2
      ⟨mem_Icc.2 ⟨le_rfl, hab.le⟩, hDsub.trans (Icc_subset_Icc_left hcov.le)⟩
    have hchain : IsChain (· < ·) ((insert a D : Finset α) : Set α) := by
      rw [coe_insert]
      exact hDchain.insert fun y hy _ ↦ Or.inl (lt_of_lt_of_le hcov.lt (mem_Icc.1 (hDsub hy)).1)
    refine mem_maximalChainFinsetsIcc.2 ⟨mem_strictChainFinsetsIcc.2
      ⟨hsub, hchain, mem_insert_self _ _, mem_insert_of_mem hbD⟩, fun z hz hznot hzch ↦ ?_⟩
    have hza : z ≠ a := fun h ↦ hznot (h ▸ mem_insert_self _ _)
    have hzD : z ∉ D := fun h ↦ hznot (mem_insert_of_mem h)
    have hzx : z ≠ x := fun h ↦ hzD (h ▸ hxD)
    rcases hzch (mem_coe.2 (mem_insert_self _ _))
        (mem_coe.2 (mem_insert_of_mem (mem_insert_of_mem hxD))) hzx with hlt | hgt
    · exact hcov.2 (lt_of_le_of_ne (mem_Icc.1 hz).1 hza.symm) hlt
    · exact hDmax z (mem_Icc.2 ⟨hgt.le, (mem_Icc.1 hz).2⟩) hzD
        (hzch.mono (coe_subset.2 (insert_subset_insert z (subset_insert a D))))
  · rintro ⟨x₁, D₁⟩ hp₁ ⟨x₂, D₂⟩ hp₂ heq
    rcases mem_sigma.1 hp₁ with ⟨hx₁, hD₁⟩
    rcases mem_sigma.1 hp₂ with ⟨hx₂, hD₂⟩
    have ha₁ : a ∉ D₁ := fun ha ↦ (mem_filter.1 hx₁).2.lt.not_ge
      (mem_Icc.1 ((mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hD₁).1).1 ha)).1
    have ha₂ : a ∉ D₂ := fun ha ↦ (mem_filter.1 hx₂).2.lt.not_ge
      (mem_Icc.1 ((mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hD₂).1).1 ha)).1
    have hD : D₁ = D₂ := by
      have h := congrArg (fun S ↦ S.erase a) heq
      rwa [erase_insert ha₁, erase_insert ha₂] at h
    have hx : x₁ = x₂ := by
      by_contra hne
      exact disjoint_left.1 (disjoint_strictChainFinsetsIcc_left hne)
        (mem_maximalChainFinsetsIcc.1 hD₁).1 (hD ▸ (mem_maximalChainFinsetsIcc.1 hD₂).1)
    subst hx; subst hD; rfl
  · intro C hC
    rcases mem_maximalChainFinsetsIcc.1 hC with ⟨hCmem, hCmax⟩
    rcases mem_strictChainFinsetsIcc.1 hCmem with ⟨hCsub, hCchain, haC, hbC⟩
    have herase_chain : IsChain (· < ·) ((C.erase a : Finset α) : Set α) :=
      hCchain.mono (coe_subset.2 (erase_subset a C))
    obtain ⟨x, hx, hxmin⟩ :=
      exists_min_of_isChain ⟨b, mem_erase.2 ⟨hab.ne', hbC⟩⟩ herase_chain
    have hxIcc := mem_Icc.1 (hCsub (mem_erase.1 hx).2)
    have hax : a < x := lt_of_le_of_ne hxIcc.1 (mem_erase.1 hx).1.symm
    have hcov : a ⋖ x := ⟨hax, fun z haz hzx ↦ by
      have hznot : z ∉ C := fun hzC ↦ hzx.not_ge (hxmin z (mem_erase.2 ⟨haz.ne', hzC⟩))
      refine hCmax z (mem_Icc.2 ⟨haz.le, hzx.le.trans hxIcc.2⟩) hznot ?_
      rw [coe_insert]
      exact hCchain.insert fun y hy _ ↦ if hya : y = a then Or.inr (hya ▸ haz)
        else Or.inl (lt_of_lt_of_le hzx (hxmin y (mem_erase.2 ⟨hya, hy⟩)))⟩
    have hD_mem : C.erase a ∈ maximalChainFinsetsIcc x b := by
      refine mem_maximalChainFinsetsIcc.2 ⟨mem_strictChainFinsetsIcc.2
        ⟨fun y hy ↦ mem_Icc.2 ⟨hxmin y hy, (mem_Icc.1 (hCsub (mem_erase.1 hy).2)).2⟩,
          herase_chain, hx, mem_erase.2 ⟨hab.ne', hbC⟩⟩, fun z hz hznot hzch ↦ ?_⟩
      have hza : z ≠ a := (lt_of_lt_of_le hax (mem_Icc.1 hz).1).ne'
      refine hCmax z (Icc_subset_Icc_left hax.le hz) (fun h ↦ hznot (mem_erase.2 ⟨hza, h⟩)) ?_
      rw [coe_insert]
      exact hCchain.insert fun y hy hzy ↦ if hya : y = a then
          Or.inr (hya ▸ lt_of_lt_of_le hax (mem_Icc.1 hz).1)
        else hzch (mem_coe.2 (mem_insert_self _ _))
          (mem_coe.2 (mem_insert_of_mem (mem_erase.2 ⟨hya, hy⟩))) hzy
    exact ⟨⟨x, C.erase a⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_Ioc.2 ⟨hax, hxIcc.2⟩, hcov⟩, hD_mem⟩,
      insert_erase haC⟩

/-- **Antichain maximal-chain packing inequality**: for any antichain $A \subseteq [a, b]$, the sum
of maximal-chain counts $\sum_{w \in A} |\mathcal{M}_{\max}(w, b)|$ is bounded above by
$|\mathcal{M}_{\max}(a, b)|$. -/
theorem sum_card_maximalChainFinsetsIcc_le_of_isAntichain {a b : α} {A : Finset α}
    (hAsub : A ⊆ Icc a b) (hAanti : IsAntichain (· ≤ ·) (A : Set α)) :
    ∑ w ∈ A, #(maximalChainFinsetsIcc w b) ≤ #(maximalChainFinsetsIcc a b) := by
  classical
  have hex : ∀ w ∈ A, ∃ L, L ∈ maximalChainFinsetsIcc a w := fun w hw ↦
    maximalChainFinsetsIcc_nonempty_of_le (mem_Icc.1 (hAsub hw)).1
  let L : α → Finset α := fun w ↦ if hw : w ∈ A then (hex w hw).choose else ∅
  have hL : ∀ w ∈ A, L w ∈ maximalChainFinsetsIcc a w := fun w hw ↦ by
    simpa [L, dite_eq_left hw] using (hex w hw).choose_spec
  have hchain_union : ∀ {w : α} {C : Finset α}, w ∈ A → C ∈ maximalChainFinsetsIcc w b →
      IsChain (· < ·) ((L w ∪ C : Finset α) : Set α) := fun hw hC ↦ by
    rcases mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 (hL _ hw)).1 with
      ⟨hLsub, hLch, _, _⟩
    rcases mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hC).1 with ⟨hCsub, hCch, _, _⟩
    rw [coe_union, isChain_union]
    exact ⟨hLch, hCch, fun x hx y hy hxy ↦
      Or.inl (lt_of_le_of_ne ((mem_Icc.1 (hLsub hx)).2.trans (mem_Icc.1 (hCsub hy)).1) hxy)⟩
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p ↦ L p.1 ∪ p.2) ?_ ?_
  · rintro ⟨w, C⟩ hp
    rcases mem_sigma.1 (mem_coe.1 hp) with ⟨hw, hC⟩
    rcases mem_maximalChainFinsetsIcc.1 (hL w hw) with ⟨hLmem, hLmax⟩
    rcases mem_strictChainFinsetsIcc.1 hLmem with ⟨hLsub, _, haL, _⟩
    rcases mem_maximalChainFinsetsIcc.1 hC with ⟨hCmem, hCmax⟩
    rcases mem_strictChainFinsetsIcc.1 hCmem with ⟨hCsub, _, hwC, hbC⟩
    have hwIcc := mem_Icc.1 (hAsub hw)
    refine mem_coe.2 (mem_maximalChainFinsetsIcc.2 ⟨mem_strictChainFinsetsIcc.2
      ⟨union_subset (hLsub.trans (Icc_subset_Icc_right hwIcc.2))
          (hCsub.trans (Icc_subset_Icc_left hwIcc.1)),
        hchain_union hw hC, mem_union_left _ haL, mem_union_right _ hbC⟩,
      fun z hz hznot hzch ↦ ?_⟩)
    have hzw : z ≠ w := by rintro rfl; exact hznot (mem_union_right _ hwC)
    rcases hzch (mem_coe.2 (mem_insert_self _ _))
        (mem_coe.2 (mem_insert_of_mem (mem_union_right _ hwC))) hzw with hlt | hgt
    · exact hLmax z (mem_Icc.2 ⟨(mem_Icc.1 hz).1, hlt.le⟩) (fun h ↦ hznot (mem_union_left _ h))
        (hzch.mono (coe_subset.2 (insert_subset_insert z subset_union_left)))
    · exact hCmax z (mem_Icc.2 ⟨hgt.le, (mem_Icc.1 hz).2⟩) (fun h ↦ hznot (mem_union_right _ h))
        (hzch.mono (coe_subset.2 (insert_subset_insert z subset_union_right)))
  · rintro ⟨w₁, C₁⟩ hp₁ ⟨w₂, C₂⟩ hp₂ heq
    dsimp only at heq
    rcases mem_sigma.1 (mem_coe.1 hp₁) with ⟨hw₁, hC₁⟩
    rcases mem_sigma.1 (mem_coe.1 hp₂) with ⟨hw₂, hC₂⟩
    have hL₁sub := (mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 (hL w₁ hw₁)).1).1
    have hw₁C₁ := (mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hC₁).1).2.2.1
    have hw₂C₂ := (mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hC₂).1).2.2.1
    have hw₁_eq_w₂ : w₁ = w₂ := by
      by_contra hne
      have hw₂_mem : w₂ ∈ L w₁ ∪ C₁ := heq.symm ▸ mem_union_right _ hw₂C₂
      rcases hchain_union hw₁ hC₁ (mem_coe.2 (mem_union_right _ hw₁C₁)) (mem_coe.2 hw₂_mem) hne with
        hlt | hgt
      · exact hAanti (mem_coe.2 hw₁) (mem_coe.2 hw₂) hne hlt.le
      · exact hAanti (mem_coe.2 hw₂) (mem_coe.2 hw₁) (Ne.symm hne) hgt.le
    subst hw₁_eq_w₂
    have hrecover : ∀ {C : Finset α}, C ∈ maximalChainFinsetsIcc w₁ b →
        C = (L w₁ ∪ C).filter (w₁ ≤ ·) := fun hC ↦ by
      rcases mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hC).1 with ⟨hCsub, _, hwC, _⟩
      ext y
      simp only [mem_filter, mem_union]
      refine ⟨fun hy ↦ ⟨Or.inr hy, (mem_Icc.1 (hCsub hy)).1⟩, fun ⟨hy, hle⟩ ↦ ?_⟩
      rcases hy with hyL | hyC
      · exact le_antisymm (mem_Icc.1 (hL₁sub hyL)).2 hle ▸ hwC
      · exact hyC
    have hC : C₁ = C₂ := by rw [hrecover (C := C₁) hC₁, hrecover (C := C₂) hC₂, heq]
    subst hC; rfl

end MaximalChains

end PosetChain

/-! ### 5. Order-isomorphism invariance of chain sets -/

namespace OrderIso

section ChainIso

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
  [LocallyFiniteOrder α] [LocallyFiniteOrder β]
  [DecidableEq α] [DecidableEq β] [DecidableLT α] [DecidableLT β]

private lemma map_mem_strictChainFinsetsIcc (e : α ≃o β) {a b : α} {C : Finset α}
    (hC : C ∈ PosetChain.strictChainFinsetsIcc a b) :
    C.map e.toEmbedding ∈ PosetChain.strictChainFinsetsIcc (e a) (e b) := by
  rcases PosetChain.mem_strictChainFinsetsIcc.1 hC with ⟨hsub, hchain, haC, hbC⟩
  refine PosetChain.mem_strictChainFinsetsIcc.2 ⟨fun y hy ↦ ?_, ?_, mem_map.2 ⟨a, haC, rfl⟩,
    mem_map.2 ⟨b, hbC, rfl⟩⟩
  · rcases mem_map.1 hy with ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub hx)
    exact mem_Icc.2 ⟨e.monotone h1, e.monotone h2⟩
  · rw [coe_map]
    exact hchain.image_of_map_rel _ _ e fun _ _ h ↦ e.strictMono h

private lemma map_mem_maximalChainFinsetsIcc (e : α ≃o β) {a b : α} {C : Finset α}
    (hC : C ∈ PosetChain.maximalChainFinsetsIcc a b) :
    C.map e.toEmbedding ∈ PosetChain.maximalChainFinsetsIcc (e a) (e b) := by
  rcases PosetChain.mem_maximalChainFinsetsIcc.1 hC with ⟨hCmem, hCmax⟩
  refine PosetChain.mem_maximalChainFinsetsIcc.2 ⟨map_mem_strictChainFinsetsIcc e hCmem,
    fun y hy hynot hych ↦ ?_⟩
  obtain ⟨h1, h2⟩ := mem_Icc.1 hy
  refine hCmax (e.symm y)
    (mem_Icc.2 ⟨by simpa using e.symm.monotone h1, by simpa using e.symm.monotone h2⟩)
    (fun h ↦ hynot (mem_map.2 ⟨e.symm y, h, by simp⟩)) ?_
  have heq : ((insert (e.symm y) C : Finset α) : Set α) =
      e.symm '' ((insert y (C.map e.toEmbedding) : Finset β) : Set β) := by
    ext x
    simp only [mem_coe, mem_insert, Set.mem_image, mem_map]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hx)
      · exact ⟨y, Or.inl rfl, rfl⟩
      · exact ⟨e x, Or.inr ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    · rintro ⟨z, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (by simpa using hu)
  rw [heq]
  exact hych.image_of_map_rel _ _ e.symm fun _ _ h ↦ e.symm.strictMono h

/-- Order isomorphisms preserve the number of endpoint-inclusive strict chains in $[a, b]$. -/
@[simp]
theorem card_strictChainFinsetsIcc_map (e : α ≃o β) (a b : α) :
    #(PosetChain.strictChainFinsetsIcc (e a) (e b)) =
      #(PosetChain.strictChainFinsetsIcc a b) := by
  refine card_nbij' (fun C ↦ C.map e.symm.toEmbedding) (fun C ↦ C.map e.toEmbedding)
    (fun C hC ↦ ?_) (fun C hC ↦ mem_coe.2 (map_mem_strictChainFinsetsIcc e (mem_coe.1 hC)))
    (fun C _ ↦ by ext y; simp) (fun C _ ↦ by ext x; simp)
  simpa using map_mem_strictChainFinsetsIcc e.symm (mem_coe.1 hC)

/-- Order isomorphisms preserve the number of maximal chains in $[a, b]$. -/
@[simp]
theorem card_maximalChainFinsetsIcc_map (e : α ≃o β) (a b : α) :
    #(PosetChain.maximalChainFinsetsIcc (e a) (e b)) =
      #(PosetChain.maximalChainFinsetsIcc a b) := by
  refine card_nbij' (fun C ↦ C.map e.symm.toEmbedding) (fun C ↦ C.map e.toEmbedding)
    (fun C hC ↦ ?_) (fun C hC ↦ mem_coe.2 (map_mem_maximalChainFinsetsIcc e (mem_coe.1 hC)))
    (fun C _ ↦ by ext y; simp) (fun C _ ↦ by ext x; simp)
  simpa using map_mem_maximalChainFinsetsIcc e.symm (mem_coe.1 hC)

end ChainIso

end OrderIso

/-! ### 6. Ziegler's maximal-chain Möbius bound -/

namespace IncidenceAlgebra

private lemma exists_min_le_in_finset {α : Type*} [PartialOrder α] [DecidableLT α]
    {U : Finset α} {z : α} (hz : z ∈ U) :
    ∃ m ∈ U.filter (fun m ↦ ∀ u ∈ U, ¬ u < m), m ≤ z := by
  classical
  obtain ⟨m, hm, hmin⟩ := (U.filter (· ≤ z)).exists_minimal ⟨z, mem_filter.2 ⟨hz, le_rfl⟩⟩
  obtain ⟨hmU, hmz⟩ := mem_filter.1 hm
  exact ⟨m, mem_filter.2 ⟨hmU, fun u hu hum ↦
    hum.not_ge (hmin (mem_filter.2 ⟨hu, hum.le.trans hmz⟩) hum.le)⟩, hmz⟩

section ZieglerBound

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]

private lemma natAbs_sum_upperIdeal_le {b : α} (U : Finset α)
    (hUb : ∀ u ∈ U, u ≤ b) (hUp : ∀ u ∈ U, ∀ v, u ≤ v → v ≤ b → v ∈ U) :
    (∑ z ∈ U, mu ℤ z b).natAbs ≤
      ∑ m ∈ U.filter (fun m ↦ ∀ u ∈ U, ¬ u < m), #(PosetChain.maximalChainFinsetsIcc m b) := by
  classical
  induction hn : #U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    let minU := U.filter fun m ↦ ∀ u ∈ U, ¬ u < m
    by_cases hmin_empty : minU = ∅
    · have hUempty : U = ∅ := eq_empty_iff_forall_notMem.2 fun z hz ↦ by
        obtain ⟨m, hm, _⟩ := exists_min_le_in_finset hz
        exact notMem_empty m (hmin_empty ▸ hm)
      simp [hUempty]
    · by_cases hcard1 : #minU = 1
      · obtain ⟨m, hm_eq⟩ := card_eq_one.1 hcard1
        have hmU : m ∈ U := (mem_filter.1 (hm_eq ▸ mem_singleton_self m)).1
        have hU_eq : U = Icc m b := by
          ext z; rw [mem_Icc]
          refine ⟨fun hz ↦ ?_, fun ⟨hmz, hzb⟩ ↦ hUp m hmU z hmz hzb⟩
          obtain ⟨m', hm', hm'z⟩ := exists_min_le_in_finset hz
          have hm'm : m' = m := mem_singleton.1 (hm_eq ▸ (hm' : m' ∈ minU))
          exact ⟨hm'm ▸ hm'z, hUb z hz⟩
        have hsumL : ∑ z ∈ U, mu ℤ z b = if m = b then 1 else 0 := by rw [hU_eq, sum_Icc_mu_left]
        rw [hsumL]
        change (if m = b then (1 : ℤ) else 0).natAbs ≤
          ∑ x ∈ minU, #(PosetChain.maximalChainFinsetsIcc x b)
        rw [hm_eq, sum_singleton]
        split_ifs with hmb
        · subst hmb; simp
        · simp
      · obtain ⟨a, ha_min⟩ := ne_empty_iff_nonempty.1 hmin_empty
        have haU : a ∈ U := (mem_filter.1 ha_min).1
        have ha_minimal : ∀ u ∈ U, ¬ u < a := (mem_filter.1 ha_min).2
        have hab_ne : a ≠ b := by
          rintro rfl
          have hlt1 : 1 < #minU := by have := card_pos.2 ⟨a, ha_min⟩; omega
          obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hlt1
          obtain ⟨m', hm', hne⟩ : ∃ m' ∈ minU, m' ≠ a :=
            if hxa : x = a then ⟨y, hy, hxa ▸ hxy.symm⟩ else ⟨x, hx, hxa⟩
          exact ha_minimal m' (mem_filter.1 hm').1
            (lt_of_le_of_ne (hUb m' (mem_filter.1 hm').1) hne)
        let U₁ : Finset α := Icc a b
        let U₂ : Finset α := U.filter fun z ↦ ∃ m ∈ minU.erase a, m ≤ z
        let W : Finset α := U₁ ∩ U₂
        have hU₁_sub : U₁ ⊆ U := fun z hz ↦ hUp a haU z (mem_Icc.1 hz).1 (mem_Icc.1 hz).2
        have hU₂_sub : U₂ ⊆ U := filter_subset _ _
        have hU_union : U = U₁ ∪ U₂ := by
          ext z; simp only [mem_union, U₁, U₂, mem_filter]
          refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun h1 ↦ hU₁_sub h1) (fun h2 ↦ h2.1)⟩
          obtain ⟨m, hm, hmz⟩ := exists_min_le_in_finset hz
          exact if hma : m = a then Or.inl (mem_Icc.2 ⟨hma ▸ hmz, hUb z hz⟩)
            else Or.inr ⟨hz, m, mem_erase.2 ⟨hma, hm⟩, hmz⟩
        have ha_not_U₂ : a ∉ U₂ := fun ha₂ ↦ by
          rcases (mem_filter.1 ha₂).2 with ⟨m, hm, hma⟩
          rcases mem_erase.1 hm with ⟨hne, hm_min⟩
          exact ha_minimal m (mem_filter.1 hm_min).1 (lt_of_le_of_ne hma hne)
        have hU₂_lt : #U₂ < n :=
          hn ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hU₂_sub, fun h ↦ ha_not_U₂ (h ▸ haU)⟩)
        have hW_lt : #W < n := (card_le_card inter_subset_right).trans_lt hU₂_lt
        have hU₂_up : ∀ u ∈ U₂, ∀ v, u ≤ v → v ≤ b → v ∈ U₂ := fun u hu v huv hvb ↦ by
          rcases mem_filter.1 hu with ⟨huU, m, hm, hmu⟩
          exact mem_filter.2 ⟨hUp u huU v huv hvb, m, hm, hmu.trans huv⟩
        have hminU₂_eq : U₂.filter (fun m ↦ ∀ u ∈ U₂, ¬ u < m) = minU.erase a := by
          ext x; simp only [mem_filter, mem_erase]
          refine ⟨fun ⟨hx₂, hxmin⟩ ↦ ?_, fun ⟨hne, hx_min⟩ ↦
            ⟨mem_filter.2 ⟨(mem_filter.1 hx_min).1, x, mem_erase.2 ⟨hne, hx_min⟩, le_rfl⟩,
              fun u hu ↦ (mem_filter.1 hx_min).2 u (hU₂_sub hu)⟩⟩
          rcases (mem_filter.1 hx₂).2 with ⟨m, hm, hmx⟩
          have hmU₂ : m ∈ U₂ :=
            mem_filter.2 ⟨(mem_filter.1 (mem_erase.1 hm).2).1, m, hm, le_rfl⟩
          have hxm : x = m := by
            by_contra hne; exact hxmin m hmU₂ (lt_of_le_of_ne hmx (Ne.symm hne))
          exact hxm ▸ mem_erase.1 hm
        have hpack :
            ∑ w ∈ W.filter (fun m ↦ ∀ u ∈ W, ¬ u < m), #(PosetChain.maximalChainFinsetsIcc w b) ≤
              #(PosetChain.maximalChainFinsetsIcc a b) :=
          PosetChain.sum_card_maximalChainFinsetsIcc_le_of_isAntichain
            ((filter_subset _ _).trans inter_subset_left) fun x hx y hy hne hxy ↦
              (mem_filter.1 (mem_coe.1 hy)).2 x (mem_filter.1 (mem_coe.1 hx)).1
                (lt_of_le_of_ne hxy hne)
        have hsum_ie : ∑ z ∈ U, mu ℤ z b = (∑ z ∈ U₂, mu ℤ z b) - ∑ z ∈ W, mu ℤ z b := by
          have h := sum_union_inter (s₁ := U₁) (s₂ := U₂) (f := fun z ↦ mu ℤ z b)
          have hU₁_zero : ∑ z ∈ U₁, mu ℤ z b = 0 := by simp [U₁, sum_Icc_mu_left, hab_ne]
          rw [← hU_union, hU₁_zero, zero_add] at h
          exact eq_sub_of_add_eq h
        have hih₂ := ih #U₂ hU₂_lt U₂ (fun u hu ↦ hUb u (hU₂_sub hu)) hU₂_up rfl
        have hihW := ih #W hW_lt W (fun u hu ↦ hUb u (hU₂_sub (mem_inter.1 hu).2))
          (fun u hu v huv hvb ↦ mem_inter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 (mem_inter.1 hu).1).1.trans huv,
            hvb⟩, hU₂_up u (mem_inter.1 hu).2 v huv hvb⟩) rfl
        rw [hminU₂_eq] at hih₂
        have htri : (∑ z ∈ U, mu ℤ z b).natAbs ≤
            (∑ z ∈ U₂, mu ℤ z b).natAbs + (∑ z ∈ W, mu ℤ z b).natAbs := by
          rw [hsum_ie, sub_eq_add_neg]
          exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg])
        calc
          (∑ z ∈ U, mu ℤ z b).natAbs
            ≤ (∑ z ∈ U₂, mu ℤ z b).natAbs + (∑ z ∈ W, mu ℤ z b).natAbs := htri
          _ ≤ (∑ m ∈ minU.erase a, #(PosetChain.maximalChainFinsetsIcc m b)) +
                #(PosetChain.maximalChainFinsetsIcc a b) :=
              Nat.add_le_add hih₂ (hihW.trans hpack)
          _ = ∑ m ∈ minU, #(PosetChain.maximalChainFinsetsIcc m b) :=
              sum_erase_add minU _ ha_min

/-- **Ziegler's maximal-chain Möbius bound**: in any locally finite partial order $\alpha$, for all
$a, b \in \alpha$, the absolute value $|\mu_{\mathbb{Z}}(a, b)|$ is bounded above by the number of
maximal chains in $[a, b]$. -/
theorem natAbs_mu_le_card_maximalChainFinsetsIcc (a b : α) :
    (mu ℤ a b).natAbs ≤ #(PosetChain.maximalChainFinsetsIcc a b) := by
  classical
  by_cases hab : a ≤ b
  · obtain rfl | hlt := hab.eq_or_lt
    · simp
    · have hmin : (Ioc a b).filter (fun m ↦ ∀ u ∈ Ioc a b, ¬ u < m) =
          (Ioc a b).filter (a ⋖ ·) := by
        ext m
        simp only [mem_filter, mem_Ioc]
        refine ⟨fun ⟨⟨ham, hmb⟩, hmin⟩ ↦ ⟨⟨ham, hmb⟩, ham, fun u hau hum ↦
            hmin u ⟨hau, hum.le.trans hmb⟩ hum⟩,
          fun ⟨⟨ham, hmb⟩, hcov⟩ ↦ ⟨⟨ham, hmb⟩, fun u ⟨hau, _⟩ hum ↦ hcov.2 hau hum⟩⟩
      have hbound := natAbs_sum_upperIdeal_le (b := b) (Ioc a b)
        (fun u hu ↦ (mem_Ioc.1 hu).2)
        (fun u hu v huv hvb ↦ mem_Ioc.2 ⟨lt_of_lt_of_le (mem_Ioc.1 hu).1 huv, hvb⟩)
      rw [hmin, ← PosetChain.card_maximalChainFinsetsIcc_eq_sum_covBy hlt] at hbound
      rw [mu_eq_neg_sum_Ioc_of_ne hlt.ne, Int.natAbs_neg]
      exact hbound
  · rw [apply_eq_zero_of_not_le hab]
    simp

end ZieglerBound

end IncidenceAlgebra

/-! ### 7. Domain-authentic `[Nontrivial]` witnesses -/

namespace PosetChain

private lemma card_maximalChain_finset_fin3_singleton (i : Fin 3) :
    #(maximalChainFinsetsIcc ({i} : Finset (Fin 3)) univ) = 2 := by
  have hlt : ({i} : Finset (Fin 3)) < univ := by revert i; decide
  rw [card_maximalChainFinsetsIcc_eq_sum_covBy hlt]
  have hcov : ((Ioc ({i} : Finset (Fin 3)) univ).filter ({i} ⋖ ·)).card = 2 := by revert i; decide
  have hone : ∀ x ∈ (Ioc ({i} : Finset (Fin 3)) univ).filter ({i} ⋖ ·),
      #(maximalChainFinsetsIcc x univ) = 1 := fun x hx ↦ by
    have hxb : x ⋖ (univ : Finset (Fin 3)) := by revert i x hx; decide
    rw [maximalChainFinsetsIcc_of_covBy hxb, card_singleton]
  rw [sum_congr rfl hone, sum_const, smul_eq_mul, mul_one, hcov]

/-- Domain-authentic `[Nontrivial]` witness on the Boolean lattice `Finset (Fin 3)`:
exhibits a positive witness (`{∅, {0}, {0, 1}, univ}`) and a negative witness (`{∅, univ}`) for
`PosetChain.IsMaximalChainIcc`, computes `#(strictChainFinsetsIcc ∅ univ) = 13` and
`#(maximalChainFinsetsIcc ∅ univ) = 6`, and verifies Ziegler's bound `|μ(∅, univ)| = 1 ≤ 6`. -/
theorem finset_fin3_maximalChain_witness :
    Nontrivial (Finset (Fin 3)) ∧
      IsMaximalChainIcc (∅ : Finset (Fin 3)) univ {∅, {0}, {0, 1}, univ} ∧
      ({∅, univ} : Finset (Finset (Fin 3))) ∈ strictChainFinsetsIcc (∅ : Finset (Fin 3)) univ ∧
      ¬ IsMaximalChainIcc (∅ : Finset (Fin 3)) univ {∅, univ} ∧
      #(strictChainFinsetsIcc (∅ : Finset (Fin 3)) univ) = 13 ∧
      #(maximalChainFinsetsIcc (∅ : Finset (Fin 3)) univ) = 6 ∧
      (IncidenceAlgebra.mu ℤ (∅ : Finset (Fin 3)) univ).natAbs = 1 ∧
      (IncidenceAlgebra.mu ℤ (∅ : Finset (Fin 3)) univ).natAbs ≤
        #(maximalChainFinsetsIcc (∅ : Finset (Fin 3)) univ) := by
  have hlt : (∅ : Finset (Fin 3)) < univ := by decide
  have hstrict_card : #(strictChainFinsetsIcc (∅ : Finset (Fin 3)) univ) = 13 := by
    have hpart : #(strictChainFinsetsIcc (∅ : Finset (Fin 3)) univ) =
        ∑ k ∈ Ico 1 4, #((strictChainFinsetsIcc (∅ : Finset (Fin 3)) univ).filter
          fun C ↦ #C - 1 = k) := by
      refine card_eq_sum_card_fiberwise fun C hC ↦ ?_
      rcases mem_strictChainFinsetsIcc.1 hC with ⟨_, hch, h0, hu⟩
      have hge2 : 2 ≤ #C := by
        have h := card_le_card (insert_subset_iff.2 ⟨h0, singleton_subset_iff.2 hu⟩)
        rwa [card_pair hlt.ne] at h
      have hcard_inj : Set.InjOn (fun s : Finset (Fin 3) ↦ #s) (C : Set (Finset (Fin 3))) := by
        intro s hs t ht hst
        by_contra hne
        rcases hch hs ht hne with hlt' | hgt'
        · exact (card_lt_card hlt').ne hst
        · exact (card_lt_card hgt').ne' hst
      have hle4 : #C ≤ 4 := by
        have himg : C.image card ⊆ range 4 := fun n hn ↦ by
          rcases mem_image.1 hn with ⟨s, _, rfl⟩
          exact mem_range.2 (Nat.lt_succ_of_le (by simpa using card_le_univ s))
        have h := card_le_card himg
        rwa [card_image_of_injOn hcard_inj, card_range] at h
      exact mem_Ico.2 ⟨by omega, by omega⟩
    rw [hpart]
    have hsum :
        ∑ k ∈ Ico 1 4, #((strictChainFinsetsIcc (∅ : Finset (Fin 3)) univ).filter
            fun C ↦ #C - 1 = k) =
          #(IncidenceAlgebra.strictChains (∅ : Finset (Fin 3)) univ 0) +
            #(IncidenceAlgebra.strictChains (∅ : Finset (Fin 3)) univ 1) +
            #(IncidenceAlgebra.strictChains (∅ : Finset (Fin 3)) univ 2) := by
      rw [show Ico 1 4 = {1, 2, 3} by decide]
      simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
        or_self, not_false_eq_true, sum_singleton]
      rw [IncidenceAlgebra.card_strictChainFinsetsIcc_filter_card hlt (by decide),
        IncidenceAlgebra.card_strictChainFinsetsIcc_filter_card hlt (by decide),
        IncidenceAlgebra.card_strictChainFinsetsIcc_filter_card hlt (by decide)]
      exact (add_assoc _ _ _).symm
    rw [hsum, IncidenceAlgebra.card_strictChains_zero, IncidenceAlgebra.card_strictChains_succ,
      IncidenceAlgebra.card_strictChains_succ]
    simp_rw [IncidenceAlgebra.card_strictChains_succ, IncidenceAlgebra.card_strictChains_zero]
    decide
  have hmax_card : #(maximalChainFinsetsIcc (∅ : Finset (Fin 3)) univ) = 6 := by
    rw [card_maximalChainFinsetsIcc_eq_sum_covBy hlt]
    have hatoms : (Ioc (∅ : Finset (Fin 3)) univ).filter ((∅ : Finset (Fin 3)) ⋖ ·) =
        {{0}, {1}, {2}} := by decide
    rw [hatoms]
    have hsum :
        ∑ x ∈ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))), #(maximalChainFinsetsIcc x univ) =
          #(maximalChainFinsetsIcc ({0} : Finset (Fin 3)) univ) +
            #(maximalChainFinsetsIcc ({1} : Finset (Fin 3)) univ) +
            #(maximalChainFinsetsIcc ({2} : Finset (Fin 3)) univ) := by
      simp [add_assoc]
    rw [hsum, card_maximalChain_finset_fin3_singleton 0,
      card_maximalChain_finset_fin3_singleton 1, card_maximalChain_finset_fin3_singleton 2]
  have hmu : (IncidenceAlgebra.mu ℤ (∅ : Finset (Fin 3)) univ).natAbs = 1 := by
    rw [IncidenceAlgebra.mu_finset_of_subset (empty_subset univ)]
    decide
  refine ⟨⟨∅, univ, by decide⟩, ?_, ?_, ?_, hstrict_card, hmax_card, hmu, ?_⟩
  · refine isMaximalChainIcc_iff.2 ⟨mem_strictChainFinsetsIcc.2 ⟨by decide, by decide, by decide,
      by decide⟩, by decide⟩
  · exact mem_strictChainFinsetsIcc.2 ⟨by decide, by decide, by decide, by decide⟩
  · intro h
    exact (isMaximalChainIcc_iff.1 h).2 {0} (by decide) (by decide) (by decide)
  · exact IncidenceAlgebra.natAbs_mu_le_card_maximalChainFinsetsIcc ∅ univ

end PosetChain
