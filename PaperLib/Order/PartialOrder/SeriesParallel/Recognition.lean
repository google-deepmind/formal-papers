module

public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Zorn

import PaperLib.Order.PartialOrder.SeriesParallel.Decomposition
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Series–Parallel Recognition, Grabowski's Lemma, and Chain–Antichain Blocker Duality

This module proves the recognition and blocker-duality characterizations of finite series–parallel
and $N$-free partially ordered sets under standard Lean axioms:

1. **Grabowski's ordinal-cut lemma**: every finite nontrivial comparability-connected $N$-free
   poset is ordinal-sum decomposable
   (`PaperLib.Order.IsNFree.isOrdinalSumDecomposable_of_not_isSumDecomposable`).
2. **Valdes–Tarjan–Lawler recognition theorem**: a nonempty finite poset is series–parallel if
   and only if it is $N$-free (`PaperLib.Order.IsNFree.isSeriesParallel`,
   `PaperLib.Order.isSeriesParallel_iff_isNFree`).
3. **Maximal chains and maximal antichains under `⊕` and `⊕ₗ`**: exact structural descriptions
   of inclusion-maximal chains and antichains on disjoint sums and ordinal sums
   (`PaperLib.Order.isMaxChain_sum_iff`, `PaperLib.Order.isMaxAntichain_sum_iff`,
   `PaperLib.Order.isMaxChain_sumLex_iff`, `PaperLib.Order.isMaxAntichain_sumLex_iff`).
4. **Grillet–Valdes–Tarjan–Lawler chain–antichain blocker duality**: every maximal chain and
   maximal antichain in a series–parallel poset intersect, every maximal-chain transversal contains
   a maximal antichain (and dually), and for finite nonempty posets these two properties
   characterize $N$-freeness (`PaperLib.Order.isNFree_of_blocker_duality`,
   `PaperLib.Order.isNFree_iff_maxChain_maxAntichain_blocker`).

## Main results

- Grabowski's lemma & recognition:
  `PaperLib.Order.IsNFree.isOrdinalSumDecomposable_of_not_isSumDecomposable`,
  `PaperLib.Order.IsNFree.isSumDecomposable_or_isOrdinalSumDecomposable`,
  `PaperLib.Order.IsNFree.isSeriesParallel`, `PaperLib.Order.isSeriesParallel_iff_isNFree`.
- Maximal chains & antichains on `⊕` and `⊕ₗ`:
  `PaperLib.Order.isMaxChain_sum_iff`, `PaperLib.Order.isMaxAntichain_sum_iff`,
  `PaperLib.Order.isMaxChain_sumLex_iff`, `PaperLib.Order.isMaxAntichain_sumLex_iff`.
- Chain–antichain blocker duality:
  `PaperLib.Order.IsSeriesParallel.inter_nonempty_of_isMaxChain_of_isMaxAntichain`,
  `PaperLib.Order.IsSeriesParallel.exists_isMaxAntichain_subset_of_forall_isMaxChain_inter`,
  `PaperLib.Order.IsSeriesParallel.exists_isMaxChain_subset_of_forall_isMaxAntichain_inter`,
  `PaperLib.Order.IsNFree.inter_nonempty_of_isMaxChain_of_isMaxAntichain`,
  `PaperLib.Order.IsNFree.exists_isMaxAntichain_subset_of_forall_isMaxChain_inter`,
  `PaperLib.Order.IsNFree.exists_isMaxChain_subset_of_forall_isMaxAntichain_inter`,
  `PaperLib.Order.isNFree_of_blocker_duality`,
  `PaperLib.Order.isNFree_iff_maxChain_maxAntichain_blocker`.

## References

- R. H. Möhring, *Computationally Tractable Classes of Ordered Sets*, in: I. Rival (ed.),
  *Algorithms and Order*, NATO ASI Series C 255, Kluwer, 1989, pp. 105–193.
  DOI: `10.1007/978-94-009-2639-4_4`.
- A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*,
  SIAM Monographs on Discrete Mathematics and Applications, 1999.
  DOI: `10.1137/1.9780898719796`.
- R. J. Duffin, *Topology of series-parallel networks*, J. Math. Anal. Appl. 10 (1965),
  303–318. DOI: `10.1016/0022-247x(65)90125-3`.
- M. Habib and R. Jégou, *$N$-free posets as generalizations of series-parallel posets*,
  Discrete Appl. Math. 12 (1985), 279–291. DOI: `10.1016/0166-218x(85)90030-7`.
- P. A. Grillet, *Maximal chains and antichains*, Fund. Math. 65 (1969), 157–167.
  DOI: `10.4064/fm-65-2-157-167`.
* Robert Ghrist, Julian Gould, Miguel Lopez, *Lattice-Valued Bottleneck Duality*,
  arXiv:2410.00315 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

open Set

namespace PaperLib.Order

/-! ### 1. Grabowski's Ordinal-Cut Lemma for Finite Connected $N$-Free Posets -/

section Grabowski

/-- Helper building an order embedding `NPoset ↪o P` from four vertices `b, u, y, a : P`
satisfying `b < y`, `u < y`, `u < a`, and pairwise incomparability of `(b, u)`, `(b, a)`, `(y, a)`.
-/
private def nPosetEmbeddingOfFour {P : Type*} [PartialOrder P] {b u y a : P}
    (hby : b < y) (huy : u < y) (hua : u < a)
    (hbu : ¬ b ≤ u) (hub : ¬ u ≤ b)
    (hba : ¬ b ≤ a) (hab : ¬ a ≤ b)
    (hya : ¬ y ≤ a) (hay : ¬ a ≤ y) : NPoset ↪o P where
  toFun x := match x.val with
    | 0 => b
    | 1 => u
    | 2 => y
    | 3 => a
  inj' x₁ x₂ hx := by
    rcases x₁ with ⟨i⟩; rcases x₂ with ⟨j⟩
    fin_cases i <;> fin_cases j <;> dsimp at hx <;> try rfl
    all_goals exfalso; subst hx; first
      | exact hby.ne rfl | exact huy.ne rfl | exact hua.ne rfl
      | exact hbu le_rfl | exact hba le_rfl | exact hya le_rfl
  map_rel_iff' {x₁ x₂} := by
    rcases x₁ with ⟨i⟩; rcases x₂ with ⟨j⟩
    fin_cases i <;> fin_cases j <;> dsimp <;> rw [NPoset.le_iff]
    · exact iff_of_true le_rfl (Or.inl rfl)
    · exact iff_of_false hbu (by decide)
    · exact iff_of_true hby.le (by decide)
    · exact iff_of_false hba (by decide)
    · exact iff_of_false hub (by decide)
    · exact iff_of_true le_rfl (Or.inl rfl)
    · exact iff_of_true huy.le (by decide)
    · exact iff_of_true hua.le (by decide)
    · exact iff_of_false (not_le_of_gt hby) (by decide)
    · exact iff_of_false (not_le_of_gt huy) (by decide)
    · exact iff_of_true le_rfl (Or.inl rfl)
    · exact iff_of_false hya (by decide)
    · exact iff_of_false hab (by decide)
    · exact iff_of_false (not_le_of_gt hua) (by decide)
    · exact iff_of_false hay (by decide)
    · exact iff_of_true le_rfl (Or.inl rfl)

private lemma exists_minimal_le_univ {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    ∃ m : P, Minimal (fun _ ↦ True) m ∧ m ≤ x := by
  obtain ⟨m, hmx, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : P ↦ True) x trivial
  exact ⟨m, hm, hmx⟩

private lemma eqvGen_commonUpper_of_compConnected {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hconn : CompConnected P x y) :
    ∀ {mx my : {m : P // Minimal (fun _ ↦ True) m}}, mx.val ≤ x → my.val ≤ y →
      Relation.EqvGen (fun m₁ m₂ : {m : P // Minimal (fun _ ↦ True) m} ↦
        ∃ z : P, m₁.val ≤ z ∧ m₂.val ≤ z) mx my := by
  rw [compConnected_iff] at hconn
  induction hconn with
  | rel u v huv =>
    intro mu mv hmu hmv
    rcases huv with huv | hvu
    · exact Relation.EqvGen.rel _ _ ⟨v, hmu.trans huv, hmv⟩
    · exact Relation.EqvGen.rel _ _ ⟨u, hmu, hmv.trans hvu⟩
  | refl u =>
    intro mu mv hmu hmv
    exact Relation.EqvGen.rel _ _ ⟨u, hmu, hmv⟩
  | symm u v _ ih =>
    intro mu mv hmu hmv
    exact Relation.EqvGen.symm _ _ (ih hmv hmu)
  | trans u v w _ _ ih₁ ih₂ =>
    intro mu mw hmu hmw
    obtain ⟨m, hm, hmv⟩ := exists_minimal_le_univ v
    exact Relation.EqvGen.trans _ _ _
      (ih₁ (my := ⟨m, hm⟩) hmu hmv) (ih₂ (mx := ⟨m, hm⟩) hmv hmw)

private lemma exists_edge_across_of_eqvGen {α : Type*} {R : α → α → Prop}
    {a b : α} (hab : Relation.EqvGen R a b) {p : α → Prop} : p a → ¬ p b →
    ∃ x y : α, p x ∧ ¬ p y ∧ (R x y ∨ R y x) := by
  induction hab generalizing p with
  | rel u v huv =>
    intro hu hv
    exact ⟨u, v, hu, hv, Or.inl huv⟩
  | refl u =>
    intro hu hnu
    exact (hnu hu).elim
  | symm u v _ ih =>
    intro hv hnu
    obtain ⟨x, y, hx, hy, hxy⟩ := ih (p := fun w ↦ ¬ p w) hnu (not_not.mpr hv)
    exact ⟨y, x, not_not.mp hy, hx, hxy.symm⟩
  | trans u v w _ _ ih₁ ih₂ =>
    intro hu hnw
    by_cases hpv : p v
    · exact ih₂ hpv hnw
    · exact ih₁ hu hpv

/-- **Grabowski's Ordinal-Cut Lemma**: every finite, nontrivial, comparability-connected $N$-free
partially ordered set is ordinal-sum decomposable. -/
theorem IsNFree.isOrdinalSumDecomposable_of_not_isSumDecomposable
    {P : Type u} [PartialOrder P] [Finite P] [Nontrivial P]
    (hN : IsNFree P) (hconn : ¬ IsSumDecomposable P) :
    IsOrdinalSumDecomposable P := by
  let M : Set P := {m : P | Minimal (fun _ ↦ True) m}
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne P
  obtain ⟨m₀, hm₀M, _⟩ := exists_minimal_le_univ x₀
  by_cases hsub : M.Subsingleton
  · refine ⟨{m₀}, singleton_nonempty m₀, ?_, fun a ha b _ ↦ ?_⟩
    · by_cases hx : x₀ = m₀
      · exact ⟨y₀, fun hy ↦ hxy₀ (hx.trans (mem_singleton_iff.mp hy).symm)⟩
      · exact ⟨x₀, hx⟩
    · rw [mem_singleton_iff.mp ha]
      obtain ⟨mb, hmbM, hmbb⟩ := exists_minimal_le_univ b
      exact (hsub hm₀M hmbM).trans_le hmbb
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨m_a, hm_aM, m_b, hm_bM, hne_mab⟩ := hsub
    let T : Set P := {y : P | ∀ m ∈ M, m < y}
    have hT_ne : T.Nonempty := by
      classical
      have : Fintype P := Fintype.ofFinite P
      let f : P → ℕ := fun y ↦ {m ∈ M | m ≤ y}.ncard
      obtain ⟨y, -, hyMax⟩ := Finset.exists_max_image Finset.univ f ⟨m₀, Finset.mem_univ m₀⟩
      have hall_le : ∀ m ∈ M, m ≤ y := by
        intro m_goal hm_goal
        by_contra hnot_goal
        obtain ⟨my, hmyM, hmy_le⟩ := exists_minimal_le_univ y
        have hrel : Relation.EqvGen (fun m₁ m₂ : ↥M ↦ ∃ z : P, m₁.val ≤ z ∧ m₂.val ≤ z)
            ⟨my, hmyM⟩ ⟨m_goal, hm_goal⟩ :=
          eqvGen_commonUpper_of_compConnected
            ((not_isSumDecomposable_iff_forall_compConnected.mp hconn) y m_goal) hmy_le le_rfl
        obtain ⟨⟨m₁, hm₁M⟩, ⟨m₂, hm₂M⟩, hm₁y, hm₂ny, hstep⟩ :=
          exists_edge_across_of_eqvGen (p := fun m : ↥M ↦ m.val ≤ y) hrel hmy_le hnot_goal
        have ⟨z, hm₁z, hm₂z⟩ : ∃ z : P, m₁ ≤ z ∧ m₂ ≤ z :=
          hstep.elim id fun ⟨z, h₂, h₁⟩ ↦ ⟨z, h₁, h₂⟩
        have hm₁₂_ne : m₁ ≠ m₂ := fun h ↦ hm₂ny (h ▸ hm₁y)
        have hm₁y_lt : m₁ < y := lt_of_le_of_ne hm₁y fun h ↦ by
          subst h
          have hsub_yz : {m ∈ M | m ≤ m₁} ⊂ {m ∈ M | m ≤ z} :=
            ⟨fun m ⟨hmM, hml⟩ ↦ ⟨hmM, hml.trans hm₁z⟩, fun hsub' ↦ by
              have hm₂m₁ := (hsub' ⟨hm₂M, hm₂z⟩).2
              exact hm₁₂_ne (le_antisymm (hm₁M.2 trivial hm₂m₁) hm₂m₁)⟩
          exact (Set.ncard_lt_ncard hsub_yz (Set.toFinite _)).not_ge (hyMax z (Finset.mem_univ z))
        have hm₂z_lt : m₂ < z := lt_of_le_of_ne hm₂z fun h ↦ by
          subst h; exact hm₁₂_ne (le_antisymm hm₁z (hm₂M.2 trivial hm₁z))
        have hm₁z_lt : m₁ < z := lt_of_le_of_ne hm₁z fun h ↦ by
          subst h; exact hm₁₂_ne.symm (le_antisymm hm₂z (hm₁M.2 trivial hm₂z))
        have hyz : ¬ y ≤ z := fun h ↦ by
          have hsub_yz : {m ∈ M | m ≤ y} ⊂ {m ∈ M | m ≤ z} :=
            ⟨fun m ⟨hmM, hml⟩ ↦ ⟨hmM, hml.trans h⟩,
              fun hsub' ↦ hm₂ny (hsub' ⟨hm₂M, hm₂z⟩).2⟩
          exact (Set.ncard_lt_ncard hsub_yz (Set.toFinite _)).not_ge (hyMax z (Finset.mem_univ z))
        have hzy : ¬ z ≤ y := fun h ↦ hm₂ny (hm₂z.trans h)
        have hm₂m₁ : ¬ m₂ ≤ m₁ := fun h ↦ hm₁₂_ne.symm (le_antisymm h (hm₁M.2 trivial h))
        have hm₁m₂ : ¬ m₁ ≤ m₂ := fun h ↦ hm₁₂_ne (le_antisymm h (hm₂M.2 trivial h))
        have hym₂ : ¬ y ≤ m₂ := fun h ↦ hm₁m₂ (hm₁y.trans h)
        exact hN.false (nPosetEmbeddingOfFour hm₂z_lt hm₁z_lt hm₁y_lt
          hm₂m₁ hm₁m₂ hm₂ny hym₂ hzy hyz)
      refine ⟨y, fun m hmM ↦ lt_of_le_of_ne (hall_le m hmM) fun hmy ↦ ?_⟩
      subst hmy
      have ha_eq : m_a = m := le_antisymm (hall_le m_a hm_aM) (hmM.2 trivial (hall_le m_a hm_aM))
      have hb_eq : m_b = m := le_antisymm (hall_le m_b hm_bM) (hmM.2 trivial (hall_le m_b hm_bM))
      exact hne_mab (ha_eq.trans hb_eq.symm)
    refine ⟨Tᶜ, ⟨m₀, fun hm₀T ↦ (hm₀T m₀ hm₀M).false⟩, ?_, fun a ha b hb ↦ ?_⟩
    · rwa [compl_compl]
    · have hbT : b ∈ T := not_not.mp hb
      by_contra hnab
      have ha_not : ¬ ∀ m ∈ M, m < a := ha
      push Not at ha_not
      obtain ⟨m₂, hm₂M, hnm₂a⟩ := ha_not
      obtain ⟨m₁, hm₁M, hm₁a⟩ := exists_minimal_le_univ a
      have hm₁a_lt : m₁ < a := lt_of_le_of_ne hm₁a fun h ↦ by
        subst h; exact hnab (hbT m₁ hm₁M).le
      have hm₁b_lt : m₁ < b := hbT m₁ hm₁M
      have hm₂b_lt : m₂ < b := hbT m₂ hm₂M
      have hm₁₂_ne : m₁ ≠ m₂ := fun h ↦ hnm₂a (h ▸ hm₁a_lt)
      have hm₂m₁ : ¬ m₂ ≤ m₁ := fun h ↦ hm₁₂_ne.symm (le_antisymm h (hm₁M.2 trivial h))
      have hm₁m₂ : ¬ m₁ ≤ m₂ := fun h ↦ hm₁₂_ne (le_antisymm h (hm₂M.2 trivial h))
      have hm₂a : ¬ m₂ ≤ a := fun h ↦ hnm₂a (lt_of_le_of_ne h fun heq ↦ by
        subst heq; exact hm₁m₂ hm₁a)
      have ham₂ : ¬ a ≤ m₂ := fun h ↦ hm₁m₂ (hm₁a.trans h)
      have hba : ¬ b ≤ a := fun h ↦ hnm₂a (hm₂b_lt.trans_le h)
      exact hN.false (nPosetEmbeddingOfFour hm₂b_lt hm₁b_lt hm₁a_lt
        hm₂m₁ hm₁m₂ hm₂a ham₂ hba hnab)

/-- Every finite nontrivial $N$-free partial order is either disjoint-union decomposable or
ordinal-sum decomposable. -/
theorem IsNFree.isSumDecomposable_or_isOrdinalSumDecomposable
    {P : Type u} [PartialOrder P] [Finite P] [Nontrivial P] (hN : IsNFree P) :
    IsSumDecomposable P ∨ IsOrdinalSumDecomposable P := by
  by_cases hsum : IsSumDecomposable P
  · exact Or.inl hsum
  · exact Or.inr (hN.isOrdinalSumDecomposable_of_not_isSumDecomposable hsum)

end Grabowski

/-! ### 2. Valdes–Tarjan–Lawler Recognition Theorem -/

section Recognition

private lemma natCard_subtype_lt_of_compl_nonempty {P : Type*} [Finite P] {s : Set P}
    (hsc : sᶜ.Nonempty) : Nat.card s < Nat.card P := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ P]
  refine Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ ?_) Set.finite_univ
  obtain ⟨x, hx⟩ := hsc
  exact hx (h ▸ Set.mem_univ x)

/-- **Valdes–Tarjan–Lawler Recognition Theorem (sufficiency)**: every nonempty finite $N$-free
partially ordered set is series–parallel. -/
theorem IsNFree.isSeriesParallel {P : Type u} [PartialOrder P] [Finite P] [Nonempty P]
    (hN : IsNFree P) : IsSeriesParallel P := by
  suffices h : ∀ (n : ℕ) (Q : Type u) [PartialOrder Q] [Finite Q] [Nonempty Q],
      Nat.card Q = n → IsNFree Q → IsSeriesParallel Q from h (Nat.card P) P rfl hN
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q _ _ _ hcard hNQ
    by_cases hsub : Subsingleton Q
    · have : Unique Q := uniqueOfSubsingleton (Classical.arbitrary Q)
      exact IsSeriesParallel.of_unique Q
    · have : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hsub
      rcases hNQ.isSumDecomposable_or_isOrdinalSumDecomposable with
        ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, hcl⟩ | ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, hcut⟩
      · let e : Q ≃o ↥s ⊕ ↥(sᶜ : Set Q) := orderIsoSumOfClopen s hcl
        have : Nonempty ↥s := ⟨⟨a, ha⟩⟩
        have : Nonempty ↥(sᶜ : Set Q) := ⟨⟨b, hb⟩⟩
        have hNs_pair : IsNFree ↥s ∧ IsNFree ↥(sᶜ : Set Q) :=
          isNFree_sum_iff.mp ((OrderIso.isNFree_iff e).mp hNQ)
        have hlt₁ : Nat.card ↥s < n := hcard ▸ natCard_subtype_lt_of_compl_nonempty ⟨b, hb⟩
        have hlt₂ : Nat.card ↥(sᶜ : Set Q) < n := hcard ▸
          natCard_subtype_lt_of_compl_nonempty (by rw [compl_compl]; exact ⟨a, ha⟩)
        exact ((ih _ hlt₁ ↥s rfl hNs_pair.1).sum
          (ih _ hlt₂ ↥(sᶜ : Set Q) rfl hNs_pair.2)).of_orderIso e.symm
      · let e : Q ≃o ↥s ⊕ₗ ↥(sᶜ : Set Q) := orderIsoSumLexOfCut s hcut
        have : Nonempty ↥s := ⟨⟨a, ha⟩⟩
        have : Nonempty ↥(sᶜ : Set Q) := ⟨⟨b, hb⟩⟩
        have hNs_pair : IsNFree ↥s ∧ IsNFree ↥(sᶜ : Set Q) :=
          isNFree_sumLex_iff.mp ((OrderIso.isNFree_iff e).mp hNQ)
        have hlt₁ : Nat.card ↥s < n := hcard ▸ natCard_subtype_lt_of_compl_nonempty ⟨b, hb⟩
        have hlt₂ : Nat.card ↥(sᶜ : Set Q) < n := hcard ▸
          natCard_subtype_lt_of_compl_nonempty (by rw [compl_compl]; exact ⟨a, ha⟩)
        exact ((ih _ hlt₁ ↥s rfl hNs_pair.1).sumLex
          (ih _ hlt₂ ↥(sᶜ : Set Q) rfl hNs_pair.2)).of_orderIso e.symm

/-- **Valdes–Tarjan–Lawler Recognition Theorem**: a nonempty finite partially ordered set is
series–parallel if and only if it is $N$-free. -/
theorem isSeriesParallel_iff_isNFree {P : Type u} [PartialOrder P] [Finite P] [Nonempty P] :
    IsSeriesParallel P ↔ IsNFree P :=
  ⟨IsSeriesParallel.isNFree, IsNFree.isSeriesParallel⟩

end Recognition

/-! ### 3. Maximal Chains and Maximal Antichains under `⊕` and `⊕ₗ` -/

section SumAndSumLexChainsAntichains

private lemma sum_eq_image_preimage {P Q : Type*} (s : Set (P ⊕ Q)) :
    s = (Sum.inl '' (Sum.inl ⁻¹' s)) ∪ (Sum.inr '' (Sum.inr ⁻¹' s)) := by
  ext z; rcases z with a | b <;> simp

private lemma sumLex_eq_image_preimage {P Q : Type*} (s : Set (P ⊕ₗ Q)) :
    s = ((toLex ∘ Sum.inl) '' ((toLex ∘ Sum.inl) ⁻¹' s)) ∪
      ((toLex ∘ Sum.inr) '' ((toLex ∘ Sum.inr) ⁻¹' s)) := by
  ext z; rcases hz : ofLex z with a | b <;> rw [← toLex_ofLex z, hz] <;> simp

/-- In a disjoint sum `P ⊕ Q` of nonempty preorders, a subset `s` is an inclusion-maximal chain
if and only if `s` is the `Sum.inl`-image of a maximal chain in `P` or the `Sum.inr`-image of a
maximal chain in `Q`. -/
theorem isMaxChain_sum_iff {P Q : Type*} [Preorder P] [Preorder Q] [Nonempty P] [Nonempty Q]
    {s : Set (P ⊕ Q)} :
    IsMaxChain (· ≤ ·) s ↔
      (∃ c : Set P, IsMaxChain (· ≤ ·) c ∧ s = Sum.inl '' c) ∨
        (∃ d : Set Q, IsMaxChain (· ≤ ·) d ∧ s = Sum.inr '' d) := by
  constructor
  · rintro ⟨hsc, hsmax⟩
    obtain ⟨x₀, hx₀⟩ := (IsMaxChain.nonempty_iff ⟨hsc, hsmax⟩).mp inferInstance
    rcases x₀ with a₀ | b₀
    · have hno_inr : ∀ b : Q, Sum.inr b ∉ s := fun b hb ↦ by
        rcases hsc hx₀ hb (by simp) with hle | hle
        · exact Sum.not_inl_le_inr hle
        · exact Sum.not_inr_le_inl hle
      have hs_eq : s = Sum.inl '' (Sum.inl ⁻¹' s) := by
        ext z; rcases z with a | b
        · simp
        · simp [hno_inr b]
      refine Or.inl ⟨Sum.inl ⁻¹' s, ⟨hsc.preimage _ _ Sum.inl Sum.inl_injective
        fun _ _ ↦ Sum.inl_le_inl_iff.mp, fun t ht hsub ↦ ?_⟩, hs_eq⟩
      have ht_chain : IsChain (· ≤ ·) (Sum.inl '' t : Set (P ⊕ Q)) :=
        ht.image_of_map_rel _ _ Sum.inl fun _ _ ↦ Sum.inl_le_inl_iff.mpr
      have himg_eq := hsmax ht_chain (by rw [hs_eq]; exact Set.image_mono hsub)
      rw [hs_eq] at himg_eq
      exact Set.image_injective.mpr Sum.inl_injective himg_eq
    · have hno_inl : ∀ a : P, Sum.inl a ∉ s := fun a ha ↦ by
        rcases hsc ha hx₀ (by simp) with hle | hle
        · exact Sum.not_inl_le_inr hle
        · exact Sum.not_inr_le_inl hle
      have hs_eq : s = Sum.inr '' (Sum.inr ⁻¹' s) := by
        ext z; rcases z with a | b
        · simp [hno_inl a]
        · simp
      refine Or.inr ⟨Sum.inr ⁻¹' s, ⟨hsc.preimage _ _ Sum.inr Sum.inr_injective
        fun _ _ ↦ Sum.inr_le_inr_iff.mp, fun t ht hsub ↦ ?_⟩, hs_eq⟩
      have ht_chain : IsChain (· ≤ ·) (Sum.inr '' t : Set (P ⊕ Q)) :=
        ht.image_of_map_rel _ _ Sum.inr fun _ _ ↦ Sum.inr_le_inr_iff.mpr
      have himg_eq := hsmax ht_chain (by rw [hs_eq]; exact Set.image_mono hsub)
      rw [hs_eq] at himg_eq
      exact Set.image_injective.mpr Sum.inr_injective himg_eq
  · rintro (⟨c, ⟨hcc, hcmax⟩, rfl⟩ | ⟨d, ⟨hdc, hdmax⟩, rfl⟩)
    · obtain ⟨a₀, ha₀⟩ := (IsMaxChain.nonempty_iff ⟨hcc, hcmax⟩).mp inferInstance
      refine ⟨hcc.image_of_map_rel _ _ Sum.inl fun _ _ ↦ Sum.inl_le_inl_iff.mpr,
        fun t htc hsub ↦ hsub.antisymm fun z hzt ↦ ?_⟩
      rcases z with a | b
      · have hpre : IsChain (· ≤ ·) (Sum.inl ⁻¹' t) :=
          htc.preimage _ _ Sum.inl Sum.inl_injective fun _ _ ↦ Sum.inl_le_inl_iff.mp
        have hc_eq := hcmax hpre fun x hx ↦ hsub ⟨x, hx, rfl⟩
        exact ⟨a, hc_eq.symm ▸ hzt, rfl⟩
      · exfalso
        rcases htc (hsub ⟨a₀, ha₀, rfl⟩) hzt (by simp) with hle | hle
        · exact Sum.not_inl_le_inr hle
        · exact Sum.not_inr_le_inl hle
    · obtain ⟨b₀, hb₀⟩ := (IsMaxChain.nonempty_iff ⟨hdc, hdmax⟩).mp inferInstance
      refine ⟨hdc.image_of_map_rel _ _ Sum.inr fun _ _ ↦ Sum.inr_le_inr_iff.mpr,
        fun t htc hsub ↦ hsub.antisymm fun z hzt ↦ ?_⟩
      rcases z with a | b
      · exfalso
        rcases htc hzt (hsub ⟨b₀, hb₀, rfl⟩) (by simp) with hle | hle
        · exact Sum.not_inl_le_inr hle
        · exact Sum.not_inr_le_inl hle
      · have hpre : IsChain (· ≤ ·) (Sum.inr ⁻¹' t) :=
          htc.preimage _ _ Sum.inr Sum.inr_injective fun _ _ ↦ Sum.inr_le_inr_iff.mp
        have hd_eq := hdmax hpre fun y hy ↦ hsub ⟨y, hy, rfl⟩
        exact ⟨b, hd_eq.symm ▸ hzt, rfl⟩

/-- In a disjoint sum `P ⊕ Q` of preorders, a subset `s` is an inclusion-maximal antichain if and
only if its preimages `Sum.inl ⁻¹' s` and `Sum.inr ⁻¹' s` are maximal antichains in `P` and `Q`. -/
theorem isMaxAntichain_sum_iff {P Q : Type*} [Preorder P] [Preorder Q] {s : Set (P ⊕ Q)} :
    IsMaxAntichain (· ≤ ·) s ↔
      IsMaxAntichain (· ≤ ·) (Sum.inl ⁻¹' s) ∧ IsMaxAntichain (· ≤ ·) (Sum.inr ⁻¹' s) := by
  have hanti_iff : ∀ u : Set (P ⊕ Q), IsAntichain (· ≤ ·) u ↔
      IsAntichain (· ≤ ·) (Sum.inl ⁻¹' u) ∧ IsAntichain (· ≤ ·) (Sum.inr ⁻¹' u) := fun u ↦ by
    refine ⟨fun hu ↦ ⟨fun x hx y hy hne hle ↦ hu hx hy (Sum.inl_injective.ne hne)
        (Sum.inl_le_inl_iff.mpr hle),
      fun x hx y hy hne hle ↦ hu hx hy (Sum.inr_injective.ne hne)
        (Sum.inr_le_inr_iff.mpr hle)⟩, fun ⟨hu₁, hu₂⟩ z₁ hz₁ z₂ hz₂ hne hle ↦ ?_⟩
    rcases z₁ with a₁ | b₁ <;> rcases z₂ with a₂ | b₂
    · exact hu₁ hz₁ hz₂ (fun h ↦ hne (congrArg Sum.inl h)) (Sum.inl_le_inl_iff.mp hle)
    · exact Sum.not_inl_le_inr hle
    · exact Sum.not_inr_le_inl hle
    · exact hu₂ hz₁ hz₂ (fun h ↦ hne (congrArg Sum.inr h)) (Sum.inr_le_inr_iff.mp hle)
  constructor
  · rintro ⟨hsa, hsmax⟩
    obtain ⟨ha₁, ha₂⟩ := (hanti_iff s).mp hsa
    refine ⟨⟨ha₁, fun t₁ ht₁ hsub₁ ↦ ?_⟩, ⟨ha₂, fun t₂ ht₂ hsub₂ ↦ ?_⟩⟩
    · let u : Set (P ⊕ Q) := (Sum.inl '' t₁) ∪ (Sum.inr '' (Sum.inr ⁻¹' s))
      have hu_anti : IsAntichain (· ≤ ·) u := (hanti_iff u).mpr <| by
        simp [u, Set.preimage_image_eq _ Sum.inl_injective,
          Set.preimage_image_eq _ Sum.inr_injective, ht₁, ha₂]
      have hsu : s ⊆ u := by
        intro z hz; rcases z with a | b
        · exact Or.inl ⟨a, hsub₁ hz, rfl⟩
        · exact Or.inr ⟨b, hz, rfl⟩
      have heq := congrArg (Sum.inl ⁻¹' ·) (hsmax hu_anti hsu)
      simpa [u, Set.preimage_image_eq _ Sum.inl_injective] using heq
    · let u : Set (P ⊕ Q) := (Sum.inl '' (Sum.inl ⁻¹' s)) ∪ (Sum.inr '' t₂)
      have hu_anti : IsAntichain (· ≤ ·) u := (hanti_iff u).mpr <| by
        simp [u, Set.preimage_image_eq _ Sum.inl_injective,
          Set.preimage_image_eq _ Sum.inr_injective, ha₁, ht₂]
      have hsu : s ⊆ u := by
        intro z hz; rcases z with a | b
        · exact Or.inl ⟨a, hz, rfl⟩
        · exact Or.inr ⟨b, hsub₂ hz, rfl⟩
      have heq := congrArg (Sum.inr ⁻¹' ·) (hsmax hu_anti hsu)
      simpa [u, Set.preimage_image_eq _ Sum.inr_injective] using heq
  · rintro ⟨⟨ha₁, hmax₁⟩, ⟨ha₂, hmax₂⟩⟩
    refine ⟨(hanti_iff s).mpr ⟨ha₁, ha₂⟩, fun t ht hsub ↦ ?_⟩
    obtain ⟨ht₁, ht₂⟩ := (hanti_iff t).mp ht
    have heq₁ := hmax₁ ht₁ (Set.preimage_mono hsub)
    have heq₂ := hmax₂ ht₂ (Set.preimage_mono hsub)
    rw [sum_eq_image_preimage s, sum_eq_image_preimage t, heq₁, heq₂]

/-- In an ordinal sum `P ⊕ₗ Q` of preorders, a subset `s` is an inclusion-maximal chain if and
only if its left and right slices `(toLex ∘ Sum.inl) ⁻¹' s` and `(toLex ∘ Sum.inr) ⁻¹' s` are
maximal chains in `P` and `Q`. -/
theorem isMaxChain_sumLex_iff {P Q : Type*} [Preorder P] [Preorder Q] {s : Set (P ⊕ₗ Q)} :
    IsMaxChain (· ≤ ·) s ↔
      IsMaxChain (· ≤ ·) ((toLex ∘ Sum.inl) ⁻¹' s) ∧
        IsMaxChain (· ≤ ·) ((toLex ∘ Sum.inr) ⁻¹' s) := by
  have hinl_inj : Function.Injective (toLex ∘ @Sum.inl P Q) :=
    toLex.injective.comp Sum.inl_injective
  have hinr_inj : Function.Injective (toLex ∘ @Sum.inr P Q) :=
    toLex.injective.comp Sum.inr_injective
  have hchain_iff : ∀ u : Set (P ⊕ₗ Q), IsChain (· ≤ ·) u ↔
      IsChain (· ≤ ·) ((toLex ∘ Sum.inl) ⁻¹' u) ∧
        IsChain (· ≤ ·) ((toLex ∘ Sum.inr) ⁻¹' u) := fun u ↦ by
    refine ⟨fun hu ↦ ⟨hu.preimage _ _ _ hinl_inj fun _ _ ↦ Sum.Lex.inl_le_inl_iff.mp,
      hu.preimage _ _ _ hinr_inj fun _ _ ↦ Sum.Lex.inr_le_inr_iff.mp⟩,
      fun ⟨hu₁, hu₂⟩ z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
    induction z₁ using Lex.rec with | h z₁ =>
    induction z₂ using Lex.rec with | h z₂ =>
    rcases z₁ with a₁ | b₁ <;> rcases z₂ with a₂ | b₂
    · exact (hu₁ hz₁ hz₂ fun h ↦ hne (congrArg (toLex ∘ Sum.inl) h)).imp
        Sum.Lex.inl_le_inl_iff.mpr Sum.Lex.inl_le_inl_iff.mpr
    · exact Or.inl (Sum.Lex.inl_le_inr a₁ b₂)
    · exact Or.inr (Sum.Lex.inl_le_inr a₂ b₁)
    · exact (hu₂ hz₁ hz₂ fun h ↦ hne (congrArg (toLex ∘ Sum.inr) h)).imp
        Sum.Lex.inr_le_inr_iff.mpr Sum.Lex.inr_le_inr_iff.mpr
  constructor
  · rintro ⟨hsc, hsmax⟩
    obtain ⟨hc₁, hc₂⟩ := (hchain_iff s).mp hsc
    refine ⟨⟨hc₁, fun t₁ ht₁ hsub₁ ↦ ?_⟩, ⟨hc₂, fun t₂ ht₂ hsub₂ ↦ ?_⟩⟩
    · let u : Set (P ⊕ₗ Q) :=
        ((toLex ∘ Sum.inl) '' t₁) ∪ ((toLex ∘ Sum.inr) '' ((toLex ∘ Sum.inr) ⁻¹' s))
      have hu_pre₁ : (toLex ∘ Sum.inl) ⁻¹' u = t₁ := by ext x; simp [u]
      have hu_pre₂ : (toLex ∘ Sum.inr) ⁻¹' u = (toLex ∘ Sum.inr) ⁻¹' s := by ext y; simp [u]
      have hu_ch : IsChain (· ≤ ·) u := (hchain_iff u).mpr <| by
        rw [hu_pre₁, hu_pre₂]; exact ⟨ht₁, hc₂⟩
      have hsu : s ⊆ u := by
        intro z hz; induction z using Lex.rec with | h z =>
        rcases z with a | b
        · exact Or.inl ⟨a, hsub₁ hz, rfl⟩
        · exact Or.inr ⟨b, hz, rfl⟩
      have heq := congrArg ((toLex ∘ Sum.inl) ⁻¹' ·) (hsmax hu_ch hsu)
      rwa [hu_pre₁] at heq
    · let u : Set (P ⊕ₗ Q) :=
        ((toLex ∘ Sum.inl) '' ((toLex ∘ Sum.inl) ⁻¹' s)) ∪ ((toLex ∘ Sum.inr) '' t₂)
      have hu_pre₁ : (toLex ∘ Sum.inl) ⁻¹' u = (toLex ∘ Sum.inl) ⁻¹' s := by ext x; simp [u]
      have hu_pre₂ : (toLex ∘ Sum.inr) ⁻¹' u = t₂ := by ext y; simp [u]
      have hu_ch : IsChain (· ≤ ·) u := (hchain_iff u).mpr <| by
        rw [hu_pre₁, hu_pre₂]; exact ⟨hc₁, ht₂⟩
      have hsu : s ⊆ u := by
        intro z hz; induction z using Lex.rec with | h z =>
        rcases z with a | b
        · exact Or.inl ⟨a, hz, rfl⟩
        · exact Or.inr ⟨b, hsub₂ hz, rfl⟩
      have heq := congrArg ((toLex ∘ Sum.inr) ⁻¹' ·) (hsmax hu_ch hsu)
      rwa [hu_pre₂] at heq
  · rintro ⟨⟨hc₁, hmax₁⟩, ⟨hc₂, hmax₂⟩⟩
    refine ⟨(hchain_iff s).mpr ⟨hc₁, hc₂⟩, fun t ht hsub ↦ ?_⟩
    obtain ⟨ht₁, ht₂⟩ := (hchain_iff t).mp ht
    have heq₁ := hmax₁ ht₁ (Set.preimage_mono hsub)
    have heq₂ := hmax₂ ht₂ (Set.preimage_mono hsub)
    rw [sumLex_eq_image_preimage s, sumLex_eq_image_preimage t, heq₁, heq₂]

/-- In an ordinal sum `P ⊕ₗ Q` of nonempty preorders, a subset `s` is an inclusion-maximal
antichain if and only if `s` is the `(toLex ∘ Sum.inl)`-image of a maximal antichain in `P` or the
`(toLex ∘ Sum.inr)`-image of a maximal antichain in `Q`. -/
theorem isMaxAntichain_sumLex_iff {P Q : Type*} [Preorder P] [Preorder Q] [Nonempty P] [Nonempty Q]
    {s : Set (P ⊕ₗ Q)} :
    IsMaxAntichain (· ≤ ·) s ↔
      (∃ a : Set P, IsMaxAntichain (· ≤ ·) a ∧ s = (toLex ∘ Sum.inl) '' a) ∨
        (∃ b : Set Q, IsMaxAntichain (· ≤ ·) b ∧ s = (toLex ∘ Sum.inr) '' b) := by
  have hinl_inj : Function.Injective (toLex ∘ @Sum.inl P Q) :=
    toLex.injective.comp Sum.inl_injective
  have hinr_inj : Function.Injective (toLex ∘ @Sum.inr P Q) :=
    toLex.injective.comp Sum.inr_injective
  constructor
  · rintro ⟨hsa, hsmax⟩
    obtain ⟨z₀, hz₀⟩ := (IsMaxAntichain.nonempty_iff ⟨hsa, hsmax⟩).mp inferInstance
    induction z₀ using Lex.rec with | h z₀ =>
    rcases z₀ with a₀ | b₀
    · have hno_inr : ∀ b : Q, toLex (Sum.inr b) ∉ s := fun b hb ↦
        hsa hz₀ hb (by simp) (Sum.Lex.inl_le_inr a₀ b)
      have hs_eq : s = (toLex ∘ Sum.inl) '' ((toLex ∘ Sum.inl) ⁻¹' s) := by
        ext z; induction z using Lex.rec with | h z =>
        rcases z with a | b
        · simp
        · simp [hno_inr b]
      refine Or.inl ⟨(toLex ∘ Sum.inl) ⁻¹' s, ⟨fun x hx y hy hne hle ↦
        hsa hx hy (hinl_inj.ne hne) (Sum.Lex.inl_le_inl_iff.mpr hle),
        fun t ht hsub ↦ ?_⟩, hs_eq⟩
      have ht_anti : IsAntichain (· ≤ ·) ((toLex ∘ Sum.inl) '' t : Set (P ⊕ₗ Q)) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
        exact ht hx hy (fun h ↦ hne (congrArg _ h)) (Sum.Lex.inl_le_inl_iff.mp hle)
      have himg_eq := hsmax ht_anti (by rw [hs_eq]; exact Set.image_mono hsub)
      rw [hs_eq] at himg_eq
      exact Set.image_injective.mpr hinl_inj himg_eq
    · have hno_inl : ∀ a : P, toLex (Sum.inl a) ∉ s := fun a ha ↦
        hsa ha hz₀ (by simp) (Sum.Lex.inl_le_inr a b₀)
      have hs_eq : s = (toLex ∘ Sum.inr) '' ((toLex ∘ Sum.inr) ⁻¹' s) := by
        ext z; induction z using Lex.rec with | h z =>
        rcases z with a | b
        · simp [hno_inl a]
        · simp
      refine Or.inr ⟨(toLex ∘ Sum.inr) ⁻¹' s, ⟨fun x hx y hy hne hle ↦
        hsa hx hy (hinr_inj.ne hne) (Sum.Lex.inr_le_inr_iff.mpr hle),
        fun t ht hsub ↦ ?_⟩, hs_eq⟩
      have ht_anti : IsAntichain (· ≤ ·) ((toLex ∘ Sum.inr) '' t : Set (P ⊕ₗ Q)) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
        exact ht hx hy (fun h ↦ hne (congrArg _ h)) (Sum.Lex.inr_le_inr_iff.mp hle)
      have himg_eq := hsmax ht_anti (by rw [hs_eq]; exact Set.image_mono hsub)
      rw [hs_eq] at himg_eq
      exact Set.image_injective.mpr hinr_inj himg_eq
  · rintro (⟨a, ⟨haa, hamax⟩, rfl⟩ | ⟨b, ⟨hba, hbmax⟩, rfl⟩)
    · obtain ⟨a₀, ha₀⟩ := (IsMaxAntichain.nonempty_iff ⟨haa, hamax⟩).mp inferInstance
      refine ⟨?_, fun t htt hsub ↦ hsub.antisymm fun z hzt ↦ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
        exact haa hx hy (fun h ↦ hne (congrArg _ h)) (Sum.Lex.inl_le_inl_iff.mp hle)
      · induction z using Lex.rec with | h z =>
        rcases z with x | y
        · have hpre : IsAntichain (· ≤ ·) ((toLex ∘ Sum.inl) ⁻¹' t) :=
            fun u hu v hv hne hle ↦ htt hu hv (hinl_inj.ne hne) (Sum.Lex.inl_le_inl_iff.mpr hle)
          have ha_eq := hamax hpre fun u hu ↦ hsub ⟨u, hu, rfl⟩
          exact ⟨x, ha_eq.symm ▸ hzt, rfl⟩
        · exfalso
          exact htt (hsub ⟨a₀, ha₀, rfl⟩) hzt (by simp) (Sum.Lex.inl_le_inr a₀ y)
    · obtain ⟨b₀, hb₀⟩ := (IsMaxAntichain.nonempty_iff ⟨hba, hbmax⟩).mp inferInstance
      refine ⟨?_, fun t htt hsub ↦ hsub.antisymm fun z hzt ↦ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
        exact hba hx hy (fun h ↦ hne (congrArg _ h)) (Sum.Lex.inr_le_inr_iff.mp hle)
      · induction z using Lex.rec with | h z =>
        rcases z with x | y
        · exfalso
          exact htt hzt (hsub ⟨b₀, hb₀, rfl⟩) (by simp) (Sum.Lex.inl_le_inr x b₀)
        · have hpre : IsAntichain (· ≤ ·) ((toLex ∘ Sum.inr) ⁻¹' t) :=
            fun u hu v hv hne hle ↦ htt hu hv (hinr_inj.ne hne) (Sum.Lex.inr_le_inr_iff.mpr hle)
          have hb_eq := hbmax hpre fun u hu ↦ hsub ⟨u, hu, rfl⟩
          exact ⟨y, hb_eq.symm ▸ hzt, rfl⟩

end SumAndSumLexChainsAntichains

/-! ### 4. Grillet–Valdes–Tarjan–Lawler Chain–Antichain Blocker Duality -/

section BlockerDuality

/-- In any series–parallel partial order, every inclusion-maximal chain intersects every
inclusion-maximal antichain. -/
theorem IsSeriesParallel.inter_nonempty_of_isMaxChain_of_isMaxAntichain
    {P : Type u} [PartialOrder P] (hP : IsSeriesParallel P) :
    ∀ {c a : Set P}, IsMaxChain (· ≤ ·) c → IsMaxAntichain (· ≤ ·) a → (c ∩ a).Nonempty := by
  rw [isSeriesParallel_iff] at hP
  induction hP with
  | @of Q _ hgen =>
    intro c a hc ha
    obtain ⟨e⟩ := hgen
    have : Unique Q := e.toEquiv.unique
    obtain ⟨x, hxc⟩ := hc.nonempty_iff.mp inferInstance
    obtain ⟨y, hya⟩ := ha.nonempty_iff.mp inferInstance
    exact ⟨x, hxc, Subsingleton.elim y x ▸ hya⟩
  | iso _ hiso ih =>
    intro c a hc ha
    obtain ⟨e⟩ := hiso
    have hc' : IsMaxChain (· ≤ ·) (e.symm '' c) := hc.image (e.symm : (· ≤ ·) ≃r (· ≤ ·))
    have ha' : IsMaxAntichain (· ≤ ·) (e.symm '' a) := ha.image (e.symm : (· ≤ ·) ≃r (· ≤ ·))
    obtain ⟨x, ⟨y, hyc, rfl⟩, ⟨z, hza, hzeq⟩⟩ := ih hc' ha'
    exact ⟨y, hyc, e.symm.injective hzeq ▸ hza⟩
  | sum hP₁ hP₂ ih₁ ih₂ =>
    intro c a hc ha
    have := IsSeriesParallel.nonempty hP₁; have := IsSeriesParallel.nonempty hP₂
    obtain ⟨ha₁, ha₂⟩ := isMaxAntichain_sum_iff.mp ha
    rcases isMaxChain_sum_iff.mp hc with ⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩
    · obtain ⟨x, hxc₁, hxa₁⟩ := ih₁ hc₁ ha₁
      exact ⟨Sum.inl x, ⟨x, hxc₁, rfl⟩, hxa₁⟩
    · obtain ⟨y, hyc₂, hya₂⟩ := ih₂ hc₂ ha₂
      exact ⟨Sum.inr y, ⟨y, hyc₂, rfl⟩, hya₂⟩
  | sumLex hP₁ hP₂ ih₁ ih₂ =>
    intro c a hc ha
    have := IsSeriesParallel.nonempty hP₁; have := IsSeriesParallel.nonempty hP₂
    obtain ⟨hc₁, hc₂⟩ := isMaxChain_sumLex_iff.mp hc
    rcases isMaxAntichain_sumLex_iff.mp ha with ⟨a₁, ha₁, rfl⟩ | ⟨a₂, ha₂, rfl⟩
    · obtain ⟨x, hxc₁, hxa₁⟩ := ih₁ hc₁ ha₁
      exact ⟨toLex (Sum.inl x), hxc₁, ⟨x, hxa₁, rfl⟩⟩
    · obtain ⟨y, hyc₂, hya₂⟩ := ih₂ hc₂ ha₂
      exact ⟨toLex (Sum.inr y), hyc₂, ⟨y, hya₂, rfl⟩⟩

/-- In any series–parallel partial order, every subset `t` that meets every inclusion-maximal
chain contains an inclusion-maximal antichain. -/
theorem IsSeriesParallel.exists_isMaxAntichain_subset_of_forall_isMaxChain_inter
    {P : Type u} [PartialOrder P] (hP : IsSeriesParallel P) :
    ∀ {t : Set P}, (∀ c : Set P, IsMaxChain (· ≤ ·) c → (c ∩ t).Nonempty) →
      ∃ a : Set P, IsMaxAntichain (· ≤ ·) a ∧ a ⊆ t := by
  rw [isSeriesParallel_iff] at hP
  induction hP with
  | @of Q _ hgen =>
    intro t ht
    obtain ⟨e⟩ := hgen
    have : Unique Q := e.toEquiv.unique
    have hmax_univ : IsMaxChain (· ≤ ·) (Set.univ : Set Q) :=
      ⟨Set.subsingleton_of_subsingleton.isChain,
        fun _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩
    obtain ⟨x, -, hxt⟩ := ht Set.univ hmax_univ
    refine ⟨{x}, ⟨IsAntichain.singleton, fun u _ hsub ↦ hsub.antisymm fun y _ ↦ ?_⟩,
      Set.singleton_subset_iff.mpr hxt⟩
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim y x)
  | iso _ hiso ih =>
    intro t ht
    obtain ⟨e⟩ := hiso
    obtain ⟨a₀, ha₀, hsub⟩ := ih (t := (e : _ → _) ⁻¹' t) fun c₀ hc₀ ↦ by
      obtain ⟨y, ⟨x, hxc₀, rfl⟩, hyt⟩ := ht (e '' c₀) (hc₀.image (e : (· ≤ ·) ≃r (· ≤ ·)))
      exact ⟨x, hxc₀, hyt⟩
    refine ⟨e '' a₀, ha₀.image (e : (· ≤ ·) ≃r (· ≤ ·)), ?_⟩
    rintro _ ⟨x, hxa₀, rfl⟩
    exact hsub hxa₀
  | sum hP₁ hP₂ ih₁ ih₂ =>
    intro t ht
    have := IsSeriesParallel.nonempty hP₁; have := IsSeriesParallel.nonempty hP₂
    obtain ⟨a₁, ha₁, hsub₁⟩ := ih₁ (t := Sum.inl ⁻¹' t) fun c₁ hc₁ ↦ by
      obtain ⟨z, ⟨x, hxc₁, rfl⟩, hzt⟩ :=
        ht (Sum.inl '' c₁) (isMaxChain_sum_iff.mpr (Or.inl ⟨c₁, hc₁, rfl⟩))
      exact ⟨x, hxc₁, hzt⟩
    obtain ⟨a₂, ha₂, hsub₂⟩ := ih₂ (t := Sum.inr ⁻¹' t) fun c₂ hc₂ ↦ by
      obtain ⟨z, ⟨y, hyc₂, rfl⟩, hzt⟩ :=
        ht (Sum.inr '' c₂) (isMaxChain_sum_iff.mpr (Or.inr ⟨c₂, hc₂, rfl⟩))
      exact ⟨y, hyc₂, hzt⟩
    refine ⟨(Sum.inl '' a₁) ∪ (Sum.inr '' a₂), isMaxAntichain_sum_iff.mpr ?_, ?_⟩
    · simp [Set.preimage_image_eq _ Sum.inl_injective,
        Set.preimage_image_eq _ Sum.inr_injective, ha₁, ha₂]
    · rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact hsub₁ hx
      · exact hsub₂ hy
  | sumLex hP₁ hP₂ ih₁ ih₂ =>
    intro t ht
    have := IsSeriesParallel.nonempty hP₁; have := IsSeriesParallel.nonempty hP₂
    by_cases h₁ : ∀ c₁ : Set _, IsMaxChain (· ≤ ·) c₁ → (c₁ ∩ ((toLex ∘ Sum.inl) ⁻¹' t)).Nonempty
    · obtain ⟨a₁, ha₁, hsub₁⟩ := ih₁ h₁
      refine ⟨(toLex ∘ Sum.inl) '' a₁, isMaxAntichain_sumLex_iff.mpr (Or.inl ⟨a₁, ha₁, rfl⟩), ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact hsub₁ hx
    · push Not at h₁
      obtain ⟨c₁, hc₁, hdisj₁⟩ := h₁
      obtain ⟨a₂, ha₂, hsub₂⟩ := ih₂ (t := (toLex ∘ Sum.inr) ⁻¹' t) fun c₂ hc₂ ↦ by
        let c := ((toLex ∘ Sum.inl) '' c₁) ∪ ((toLex ∘ Sum.inr) '' c₂)
        have hc : IsMaxChain (· ≤ ·) c := isMaxChain_sumLex_iff.mpr <| by
          refine ⟨?_, ?_⟩
          · convert hc₁; ext x; simp [c]
          · convert hc₂; ext y; simp [c]
        obtain ⟨z, hzc, hzt⟩ := ht c hc
        induction z using Lex.rec with | h z =>
        rcases z with x | y
        · exfalso
          have hxc₁ : x ∈ c₁ := by simpa [c] using hzc
          exact Set.not_nonempty_iff_eq_empty.mpr hdisj₁ ⟨x, hxc₁, hzt⟩
        · exact ⟨y, by simpa [c] using hzc, hzt⟩
      refine ⟨(toLex ∘ Sum.inr) '' a₂, isMaxAntichain_sumLex_iff.mpr (Or.inr ⟨a₂, ha₂, rfl⟩), ?_⟩
      rintro _ ⟨y, hy, rfl⟩; exact hsub₂ hy

/-- Dual blocker property on series–parallel partial orders: every subset `t` that meets every
inclusion-maximal antichain contains an inclusion-maximal chain. -/
theorem IsSeriesParallel.exists_isMaxChain_subset_of_forall_isMaxAntichain_inter
    {P : Type u} [PartialOrder P] (hP : IsSeriesParallel P) :
    ∀ {t : Set P}, (∀ a : Set P, IsMaxAntichain (· ≤ ·) a → (a ∩ t).Nonempty) →
      ∃ c : Set P, IsMaxChain (· ≤ ·) c ∧ c ⊆ t := by
  rw [isSeriesParallel_iff] at hP
  induction hP with
  | @of Q _ hgen =>
    intro t ht
    obtain ⟨e⟩ := hgen
    have hU : Unique Q := e.toEquiv.unique
    obtain ⟨x, -, hxt⟩ := ht {hU.default} ⟨IsAntichain.singleton, fun u _ hsub ↦
      hsub.antisymm fun y _ ↦ Set.mem_singleton_iff.mpr (hU.uniq y)⟩
    refine ⟨{x}, ⟨IsChain.singleton, fun u _ hsub ↦ hsub.antisymm fun y _ ↦ ?_⟩,
      Set.singleton_subset_iff.mpr hxt⟩
    exact Set.mem_singleton_iff.mpr ((hU.uniq y).trans (hU.uniq x).symm)
  | iso _ hiso ih =>
    intro t ht
    obtain ⟨e⟩ := hiso
    obtain ⟨c₀, hc₀, hsub⟩ := ih (t := (e : _ → _) ⁻¹' t) fun a₀ ha₀ ↦ by
      obtain ⟨y, ⟨x, hxa₀, rfl⟩, hyt⟩ := ht (e '' a₀) (ha₀.image (e : (· ≤ ·) ≃r (· ≤ ·)))
      exact ⟨x, hxa₀, hyt⟩
    refine ⟨e '' c₀, hc₀.image (e : (· ≤ ·) ≃r (· ≤ ·)), ?_⟩
    rintro _ ⟨x, hxc₀, rfl⟩
    exact hsub hxc₀
  | sum hP₁ hP₂ ih₁ ih₂ =>
    intro t ht
    have := IsSeriesParallel.nonempty hP₁; have := IsSeriesParallel.nonempty hP₂
    by_cases h₁ : ∀ a₁ : Set _, IsMaxAntichain (· ≤ ·) a₁ → (a₁ ∩ (Sum.inl ⁻¹' t)).Nonempty
    · obtain ⟨c₁, hc₁, hsub₁⟩ := ih₁ h₁
      refine ⟨Sum.inl '' c₁, isMaxChain_sum_iff.mpr (Or.inl ⟨c₁, hc₁, rfl⟩), ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact hsub₁ hx
    · push Not at h₁
      obtain ⟨a₁, ha₁, hdisj₁⟩ := h₁
      obtain ⟨c₂, hc₂, hsub₂⟩ := ih₂ (t := Sum.inr ⁻¹' t) fun a₂ ha₂ ↦ by
        let a := (Sum.inl '' a₁) ∪ (Sum.inr '' a₂)
        have ha : IsMaxAntichain (· ≤ ·) a := isMaxAntichain_sum_iff.mpr <| by
          simp [a, Set.preimage_image_eq _ Sum.inl_injective,
            Set.preimage_image_eq _ Sum.inr_injective, ha₁, ha₂]
        obtain ⟨z, hza, hzt⟩ := ht a ha
        rcases z with x | y
        · exfalso
          have hxa₁ : x ∈ a₁ := by simpa [a] using hza
          exact Set.not_nonempty_iff_eq_empty.mpr hdisj₁ ⟨x, hxa₁, hzt⟩
        · exact ⟨y, by simpa [a] using hza, hzt⟩
      refine ⟨Sum.inr '' c₂, isMaxChain_sum_iff.mpr (Or.inr ⟨c₂, hc₂, rfl⟩), ?_⟩
      rintro _ ⟨y, hy, rfl⟩; exact hsub₂ hy
  | sumLex hP₁ hP₂ ih₁ ih₂ =>
    intro t ht
    have := IsSeriesParallel.nonempty hP₁; have := IsSeriesParallel.nonempty hP₂
    obtain ⟨c₁, hc₁, hsub₁⟩ := ih₁ (t := (toLex ∘ Sum.inl) ⁻¹' t) fun a₁ ha₁ ↦ by
      obtain ⟨z, ⟨x, hxa₁, rfl⟩, hzt⟩ := ht ((toLex ∘ Sum.inl) '' a₁)
        (isMaxAntichain_sumLex_iff.mpr (Or.inl ⟨a₁, ha₁, rfl⟩))
      exact ⟨x, hxa₁, hzt⟩
    obtain ⟨c₂, hc₂, hsub₂⟩ := ih₂ (t := (toLex ∘ Sum.inr) ⁻¹' t) fun a₂ ha₂ ↦ by
      obtain ⟨z, ⟨y, hya₂, rfl⟩, hzt⟩ := ht ((toLex ∘ Sum.inr) '' a₂)
        (isMaxAntichain_sumLex_iff.mpr (Or.inr ⟨a₂, ha₂, rfl⟩))
      exact ⟨y, hya₂, hzt⟩
    let c := ((toLex ∘ Sum.inl) '' c₁) ∪ ((toLex ∘ Sum.inr) '' c₂)
    refine ⟨c, isMaxChain_sumLex_iff.mpr ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · convert hc₁; ext x; simp [c]
      · convert hc₂; ext y; simp [c]
    · rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact hsub₁ hx
      · exact hsub₂ hy

/-- **Grillet's Theorem (chain–antichain intersection)**: in any nonempty finite $N$-free partial
order, every maximal chain intersects every maximal antichain. -/
theorem IsNFree.inter_nonempty_of_isMaxChain_of_isMaxAntichain
    {P : Type u} [PartialOrder P] [Finite P] [Nonempty P] (hN : IsNFree P)
    {c a : Set P} (hc : IsMaxChain (· ≤ ·) c) (ha : IsMaxAntichain (· ≤ ·) a) :
    (c ∩ a).Nonempty :=
  hN.isSeriesParallel.inter_nonempty_of_isMaxChain_of_isMaxAntichain hc ha

/-- **Maximal-Chain Blocker Property for Finite $N$-Free Posets**: in any nonempty finite $N$-free
partial order, every subset meeting every maximal chain contains a maximal antichain. -/
theorem IsNFree.exists_isMaxAntichain_subset_of_forall_isMaxChain_inter
    {P : Type u} [PartialOrder P] [Finite P] [Nonempty P] (hN : IsNFree P) {t : Set P}
    (ht : ∀ c : Set P, IsMaxChain (· ≤ ·) c → (c ∩ t).Nonempty) :
    ∃ a : Set P, IsMaxAntichain (· ≤ ·) a ∧ a ⊆ t :=
  hN.isSeriesParallel.exists_isMaxAntichain_subset_of_forall_isMaxChain_inter ht

/-- **Maximal-Antichain Blocker Property for Finite $N$-Free Posets**: in any nonempty finite
$N$-free partial order, every subset meeting every maximal antichain contains a maximal chain. -/
theorem IsNFree.exists_isMaxChain_subset_of_forall_isMaxAntichain_inter
    {P : Type u} [PartialOrder P] [Finite P] [Nonempty P] (hN : IsNFree P) {t : Set P}
    (ht : ∀ a : Set P, IsMaxAntichain (· ≤ ·) a → (a ∩ t).Nonempty) :
    ∃ c : Set P, IsMaxChain (· ≤ ·) c ∧ c ⊆ t :=
  hN.isSeriesParallel.exists_isMaxChain_subset_of_forall_isMaxAntichain_inter ht

/-- **Converse of Chain–Antichain Blocker Duality**: if a partial order `P` satisfies both the
chain–antichain intersection property (every maximal chain meets every maximal antichain) and the
blocker property (every maximal-chain transversal contains a maximal antichain), then `P` is
$N$-free (requiring no finiteness assumption on `P`). -/
theorem isNFree_of_blocker_duality {P : Type*} [PartialOrder P]
    (hinter : ∀ c a : Set P, IsMaxChain (· ≤ ·) c → IsMaxAntichain (· ≤ ·) a → (c ∩ a).Nonempty)
    (hblocker : ∀ t : Set P, (∀ c : Set P, IsMaxChain (· ≤ ·) c → (c ∩ t).Nonempty) →
      ∃ a : Set P, IsMaxAntichain (· ≤ ·) a ∧ a ⊆ t) :
    IsNFree P := by
  refine ⟨fun f ↦ ?_⟩
  let b : P := f (NPoset.of 0)
  let u : P := f (NPoset.of 1)
  let y : P := f (NPoset.of 2)
  let a : P := f (NPoset.of 3)
  have hby : b ≤ y := f.map_rel_iff.mpr NPoset.of_zero_le_two
  have huy : u ≤ y := f.map_rel_iff.mpr NPoset.of_one_le_two
  have hua : u ≤ a := f.map_rel_iff.mpr NPoset.of_one_le_three
  have hbu : ¬ b ≤ u := fun h ↦ NPoset.not_of_zero_le_one (f.map_rel_iff.mp h)
  have hub : ¬ u ≤ b := fun h ↦ NPoset.not_of_one_le_zero (f.map_rel_iff.mp h)
  have hba : ¬ b ≤ a := fun h ↦ NPoset.not_of_zero_le_three (f.map_rel_iff.mp h)
  have hab : ¬ a ≤ b := fun h ↦ (by decide : ¬ NPoset.of 3 ≤ NPoset.of 0) (f.map_rel_iff.mp h)
  have hya : ¬ y ≤ a := fun h ↦ (by decide : ¬ NPoset.of 2 ≤ NPoset.of 3) (f.map_rel_iff.mp h)
  have hay : ¬ a ≤ y := fun h ↦ (by decide : ¬ NPoset.of 3 ≤ NPoset.of 2) (f.map_rel_iff.mp h)
  have hanti_ub : IsAntichain (· ≤ ·) ({u, b} : Set P) := by
    rintro x (rfl | rfl) z (rfl | rfl) hne hle
    · exact hne rfl
    · exact hub hle
    · exact hbu hle
    · exact hne rfl
  have hanti_ya : IsAntichain (· ≤ ·) ({y, a} : Set P) := by
    rintro x (rfl | rfl) z (rfl | rfl) hne hle
    · exact hne rfl
    · exact hya hle
    · exact hay hle
    · exact hne rfl
  obtain ⟨A₁, hsub₁, hmax₁⟩ := hanti_ub.exists_subset_isMaxAntichain
  obtain ⟨A₂, hsub₂, hmax₂⟩ := hanti_ya.exists_subset_isMaxAntichain
  have huA₁ : u ∈ A₁ := hsub₁ (Or.inl rfl)
  have hbA₁ : b ∈ A₁ := hsub₁ (Or.inr rfl)
  have hyA₂ : y ∈ A₂ := hsub₂ (Or.inl rfl)
  have haA₂ : a ∈ A₂ := hsub₂ (Or.inr rfl)
  let t : Set P := (A₁ \ {b}) ∪ (A₂ \ {a})
  have ht_trans : ∀ c : Set P, IsMaxChain (· ≤ ·) c → (c ∩ t).Nonempty := by
    intro c hc
    obtain ⟨x₁, hx₁c, hx₁A₁⟩ := hinter c A₁ hc hmax₁
    by_cases hx₁b : x₁ = b
    · subst hx₁b
      obtain ⟨x₂, hx₂c, hx₂A₂⟩ := hinter c A₂ hc hmax₂
      by_cases hx₂a : x₂ = a
      · subst hx₂a
        have hbne : b ≠ a := fun h ↦ hba (h ▸ le_rfl)
        exact (hc.isChain hx₁c hx₂c hbne).elim (fun h ↦ (hba h).elim) fun h ↦ (hab h).elim
      · exact ⟨x₂, hx₂c, Or.inr ⟨hx₂A₂, hx₂a⟩⟩
    · exact ⟨x₁, hx₁c, Or.inl ⟨hx₁A₁, hx₁b⟩⟩
  obtain ⟨A, hmaxA, hAsub⟩ := hblocker t ht_trans
  have huA : u ∈ A := by
    obtain ⟨c₁, hc₁, hsub_c₁⟩ := (IsChain.pair hua).exists_maxChain
    have huc₁ : u ∈ c₁ := hsub_c₁ (Or.inl rfl)
    have hac₁ : a ∈ c₁ := hsub_c₁ (Or.inr rfl)
    obtain ⟨w, hwc₁, hwA⟩ := hinter c₁ A hc₁ hmaxA
    rcases hAsub hwA with ⟨hwA₁, _⟩ | ⟨hwA₂, hwnea⟩
    · by_cases hwu : w = u
      · exact hwu ▸ hwA
      · exfalso
        rcases hc₁.isChain hwc₁ huc₁ hwu with hle | hle
        · exact hmax₁.isAntichain hwA₁ huA₁ hwu hle
        · exact hmax₁.isAntichain huA₁ hwA₁ (Ne.symm hwu) hle
    · exfalso
      rcases hc₁.isChain hwc₁ hac₁ hwnea with hle | hle
      · exact hmax₂.isAntichain hwA₂ haA₂ hwnea hle
      · exact hmax₂.isAntichain haA₂ hwA₂ (Ne.symm hwnea) hle
  have hyA : y ∈ A := by
    obtain ⟨c₂, hc₂, hsub_c₂⟩ := (IsChain.pair hby).exists_maxChain
    have hbc₂ : b ∈ c₂ := hsub_c₂ (Or.inl rfl)
    have hyc₂ : y ∈ c₂ := hsub_c₂ (Or.inr rfl)
    obtain ⟨w, hwc₂, hwA⟩ := hinter c₂ A hc₂ hmaxA
    rcases hAsub hwA with ⟨hwA₁, hwneb⟩ | ⟨hwA₂, _⟩
    · exfalso
      rcases hc₂.isChain hwc₂ hbc₂ hwneb with hle | hle
      · exact hmax₁.isAntichain hwA₁ hbA₁ hwneb hle
      · exact hmax₁.isAntichain hbA₁ hwA₁ (Ne.symm hwneb) hle
    · by_cases hwy : w = y
      · exact hwy ▸ hwA
      · exfalso
        rcases hc₂.isChain hwc₂ hyc₂ hwy with hle | hle
        · exact hmax₂.isAntichain hwA₂ hyA₂ hwy hle
        · exact hmax₂.isAntichain hyA₂ hwA₂ (Ne.symm hwy) hle
  have huy_ne : u ≠ y := fun h ↦ hbu (h ▸ hby)
  exact hmaxA.isAntichain huA hyA huy_ne huy

/-- **Grillet–Valdes–Tarjan–Lawler Chain–Antichain Blocker Duality**: a nonempty finite partially
ordered set `P` is $N$-free if and only if every maximal chain intersects every maximal antichain
and every maximal-chain transversal contains a maximal antichain. -/
theorem isNFree_iff_maxChain_maxAntichain_blocker
    {P : Type u} [PartialOrder P] [Finite P] [Nonempty P] :
    IsNFree P ↔
      (∀ c a : Set P, IsMaxChain (· ≤ ·) c → IsMaxAntichain (· ≤ ·) a → (c ∩ a).Nonempty) ∧
        (∀ t : Set P, (∀ c : Set P, IsMaxChain (· ≤ ·) c → (c ∩ t).Nonempty) →
          ∃ a : Set P, IsMaxAntichain (· ≤ ·) a ∧ a ⊆ t) :=
  ⟨fun hN ↦ ⟨fun _ _ hc ha ↦ hN.inter_nonempty_of_isMaxChain_of_isMaxAntichain hc ha,
    fun _ ht ↦ hN.exists_isMaxAntichain_subset_of_forall_isMaxChain_inter ht⟩,
   fun ⟨hinter, hblocker⟩ ↦ isNFree_of_blocker_duality hinter hblocker⟩

end BlockerDuality

end PaperLib.Order
