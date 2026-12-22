module

public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.SigmaLinked
public import PaperLib.SetTheory.Cardinal.IdealSaturation

import PaperLib.SetTheory.BanachBiorthogonalConsistency.DeltaSystem
import Mathlib.Data.Nat.Pairing

/-!
# Bell's $\sigma$-$n$-Linked Boolean Subalgebras of $\mathcal{P}(\mathbb{N})/\mathrm{fin}$

This module establishes Murray Bell's (1983) separating hierarchy of Boolean subalgebras of
$\mathcal{P}(\mathbb{N})/\mathrm{fin}$ (`(Order.Ideal.finiteIdeal ℕ).BooleanQuotient`) completely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- a Boolean subalgebra satisfying the countable chain condition
  (`Order.PataraiaAntimatroidSikorski.IsBooleanCCC`) that fails to be $\sigma$-$2$-linked
  (`¬ BooleanAlgebra.IsSigmaLinked 2`), constructed via marked convergent binary sequences on
  finite layers and verified using the indexed uncountable `Δ`-system lemma and direct diagonal
  recursion;
- for every `n ≥ 2`, a Boolean subalgebra that is $\sigma$-$n$-linked
  (`BooleanAlgebra.IsSigmaLinked n`) yet fails to be $\sigma$-$(n + 1)$-linked, using an explicit
  finite-layer tree-avoidance construction and direct prefix diagonalization on `ℕ → Fin (n + 1)`;
- the combined sequence and nontriviality corollaries, together with positive, negative, and
  finiteness-sharpness witnesses under standard Lean axioms.

## Main declarations

* `Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two`: standard Lean axioms proof of Bell's
  (1983) theorem constructing a `ccc` Boolean subalgebra of `(finiteIdeal ℕ).BooleanQuotient` that
  is not $\sigma$-$2$-linked.
* `Order.Ideal.bell_1983_exists_isSigmaLinked_not_succ`: standard Lean axioms proof of Bell's
  (1983) hierarchy theorem constructing, for every `n ≥ 2`, a $\sigma$-$n$-linked Boolean
  subalgebra of `(finiteIdeal ℕ).BooleanQuotient` that is not $\sigma$-$(n + 1)$-linked.
* `Order.Ideal.bell_1983_subalgebra_sequence`: combined sequence packaging of the full hierarchy.
* `Order.Ideal.bell_1983_exists_ccc_and_isSigmaLinked_not_succ`: standard Lean axioms corollary
  showing the `n ≥ 2` separating subalgebras are nontrivial, infinite, and satisfy `IsBooleanCCC`.
* `Order.Ideal.exists_nontrivial_isSigmaLinked_booleanSubalgebra_finiteIdeal_nat`: unmarked standard
  Lean axioms witness of a nontrivial Boolean subalgebra of `(finiteIdeal ℕ).BooleanQuotient`
  (order-isomorphic to `Set ℕ`) that is $\sigma$-$n$-linked for every `n : ℕ`.
* `Order.Ideal.not_isBooleanCCC_finiteIdeal_booleanQuotient_nat`,
  `Order.Ideal.not_isSigmaLinked_two_finiteIdeal_booleanQuotient_nat`, and
  `Order.Ideal.isSigmaLinked_one_finiteIdeal_booleanQuotient_nat`: unmarked standard Lean axioms
  witnesses showing the ambient quotient `(finiteIdeal ℕ).BooleanQuotient` is $\sigma$-$1$-linked
  yet fails `ccc` and $\sigma$-$2$-linkedness.
* `Order.Ideal.isSigmaLinked_finiteIdeal_booleanQuotient_fin_two`: unmarked standard Lean axioms
  sharpness witness showing `(finiteIdeal (Fin 2)).BooleanQuotient` collapses to a subsingleton
  and is $\sigma$-$n$-linked for every `n : ℕ`.

## References

* Murray Bell, *Two Boolean algebras with extreme cellular and compactness properties*,
  Canad. J. Math. 35 (1983), no. 5, 824–838 (`MR0735899`, `doi:10.4153/CJM-1983-047-7`).
* Sabine Koppelberg, *Handbook of Boolean Algebras*, Vol. 1, North-Holland, Amsterdam (1989).
* Klaas Pieter Hart, *Many subalgebras of $\mathcal{P}(ω)/\mathit{fin}$*, arXiv:2303.08491
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Order.Ideal

/-! ### 1. Bell's (1983) $\sigma$-$n$-Linked Hierarchy Theorem (Standard Lean Axioms) -/

private abbrev TreeBranch (n : ℕ) : Type := ℕ → Fin (n + 1)

private def treeRestrict {n : ℕ} (m : ℕ) (f : TreeBranch n) : Fin m → Fin (n + 1) :=
  fun i ↦ f i.val

private def treeTrunc {n m k : ℕ} (hmk : m ≤ k) (u : Fin k → Fin (n + 1)) :
    Fin m → Fin (n + 1) :=
  fun i ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩

private lemma treeTrunc_treeRestrict {n m k : ℕ} (hmk : m ≤ k) (f : TreeBranch n) :
    treeTrunc hmk (treeRestrict k f) = treeRestrict m f := rfl

private def IsTreeAvoiding (n : ℕ) (P : Finset (TreeBranch n)) : Prop :=
  ∀ (m : ℕ) (s : Fin m → Fin (n + 1)),
    ∃ j : Fin (n + 1), ∀ f ∈ P, treeRestrict m f = s → f m ≠ j

private lemma isTreeAvoiding_singleton {n : ℕ} (hn : 1 ≤ n) (f : TreeBranch n) :
    IsTreeAvoiding n {f} := by
  intro m _
  by_cases h0 : f m = ⟨0, Nat.succ_pos n⟩
  · refine ⟨⟨1, by omega⟩, fun g hg _ hEq ↦ ?_⟩
    rw [Finset.mem_singleton.mp hg, h0] at hEq
    exact absurd (congrArg Fin.val hEq) (by norm_num)
  · refine ⟨⟨0, Nat.succ_pos n⟩, fun g hg _ hEq ↦ ?_⟩
    rw [Finset.mem_singleton.mp hg] at hEq
    exact h0 hEq

private def BellLayer (n k : ℕ) : Type :=
  { S : Finset (Fin k → Fin (n + 1)) //
    ∀ (m : ℕ) (hmk : m < k) (s : Fin m → Fin (n + 1)),
      ∃ j : Fin (n + 1), ∀ u ∈ S, treeTrunc hmk.le u = s → u ⟨m, hmk⟩ ≠ j }

private instance instFiniteBellLayer (n k : ℕ) : Finite (BellLayer n k) :=
  Subtype.finite

private def bellLayerEmpty (n k : ℕ) : BellLayer n k :=
  ⟨∅, fun _ _ _ ↦ ⟨⟨0, Nat.succ_pos n⟩, fun _ hu ↦ False.elim (Finset.notMem_empty _ hu)⟩⟩

private abbrev BellBase (n : ℕ) : Type := Σ k : ℕ, BellLayer n k

private instance instCountableBellBase (n : ℕ) : Countable (BellBase n) :=
  inferInstance

private instance instInfiniteBellBase (n : ℕ) : Infinite (BellBase n) :=
  Infinite.of_injective (fun k : ℕ ↦ (⟨k, bellLayerEmpty n k⟩ : BellBase n))
    fun _ _ h ↦ congrArg Sigma.fst h

private def bellGenSet (n : ℕ) (f : TreeBranch n) : Set (BellBase n) :=
  { x : BellBase n | treeRestrict x.1 f ∈ x.2.val }

private def bellGen (n : ℕ) (f : TreeBranch n) : (finiteIdeal (BellBase n)).BooleanQuotient :=
  (finiteIdeal (BellBase n)).mkBooleanQuotient (bellGenSet n f)

private def bellSubalgebra (n : ℕ) :
    BooleanSubalgebra (finiteIdeal (BellBase n)).BooleanQuotient :=
  BooleanSubalgebra.closure (Set.range (bellGen n))

private def elemConj {α ι : Type*} [BooleanAlgebra α] (a : ι → α)
    (P Q : Finset ι) : α :=
  (P.inf a) ⊓ (Q.inf fun g ↦ (a g)ᶜ)

private lemma elemConj_inf {α ι : Type*} [BooleanAlgebra α] [DecidableEq ι] (a : ι → α)
    (P₁ Q₁ P₂ Q₂ : Finset ι) :
    elemConj a P₁ Q₁ ⊓ elemConj a P₂ Q₂ = elemConj a (P₁ ∪ P₂) (Q₁ ∪ Q₂) := by
  simp only [elemConj, Finset.inf_union]
  exact inf_inf_inf_comm _ _ _ _

private lemma elemConj_anti {α ι : Type*} [BooleanAlgebra α] (a : ι → α)
    {P₁ P₂ Q₁ Q₂ : Finset ι} (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    elemConj a P₂ Q₂ ≤ elemConj a P₁ Q₁ :=
  inf_le_inf (Finset.inf_mono hP) (Finset.inf_mono hQ)

private lemma elemConj_mem_closure {α ι : Type*} [BooleanAlgebra α] (a : ι → α)
    (P Q : Finset ι) :
    elemConj a P Q ∈ BooleanSubalgebra.closure (Set.range a) := by
  classical
  have hP : P.inf a ∈ BooleanSubalgebra.closure (Set.range a) := by
    induction P using Finset.induction_on with
    | empty =>
      simp
    | insert x s _ ih =>
      rw [Finset.inf_insert]
      exact (BooleanSubalgebra.closure (Set.range a)).inf_mem
        (BooleanSubalgebra.subset_closure ⟨x, rfl⟩) ih
  have hQ : (Q.inf fun g ↦ (a g)ᶜ) ∈ BooleanSubalgebra.closure (Set.range a) := by
    induction Q using Finset.induction_on with
    | empty =>
      simp
    | insert x s _ ih =>
      rw [Finset.inf_insert]
      exact (BooleanSubalgebra.closure (Set.range a)).inf_mem
        ((BooleanSubalgebra.closure (Set.range a)).compl_mem
          (BooleanSubalgebra.subset_closure ⟨x, rfl⟩)) ih
  exact (BooleanSubalgebra.closure (Set.range a)).inf_mem hP hQ

private lemma exists_elemConj_le_of_mem_closure {α ι : Type*} [BooleanAlgebra α] (a : ι → α)
    {b : α} (hb : b ∈ BooleanSubalgebra.closure (Set.range a)) (hne : b ≠ ⊥) :
    ∃ P Q : Finset ι, elemConj a P Q ≠ ⊥ ∧ elemConj a P Q ≤ b := by
  classical
  let D : Set α := { x : α | ∃ ℱ : Finset (Finset ι × Finset ι),
    x = ℱ.sup fun pq ↦ elemConj a pq.1 pq.2 }
  have hbot : (⊥ : α) ∈ D := ⟨∅, by simp⟩
  have htop : (⊤ : α) ∈ D := ⟨{(∅, ∅)}, by simp [elemConj]⟩
  have hsup : ∀ {x y : α}, x ∈ D → y ∈ D → x ⊔ y ∈ D := by
    rintro x y ⟨ℱ₁, rfl⟩ ⟨ℱ₂, rfl⟩
    exact ⟨ℱ₁ ∪ ℱ₂, by rw [Finset.sup_union]⟩
  have hinf_elem : ∀ (u : Finset ι × Finset ι) (ℱ₂ : Finset (Finset ι × Finset ι)),
      elemConj a u.1 u.2 ⊓ (ℱ₂.sup fun pq ↦ elemConj a pq.1 pq.2) ∈ D := by
    intro u ℱ₂
    induction ℱ₂ using Finset.induction_on with
    | empty =>
      simpa using hbot
    | insert v t _ ih =>
      rw [Finset.sup_insert, inf_sup_left]
      exact hsup ⟨{(u.1 ∪ v.1, u.2 ∪ v.2)}, by simpa using elemConj_inf a u.1 u.2 v.1 v.2⟩ ih
  have hinf : ∀ {x y : α}, x ∈ D → y ∈ D → x ⊓ y ∈ D := by
    rintro x y ⟨ℱ₁, rfl⟩ ⟨ℱ₂, rfl⟩
    induction ℱ₁ using Finset.induction_on with
    | empty =>
      simpa using hbot
    | insert u s _ ih =>
      rw [Finset.sup_insert, inf_sup_right]
      exact hsup (hinf_elem u ℱ₂) ih
  have hcompl_elem : ∀ P Q : Finset ι, (elemConj a P Q)ᶜ ∈ D := by
    intro P Q
    have hP : (P.inf a)ᶜ ∈ D := by
      induction P using Finset.induction_on with
      | empty => simpa using hbot
      | insert x s _ ih =>
        rw [Finset.inf_insert, compl_inf]
        exact hsup ⟨{(∅, {x})}, by simp [elemConj]⟩ ih
    have hQ : (Q.inf fun g ↦ (a g)ᶜ)ᶜ ∈ D := by
      induction Q using Finset.induction_on with
      | empty => simpa using hbot
      | insert x s _ ih =>
        rw [Finset.inf_insert, compl_inf, compl_compl]
        exact hsup ⟨{({x}, ∅)}, by simp [elemConj]⟩ ih
    rw [elemConj, compl_inf]
    exact hsup hP hQ
  have hcompl : ∀ {x : α}, x ∈ D → xᶜ ∈ D := by
    rintro x ⟨ℱ, rfl⟩
    induction ℱ using Finset.induction_on with
    | empty => simpa using htop
    | insert u s _ ih =>
      rw [Finset.sup_insert, compl_sup]
      exact hinf (hcompl_elem u.1 u.2) ih
  let S : BooleanSubalgebra α :=
    { carrier := D
      supClosed' := fun _ hx _ hy ↦ hsup hx hy
      infClosed' := fun _ hx _ hy ↦ hinf hx hy
      bot_mem' := hbot
      compl_mem' := hcompl }
  have hle : BooleanSubalgebra.closure (Set.range a) ≤ S := by
    rw [BooleanSubalgebra.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨{({i}, ∅)}, by simp [elemConj]⟩
  obtain ⟨ℱ, hℱ⟩ := hle hb
  by_contra hnone
  push Not at hnone
  apply hne
  rw [hℱ]
  refine le_bot_iff.mp (Finset.sup_le fun pq hpq ↦ ?_)
  have hle_b : elemConj a pq.1 pq.2 ≤ b := by
    rw [hℱ]
    exact Finset.le_sup (f := fun pq : Finset ι × Finset ι ↦ elemConj a pq.1 pq.2) hpq
  by_cases hzero : elemConj a pq.1 pq.2 = ⊥
  · exact hzero.le
  · exact absurd hle_b (hnone pq.1 pq.2 hzero)

private def bellElemSet (n : ℕ) (P Q : Finset (TreeBranch n)) : Set (BellBase n) :=
  (⋂ f ∈ P, bellGenSet n f) ∩ (⋂ g ∈ Q, (bellGenSet n g)ᶜ)

private lemma mkBooleanQuotient_bellElemSet (n : ℕ) (P Q : Finset (TreeBranch n)) :
    (finiteIdeal (BellBase n)).mkBooleanQuotient (bellElemSet n P Q) =
      elemConj (bellGen n) P Q := by
  classical
  let q := (finiteIdeal (BellBase n)).mkBooleanQuotient
  have hP : q (⋂ f ∈ P, bellGenSet n f) = P.inf (bellGen n) := by
    induction P using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.inf_empty]
      exact map_top q
    | insert f s _ ih =>
      rw [Finset.inf_insert, ← ih]
      have hset : (⋂ h ∈ insert f s, bellGenSet n h) =
          bellGenSet n f ∩ ⋂ h ∈ s, bellGenSet n h := by
        ext x
        simp
      rw [hset]
      exact map_inf q _ _
  have hQ : q (⋂ g ∈ Q, (bellGenSet n g)ᶜ) = Q.inf fun g ↦ (bellGen n g)ᶜ := by
    induction Q using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.inf_empty]
      exact map_top q
    | insert g s _ ih =>
      rw [Finset.inf_insert, ← ih]
      have hset : (⋂ h ∈ insert g s, (bellGenSet n h)ᶜ) =
          (bellGenSet n g)ᶜ ∩ ⋂ h ∈ s, (bellGenSet n h)ᶜ := by
        ext x
        simp
      rw [hset]
      have hcompl : q (bellGenSet n g)ᶜ = (bellGen n g)ᶜ :=
        map_compl' q (bellGenSet n g)
      rw [← hcompl]
      exact map_inf q _ _
  rw [bellElemSet, map_inf q, hP, hQ, elemConj]

private lemma exists_separating_level {n : ℕ} (R : Finset (TreeBranch n)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Set.InjOn (treeRestrict k) (R : Set (TreeBranch n)) := by
  classical
  let sep : TreeBranch n × TreeBranch n → ℕ := fun p ↦
    if h : p.1 ≠ p.2 then Classical.choose (Function.ne_iff.mp h) else 0
  refine ⟨(R ×ˢ R).sup sep + 1, fun k hk f hf g hg hfg ↦ ?_⟩
  by_contra hne
  have hmem : (f, g) ∈ R ×ˢ R := Finset.mem_product.mpr ⟨hf, hg⟩
  have hlt : sep (f, g) < k :=
    lt_of_le_of_lt (Finset.le_sup (f := sep) hmem) (Nat.lt_of_succ_le hk)
  have hsep : sep (f, g) = Classical.choose (Function.ne_iff.mp hne) := by
    simp [sep, hne]
  have hspec : f (sep (f, g)) ≠ g (sep (f, g)) := by
    rw [hsep]
    exact Classical.choose_spec (Function.ne_iff.mp hne)
  have heval := congrFun hfg ⟨sep (f, g), hlt⟩
  exact hspec heval

private lemma elemConj_bellGen_ne_bot_iff {n : ℕ} (P Q : Finset (TreeBranch n)) :
    elemConj (bellGen n) P Q ≠ ⊥ ↔ Disjoint P Q ∧ IsTreeAvoiding n P := by
  classical
  rw [← mkBooleanQuotient_bellElemSet, ne_eq, mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff]
  constructor
  · intro hinf
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro h hP hQ
      apply hinf
      have hempty : bellElemSet n P Q = ∅ := by
        ext x
        simp only [bellElemSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        exact h2 h hQ (h1 h hP)
      rw [hempty]
      exact Set.finite_empty
    · by_contra hnot
      simp only [IsTreeAvoiding, not_forall, not_exists, not_not] at hnot
      obtain ⟨m, s, hall⟩ := hnot
      have hsub : bellElemSet n P Q ⊆ ⋃ k ∈ Finset.range (m + 1),
          Set.range (fun S : BellLayer n k ↦ (⟨k, S⟩ : BellBase n)) := by
        rintro ⟨k, S⟩ hx
        have hkm : k ≤ m := by
          by_contra hlt
          have hmk : m < k := Nat.lt_of_not_le hlt
          obtain ⟨j, hj⟩ := S.property m hmk s
          obtain ⟨f, hfP, hfrest, hfm⟩ := hall j
          have hfu : treeRestrict k f ∈ S.val := (Set.mem_iInter₂.mp hx.1 f hfP)
          exact hj (treeRestrict k f) hfu hfrest hfm
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) ⟨S, rfl⟩
      have hfin : (⋃ k ∈ Finset.range (m + 1),
          Set.range (fun S : BellLayer n k ↦ (⟨k, S⟩ : BellBase n))).Finite :=
        (Finset.finite_toSet _).biUnion fun k _ ↦ Set.finite_range _
      exact hinf (hfin.subset hsub)
  · rintro ⟨hdisj, havoid⟩
    obtain ⟨k₀, hk₀⟩ := exists_separating_level (P ∪ Q)
    have hlayer : ∀ k : ℕ, ∃ S : BellLayer n k, S.val = P.image (treeRestrict k) := by
      intro k
      refine ⟨⟨P.image (treeRestrict k), fun m hmk s ↦ ?_⟩, rfl⟩
      obtain ⟨j, hj⟩ := havoid m s
      refine ⟨j, fun u hu htrunc ↦ ?_⟩
      obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp hu
      exact hj f hfP htrunc
    let witness : ℕ → BellBase n := fun t ↦ ⟨k₀ + t, Classical.choose (hlayer (k₀ + t))⟩
    have hinj : Function.Injective witness := fun t₁ t₂ h ↦ by
      have hf : k₀ + t₁ = k₀ + t₂ := congrArg Sigma.fst h
      omega
    have hsub : Set.range witness ⊆ bellElemSet n P Q := by
      rintro _ ⟨t, rfl⟩
      have hspec : (Classical.choose (hlayer (k₀ + t))).val = P.image (treeRestrict (k₀ + t)) :=
        Classical.choose_spec (hlayer (k₀ + t))
      refine ⟨Set.mem_iInter₂.mpr fun f hfP ↦ ?_, Set.mem_iInter₂.mpr fun g hgQ ↦ ?_⟩
      · change treeRestrict (k₀ + t) f ∈ (Classical.choose (hlayer (k₀ + t))).val
        rw [hspec]
        exact Finset.mem_image_of_mem _ hfP
      · change treeRestrict (k₀ + t) g ∉ (Classical.choose (hlayer (k₀ + t))).val
        rw [hspec, Finset.mem_image]
        rintro ⟨f, hfP, heq⟩
        have hfg : f = g := hk₀ (k₀ + t) (Nat.le_add_right k₀ t)
          (Finset.mem_coe.mpr (Finset.mem_union_left Q hfP))
          (Finset.mem_coe.mpr (Finset.mem_union_right P hgQ)) heq
        exact Finset.disjoint_left.mp hdisj hfP (hfg ▸ hgQ)
    intro hfin
    exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

private abbrev BellCode (n : ℕ) : Type :=
  Σ N : ℕ, Finset (Fin N → Fin (n + 1)) × Finset (Fin N → Fin (n + 1))

private instance instCountableBellCode (n : ℕ) : Countable (BellCode n) :=
  inferInstance

private instance instNonemptyBellCode (n : ℕ) : Nonempty (BellCode n) :=
  ⟨⟨0, (∅, ∅)⟩⟩

private lemma isSigmaLinked_bellSubalgebra (n : ℕ) :
    BooleanAlgebra.IsSigmaLinked n (bellSubalgebra n) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat (BellCode n)
  let Lcode : BellCode n → Set (bellSubalgebra n) := fun ⟨N, Tpos, Tneg⟩ ↦
    { b : bellSubalgebra n |
      ∃ P Q : Finset (TreeBranch n),
        elemConj (bellGen n) P Q ≤ b.val ∧
        Set.InjOn (treeRestrict N) ((P ∪ Q : Finset (TreeBranch n)) : Set (TreeBranch n)) ∧
        P.image (treeRestrict N) = Tpos ∧
        Q.image (treeRestrict N) = Tneg ∧
        Disjoint Tpos Tneg ∧
        IsTreeAvoiding n P }
  refine ⟨fun k ↦ Lcode (enum k), ?_, fun k ↦ ?_⟩
  · intro b hb
    have hb_ne : b.val ≠ ⊥ := fun h ↦ hb (Subtype.ext h)
    obtain ⟨P, Q, hne, hle⟩ := exists_elemConj_le_of_mem_closure (bellGen n) b.property hb_ne
    obtain ⟨hdisjPQ, havoidP⟩ := (elemConj_bellGen_ne_bot_iff P Q).mp hne
    obtain ⟨N, hN⟩ := exists_separating_level (P ∪ Q)
    have hinjN : Set.InjOn (treeRestrict N)
        ((P ∪ Q : Finset (TreeBranch n)) : Set (TreeBranch n)) := hN N le_rfl
    let Tpos := P.image (treeRestrict N)
    let Tneg := Q.image (treeRestrict N)
    have hdisjT : Disjoint Tpos Tneg := by
      rw [Finset.disjoint_left]
      intro u huP huQ
      obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp huP
      obtain ⟨g, hgQ, hfg⟩ := Finset.mem_image.mp huQ
      have heq : f = g := hinjN (Finset.mem_coe.mpr (Finset.mem_union_left Q hfP))
        (Finset.mem_coe.mpr (Finset.mem_union_right P hgQ)) hfg.symm
      exact Finset.disjoint_left.mp hdisjPQ hfP (heq ▸ hgQ)
    obtain ⟨k, hk⟩ := henum ⟨N, (Tpos, Tneg)⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [hk]
    exact ⟨P, Q, hle, hinjN, rfl, rfl, hdisjT, havoidP⟩
  · rcases hcode : enum k with ⟨N, Tpos, Tneg⟩
    intro ℱ hℱL hℱne hℱcard
    have hwit : ∀ b : bellSubalgebra n, b ∈ ℱ →
        ∃ P Q : Finset (TreeBranch n),
          elemConj (bellGen n) P Q ≤ b.val ∧
          Set.InjOn (treeRestrict N) ((P ∪ Q : Finset (TreeBranch n)) : Set (TreeBranch n)) ∧
          P.image (treeRestrict N) = Tpos ∧
          Q.image (treeRestrict N) = Tneg ∧
          Disjoint Tpos Tneg ∧
          IsTreeAvoiding n P := fun b hb ↦ by
      have hmem := hℱL hb
      dsimp only at hmem
      rw [hcode] at hmem
      exact hmem
    let Pof : bellSubalgebra n → Finset (TreeBranch n) := fun b ↦
      if h : b ∈ ℱ then Classical.choose (hwit b h) else ∅
    let Qof : bellSubalgebra n → Finset (TreeBranch n) := fun b ↦
      if h : b ∈ ℱ then Classical.choose (Classical.choose_spec (hwit b h)) else ∅
    have hspec : ∀ b (hb : b ∈ ℱ),
        elemConj (bellGen n) (Pof b) (Qof b) ≤ b.val ∧
        Set.InjOn (treeRestrict N) ((Pof b ∪ Qof b : Finset (TreeBranch n)) : Set (TreeBranch n)) ∧
        (Pof b).image (treeRestrict N) = Tpos ∧
        (Qof b).image (treeRestrict N) = Tneg ∧
        Disjoint Tpos Tneg ∧
        IsTreeAvoiding n (Pof b) := fun b hb ↦ by
      simp only [Pof, Qof, hb, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hwit b hb))
    let Pstar : Finset (TreeBranch n) := ℱ.biUnion Pof
    let Qstar : Finset (TreeBranch n) := ℱ.biUnion Qof
    have hdisjStar : Disjoint Pstar Qstar := by
      rw [Finset.disjoint_left]
      intro f hfP hfQ
      obtain ⟨b₁, hb₁, hfP₁⟩ := Finset.mem_biUnion.mp hfP
      obtain ⟨b₂, hb₂, hfQ₂⟩ := Finset.mem_biUnion.mp hfQ
      have h1 := hspec b₁ hb₁
      have h2 := hspec b₂ hb₂
      have huP : treeRestrict N f ∈ Tpos := by
        rw [← h1.2.2.1]
        exact Finset.mem_image_of_mem _ hfP₁
      have huQ : treeRestrict N f ∈ Tneg := by
        rw [← h2.2.2.2.1]
        exact Finset.mem_image_of_mem _ hfQ₂
      exact Finset.disjoint_left.mp h1.2.2.2.2.1 huP huQ
    have havoidStar : IsTreeAvoiding n Pstar := by
      intro m s
      rcases lt_or_ge m N with hmN | hNm
      · obtain ⟨b₀, hb₀⟩ := hℱne
        have h0 := hspec b₀ hb₀
        obtain ⟨j, hj⟩ := h0.2.2.2.2.2 m s
        refine ⟨j, fun f hfP hfs ↦ ?_⟩
        obtain ⟨b, hb, hfPb⟩ := Finset.mem_biUnion.mp hfP
        have hfb := hspec b hb
        have hu : treeRestrict N f ∈ (Pof b₀).image (treeRestrict N) := by
          rw [h0.2.2.1, ← hfb.2.2.1]
          exact Finset.mem_image_of_mem _ hfPb
        obtain ⟨f₀, hf₀P, hf₀eq⟩ := Finset.mem_image.mp hu
        have hf₀rest : treeRestrict m f₀ = s := by
          rw [← hfs, ← treeTrunc_treeRestrict hmN.le f₀, ← treeTrunc_treeRestrict hmN.le f, hf₀eq]
        have hf₀m : f₀ m = f m := congrFun hf₀eq ⟨m, hmN⟩
        exact hf₀m ▸ hj f₀ hf₀P hf₀rest
      · let hit : Finset (TreeBranch n) := Pstar.filter fun f ↦ treeRestrict m f = s
        let vals : Finset (Fin (n + 1)) := hit.image fun f ↦ f m
        have hcard_each : ∀ b ∈ ℱ,
            ((Pof b).filter fun f ↦ treeRestrict m f = s).card ≤ 1 := by
          intro b hb
          refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
          rw [Finset.mem_filter] at hf₁ hf₂
          have hN12 : treeRestrict N f₁ = treeRestrict N f₂ := by
            rw [← treeTrunc_treeRestrict hNm f₁, ← treeTrunc_treeRestrict hNm f₂, hf₁.2, hf₂.2]
          exact (hspec b hb).2.1
            (Finset.mem_coe.mpr (Finset.mem_union_left _ hf₁.1))
            (Finset.mem_coe.mpr (Finset.mem_union_left _ hf₂.1)) hN12
        have hhit_sub : hit ⊆ ℱ.biUnion fun b ↦ (Pof b).filter fun f ↦ treeRestrict m f = s := by
          intro f hf
          rw [Finset.mem_filter] at hf
          obtain ⟨b, hb, hfb⟩ := Finset.mem_biUnion.mp hf.1
          exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hfb, hf.2⟩⟩
        have hvals_lt : vals.card < Fintype.card (Fin (n + 1)) := by
          calc vals.card
            _ ≤ hit.card := Finset.card_image_le
            _ ≤ (ℱ.biUnion fun b ↦ (Pof b).filter fun f ↦ treeRestrict m f = s).card :=
                Finset.card_le_card hhit_sub
            _ ≤ ∑ b ∈ ℱ, ((Pof b).filter fun f ↦ treeRestrict m f = s).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _b ∈ ℱ, 1 := Finset.sum_le_sum hcard_each
            _ = ℱ.card := by simp
            _ ≤ n := hℱcard
            _ < n + 1 := Nat.lt_succ_self n
            _ = Fintype.card (Fin (n + 1)) := (Fintype.card_fin (n + 1)).symm
        have hne_univ : vals ≠ Finset.univ := fun h ↦ by
          rw [h, Finset.card_univ] at hvals_lt
          exact lt_irrefl _ hvals_lt
        have hssub : vals ⊂ Finset.univ :=
          ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_univ⟩
        obtain ⟨j, _, hjnot⟩ := Finset.exists_of_ssubset hssub
        refine ⟨j, fun f hfP hfs hfm ↦ hjnot ?_⟩
        exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfP, hfs⟩, hfm⟩
    have hstar_ne : elemConj (bellGen n) Pstar Qstar ≠ ⊥ :=
      (elemConj_bellGen_ne_bot_iff Pstar Qstar).mpr ⟨hdisjStar, havoidStar⟩
    let cstar : bellSubalgebra n :=
      ⟨elemConj (bellGen n) Pstar Qstar, elemConj_mem_closure (bellGen n) Pstar Qstar⟩
    have hcstar_le : cstar ≤ ℱ.inf id := by
      refine Finset.le_inf fun b hb ↦ ?_
      change elemConj (bellGen n) Pstar Qstar ≤ b.val
      exact (elemConj_anti (bellGen n)
        (Finset.subset_biUnion_of_mem Pof hb) (Finset.subset_biUnion_of_mem Qof hb)).trans
        (hspec b hb).1
    intro hbot
    rw [hbot] at hcstar_le
    exact hstar_ne (congrArg Subtype.val (le_bot_iff.mp hcstar_le))

private lemma exists_full_split_of_cover {n : ℕ} (C : ℕ → Set (TreeBranch n))
    (hcov : ∀ f : TreeBranch n, ∃ r : ℕ, f ∈ C r) :
    ∃ (r m : ℕ) (s : Fin m → Fin (n + 1)),
      ∀ j : Fin (n + 1), ∃ f ∈ C r, treeRestrict m f = s ∧ f m = j := by
  classical
  by_contra hnone
  push Not at hnone
  let avoid : ∀ (r m : ℕ), (Fin m → Fin (n + 1)) → Fin (n + 1) :=
    fun r m s ↦ Classical.choose (hnone r m s)
  have havoid_spec : ∀ (r m : ℕ) (s : Fin m → Fin (n + 1)) (f : TreeBranch n),
      f ∈ C r → treeRestrict m f = s → f m ≠ avoid r m s :=
    fun r m s ↦ Classical.choose_spec (hnone r m s)
  let pref : ∀ m : ℕ, Fin m → Fin (n + 1) :=
    Nat.rec Fin.elim0 fun m s i ↦
      if h : i.val < m then s ⟨i.val, h⟩ else avoid m m s
  let f : TreeBranch n := fun m ↦ avoid m m (pref m)
  have hpref : ∀ m : ℕ, treeRestrict m f = pref m := by
    intro m
    induction m with
    | zero =>
      funext i
      exact Fin.elim0 i
    | succ m ih =>
      funext i
      change f i.val = if h : i.val < m then pref m ⟨i.val, h⟩ else avoid m m (pref m)
      split_ifs with h
      · exact congrFun ih ⟨i.val, h⟩
      · have heq : i.val = m := by omega
        rw [heq]
  obtain ⟨r, hr⟩ := hcov f
  exact havoid_spec r r (pref r) f hr (hpref r) rfl

private lemma not_isSigmaLinked_succ_bellSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (bellSubalgebra n) := by
  classical
  rintro ⟨M, hcov, hlinked⟩
  let genElem : TreeBranch n → bellSubalgebra n := fun f ↦
    ⟨bellGen n f, BooleanSubalgebra.subset_closure ⟨f, rfl⟩⟩
  let C : ℕ → Set (TreeBranch n) := fun r ↦ { f : TreeBranch n | genElem f ∈ M r }
  have hCcov : ∀ f : TreeBranch n, ∃ r : ℕ, f ∈ C r := by
    intro f
    have hne : bellGen n f ≠ ⊥ := by
      have hc := (elemConj_bellGen_ne_bot_iff {f} ∅).mpr
        ⟨Finset.disjoint_empty_right {f}, isTreeAvoiding_singleton hn f⟩
      simpa [elemConj] using hc
    have hgen_ne : genElem f ≠ ⊥ := fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcov hgen_ne)
    exact ⟨r, hr⟩
  obtain ⟨r, m, s, hsplit⟩ := exists_full_split_of_cover C hCcov
  let branch : Fin (n + 1) → TreeBranch n := fun j ↦ Classical.choose (hsplit j)
  have hbranch : ∀ j : Fin (n + 1),
      branch j ∈ C r ∧ treeRestrict m (branch j) = s ∧ branch j m = j :=
    fun j ↦ Classical.choose_spec (hsplit j)
  let ℱ : Finset (bellSubalgebra n) := Finset.univ.image fun j : Fin (n + 1) ↦ genElem (branch j)
  have hℱsub : (ℱ : Set (bellSubalgebra n)) ⊆ M r := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact (hbranch j).1
  have hℱne : ℱ.Nonempty := ⟨genElem (branch ⟨0, Nat.succ_pos n⟩),
    Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _, rfl⟩⟩
  have hℱcard : ℱ.card ≤ n + 1 :=
    Finset.card_image_le.trans (by simp)
  have hinf_ne : ℱ.inf id ≠ ⊥ := hlinked r ℱ hℱsub hℱne hℱcard
  let P : Finset (TreeBranch n) := Finset.univ.image branch
  have hnot_avoid : ¬ IsTreeAvoiding n P := by
    intro hav
    obtain ⟨j, hj⟩ := hav m s
    exact hj (branch j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (hbranch j).2.1 (hbranch j).2.2
  have hconj_bot : elemConj (bellGen n) P ∅ = ⊥ := by
    by_contra hne
    exact hnot_avoid ((elemConj_bellGen_ne_bot_iff P ∅).mp hne).2
  have hval_le : (ℱ.inf id).val ≤ elemConj (bellGen n) P ∅ := by
    simp only [elemConj, Finset.inf_empty, inf_top_eq]
    refine Finset.le_inf fun f hfP ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfP
    have hmem : genElem (branch j) ∈ ℱ :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    exact Finset.inf_le (f := id) hmem
  rw [hconj_bot] at hval_le
  exact hinf_ne (Subtype.ext (le_bot_iff.mp hval_le))

private noncomputable def finiteIdealBooleanQuotientOrderIso {α β : Type*} (e : α ≃ β) :
    (finiteIdeal α).BooleanQuotient ≃o (finiteIdeal β).BooleanQuotient := by
  let fwdSet : BoundedLatticeHom (Set α) (Set β) :=
    { toFun := fun s ↦ e '' s
      map_sup' := fun s t ↦ Set.image_union e s t
      map_inf' := fun s t ↦ Set.image_inter e.injective
      map_top' := by simp [Set.top_eq_univ]
      map_bot' := Set.image_empty e }
  let bwdSet : BoundedLatticeHom (Set β) (Set α) :=
    { toFun := fun t ↦ e.symm '' t
      map_sup' := fun s t ↦ Set.image_union e.symm s t
      map_inf' := fun s t ↦ Set.image_inter e.symm.injective
      map_top' := by simp [Set.top_eq_univ]
      map_bot' := Set.image_empty e.symm }
  let fwd : BoundedLatticeHom (finiteIdeal α).BooleanQuotient (finiteIdeal β).BooleanQuotient :=
    (finiteIdeal α).liftBooleanQuotient ((finiteIdeal β).mkBooleanQuotient.comp fwdSet)
      fun s hs ↦ by
        rw [BoundedLatticeHom.comp_apply, mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff]
        exact ((mem_finiteIdeal_iff s).mp hs).image e
  let bwd : BoundedLatticeHom (finiteIdeal β).BooleanQuotient (finiteIdeal α).BooleanQuotient :=
    (finiteIdeal β).liftBooleanQuotient ((finiteIdeal α).mkBooleanQuotient.comp bwdSet)
      fun t ht ↦ by
        rw [BoundedLatticeHom.comp_apply, mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff]
        exact ((mem_finiteIdeal_iff t).mp ht).image e.symm
  have hleft : ∀ q, bwd (fwd q) = q := fun q ↦ by
    induction q using BooleanQuotient.ind with | _ s =>
    simp only [fwd, bwd, liftBooleanQuotient_mk, BoundedLatticeHom.comp_apply, fwdSet, bwdSet,
      BoundedLatticeHom.coe_mk, LatticeHom.coe_mk, SupHom.coe_mk]
    have hss : e.symm '' (e '' s) = s := by
      ext x
      simp
    rw [hss]
  have hright : ∀ q, fwd (bwd q) = q := fun q ↦ by
    induction q using BooleanQuotient.ind with | _ t =>
    simp only [fwd, bwd, liftBooleanQuotient_mk, BoundedLatticeHom.comp_apply, fwdSet, bwdSet,
      BoundedLatticeHom.coe_mk, LatticeHom.coe_mk, SupHom.coe_mk]
    have htt : e '' (e.symm '' t) = t := by
      ext y
      simp
    rw [htt]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {q₁ q₂} ↦
        ⟨fun h ↦ by simpa [hleft] using OrderHomClass.mono bwd h,
          fun h ↦ OrderHomClass.mono fwd h⟩ }

/-- **Bell's (1983) $\sigma$-$n$-Linked Hierarchy Theorem**: for every `n ≥ 2`, there exists a
Boolean subalgebra `B` of `(finiteIdeal ℕ).BooleanQuotient` that is $\sigma$-$n$-linked
(`BooleanAlgebra.IsSigmaLinked n B`) yet fails to be $\sigma$-$(n + 1)$-linked
(`¬ BooleanAlgebra.IsSigmaLinked (n + 1) B`).

Proved unconditionally under standard Lean axioms via an explicit finite-layer tree-avoidance
construction on `ℕ → Fin (n + 1)` and direct prefix diagonalization.

Citation: Murray Bell (1983), *Two Boolean algebras with extreme cellular and compactness
properties*, Canad. J. Math. 35 (1983), no. 5, 824–838 (`MR0735899`,
`doi:10.4153/CJM-1983-047-7`). -/
theorem bell_1983_exists_isSigmaLinked_not_succ :
    ∀ n : ℕ, 2 ≤ n →
      ∃ B : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
        BooleanAlgebra.IsSigmaLinked n B ∧ ¬ BooleanAlgebra.IsSigmaLinked (n + 1) B := by
  intro n hn
  have hcard : Cardinal.mk (BellBase n) = Cardinal.mk ℕ := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_nat]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let Φ := finiteIdealBooleanQuotientOrderIso e
  let f : BoundedLatticeHom (bellSubalgebra n) (finiteIdeal ℕ).BooleanQuotient :=
    { toFun := fun b ↦ Φ b.val
      map_sup' := fun a b ↦ map_sup Φ a.val b.val
      map_inf' := fun a b ↦ map_inf Φ a.val b.val
      map_top' := map_top Φ
      map_bot' := map_bot Φ }
  let S : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient := f.rangeSubalgebra
  have hbij : Function.Bijective f.rangeRestrict := by
    refine ⟨fun a b h ↦ Subtype.ext (Φ.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := BoundedLatticeHom.mem_rangeSubalgebra.mp hy
    exact ⟨a, rfl⟩
  let iso : bellSubalgebra n ≃o S :=
    { toEquiv := Equiv.ofBijective f.rangeRestrict hbij
      map_rel_iff' := fun {a b} ↦ Φ.map_rel_iff }
  refine ⟨S, (OrderIso.isSigmaLinked_iff iso).mp (isSigmaLinked_bellSubalgebra n), ?_⟩
  intro hsucc
  exact not_isSigmaLinked_succ_bellSubalgebra (by omega)
    ((OrderIso.isSigmaLinked_iff iso).mpr hsucc)

/-! ### 2. Murray Bell's (1983) CCC Non-$\sigma$-$2$-Linked Subalgebra (Standard Lean Axioms) -/

section BellCCCNotSigmaLinked

private abbrev BoolSeq : Type := ℕ → Bool

private def boolRestrict (k : ℕ) (f : BoolSeq) : Fin k → Bool := fun j ↦ f j.val

private def consBit (b : Bool) (f : BoolSeq) : BoolSeq
  | 0 => b
  | k + 1 => f k

private lemma consBit_injective {b₁ b₂ : Bool} {f₁ f₂ : BoolSeq}
    (h : consBit b₁ f₁ = consBit b₂ f₂) : b₁ = b₂ ∧ f₁ = f₂ :=
  ⟨congrFun h 0, funext fun k ↦ congrFun h (k + 1)⟩

private structure MarkedSeq where
  lim : BoolSeq
  seq : ℕ → BoolSeq
  agree : ∀ n m, m < n → seq n m = lim m
  diff : ∀ n, seq n n ≠ lim n

private def markedCode (i : MarkedSeq) : BoolSeq := fun k ↦
  match (Nat.unpair k).1 with
  | 0 => i.lim (Nat.unpair k).2
  | n + 1 => i.seq n (Nat.unpair k).2

private lemma markedCode_injective : Function.Injective markedCode := fun i j h ↦ by
  cases i with | mk l₁ s₁ _ _ =>
  cases j with | mk l₂ s₂ _ _ =>
  congr 1
  · funext m
    simpa [markedCode, Nat.unpair_pair] using congrFun h (Nat.pair 0 m)
  · funext n m
    simpa [markedCode, Nat.unpair_pair] using congrFun h (Nat.pair (n + 1) m)

private def markedMarker (i : MarkedSeq) : BoolSeq := consBit false (markedCode i)

private def markedTarget (i : MarkedSeq) : BoolSeq := consBit true i.lim

private def markedSeqPt (i : MarkedSeq) (n : ℕ) : BoolSeq := consBit true (i.seq n)

private def markedAvoid (i : MarkedSeq) : Set BoolSeq :=
  insert (markedMarker i) (Set.range (markedSeqPt i))

private def markedClosed (i : MarkedSeq) : Set BoolSeq :=
  insert (markedTarget i) (markedAvoid i)

private lemma markedMarker_injective : Function.Injective markedMarker := fun _ _ h ↦
  markedCode_injective (consBit_injective h).2

private lemma markedTarget_notMem_markedAvoid (i : MarkedSeq) :
    markedTarget i ∉ markedAvoid i := by
  rintro (hm | ⟨n, hn⟩)
  · exact Bool.noConfusion (congrFun hm 0)
  · exact i.diff n (congrFun hn (n + 1))

private lemma markedClosed_countable (i : MarkedSeq) : (markedClosed i).Countable :=
  ((Set.countable_range (markedSeqPt i)).insert _).insert _

private lemma exists_restrict_notMem_markedClosed (i : MarkedSeq) {y : BoolSeq}
    (hy : y ∉ markedClosed i) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, boolRestrict k y ∉ boolRestrict k '' markedClosed i := by
  classical
  have hy_ne_t : y ≠ markedTarget i := fun h ↦ hy (Set.mem_insert_iff.mpr (Or.inl h))
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hy_ne_t
  have hge_ne : ∀ n ≥ r, y r ≠ markedSeqPt i n r := by
    intro n hn
    cases r with
    | zero => exact hr
    | succ r' =>
      have hagree : markedSeqPt i n (r' + 1) = markedTarget i (r' + 1) :=
        i.agree n r' (Nat.lt_of_succ_le hn)
      rw [hagree]
      exact hr
  let F : Finset BoolSeq :=
    insert (markedTarget i) (insert (markedMarker i) ((Finset.range r).image (markedSeqPt i)))
  have hyF : ∀ z ∈ F, y ≠ z := fun z hz heq ↦ by
    subst heq
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | rfl | ⟨n, _, rfl⟩
    · exact hy (Set.mem_insert_iff.mpr (Or.inl rfl))
    · exact hy (Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl rfl)))
    · exact hy (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨n, rfl⟩))
  let diffCoord : BoolSeq → ℕ := fun z ↦
    if h : y ≠ z then Classical.choose (Function.ne_iff.mp h) else 0
  refine ⟨max (r + 1) (F.sup diffCoord + 1), fun k hk ↦ ?_⟩
  rintro ⟨z, hz, hzk⟩
  have hlt_r : r < k := lt_of_lt_of_le (Nat.lt_succ_self r) ((le_max_left _ _).trans hk)
  have hsub : z ∈ F ∨ ∃ n ≥ r, z = markedSeqPt i n := by
    rcases hz with rfl | rfl | ⟨n, rfl⟩
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · by_cases hnr : n < r
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnr, rfl⟩)))
      · exact Or.inr ⟨n, Nat.le_of_not_lt hnr, rfl⟩
  rcases hsub with hzF | ⟨n, hnr, rfl⟩
  · have hne : y ≠ z := hyF z hzF
    have hc_lt : diffCoord z < k :=
      lt_of_le_of_lt (Finset.le_sup (f := diffCoord) hzF)
        (Nat.lt_of_succ_le ((le_max_right _ _).trans hk))
    have hspec : y (diffCoord z) ≠ z (diffCoord z) := by
      simpa [diffCoord, hne] using Classical.choose_spec (Function.ne_iff.mp hne)
    exact hspec (congrFun hzk ⟨diffCoord z, hc_lt⟩).symm
  · exact hge_ne n hnr (congrFun hzk ⟨r, hlt_r⟩).symm

private abbrev MarkedBase : Type := Σ k : ℕ, Finset (Fin k → Bool)

private instance instCountableMarkedBase : Countable MarkedBase := inferInstance

private instance instInfiniteMarkedBase : Infinite MarkedBase :=
  Infinite.of_injective (fun k : ℕ ↦ (⟨k, ∅⟩ : MarkedBase)) fun _ _ h ↦ congrArg Sigma.fst h

private def cccGenSet (i : MarkedSeq) : Set MarkedBase :=
  { x : MarkedBase |
    boolRestrict x.1 (markedTarget i) ∈ x.2 ∧
    ∀ u ∈ x.2, u ∈ boolRestrict x.1 '' markedAvoid i → u = boolRestrict x.1 (markedTarget i) }

private def cccGen (i : MarkedSeq) : (finiteIdeal MarkedBase).BooleanQuotient :=
  (finiteIdeal MarkedBase).mkBooleanQuotient (cccGenSet i)

private def cccSubalgebra : BooleanSubalgebra (finiteIdeal MarkedBase).BooleanQuotient :=
  BooleanSubalgebra.closure (Set.range cccGen)

private def cccElemSet (P Q : Finset MarkedSeq) : Set MarkedBase :=
  (⋂ i ∈ P, cccGenSet i) ∩ (⋂ j ∈ Q, (cccGenSet j)ᶜ)

private lemma mkBooleanQuotient_cccElemSet (P Q : Finset MarkedSeq) :
    (finiteIdeal MarkedBase).mkBooleanQuotient (cccElemSet P Q) = elemConj cccGen P Q := by
  classical
  let q := (finiteIdeal MarkedBase).mkBooleanQuotient
  have hP : q (⋂ i ∈ P, cccGenSet i) = P.inf cccGen := by
    induction P using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.inf_empty]
      exact map_top q
    | insert f s _ ih =>
      rw [Finset.inf_insert, ← ih]
      have hset : (⋂ h ∈ insert f s, cccGenSet h) = cccGenSet f ∩ ⋂ h ∈ s, cccGenSet h := by
        ext x; simp
      rw [hset]
      exact map_inf q _ _
  have hQ : q (⋂ j ∈ Q, (cccGenSet j)ᶜ) = Q.inf fun j ↦ (cccGen j)ᶜ := by
    induction Q using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.inf_empty]
      exact map_top q
    | insert g s _ ih =>
      rw [Finset.inf_insert, ← ih]
      have hset : (⋂ h ∈ insert g s, (cccGenSet h)ᶜ) =
          (cccGenSet g)ᶜ ∩ ⋂ h ∈ s, (cccGenSet h)ᶜ := by
        ext x; simp
      rw [hset]
      have hcompl : q (cccGenSet g)ᶜ = (cccGen g)ᶜ := map_compl' q (cccGenSet g)
      rw [← hcompl]
      exact map_inf q _ _
  rw [cccElemSet, map_inf q, hP, hQ, elemConj]

private lemma elemConj_cccGen_ne_bot_iff (P Q : Finset MarkedSeq) :
    elemConj cccGen P Q ≠ ⊥ ↔
      Disjoint P Q ∧ ∀ i ∈ P, ∀ j ∈ P, markedTarget i ∉ markedAvoid j := by
  classical
  rw [← mkBooleanQuotient_cccElemSet, ne_eq, mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff]
  constructor
  · intro hinf
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro i hiP hiQ
      apply hinf
      have hempty : cccElemSet P Q = ∅ := by
        ext x
        simp only [cccElemSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        exact h2 i hiQ (h1 i hiP)
      rw [hempty]
      exact Set.finite_empty
    · intro i hiP j hjP hmem
      have hne : markedTarget i ≠ markedTarget j := fun h ↦
        markedTarget_notMem_markedAvoid j (h ▸ hmem)
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
      have hsub : cccElemSet P Q ⊆ ⋃ k ∈ Finset.range (r + 1),
          Set.range (fun S : Finset (Fin k → Bool) ↦ (⟨k, S⟩ : MarkedBase)) := by
        rintro ⟨k, S⟩ hx
        have hkr : k ≤ r := by
          by_contra hlt
          have hrk : r < k := Nat.lt_of_not_le hlt
          have hxi := Set.mem_iInter₂.mp hx.1 i hiP
          have hxj := Set.mem_iInter₂.mp hx.1 j hjP
          have heq := hxj.2 (boolRestrict k (markedTarget i)) hxi.1 ⟨markedTarget i, hmem, rfl⟩
          exact hr (congrFun heq ⟨r, hrk⟩)
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr)) ⟨S, rfl⟩
      have hfin : (⋃ k ∈ Finset.range (r + 1),
          Set.range (fun S : Finset (Fin k → Bool) ↦ (⟨k, S⟩ : MarkedBase))).Finite :=
        (Finset.finite_toSet _).biUnion fun k _ ↦ Set.finite_range _
      exact hinf (hfin.subset hsub)
  · rintro ⟨hdisj, hcompat⟩
    let badPts : Finset (BoolSeq × MarkedSeq) :=
      ((P ×ˢ P).filter fun p ↦ markedTarget p.1 ≠ markedTarget p.2).image
        (fun p ↦ (markedTarget p.1, p.2)) ∪
      (Q ×ˢ P).image (fun p ↦ (markedMarker p.1, p.2))
    have hbad : ∀ q ∈ badPts, q.1 ∉ markedClosed q.2 := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · obtain ⟨⟨h, i⟩, hhi, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hhi
        obtain ⟨hhP, hiP⟩ := Finset.mem_product.mp hmem
        rintro (ht | hav)
        · exact hne ht
        · exact hcompat h hhP i hiP hav
      · obtain ⟨⟨j, i⟩, hji, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hjQ, hiP⟩ := Finset.mem_product.mp hji
        rintro (ht | hm | ⟨n, hn⟩)
        · exact Bool.noConfusion (congrFun ht 0)
        · exact Finset.disjoint_left.mp hdisj hiP (markedMarker_injective hm ▸ hjQ)
        · exact Bool.noConfusion (congrFun hn 0)
    let lvl : BoolSeq × MarkedSeq → ℕ := fun q ↦
      if h : q.1 ∉ markedClosed q.2 then
        Classical.choose (exists_restrict_notMem_markedClosed q.2 h)
      else 0
    let k₀ : ℕ := max 1 (badPts.sup lvl)
    let layer (k : ℕ) : Finset (Fin k → Bool) :=
      P.image (fun i ↦ boolRestrict k (markedTarget i)) ∪
      Q.image (fun j ↦ boolRestrict k (markedMarker j))
    let wit : ℕ → MarkedBase := fun t ↦ ⟨k₀ + t, layer (k₀ + t)⟩
    have hinj : Function.Injective wit := fun _ _ h ↦ by
      have hf : k₀ + _ = k₀ + _ := congrArg Sigma.fst h
      omega
    have hsub : Set.range wit ⊆ cccElemSet P Q := by
      rintro _ ⟨t, rfl⟩
      have hk_ge : k₀ ≤ k₀ + t := Nat.le_add_right k₀ t
      have hk_pos : 0 < k₀ + t := lt_of_lt_of_le (by omega : 0 < 1) ((le_max_left _ _).trans hk_ge)
      refine ⟨Set.mem_iInter₂.mpr fun i hiP ↦ ⟨?_, ?_⟩, Set.mem_iInter₂.mpr fun j hjQ hmem ↦ ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hiP, rfl⟩)
      · intro u hu huv
        rcases Finset.mem_union.mp hu with huP | huQ
        · obtain ⟨h, hhP, rfl⟩ := Finset.mem_image.mp huP
          by_cases hti : markedTarget h = markedTarget i
          · rw [hti]
          · exfalso
            have hq : (markedTarget h, i) ∈ badPts := Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(h, i), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hhP, hiP⟩, hti⟩, rfl⟩)
            have hnot := hbad _ hq
            have hspec := Classical.choose_spec (exists_restrict_notMem_markedClosed i hnot)
            have hge : lvl (markedTarget h, i) ≤ k₀ + t :=
              (Finset.le_sup (f := lvl) hq).trans ((le_max_right _ _).trans hk_ge)
            have hge' : Classical.choose (exists_restrict_notMem_markedClosed i hnot) ≤ k₀ + t := by
              simpa [lvl, hnot] using hge
            obtain ⟨z, hz, hzeq⟩ := huv
            exact hspec (k₀ + t) hge' ⟨z, Set.mem_insert_of_mem _ hz, hzeq⟩
        · obtain ⟨j, hjQ, rfl⟩ := Finset.mem_image.mp huQ
          exfalso
          have hq : (markedMarker j, i) ∈ badPts := Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(j, i), Finset.mem_product.mpr ⟨hjQ, hiP⟩, rfl⟩)
          have hnot := hbad _ hq
          have hspec := Classical.choose_spec (exists_restrict_notMem_markedClosed i hnot)
          have hge : lvl (markedMarker j, i) ≤ k₀ + t :=
            (Finset.le_sup (f := lvl) hq).trans ((le_max_right _ _).trans hk_ge)
          have hge' : Classical.choose (exists_restrict_notMem_markedClosed i hnot) ≤ k₀ + t := by
            simpa [lvl, hnot] using hge
          obtain ⟨z, hz, hzeq⟩ := huv
          exact hspec (k₀ + t) hge' ⟨z, Set.mem_insert_of_mem _ hz, hzeq⟩
      · have hmu : boolRestrict (k₀ + t) (markedMarker j) ∈ layer (k₀ + t) :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjQ, rfl⟩)
        have hmk : boolRestrict (k₀ + t) (markedMarker j) ∈
            boolRestrict (k₀ + t) '' markedAvoid j :=
          ⟨markedMarker j, Set.mem_insert_iff.mpr (Or.inl rfl), rfl⟩
        have heq := hmem.2 _ hmu hmk
        exact Bool.noConfusion (congrFun heq ⟨0, hk_pos⟩)
    intro hfin
    exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

private lemma isBooleanCCC_cccSubalgebra :
    Order.PataraiaAntimatroidSikorski.IsBooleanCCC cccSubalgebra := by
  classical
  intro D hD
  by_contra hDunc
  have hwit : ∀ b : cccSubalgebra, b ∈ D →
      ∃ P Q : Finset MarkedSeq, elemConj cccGen P Q ≠ ⊥ ∧ elemConj cccGen P Q ≤ b.val :=
    fun b hb ↦ exists_elemConj_le_of_mem_closure cccGen b.property fun h ↦
      hD.1 (Subtype.ext (show b.val = (⊥ : cccSubalgebra).val from h) ▸ hb)
  let Pof (b : cccSubalgebra) : Finset MarkedSeq :=
    if h : b ∈ D then Classical.choose (hwit b h) else ∅
  let Qof (b : cccSubalgebra) : Finset MarkedSeq :=
    if h : b ∈ D then Classical.choose (Classical.choose_spec (hwit b h)) else ∅
  have hspec : ∀ b ∈ D, elemConj cccGen (Pof b) (Qof b) ≠ ⊥ ∧
      elemConj cccGen (Pof b) (Qof b) ≤ b.val := fun b hb ↦ by
    simp only [Pof, Qof, hb, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hwit b hb))
  obtain ⟨R₀, D₁, hD₁_sub, hD₁_unc, hD₁_pw⟩ :=
    Finset.exists_uncountable_pairwise_inter_eq hDunc (fun b ↦ Pof b ∪ Qof b)
  let signPart (b : cccSubalgebra) : Finset MarkedSeq × Finset MarkedSeq :=
    (Pof b ∩ R₀, Qof b ∩ R₀)
  have hrange_fin : (signPart '' D₁).Finite := by
    refine ((R₀.powerset ×ˢ R₀.powerset).finite_toSet).subset ?_
    rintro _ ⟨b, _, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
  have hsign_ex : ∃ sp ∈ signPart '' D₁, ¬ {b ∈ D₁ | signPart b = sp}.Countable := by
    by_contra hAll
    push Not at hAll
    have hcov : D₁ ⊆ ⋃ sp ∈ signPart '' D₁, {b ∈ D₁ | signPart b = sp} :=
      fun b hb ↦ Set.mem_biUnion ⟨b, hb, rfl⟩ ⟨hb, rfl⟩
    exact hD₁_unc ((hrange_fin.countable.biUnion hAll).mono hcov)
  obtain ⟨sp, _, hD₂_unc⟩ := hsign_ex
  let D₂ : Set cccSubalgebra := {b ∈ D₁ | signPart b = sp}
  have hD₂_sub : D₂ ⊆ D₁ := fun _ h ↦ h.1
  have hPQ_disj : ∀ b₁ ∈ D₂, ∀ b₂ ∈ D₂, Disjoint (Pof b₁) (Qof b₂) := by
    intro b₁ hb₁ b₂ hb₂
    by_cases heq : b₁ = b₂
    · subst heq
      exact ((elemConj_cccGen_ne_bot_iff _ _).mp (hspec b₁ (hD₁_sub hb₁.1)).1).1
    · rw [Finset.disjoint_left]
      intro i hiP hiQ
      have hiR : i ∈ R₀ := by
        rw [← hD₁_pw hb₁.1 hb₂.1 heq]
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hiP, Finset.mem_union_right _ hiQ⟩
      have hiQ1 : i ∈ Qof b₁ ∩ R₀ := by
        have hqeq : Qof b₁ ∩ R₀ = Qof b₂ ∩ R₀ := by
          have h1 := congrArg Prod.snd hb₁.2
          have h2 := congrArg Prod.snd hb₂.2
          exact h1.trans h2.symm
        rw [hqeq]
        exact Finset.mem_inter.mpr ⟨hiQ, hiR⟩
      exact Finset.disjoint_left.mp
        ((elemConj_cccGen_ne_bot_iff _ _).mp (hspec b₁ (hD₁_sub hb₁.1)).1).1
        hiP (Finset.mem_inter.mp hiQ1).1
  let Tof (b : cccSubalgebra) : Finset BoolSeq := (Pof b).image markedTarget
  obtain ⟨R, D₃, hD₃_sub, hD₃_unc, hD₃_pw⟩ :=
    Finset.exists_uncountable_pairwise_inter_eq hD₂_unc Tof
  let Eof (b : cccSubalgebra) : Finset BoolSeq := Tof b \ R
  let Fof (b : cccSubalgebra) : Set BoolSeq := ⋃ i ∈ Pof b, markedAvoid i
  let Hof (b : cccSubalgebra) : Set BoolSeq := ⋃ i ∈ Pof b, markedClosed i
  have hF_sub_H : ∀ b, Fof b ⊆ Hof b := fun b _ hx ↦ by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_insert_of_mem _ hxi⟩
  have hH_count : ∀ b, (Hof b).Countable := fun b ↦
    (Pof b).countable_toSet.biUnion fun i _ ↦ markedClosed_countable i
  have hE_disj : D₃.Pairwise fun b₁ b₂ ↦ Disjoint (Eof b₁) (Eof b₂) := fun b₁ hb₁ b₂ hb₂ hne ↦ by
    dsimp only
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hxT₁ := (Finset.mem_sdiff.mp hx₁).1
    have hxT₂ := (Finset.mem_sdiff.mp hx₂).1
    have hxR : x ∈ R := by
      rw [← hD₃_pw hb₁ hb₂ hne]
      exact Finset.mem_inter.mpr ⟨hxT₁, hxT₂⟩
    exact (Finset.mem_sdiff.mp hx₁).2 hxR
  have hTF_disj : ∀ b ∈ D₃, ∀ x ∈ Tof b, x ∉ Fof b := by
    intro b hb x hxT hxF
    obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.mp hxT
    obtain ⟨j, hjP, hmem⟩ := Set.mem_iUnion₂.mp hxF
    exact ((elemConj_cccGen_ne_bot_iff _ _).mp
      (hspec b (hD₁_sub (hD₂_sub (hD₃_sub hb)))).1).2 i hiP j hjP hmem
  have hR_sub_T : ∀ b ∈ D₃, R ⊆ Tof b := by
    intro b hb
    have hne : ∃ b' ∈ D₃, b' ≠ b := by
      by_contra hno
      push Not at hno
      exact hD₃_unc ((Set.countable_singleton b).mono fun x hx ↦ hno x hx)
    obtain ⟨b', hb', hne'⟩ := hne
    rw [← hD₃_pw hb hb' hne'.symm]
    exact Finset.inter_subset_left
  have hcross : ∀ b₁ ∈ D₃, ∀ b₂ ∈ D₃, b₁ ≠ b₂ →
      (∃ x ∈ Eof b₁, x ∈ Fof b₂) ∨ (∃ x ∈ Eof b₂, x ∈ Fof b₁) := by
    intro b₁ hb₁ b₂ hb₂ hne
    have hbot : elemConj cccGen (Pof b₁ ∪ Pof b₂) (Qof b₁ ∪ Qof b₂) = ⊥ := by
      rw [← elemConj_inf]
      have hle : elemConj cccGen (Pof b₁) (Qof b₁) ⊓ elemConj cccGen (Pof b₂) (Qof b₂) ≤
          b₁.val ⊓ b₂.val :=
        inf_le_inf (hspec b₁ (hD₁_sub (hD₂_sub (hD₃_sub hb₁)))).2
          (hspec b₂ (hD₁_sub (hD₂_sub (hD₃_sub hb₂)))).2
      have hdisj12 : b₁.val ⊓ b₂.val = ⊥ :=
        congrArg Subtype.val (disjoint_iff.mp
          (hD.2 (hD₁_sub (hD₂_sub (hD₃_sub hb₁))) (hD₁_sub (hD₂_sub (hD₃_sub hb₂))) hne))
      rw [hdisj12] at hle
      exact le_bot_iff.mp hle
    have hdisjPQ : Disjoint (Pof b₁ ∪ Pof b₂) (Qof b₁ ∪ Qof b₂) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨hPQ_disj b₁ (hD₃_sub hb₁) b₁ (hD₃_sub hb₁),
           hPQ_disj b₁ (hD₃_sub hb₁) b₂ (hD₃_sub hb₂)⟩,
         Finset.disjoint_union_right.mpr
          ⟨hPQ_disj b₂ (hD₃_sub hb₂) b₁ (hD₃_sub hb₁),
           hPQ_disj b₂ (hD₃_sub hb₂) b₂ (hD₃_sub hb₂)⟩⟩
    have hnot : ¬ ∀ i ∈ Pof b₁ ∪ Pof b₂, ∀ j ∈ Pof b₁ ∪ Pof b₂,
        markedTarget i ∉ markedAvoid j := fun h ↦
      ((elemConj_cccGen_ne_bot_iff _ _).mpr ⟨hdisjPQ, h⟩) hbot
    push Not at hnot
    obtain ⟨i, hi, j, hj, hij⟩ := hnot
    rcases Finset.mem_union.mp hi with hi₁ | hi₂ <;> rcases Finset.mem_union.mp hj with hj₁ | hj₂
    · exact False.elim (((elemConj_cccGen_ne_bot_iff _ _).mp
        (hspec b₁ (hD₁_sub (hD₂_sub (hD₃_sub hb₁)))).1).2 i hi₁ j hj₁ hij)
    · refine Or.inl ⟨markedTarget i, Finset.mem_sdiff.mpr
        ⟨Finset.mem_image_of_mem _ hi₁, fun hR ↦
          hTF_disj b₂ hb₂ _ (hR_sub_T b₂ hb₂ hR) (Set.mem_iUnion₂.mpr ⟨j, hj₂, hij⟩)⟩,
        Set.mem_iUnion₂.mpr ⟨j, hj₂, hij⟩⟩
    · refine Or.inr ⟨markedTarget i, Finset.mem_sdiff.mpr
        ⟨Finset.mem_image_of_mem _ hi₂, fun hR ↦
          hTF_disj b₁ hb₁ _ (hR_sub_T b₁ hb₁ hR) (Set.mem_iUnion₂.mpr ⟨j, hj₁, hij⟩)⟩,
        Set.mem_iUnion₂.mpr ⟨j, hj₁, hij⟩⟩
    · exact False.elim (((elemConj_cccGen_ne_bot_iff _ _).mp
        (hspec b₂ (hD₁_sub (hD₂_sub (hD₃_sub hb₂)))).1).2 i hi₂ j hj₂ hij)
  let realized : Set MarkedBase :=
    { x : MarkedBase | ∃ b ∈ D₃, (Eof b).image (boolRestrict x.1) = x.2 }
  let rep : realized → cccSubalgebra := fun x ↦ Classical.choose x.property
  have hrep_spec : ∀ x : realized,
      rep x ∈ D₃ ∧ (Eof (rep x)).image (boolRestrict x.val.1) = x.val.2 :=
    fun x ↦ Classical.choose_spec x.property
  let Drep : Set cccSubalgebra := Set.range rep
  have hDrep_count : Drep.Countable := Set.countable_range rep
  let C₀ : Set BoolSeq := ⋃ d ∈ Drep, Hof d
  have hC₀_count : C₀.Countable := hDrep_count.biUnion fun d _ ↦ hH_count d
  have hmeet_C₀_count : {b ∈ D₃ | ((Eof b : Set BoolSeq) ∩ C₀).Nonempty}.Countable := by
    let S := {b ∈ D₃ | ((Eof b : Set BoolSeq) ∩ C₀).Nonempty}
    let pick : S → C₀ := fun b ↦
      ⟨Classical.choose b.property.2, (Classical.choose_spec b.property.2).2⟩
    have hpick_inj : Function.Injective pick := fun b₁ b₂ h ↦ by
      by_contra hne
      have hne_val : b₁.val ≠ b₂.val := fun hv ↦ hne (Subtype.ext hv)
      have hx₁ : Classical.choose b₁.property.2 ∈ Eof b₁.val :=
        (Classical.choose_spec b₁.property.2).1
      have hx₂ : Classical.choose b₂.property.2 ∈ Eof b₂.val :=
        (Classical.choose_spec b₂.property.2).1
      have heq : Classical.choose b₁.property.2 = Classical.choose b₂.property.2 :=
        congrArg Subtype.val h
      exact Finset.disjoint_left.mp (hE_disj b₁.property.1 b₂.property.1 hne_val) hx₁ (heq ▸ hx₂)
    have : Countable C₀ := hC₀_count.to_subtype
    exact Set.countable_coe_iff.mp (hpick_inj.countable)
  have hβ_ex : ∃ β ∈ D₃, β ∉ Drep ∧ ¬ ((Eof β : Set BoolSeq) ∩ C₀).Nonempty := by
    by_contra hno
    push Not at hno
    have hsub : D₃ ⊆ Drep ∪ {b ∈ D₃ | ((Eof b : Set BoolSeq) ∩ C₀).Nonempty} := by
      intro b hb
      by_cases hr : b ∈ Drep
      · exact Or.inl hr
      · exact Or.inr ⟨hb, hno b hb hr⟩
    exact hD₃_unc ((hDrep_count.union hmeet_C₀_count).mono hsub)
  obtain ⟨β, hβD₃, hβ_not_rep, hβ_disj_C₀⟩ := hβ_ex
  have hd_meet_Fβ : ∀ d ∈ Drep, ∃ x ∈ Eof d, x ∈ Fof β := by
    rintro d ⟨x, rfl⟩
    have hdD₃ : rep x ∈ D₃ := (hrep_spec x).1
    have hne : rep x ≠ β := fun h ↦ hβ_not_rep (h ▸ ⟨x, rfl⟩)
    rcases hcross (rep x) hdD₃ β hβD₃ hne with h1 | ⟨y, hyE, hyF⟩
    · exact h1
    · exfalso
      exact hβ_disj_C₀ ⟨y, hyE, Set.mem_biUnion ⟨x, rfl⟩ (hF_sub_H (rep x) hyF)⟩
  have hall_meet_Hβ : ∀ α ∈ D₃, ((Eof α : Set BoolSeq) ∩ Hof β).Nonempty := by
    intro α hαD₃
    by_contra hno
    have hnotH : ∀ y ∈ Eof α, ∀ j ∈ Pof β, y ∉ markedClosed j := fun y hy j hj hmem ↦
      hno ⟨y, hy, Set.mem_iUnion₂.mpr ⟨j, hj, hmem⟩⟩
    let lvl : BoolSeq × MarkedSeq → ℕ := fun q ↦
      if h : q.1 ∉ markedClosed q.2 then
        Classical.choose (exists_restrict_notMem_markedClosed q.2 h)
      else 0
    let k : ℕ := (Eof α ×ˢ Pof β).sup lvl
    let code : MarkedBase := ⟨k, (Eof α).image (boolRestrict k)⟩
    have hcode_real : code ∈ realized := ⟨α, hαD₃, rfl⟩
    let d := rep ⟨code, hcode_real⟩
    have hd_img : (Eof d).image (boolRestrict k) = (Eof α).image (boolRestrict k) :=
      (hrep_spec ⟨code, hcode_real⟩).2
    obtain ⟨x, hxEd, hxFβ⟩ := hd_meet_Fβ d ⟨⟨code, hcode_real⟩, rfl⟩
    have hrx : boolRestrict k x ∈ (Eof α).image (boolRestrict k) := by
      rw [← hd_img]
      exact Finset.mem_image_of_mem _ hxEd
    obtain ⟨y, hyEα, hyx⟩ := Finset.mem_image.mp hrx
    obtain ⟨j, hjPβ, hxj⟩ := Set.mem_iUnion₂.mp hxFβ
    have hynot : y ∉ markedClosed j := hnotH y hyEα j hjPβ
    have hspec_y := Classical.choose_spec (exists_restrict_notMem_markedClosed j hynot)
    have hle_k : Classical.choose (exists_restrict_notMem_markedClosed j hynot) ≤ k := by
      have hmem_prod : (y, j) ∈ Eof α ×ˢ Pof β := Finset.mem_product.mpr ⟨hyEα, hjPβ⟩
      have hsup : lvl (y, j) ≤ k := Finset.le_sup (f := lvl) hmem_prod
      have hlvl : lvl (y, j) = Classical.choose (exists_restrict_notMem_markedClosed j hynot) :=
        dite_eq_left hynot
      exact hlvl ▸ hsup
    exact hspec_y k hle_k ⟨x, Set.mem_insert_of_mem _ hxj, hyx.symm⟩
  let pickH : D₃ → Hof β := fun α ↦
    ⟨Classical.choose (hall_meet_Hβ α.val α.property),
      (Classical.choose_spec (hall_meet_Hβ α.val α.property)).2⟩
  have hpickH_inj : Function.Injective pickH := fun α₁ α₂ h ↦ by
    by_contra hne
    have hne_val : α₁.val ≠ α₂.val := fun hv ↦ hne (Subtype.ext hv)
    have hx₁ : Classical.choose (hall_meet_Hβ α₁.val α₁.property) ∈ Eof α₁.val :=
      (Classical.choose_spec (hall_meet_Hβ α₁.val α₁.property)).1
    have hx₂ : Classical.choose (hall_meet_Hβ α₂.val α₂.property) ∈ Eof α₂.val :=
      (Classical.choose_spec (hall_meet_Hβ α₂.val α₂.property)).1
    have heq : Classical.choose (hall_meet_Hβ α₁.val α₁.property) =
        Classical.choose (hall_meet_Hβ α₂.val α₂.property) := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (hE_disj α₁.property α₂.property hne_val) hx₁ (heq ▸ hx₂)
  have : Countable (Hof β) := (hH_count β).to_subtype
  exact hD₃_unc (Set.countable_coe_iff.mp (hpickH_inj.countable))

private lemma not_isSigmaLinked_two_cccSubalgebra :
    ¬ BooleanAlgebra.IsSigmaLinked 2 cccSubalgebra := by
  classical
  rintro ⟨L, hcov, hlinked⟩
  let genElem (i : MarkedSeq) : cccSubalgebra :=
    ⟨cccGen i, BooleanSubalgebra.subset_closure ⟨i, rfl⟩⟩
  let stepBranch (n : ℕ) (s : Fin n → Bool) : BoolSeq :=
    if h : ∃ i : MarkedSeq, genElem i ∈ L n ∧ boolRestrict n i.lim = s then
      (Classical.choose h).lim
    else fun m ↦ if hm : m < n then s ⟨m, hm⟩ else false
  let pref : ∀ n : ℕ, Fin n → Bool :=
    Nat.rec Fin.elim0 fun n s j ↦
      if h : j.val < n then s ⟨j.val, h⟩ else !(stepBranch n s n)
  let yseq : ℕ → BoolSeq := fun n ↦ stepBranch n (pref n)
  let lim : BoolSeq := fun n ↦ !(yseq n n)
  have hpref : ∀ n : ℕ, boolRestrict n lim = pref n := by
    intro n
    induction n with
    | zero =>
      funext j
      exact Fin.elim0 j
    | succ n ih =>
      funext j
      change lim j.val = if h : j.val < n then pref n ⟨j.val, h⟩ else !(stepBranch n (pref n) n)
      split_ifs with h
      · exact congrFun ih ⟨j.val, h⟩
      · have heq : j.val = n := by omega
        rw [heq]
  have hy_agree : ∀ n : ℕ, boolRestrict n (yseq n) = pref n := by
    intro n
    dsimp only [yseq, stepBranch]
    split
    · next h => exact (Classical.choose_spec h).2
    · funext j
      simp [boolRestrict]
  let istar : MarkedSeq :=
    ⟨lim, yseq,
      fun n m hm ↦ (congrFun (hy_agree n) ⟨m, hm⟩).trans (congrFun (hpref n) ⟨m, hm⟩).symm,
      fun n ↦ by simp [lim]⟩
  have histar_ne : genElem istar ≠ ⊥ := by
    have hne : elemConj cccGen {istar} ∅ ≠ ⊥ :=
      (elemConj_cccGen_ne_bot_iff {istar} ∅).mpr
        ⟨Finset.disjoint_empty_right _, fun i hi j hj ↦ by
          rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
          exact markedTarget_notMem_markedAvoid istar⟩
    intro hbot
    apply hne
    simpa [elemConj, genElem] using congrArg Subtype.val hbot
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcov histar_ne)
  have hex : ∃ i : MarkedSeq, genElem i ∈ L r ∧ boolRestrict r i.lim = pref r :=
    ⟨istar, hr, hpref r⟩
  let j : MarkedSeq := Classical.choose hex
  have hjL : genElem j ∈ L r := (Classical.choose_spec hex).1
  have hj_eq : j.lim = yseq r := by
    simp only [yseq, stepBranch, hex, ↓reduceDIte, j]
  have hinf_ne : genElem j ⊓ genElem istar ≠ ⊥ :=
    (BooleanAlgebra.isNLinked_two_iff (L r)).mp (hlinked r) (genElem j) hjL (genElem istar) hr
  have hbot : elemConj cccGen {j, istar} ∅ = ⊥ := by
    by_contra hne
    have hcompat := ((elemConj_cccGen_ne_bot_iff {j, istar} ∅).mp hne).2
      j (Finset.mem_insert_self _ _) istar (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    apply hcompat
    refine Set.mem_insert_of_mem _ ⟨r, ?_⟩
    show markedSeqPt istar r = markedTarget j
    simp [markedSeqPt, markedTarget, istar, hj_eq]
  have hval_eq : (genElem j ⊓ genElem istar).val = elemConj cccGen {j, istar} ∅ := by
    simp [elemConj, genElem]
  exact hinf_ne (Subtype.ext (hval_eq.trans hbot))

end BellCCCNotSigmaLinked

/-- **Bell's (1983) CCC Non-$\sigma$-$2$-Linked Subalgebra Theorem**: there exists a Boolean
subalgebra `B` of `(finiteIdeal ℕ).BooleanQuotient` satisfying the countable chain condition
(`Order.PataraiaAntimatroidSikorski.IsBooleanCCC B`) that is not $\sigma$-$2$-linked
(`¬ BooleanAlgebra.IsSigmaLinked 2 B`).

Proved unconditionally under standard Lean axioms via marked convergent binary sequences on
finite layers, the indexed uncountable `Δ`-system lemma, and direct diagonal recursion.

Citation: Murray Bell (1983), *Two Boolean algebras with extreme cellular and compactness
properties*, Canad. J. Math. 35 (1983), no. 5, 824–838 (`MR0735899`,
`doi:10.4153/CJM-1983-047-7`). -/
theorem bell_1983_exists_ccc_not_isSigmaLinked_two :
    ∃ B : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC B ∧ ¬ BooleanAlgebra.IsSigmaLinked 2 B := by
  have hcard : Cardinal.mk MarkedBase = Cardinal.mk ℕ := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_nat]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let Φ := finiteIdealBooleanQuotientOrderIso e
  let f : BoundedLatticeHom cccSubalgebra (finiteIdeal ℕ).BooleanQuotient :=
    { toFun := fun b ↦ Φ b.val
      map_sup' := fun a b ↦ map_sup Φ a.val b.val
      map_inf' := fun a b ↦ map_inf Φ a.val b.val
      map_top' := map_top Φ
      map_bot' := map_bot Φ }
  let S : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient := f.rangeSubalgebra
  have hbij : Function.Bijective f.rangeRestrict := by
    refine ⟨fun a b h ↦ Subtype.ext (Φ.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := BoundedLatticeHom.mem_rangeSubalgebra.mp hy
    exact ⟨a, rfl⟩
  let iso : cccSubalgebra ≃o S :=
    { toEquiv := Equiv.ofBijective f.rangeRestrict hbij
      map_rel_iff' := fun {a b} ↦ Φ.map_rel_iff }
  refine ⟨S,
    (Order.PataraiaAntimatroidSikorski.isBooleanCCC_iff_of_orderIso iso).mp
      isBooleanCCC_cccSubalgebra, ?_⟩
  intro hlinked
  exact not_isSigmaLinked_two_cccSubalgebra ((OrderIso.isSigmaLinked_iff iso).mpr hlinked)

/-! ### 3. Derived Sequence and Hierarchy Corollaries -/

/-- Combined Bell (1983) sequence of Boolean subalgebras of `(finiteIdeal ℕ).BooleanQuotient`:
`B 1` satisfies `IsBooleanCCC` while failing `IsSigmaLinked 2`, and for every `n ≥ 2`, `B n`
satisfies `IsSigmaLinked n` while failing `IsSigmaLinked (n + 1)`. -/
theorem bell_1983_subalgebra_sequence :
    ∃ B : ℕ → BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC (B 1) ∧
        ¬ BooleanAlgebra.IsSigmaLinked 2 (B 1) ∧
        ∀ n : ℕ, 2 ≤ n →
          BooleanAlgebra.IsSigmaLinked n (B n) ∧ ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (B n) := by
  classical
  obtain ⟨B₁, hB₁_ccc, hB₁_not⟩ := bell_1983_exists_ccc_not_isSigmaLinked_two
  let B : ℕ → BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient
    | 0 => B₁
    | 1 => B₁
    | n + 2 => Classical.choose (bell_1983_exists_isSigmaLinked_not_succ (n + 2) (by omega))
  refine ⟨B, hB₁_ccc, hB₁_not, fun n hn ↦ ?_⟩
  rcases n with _ | _ | k
  · omega
  · omega
  · exact Classical.choose_spec (bell_1983_exists_isSigmaLinked_not_succ (k + 2) (by omega))

/-- For every `n ≥ 2`, the witnessing Boolean subalgebra of `(finiteIdeal ℕ).BooleanQuotient` from
`bell_1983_exists_isSigmaLinked_not_succ` is nontrivial, infinite, and satisfies `IsBooleanCCC`. -/
theorem bell_1983_exists_ccc_and_isSigmaLinked_not_succ {n : ℕ} (hn : 2 ≤ n) :
    ∃ B : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
      Nontrivial B ∧ Infinite B ∧
        Order.PataraiaAntimatroidSikorski.IsBooleanCCC B ∧
        BooleanAlgebra.IsSigmaLinked n B ∧ ¬ BooleanAlgebra.IsSigmaLinked (n + 1) B := by
  obtain ⟨B, hlinked, hnot⟩ := bell_1983_exists_isSigmaLinked_not_succ n hn
  have hinf : Infinite B := BooleanAlgebra.infinite_of_not_isSigmaLinked hnot
  exact ⟨B, inferInstance, hinf, hlinked.to_isBooleanCCC hn, hlinked, hnot⟩

/-! ### 4. Standard Lean Axioms Witnesses and Sharpness Results -/

private def projPairFirstHom : BoundedLatticeHom (Set ℕ) (Set ℕ) where
  toFun A := (fun k ↦ (Nat.unpair k).1) ⁻¹' A
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

private def embedPowersetFiniteQuotient :
    BoundedLatticeHom (Set ℕ) (finiteIdeal ℕ).BooleanQuotient :=
  (finiteIdeal ℕ).mkBooleanQuotient.comp projPairFirstHom

private lemma embedPowersetFiniteQuotient_le_iff (A B : Set ℕ) :
    embedPowersetFiniteQuotient A ≤ embedPowersetFiniteQuotient B ↔ A ≤ B := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ OrderHomClass.mono embedPowersetFiniteQuotient hle⟩
  by_contra hnot
  obtain ⟨n, hnA, hnB⟩ := Set.not_subset.mp hnot
  have hfin : (((fun k ↦ (Nat.unpair k).1) ⁻¹' A) \
      ((fun k ↦ (Nat.unpair k).1) ⁻¹' B)).Finite :=
    (mem_finiteIdeal_iff _).mp ((mkBooleanQuotient_le_iff).mp hle)
  have hsub : Set.range (fun m : ℕ ↦ Nat.pair n m) ⊆
      ((fun k ↦ (Nat.unpair k).1) ⁻¹' A) \ ((fun k ↦ (Nat.unpair k).1) ⁻¹' B) := by
    rintro _ ⟨m, rfl⟩
    have hunp : (Nat.unpair (Nat.pair n m)).1 = n := by simp [Nat.unpair_pair]
    exact ⟨by simpa [hunp] using hnA, by simpa [hunp] using hnB⟩
  have hinj : Function.Injective (fun m : ℕ ↦ Nat.pair n m) := fun m₁ m₂ h ↦
    (Nat.pair_eq_pair.mp h).2
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

private lemma embedPowersetFiniteQuotient_injective :
    Function.Injective embedPowersetFiniteQuotient := fun A B h ↦
  le_antisymm ((embedPowersetFiniteQuotient_le_iff A B).mp h.le)
    ((embedPowersetFiniteQuotient_le_iff B A).mp h.ge)

/-- Positive standard Lean axioms witness: `(finiteIdeal ℕ).BooleanQuotient` contains a nontrivial
Boolean subalgebra (order-isomorphic to `Set ℕ`) that is $\sigma$-$n$-linked for every `n : ℕ`. -/
theorem exists_nontrivial_isSigmaLinked_booleanSubalgebra_finiteIdeal_nat :
    ∃ B : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
      Nontrivial B ∧ ∀ n : ℕ, BooleanAlgebra.IsSigmaLinked n B := by
  let S := embedPowersetFiniteQuotient.rangeSubalgebra
  have hbij : Function.Bijective embedPowersetFiniteQuotient.rangeRestrict := by
    refine ⟨fun A B h ↦ embedPowersetFiniteQuotient_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨A, rfl⟩ := BoundedLatticeHom.mem_rangeSubalgebra.mp hy
    exact ⟨A, rfl⟩
  let e : Set ℕ ≃o S :=
    { toEquiv := Equiv.ofBijective embedPowersetFiniteQuotient.rangeRestrict hbij
      map_rel_iff' := fun {A B} ↦ embedPowersetFiniteQuotient_le_iff A B }
  refine ⟨S, e.injective.nontrivial, fun n ↦ ?_⟩
  exact (OrderIso.isSigmaLinked_iff e).mp (BooleanAlgebra.isSigmaLinked_set_nat n)

private def binaryBranchCode (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * binaryBranchCode f k + if f k then 1 else 0

private lemma binaryBranchCode_ne_of_gt {f g : ℕ → Bool} {m : ℕ} (hfg : f m ≠ g m) :
    ∀ k : ℕ, m < k → binaryBranchCode f k ≠ binaryBranchCode g k
  | 0, hk => absurd hk (Nat.not_lt_zero m)
  | k + 1, hk => by
    intro heq
    simp only [binaryBranchCode] at heq
    have hf1 : (if f k then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hg1 : (if g k then 1 else 0) ≤ 1 := by split_ifs <;> omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact binaryBranchCode_ne_of_gt hfg k hlt (by omega)
    · have hbit : (if f m then 1 else 0) = (if g m then 1 else 0) := by omega
      cases hf : f m <;> cases hg : g m <;> simp_all

private def binaryBranchSet (f : ℕ → Bool) : Set ℕ :=
  Set.range fun k : ℕ ↦ Nat.pair k (binaryBranchCode f k)

private lemma binaryBranchSet_infinite (f : ℕ → Bool) : (binaryBranchSet f).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ (Nat.pair_eq_pair.mp h).1

private lemma binaryBranchSet_inter_finite {f g : ℕ → Bool} (hfg : f ≠ g) :
    (binaryBranchSet f ∩ binaryBranchSet g).Finite := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hfg
  have hsub : binaryBranchSet f ∩ binaryBranchSet g ⊆
      (fun k : ℕ ↦ Nat.pair k (binaryBranchCode f k)) '' Set.Iic m := by
    rintro x ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
    obtain ⟨hk, hcode⟩ := Nat.pair_eq_pair.mp hk₂.symm
    subst hk
    have hle : k₁ ≤ m := by
      by_contra hlt
      exact binaryBranchCode_ne_of_gt hm k₁ (Nat.lt_of_not_le hlt) hcode
    exact ⟨k₁, hle, rfl⟩
  exact ((Set.finite_le_nat m).image _).subset hsub

/-- Negative standard Lean axioms witness: the ambient quotient `(finiteIdeal ℕ).BooleanQuotient`
fails the countable chain condition, witnessed by an uncountable almost-disjoint family of
branches indexed by `ℕ → Bool`. -/
theorem not_isBooleanCCC_finiteIdeal_booleanQuotient_nat :
    ¬ Order.PataraiaAntimatroidSikorski.IsBooleanCCC (finiteIdeal ℕ).BooleanQuotient := by
  intro hccc
  let elem : (ℕ → Bool) → (finiteIdeal ℕ).BooleanQuotient := fun f ↦
    (finiteIdeal ℕ).mkBooleanQuotient (binaryBranchSet f)
  have hne : ∀ f : ℕ → Bool, elem f ≠ ⊥ := fun f hbot ↦
    binaryBranchSet_infinite f ((mem_finiteIdeal_iff _).mp (mkBooleanQuotient_eq_bot_iff.mp hbot))
  have hdisj : Pairwise (Function.onFun Disjoint elem) := fun f g hfg ↦ by
    rw [Function.onFun, disjoint_iff]
    change (finiteIdeal ℕ).mkBooleanQuotient (binaryBranchSet f) ⊓
        (finiteIdeal ℕ).mkBooleanQuotient (binaryBranchSet g) = ⊥
    rw [← map_inf (finiteIdeal ℕ).mkBooleanQuotient, mkBooleanQuotient_eq_bot_iff,
      mem_finiteIdeal_iff]
    exact binaryBranchSet_inter_finite hfg
  have hcount : Countable (ℕ → Bool) := hccc.countable_index elem hne hdisj
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := he fun n ↦ !(e n n)
  have hkk := congrFun hk k
  cases h : e k k <;> simp_all

/-- Negative standard Lean axioms witness: `(finiteIdeal ℕ).BooleanQuotient` is not
$\sigma$-$2$-linked. -/
theorem not_isSigmaLinked_two_finiteIdeal_booleanQuotient_nat :
    ¬ BooleanAlgebra.IsSigmaLinked 2 (finiteIdeal ℕ).BooleanQuotient := fun h ↦
  not_isBooleanCCC_finiteIdeal_booleanQuotient_nat (h.to_isBooleanCCC le_rfl)

/-- Boundary sharpness standard Lean axioms witness for `n = 1`:
`(finiteIdeal ℕ).BooleanQuotient` is $\sigma$-$1$-linked even though it fails `IsBooleanCCC`. -/
theorem isSigmaLinked_one_finiteIdeal_booleanQuotient_nat :
    BooleanAlgebra.IsSigmaLinked 1 (finiteIdeal ℕ).BooleanQuotient :=
  ⟨fun _ ↦ {b | b ≠ ⊥}, fun _ hb ↦ Set.mem_iUnion.mpr ⟨0, hb⟩,
    fun _ ↦ (BooleanAlgebra.isNLinked_one_iff _).mpr fun h ↦ h rfl⟩

/-- Hypothesis-sharpness standard Lean axioms witness: replacing `ℕ` by `Fin 2` collapses
`(finiteIdeal (Fin 2)).BooleanQuotient` to a subsingleton, which is $\sigma$-$n$-linked for
every `n : ℕ`. -/
theorem isSigmaLinked_finiteIdeal_booleanQuotient_fin_two (n : ℕ) :
    BooleanAlgebra.IsSigmaLinked n (finiteIdeal (Fin 2)).BooleanQuotient := by
  have : Subsingleton (finiteIdeal (Fin 2)).BooleanQuotient := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    induction q₁ using BooleanQuotient.ind with | _ s₁ =>
    induction q₂ using BooleanQuotient.ind with | _ s₂ =>
    have hs₁ : (finiteIdeal (Fin 2)).mkBooleanQuotient s₁ = ⊥ :=
      mkBooleanQuotient_eq_bot_iff.mpr ((mem_finiteIdeal_iff s₁).mpr (Set.toFinite s₁))
    have hs₂ : (finiteIdeal (Fin 2)).mkBooleanQuotient s₂ = ⊥ :=
      mkBooleanQuotient_eq_bot_iff.mpr ((mem_finiteIdeal_iff s₂).mpr (Set.toFinite s₂))
    exact hs₁.trans hs₂.symm
  exact BooleanAlgebra.isSigmaLinked_of_countable

end Order.Ideal
