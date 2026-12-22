module

public import PaperLib.Combinatorics.CentralSet.CombinatorialWord

/-!
# Commutative C Sets and Equivalence with Combinatorial C Sets

This module develops the commutative formulation `AddSemigroup.IsCommCSet` of combinatorial $C$
sets in arbitrary additive commutative semigroups `(S, +)` (without requiring a zero element or
countability) and proves its full equivalence with `Semigroup.IsCSet` in `Multiplicative S`:

1. **Commutative $C$ sets (`AddSemigroup.IsCommCSet`)**: sets admitting $\alpha(F) \in S$ and
   $H(F) \in \mathcal{P}_f(\mathbb{N}^+)$ with $F \subsetneq G \implies \max H(F) < \min H(G)$
   such that every chain sum $\sum_{i=1}^k (\alpha(G_i) + \sum_{t \in H(G_i)} f_i(t))$ lies in
   the set, together with upward closure, nonemptiness, `Set.univ`, and `∅`.
2. **Commutative--noncommutative equivalence (`AddSemigroup.isCommCSet_iff_isCSet`)**: for any
   `AddCommSemigroup S` and `A : Set S`, `AddSemigroup.IsCommCSet A ↔ Semigroup.IsCSet
   (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S))`, proved via strong recursion on $|F|$
   building phased tower blocks in `ℕ+ → S` when `Nontrivial S` and directly when `Subsingleton S`.
3. **Concrete `[Nontrivial]` separation and non-vacuity witnesses**: positive and negative
   witnesses on `(ℕ+, +)` (`isCSet_univ_pnat_mul`, `isCommCSet_univ_pnat`,
   `isCSet_Ici_three_pnat_add`, `not_isJSet_singleton_one_pnat_add`,
   `not_isCommCSet_singleton_one_pnat`) and on `(ℕ, *)` (`isCSet_singleton_zero_nat_mul`,
   `not_isJSet_singleton_one_nat_mul`).

## Main declarations

- `AddSemigroup.IsCommCSet`, `AddSemigroup.isCommCSet_def`, `AddSemigroup.isCommCSet_iff`,
  `AddSemigroup.IsCommCSet.mono`, `AddSemigroup.IsCommCSet.nonempty`,
  `AddSemigroup.isCommCSet_univ`, `AddSemigroup.not_isCommCSet_empty`,
  `AddSemigroup.isCommCSet_iff_isCSet`: commutative $C$ sets and combinatorial equivalence.
- `Semigroup.isCSet_univ_pnat_mul`, `AddSemigroup.isCommCSet_univ_pnat`,
  `Semigroup.isCSet_Ici_three_pnat_add`, `Semigroup.not_isJSet_singleton_one_pnat_add`,
  `AddSemigroup.not_isCommCSet_singleton_one_pnat`, `Semigroup.isCSet_singleton_zero_nat_mul`,
  `Semigroup.not_isJSet_singleton_one_nat_mul`: concrete separation and non-vacuity witnesses.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

/-! ### 1. Commutative C Sets and Equivalence with Combinatorial C Sets -/

namespace AddSemigroup
section CommCSet
variable {S : Type*} [AddCommSemigroup S]

/-- A subset $A \subseteq S$ of an additive commutative semigroup $S$ satisfies the commutative
$C$-set condition (`AddSemigroup.IsCommCSet A`) if there exist
$\alpha : \mathcal{P}_f(\mathbb{N}^+ \to S) \to S$ and
$H : \mathcal{P}_f(\mathbb{N}^+ \to S) \to \mathcal{P}_f(\mathbb{N}^+)$ such that
$F \subsetneq G \implies \max H(F) < \min H(G)$ and for every strictly increasing chain
$G_1 \subsetneq \dots \subsetneq G_k$ and $f_i \in G_i$,
$\sum_{i=1}^k \bigl(\alpha(G_i) + \sum_{t \in H(G_i)} f_i(t)\bigr) \in A$. -/
def IsCommCSet (A : Set S) : Prop :=
  ∃ (α : Semigroup.NonemptyFinset (ℕ+ → S) → S)
    (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+),
    (∀ F G : Semigroup.NonemptyFinset (ℕ+ → S),
      (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) → (H F).max' < (H G).min') ∧
    ∀ (k : ℕ+) (G : Fin (k : ℕ) → Semigroup.NonemptyFinset (ℕ+ → S)),
      StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) →
      ∀ f : Fin (k : ℕ) → (ℕ+ → S), (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) →
        finSum k (fun i ↦ α (G i) + (H (G i)).sum (f i)) ∈ A

theorem isCommCSet_def (A : Set S) : IsCommCSet A =
    (∃ (α : Semigroup.NonemptyFinset (ℕ+ → S) → S)
      (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+),
      (∀ F G : Semigroup.NonemptyFinset (ℕ+ → S),
        (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) → (H F).max' < (H G).min') ∧
      ∀ (k : ℕ+) (G : Fin (k : ℕ) → Semigroup.NonemptyFinset (ℕ+ → S)),
        StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) →
        ∀ f : Fin (k : ℕ) → (ℕ+ → S), (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) →
          finSum k (fun i ↦ α (G i) + (H (G i)).sum (f i)) ∈ A) := by rfl

@[simp, grind =] theorem isCommCSet_iff {A : Set S} : IsCommCSet A ↔
    ∃ (α : Semigroup.NonemptyFinset (ℕ+ → S) → S)
      (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+),
      (∀ F G : Semigroup.NonemptyFinset (ℕ+ → S),
        (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) → (H F).max' < (H G).min') ∧
      ∀ (k : ℕ+) (G : Fin (k : ℕ) → Semigroup.NonemptyFinset (ℕ+ → S)),
        StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) →
        ∀ f : Fin (k : ℕ) → (ℕ+ → S), (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) →
          finSum k (fun i ↦ α (G i) + (H (G i)).sum (f i)) ∈ A := by rfl

/-- Upward closure of `AddSemigroup.IsCommCSet`. -/
theorem IsCommCSet.mono {A B : Set S} (hA : IsCommCSet A) (hAB : A ⊆ B) : IsCommCSet B := by
  obtain ⟨α, H, hord, hsum⟩ := isCommCSet_iff.mp hA
  exact isCommCSet_iff.mpr ⟨α, H, hord, fun k G hG f hf ↦ hAB (hsum k G hG f hf)⟩

/-- Every `IsCommCSet` in a nonempty commutative additive semigroup is nonempty. -/
theorem IsCommCSet.nonempty [Nonempty S] {A : Set S} (hA : IsCommCSet A) : A.Nonempty := by
  obtain ⟨α, H, _, hsum⟩ := isCommCSet_iff.mp hA
  let f₀ : ℕ+ → S := fun _ ↦ Classical.arbitrary S
  let G₀ := Semigroup.NonemptyFinset.singleton f₀
  have hstrict : StrictMono (fun _ : Fin ((1 : ℕ+) : ℕ) ↦ (G₀ : Finset (ℕ+ → S))) := by
    intro i j hij
    exfalso
    have hi : (i : ℕ) < 1 := i.isLt.trans_eq PNat.one_coe
    have hj : (j : ℕ) < 1 := j.isLt.trans_eq PNat.one_coe
    have hlt : (i : ℕ) < (j : ℕ) := hij
    omega
  exact ⟨_, hsum 1 (fun _ ↦ G₀) hstrict (fun _ ↦ f₀) (fun _ ↦ Finset.mem_singleton_self _)⟩

/-- The ambient set `Set.univ` always satisfies `IsCommCSet`. -/
theorem isCommCSet_univ : IsCommCSet (Set.univ : Set S) := by
  classical
  refine isCommCSet_iff.mpr ⟨fun F ↦ (Classical.choose F.nonempty) 1,
    fun F ↦ Semigroup.NonemptyFinset.singleton F.card, ?_, fun _ _ _ _ _ ↦ trivial⟩
  intro F G hFG
  rw [Semigroup.NonemptyFinset.max'_singleton, Semigroup.NonemptyFinset.min'_singleton]
  exact Finset.card_lt_card hFG

/-- The empty set never satisfies `IsCommCSet` in a nonempty commutative additive semigroup. -/
theorem not_isCommCSet_empty [Nonempty S] : ¬ IsCommCSet (∅ : Set S) :=
  fun h ↦ by simpa using h.nonempty

private noncomputable def extendChain [Nontrivial S] [DecidableEq (ℕ+ → S)]
    (X : Semigroup.NonemptyFinset (ℕ+ → S)) :
    (r : ℕ) → { L : Fin (r + 1) → Semigroup.NonemptyFinset (ℕ+ → S) // L 0 = X ∧ StrictMono L }
  | 0 => ⟨fun _ ↦ X, rfl, fun i j hij ↦ by
      exfalso; have := i.isLt; have := j.isLt; have : (i : ℕ) < (j : ℕ) := hij; omega⟩
  | r + 1 =>
    let prev := extendChain X r
    let last := prev.val (Fin.last r)
    let hinf : Infinite (ℕ+ → S) := Semigroup.infinite_pnat_fun
    let fresh := Classical.choose (@Infinite.exists_notMem_finset _ hinf (last : Finset (ℕ+ → S)))
    let next : Semigroup.NonemptyFinset (ℕ+ → S) :=
      ⟨Insert.insert fresh (last : Finset (ℕ+ → S)), Finset.insert_nonempty _ _⟩
    have hfresh : last < next := by
      rw [Semigroup.NonemptyFinset.lt_iff_ssubset, ← Semigroup.NonemptyFinset.coe_ssubset_coe]
      exact Finset.ssubset_insert
        (Classical.choose_spec (@Infinite.exists_notMem_finset _ hinf (last : Finset (ℕ+ → S))))
    ⟨Fin.snoc prev.val next, by simp [prev.property.1], by
      intro i j hij
      cases i using Fin.lastCases with
      | last => exact absurd (hij.trans_le (Fin.le_last j)) (lt_irrefl _)
      | cast i' =>
        cases j using Fin.lastCases with
        | last => simpa using (prev.property.2.monotone (Fin.le_last i')).trans_lt hfresh
        | cast j' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact prev.property.2 (Fin.castSucc_lt_castSucc_iff.mp hij)⟩

private structure PhasedTowerBlock (S : Type*)
    (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+) where
  base : Semigroup.NonemptyFinset (ℕ+ → S)
  chain : Fin (((H base).card + 1 : ℕ+) : ℕ) → Semigroup.NonemptyFinset (ℕ+ → S)
  chain_zero : chain ⟨0, ((H base).card + 1).pos⟩ = base
  chain_strict : StrictMono chain

private noncomputable def phasedTowerTop {S : Type*}
    {H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+}
    (B : PhasedTowerBlock S H) : Semigroup.NonemptyFinset (ℕ+ → S) :=
  B.chain ⟨((H B.base).card + 1 : ℕ+) - 1, Nat.sub_lt ((H B.base).card + 1).pos Nat.one_pos⟩

private noncomputable def buildPhasedTowersStep [Nontrivial S] [DecidableEq (ℕ+ → S)]
    (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+)
    (F : Semigroup.NonemptyFinset (ℕ+ → S))
    (rec : ∀ E : Semigroup.NonemptyFinset (ℕ+ → S),
      (E : Finset (ℕ+ → S)).card < (F : Finset (ℕ+ → S)).card → PhasedTowerBlock S H) :
    PhasedTowerBlock S H :=
  let prevTops : Finset (ℕ+ → S) :=
    (F : Finset (ℕ+ → S)).ssubsets.attach.biUnion fun ⟨E, hE⟩ ↦
      if hne : E.Nonempty then
        ((phasedTowerTop (rec ⟨E, hne⟩ (Finset.card_lt_card (Finset.mem_ssubsets.mp hE))) :
          Semigroup.NonemptyFinset (ℕ+ → S)) : Finset (ℕ+ → S)) else ∅
  let U : Finset (ℕ+ → S) := (F : Finset (ℕ+ → S)) ∪ prevTops
  let hinf : Infinite (ℕ+ → S) := Semigroup.infinite_pnat_fun
  let g₀ := Classical.choose (@Infinite.exists_notMem_finset _ hinf U)
  let base : Semigroup.NonemptyFinset (ℕ+ → S) := ⟨Insert.insert g₀ U, Finset.insert_nonempty _ _⟩
  let hlen : (((H base).card + 1 : ℕ+) : ℕ) = ((H base).card : ℕ) + 1 := by simp [PNat.add_coe]
  let ch := extendChain base ((H base).card : ℕ)
  ⟨base, fun j ↦ ch.val (j.cast hlen),
    by rw [show (⟨0, ((H base).card + 1).pos⟩ : Fin _).cast hlen =
        0 from Fin.ext rfl, ch.property.1],
    fun _ _ hij ↦ ch.property.2 hij⟩

private noncomputable def buildPhasedTowers [Nontrivial S] [DecidableEq (ℕ+ → S)]
    (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+) :
    Semigroup.NonemptyFinset (ℕ+ → S) → PhasedTowerBlock S H :=
  WellFounded.fix (InvImage.wf (fun F : Semigroup.NonemptyFinset (ℕ+ → S) ↦
    (F : Finset (ℕ+ → S)).card) Nat.lt_wfRel.wf) (buildPhasedTowersStep H)

omit [AddCommSemigroup S] in
private theorem subset_buildPhasedTowers_base [Nontrivial S] [DecidableEq (ℕ+ → S)]
    (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+)
    (F : Semigroup.NonemptyFinset (ℕ+ → S)) :
    (F : Finset (ℕ+ → S)) ⊆ ((buildPhasedTowers H F).base : Finset (ℕ+ → S)) := by
  rw [buildPhasedTowers, WellFounded.fix_eq]
  intro x hx; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

omit [AddCommSemigroup S] in
private theorem buildPhasedTowers_top_lt_base [Nontrivial S] [DecidableEq (ℕ+ → S)]
    (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+)
    {E F : Semigroup.NonemptyFinset (ℕ+ → S)}
    (hEF : (E : Finset (ℕ+ → S)) ⊂ (F : Finset (ℕ+ → S))) :
    phasedTowerTop (buildPhasedTowers H E) < (buildPhasedTowers H F).base := by
  conv_rhs => rw [buildPhasedTowers, WellFounded.fix_eq]
  change ((phasedTowerTop (buildPhasedTowers H E) : Semigroup.NonemptyFinset (ℕ+ → S)) :
      Finset (ℕ+ → S)) ⊂
    ((buildPhasedTowersStep H F fun y _ ↦ buildPhasedTowers H y).base : Finset (ℕ+ → S))
  dsimp only [buildPhasedTowersStep]
  set prevTops : Finset (ℕ+ → S) :=
    (F : Finset (ℕ+ → S)).ssubsets.attach.biUnion fun ⟨E', hE'⟩ ↦
      if hne : E'.Nonempty then
        ((phasedTowerTop (buildPhasedTowers H ⟨E', hne⟩) : Semigroup.NonemptyFinset (ℕ+ → S)) :
          Finset (ℕ+ → S)) else ∅
  set U : Finset (ℕ+ → S) := (F : Finset (ℕ+ → S)) ∪ prevTops
  have hinf : Infinite (ℕ+ → S) := Semigroup.infinite_pnat_fun
  have hg₀ := Classical.choose_spec (@Infinite.exists_notMem_finset _ hinf U)
  have hsubU : ((phasedTowerTop (buildPhasedTowers H E) : Semigroup.NonemptyFinset (ℕ+ → S)) :
      Finset (ℕ+ → S)) ⊆ U := fun x hx ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨⟨(E : Finset (ℕ+ → S)), Finset.mem_ssubsets.mpr hEF⟩,
      Finset.mem_attach _ _, by dsimp only; rw [dite_eq_left E.nonempty]; exact hx⟩)
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hsubU.trans (Finset.subset_insert _ _), fun heq ↦ hg₀ (hsubU ?_)⟩
  rw [heq]; exact Finset.mem_insert_self _ _

private theorem phasedTowerBlock_eval
    (α : Semigroup.NonemptyFinset (ℕ+ → S) → S)
    (H : Semigroup.NonemptyFinset (ℕ+ → S) → Semigroup.NonemptyFinset ℕ+)
    (B : PhasedTowerBlock S H) (h0 : ℕ+ → Multiplicative S)
    (hh0 : (fun n ↦ (h0 n).toAdd) ∈ (B.base : Finset (ℕ+ → S))) :
    let r : ℕ+ := (H B.base).card
    let hlen : ((r + 1 : ℕ+) : ℕ) = (r : ℕ) + 1 := by simp [PNat.add_coe]
    let g₀ := Classical.choose B.base.nonempty
    let f' : Fin ((r + 1 : ℕ+) : ℕ) → (ℕ+ → S) := fun j ↦
      if (j : ℕ) = 0 then (fun n ↦ (h0 n).toAdd) else g₀
    let αF : Fin ((r : ℕ) + 1) → Multiplicative S := fun i ↦
      if (i : ℕ) = 0 then Multiplicative.ofAdd (α B.base) else Multiplicative.ofAdd
        (α (B.chain (i.cast hlen.symm)) + (H (B.chain (i.cast hlen.symm))).sum g₀)
    (∀ j, f' j ∈ (B.chain j : Finset (ℕ+ → S))) ∧
    finSum (r + 1) (fun j ↦ α (B.chain j) + (H (B.chain j)).sum (f' j)) =
      (Semigroup.combinatorialWord r αF (H B.base).toIncreasingTuple h0).toAdd := by
  intro r hlen g₀ f' αF; refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj : (j : ℕ) = 0
    · have hj0 : j = ⟨0, (r + 1).pos⟩ := Fin.ext hj
      simp only [f', ite_true, hj]; rw [hj0, B.chain_zero]; exact hh0
    · have hsub : (B.base : Finset (ℕ+ → S)) ⊂ (B.chain j : Finset (ℕ+ → S)) := calc
        (B.base : Finset (ℕ+ → S)) = (B.chain ⟨0, (r + 1).pos⟩ : Finset (ℕ+ → S)) :=
          congrArg _ B.chain_zero.symm
        _ ⊂ (B.chain j : Finset (ℕ+ → S)) :=
          B.chain_strict (Fin.pos_of_ne_zero (Fin.ext_iff.not.mpr hj))
      simp only [f', ite_false, hj]; exact hsub.subset (Classical.choose_spec B.base.nonempty)
  · rw [Semigroup.toAdd_combinatorialWord,
      Semigroup.NonemptyFinset.toNonemptyFinset_toIncreasingTuple, finSum_succ, finSum_succ]
    have h0' : (Fin.cast hlen.symm (0 : Fin ((r : ℕ) + 1)) : ℕ) = 0 := rfl
    have h0L : B.chain (Fin.cast hlen.symm 0) = B.base := by
      have hcz : Fin.cast hlen.symm (0 : Fin ((r : ℕ) + 1)) = ⟨0, (r + 1).pos⟩ := Fin.ext rfl
      rw [hcz, B.chain_zero]
    have h0R : αF ((Fin.cast hlen.symm 0).cast hlen) = Multiplicative.ofAdd (α B.base) := by
      simp [αF]
    have htail : (fun i : Fin (r : ℕ) ↦ α (B.chain (Fin.cast hlen.symm i.succ)) +
        (H (B.chain (Fin.cast hlen.symm i.succ))).sum (f' (Fin.cast hlen.symm i.succ))) =
        (fun i : Fin (r : ℕ) ↦ (αF ((Fin.cast hlen.symm i.succ).cast hlen)).toAdd) :=
      funext fun i ↦ by
        have hs : (Fin.cast hlen.symm i.succ : ℕ) ≠ 0 := by simp
        have hs' : ((Fin.cast hlen.symm i.succ).cast hlen : ℕ) ≠ 0 := by simp
        simp only [f', αF, ite_false, hs, hs']; rfl
    rw [h0L, htail, h0R, toAdd_ofAdd]; simp only [f', ite_true, h0']; ac_rfl

private theorem strictMono_append_fin {α : Type*} [Preorder α] {n₁ n₂ : ℕ+}
    {g₁ : Fin (n₁ : ℕ) → α} {g₂ : Fin (n₂ : ℕ) → α} (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂)
    (hlink : g₁ ⟨(n₁ : ℕ) - 1, Nat.sub_lt n₁.pos Nat.one_pos⟩ < g₂ ⟨0, n₂.pos⟩) :
    StrictMono (Fin.append g₁ g₂ ∘ Fin.cast (PNat.add_coe n₁ n₂)) := by
  intro i j hij
  change Fin.append g₁ g₂ (i.cast (PNat.add_coe n₁ n₂)) <
    Fin.append g₁ g₂ (j.cast (PNat.add_coe n₁ n₂))
  have hilt := i.isLt.trans_eq (PNat.add_coe n₁ n₂)
  have hjlt := j.isLt.trans_eq (PNat.add_coe n₁ n₂)
  have hij' : (i : ℕ) < (j : ℕ) := hij
  by_cases hi : (i : ℕ) < (n₁ : ℕ) <;> by_cases hj : (j : ℕ) < (n₁ : ℕ)
  · rw [show i.cast (PNat.add_coe n₁ n₂) = Fin.castAdd (n₂ : ℕ) ⟨i, hi⟩ from Fin.ext rfl,
      show j.cast (PNat.add_coe n₁ n₂) = Fin.castAdd (n₂ : ℕ) ⟨j, hj⟩ from Fin.ext rfl,
      Fin.append_left, Fin.append_left]; exact hg₁ hij'
  · rw [show i.cast (PNat.add_coe n₁ n₂) = Fin.castAdd (n₂ : ℕ) ⟨i, hi⟩ from Fin.ext rfl,
      show j.cast (PNat.add_coe n₁ n₂) = Fin.natAdd (n₁ : ℕ) ⟨(j : ℕ) - (n₁ : ℕ), by omega⟩ from
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega),
      Fin.append_left, Fin.append_right]
    exact (hg₁.monotone (Nat.le_pred_of_lt hi)).trans_lt
      (hlink.trans_le (hg₂.monotone (Nat.zero_le _)))
  · exfalso; omega
  · rw [show i.cast (PNat.add_coe n₁ n₂) = Fin.natAdd (n₁ : ℕ) ⟨(i : ℕ) - (n₁ : ℕ), by omega⟩ from
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega),
      show j.cast (PNat.add_coe n₁ n₂) = Fin.natAdd (n₁ : ℕ) ⟨(j : ℕ) - (n₁ : ℕ), by omega⟩ from
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega),
      Fin.append_right, Fin.append_right]
    exact hg₂ (Fin.lt_def.mpr (by dsimp; omega))

omit [AddCommSemigroup S] in
private theorem finSum_append_eq {M : Type*} [AddSemigroup M] {n₁ n₂ : ℕ+}
    (g₁ : Fin (n₁ : ℕ) → M) (g₂ : Fin (n₂ : ℕ) → M) :
    finSum (n₁ + n₂) (Fin.append g₁ g₂ ∘ Fin.cast (PNat.add_coe n₁ n₂)) =
      finSum n₁ g₁ + finSum n₂ g₂ := by
  rw [finSum_append]
  have h1 : (fun i : Fin (n₁ : ℕ) ↦ (Fin.append g₁ g₂ ∘ Fin.cast (PNat.add_coe n₁ n₂))
      ((Fin.castAdd (n₂ : ℕ) i).cast (PNat.add_coe n₁ n₂).symm)) = g₁ :=
    funext fun i ↦ by
      rw [Function.comp_apply, show (Fin.cast (PNat.add_coe n₁ n₂)
        ((Fin.castAdd (n₂ : ℕ) i).cast (PNat.add_coe n₁ n₂).symm)) = Fin.castAdd (n₂ : ℕ) i from
        Fin.ext rfl, Fin.append_left]
  have h2 : (fun j : Fin (n₂ : ℕ) ↦ (Fin.append g₁ g₂ ∘ Fin.cast (PNat.add_coe n₁ n₂))
      ((Fin.natAdd (n₁ : ℕ) j).cast (PNat.add_coe n₁ n₂).symm)) = g₂ :=
    funext fun j ↦ by
      rw [Function.comp_apply, show (Fin.cast (PNat.add_coe n₁ n₂)
        ((Fin.natAdd (n₁ : ℕ) j).cast (PNat.add_coe n₁ n₂).symm)) = Fin.natAdd (n₁ : ℕ) j from
        Fin.ext rfl, Fin.append_right]
  rw [h1, h2]

private theorem isCommCSet_to_isCSet_nontrivial [Nontrivial S] {A : Set S}
    (hA : IsCommCSet A) :
    Semigroup.IsCSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S)) := by
  classical
  obtain ⟨α, H, hord, hsum⟩ := isCommCSet_iff.mp hA
  let toAddF := fun F : Semigroup.NonemptyFinset (ℕ+ → Multiplicative S) ↦
    F.image (fun f n ↦ (f n).toAdd)
  have htoAdd_ssub : ∀ F G : Semigroup.NonemptyFinset (ℕ+ → Multiplicative S),
      (F : Finset (ℕ+ → Multiplicative S)) ⊂ (G : Finset (ℕ+ → Multiplicative S)) →
        (toAddF F : Finset (ℕ+ → S)) ⊂ (toAddF G : Finset (ℕ+ → S)) :=
    fun _ _ hFG ↦ Semigroup.NonemptyFinset.ssubset_image_of_injective
      (fun _ _ h ↦ funext fun n ↦ Multiplicative.ext (congrFun h n)) hFG
  let tow := buildPhasedTowers H
  let m := fun F : Semigroup.NonemptyFinset (ℕ+ → Multiplicative S) ↦ (H (tow (toAddF F)).base).card
  let τ := fun F : Semigroup.NonemptyFinset (ℕ+ → Multiplicative S) ↦
    (H (tow (toAddF F)).base).toIncreasingTuple
  let α' : ∀ F : Semigroup.NonemptyFinset (ℕ+ → Multiplicative S),
      Fin ((m F : ℕ) + 1) → Multiplicative S := fun F i ↦
    let B := tow (toAddF F)
    let hlen : ((m F + 1 : ℕ+) : ℕ) = (m F : ℕ) + 1 := by simp [PNat.add_coe]
    if (i : ℕ) = 0 then Multiplicative.ofAdd (α B.base)
    else Multiplicative.ofAdd (α (B.chain (i.cast hlen.symm)) +
      (H (B.chain (i.cast hlen.symm))).sum (Classical.choose B.base.nonempty))
  refine Semigroup.isCSet_iff.mpr ⟨m, α', τ, ?_, ?_⟩
  · intro F G hFG
    have hlt1 : (tow (toAddF F)).base < phasedTowerTop (tow (toAddF F)) := by
      have hlt : (⟨0, ((H (tow (toAddF F)).base).card + 1).pos⟩ :
          Fin (((H (tow (toAddF F)).base).card + 1 : ℕ+) : ℕ)) <
          ⟨((H (tow (toAddF F)).base).card + 1 : ℕ+) - 1,
            Nat.sub_lt ((H (tow (toAddF F)).base).card + 1).pos Nat.one_pos⟩ := by
        simp only [PNat.add_coe, PNat.one_coe]; exact (H (tow (toAddF F)).base).card.pos
      calc (tow (toAddF F)).base = (tow (toAddF F)).chain ⟨0, _⟩ :=
            (tow (toAddF F)).chain_zero.symm
        _ < phasedTowerTop (tow (toAddF F)) := (tow (toAddF F)).chain_strict hlt
    simpa [τ] using hord _ _ (hlt1.trans (buildPhasedTowers_top_lt_base H (htoAdd_ssub F G hFG)))
  · intro k G hG f hf
    have hchain : ∀ (k : ℕ+) (G : Fin (k : ℕ) → Semigroup.NonemptyFinset (ℕ+ → Multiplicative S)),
        StrictMono (fun i ↦ (G i : Finset (ℕ+ → Multiplicative S))) →
        ∀ f : Fin (k : ℕ) → (ℕ+ → Multiplicative S),
          (∀ i, f i ∈ (G i : Finset (ℕ+ → Multiplicative S))) →
          ∃ (N : ℕ+) (G' : Fin (N : ℕ) → Semigroup.NonemptyFinset (ℕ+ → S))
            (f' : Fin (N : ℕ) → (ℕ+ → S)),
            StrictMono G' ∧ (∀ j, f' j ∈ (G' j : Finset (ℕ+ → S))) ∧
            G' ⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩ =
              phasedTowerTop (tow (toAddF (G ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩))) ∧
            finSum N (fun j ↦ α (G' j) + (H (G' j)).sum (f' j)) =
              (Semigroup.finProd k (fun i ↦
                Semigroup.combinatorialWord (m (G i)) (α' (G i)) (τ (G i)) (f i))).toAdd := by
      intro k; induction k using PNat.recOn with
      | one =>
        intro G _ f hf; set B := tow (toAddF (G 0))
        obtain ⟨hf', hval⟩ := phasedTowerBlock_eval α H B (f 0)
          (subset_buildPhasedTowers_base H _ (Finset.mem_image_of_mem _ (hf 0)))
        refine ⟨(H B.base).card + 1, B.chain,
          fun j ↦ if (j : ℕ) = 0 then (fun n ↦ (f 0 n).toAdd) else Classical.choose B.base.nonempty,
          fun _ _ hij ↦ B.chain_strict hij, hf', ?_, ?_⟩
        · have h0 : (⟨((1 : ℕ+) : ℕ) - 1, Nat.sub_lt (1 : ℕ+).pos Nat.one_pos⟩ :
              Fin ((1 : ℕ+) : ℕ)) = 0 := Fin.ext (by simp)
          rw [h0]; rfl
        · rw [hval, Semigroup.finProd_one]; rfl
      | succ k ih =>
        intro G hG f hf
        have hlen : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := by simp [PNat.add_coe]
        let G₁ := fun i : Fin (k : ℕ) ↦ G (Fin.cast hlen.symm i.castSucc)
        let f₁ := fun i : Fin (k : ℕ) ↦ f (Fin.cast hlen.symm i.castSucc)
        obtain ⟨N₁, G₁', f₁', hG₁', hf₁', htop₁, hval₁⟩ := ih G₁
          (fun _ _ hij ↦ hG (Fin.castSucc_lt_castSucc_iff.mpr hij)) f₁ (fun i ↦ hf _)
        let Glast := G (Fin.cast hlen.symm (Fin.last (k : ℕ)))
        let flast := f (Fin.cast hlen.symm (Fin.last (k : ℕ)))
        set B := tow (toAddF Glast)
        obtain ⟨hf₂', hval₂⟩ := phasedTowerBlock_eval α H B flast
          (subset_buildPhasedTowers_base H _ (Finset.mem_image_of_mem _ (hf _)))
        let N₂ : ℕ+ := (H B.base).card + 1
        let f₂' : Fin (N₂ : ℕ) → (ℕ+ → S) := fun j ↦
          if (j : ℕ) = 0 then (fun n ↦ (flast n).toAdd) else Classical.choose B.base.nonempty
        let G' := Fin.append G₁' B.chain ∘ Fin.cast (PNat.add_coe N₁ N₂)
        let f' := Fin.append f₁' f₂' ∘ Fin.cast (PNat.add_coe N₁ N₂)
        have hlink : G₁' ⟨(N₁ : ℕ) - 1, Nat.sub_lt N₁.pos Nat.one_pos⟩ < B.chain ⟨0, N₂.pos⟩ := by
          rw [htop₁, B.chain_zero]; refine buildPhasedTowers_top_lt_base H (htoAdd_ssub _ _ (hG ?_))
          change _ < ((Fin.cast hlen.symm (Fin.last (k : ℕ)) : Fin ((k + 1 : ℕ+) : ℕ)) : ℕ)
          simp [Nat.sub_lt k.pos Nat.one_pos]
        refine ⟨N₁ + N₂, G', f', strictMono_append_fin hG₁' B.chain_strict hlink, fun j ↦ ?_,
          ?_, ?_⟩
        · dsimp only [G', f', Function.comp_apply]
          cases j.cast (PNat.add_coe N₁ N₂) using Fin.addCases with
          | left j₁ => rw [Fin.append_left, Fin.append_left]; exact hf₁' j₁
          | right j₂ => rw [Fin.append_right, Fin.append_right]; exact hf₂' j₂
        · have hL : (⟨((N₁ + N₂ : ℕ+) : ℕ) - 1, Nat.sub_lt (N₁ + N₂).pos Nat.one_pos⟩ :
              Fin ((N₁ + N₂ : ℕ+) : ℕ)).cast (PNat.add_coe N₁ N₂) =
              Fin.natAdd (N₁ : ℕ) ⟨(N₂ : ℕ) - 1, Nat.sub_lt N₂.pos Nat.one_pos⟩ := by
            apply Fin.ext; simp only [Fin.val_cast, Fin.val_natAdd]; rw [PNat.add_coe]
            have := N₂.pos; omega
          have hkL : (⟨((k + 1 : ℕ+) : ℕ) - 1, Nat.sub_lt (k + 1).pos Nat.one_pos⟩ :
              Fin ((k + 1 : ℕ+) : ℕ)) = Fin.cast hlen.symm (Fin.last (k : ℕ)) :=
            Fin.ext (by simp [hlen])
          dsimp only [G', Function.comp_apply]; rw [hL, Fin.append_right, hkL]; rfl
        · have hfun : (fun j : Fin ((N₁ + N₂ : ℕ+) : ℕ) ↦ α (G' j) + (H (G' j)).sum (f' j)) =
              Fin.append (fun i ↦ α (G₁' i) + (H (G₁' i)).sum (f₁' i))
                (fun j ↦ α (B.chain j) + (H (B.chain j)).sum (f₂' j)) ∘
                Fin.cast (PNat.add_coe N₁ N₂) := funext fun j ↦ by
            dsimp only [G', f', Function.comp_apply]
            cases j.cast (PNat.add_coe N₁ N₂) using Fin.addCases with
            | left i => rw [Fin.append_left, Fin.append_left, Fin.append_left]
            | right i => rw [Fin.append_right, Fin.append_right, Fin.append_right]
          rw [hfun, finSum_append_eq, hval₁, hval₂, Semigroup.finProd_castSucc, toAdd_mul]
    obtain ⟨N, G', f', hG', hf', _, hval⟩ := hchain k G hG f hf
    change (Semigroup.finProd k (fun i ↦
      Semigroup.combinatorialWord (m (G i)) (α' (G i)) (τ (G i)) (f i))).toAdd ∈ A
    rw [← hval]; exact hsum N G' (fun _ _ hij ↦ hG' hij) f' hf'

/-- In any additive commutative semigroup `S`, `AddSemigroup.IsCommCSet A` holds if and only if
`Multiplicative.toAdd ⁻¹' A` is a combinatorial $C$ set (`Semigroup.IsCSet`) in
`Multiplicative S`. -/
theorem isCommCSet_iff_isCSet {A : Set S} :
    IsCommCSet A ↔ Semigroup.IsCSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S)) := by
  classical
  constructor
  · intro hA
    rcases subsingleton_or_nontrivial S with hsub | hnt
    · by_cases hne : Nonempty S
      · obtain ⟨x₀⟩ := hne; have : Nonempty S := ⟨x₀⟩
        have hx₀ : x₀ ∈ A := by obtain ⟨y, hy⟩ := hA.nonempty; rwa [Subsingleton.elim x₀ y]
        refine Semigroup.isCSet_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ Multiplicative.ofAdd x₀,
          fun _ ↦ Semigroup.IncreasingTuple.singleton 1, fun F G hFG ↦ ?_, fun k _ _ _ _ ↦ ?_⟩
        · exfalso; obtain ⟨f, hf⟩ := F.nonempty; obtain ⟨g, hg⟩ := G.nonempty
          refine hFG.ne (Finset.ext fun h ↦ ?_)
          have h1 : h = f := Subsingleton.elim _ _; have h2 : h = g := Subsingleton.elim _ _
          exact ⟨fun _ ↦ h2 ▸ hg, fun _ ↦ h1 ▸ hf⟩
        · rw [Set.mem_preimage, Subsingleton.elim (Multiplicative.toAdd (Semigroup.finProd k _)) x₀]
          exact hx₀
      · have hE : ∀ F : Semigroup.NonemptyFinset (ℕ+ → Multiplicative S), False :=
          fun F ↦ hne ⟨(Classical.choose F.nonempty 1).toAdd⟩
        exact Semigroup.isCSet_iff.mpr ⟨fun F ↦ (hE F).elim, fun F ↦ (hE F).elim,
          fun F ↦ (hE F).elim, fun F ↦ (hE F).elim, fun k G ↦ (hE (G ⟨0, k.pos⟩)).elim⟩
    · exact isCommCSet_to_isCSet_nontrivial hA
  · intro hC
    obtain ⟨m, α, τ, hord, hprod⟩ := Semigroup.isCSet_iff.mp hC
    let toMulF := fun F : Semigroup.NonemptyFinset (ℕ+ → S) ↦
      F.image (fun f n ↦ Multiplicative.ofAdd (f n))
    have htoMul_ssub : ∀ F G : Semigroup.NonemptyFinset (ℕ+ → S),
        (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) →
          (toMulF F : Finset (ℕ+ → Multiplicative S)) ⊂
            (toMulF G : Finset (ℕ+ → Multiplicative S)) :=
      fun _ _ hFG ↦ Semigroup.NonemptyFinset.ssubset_image_of_injective
        (g := fun (f : ℕ+ → S) n ↦ Multiplicative.ofAdd (f n))
        (fun _ _ hf ↦ funext fun n ↦ congrArg Multiplicative.toAdd (congrFun hf n)) hFG
    refine isCommCSet_iff.mpr ⟨fun F ↦ finSum (m (toMulF F) + 1) (fun i ↦ (α (toMulF F) (i.cast (by
        simp [PNat.add_coe] : ((m (toMulF F) + 1 : ℕ+) : ℕ) = (m (toMulF F) : ℕ) + 1))).toAdd),
      fun F ↦ (τ (toMulF F)).toNonemptyFinset, fun F G hFG ↦ by
        simpa using hord _ _ (htoMul_ssub F G hFG), fun k G hG f hf ↦ ?_⟩
    have hmem := hprod k (fun i ↦ toMulF (G i)) (fun _ _ hij ↦ htoMul_ssub _ _ (hG hij))
      (fun i n ↦ Multiplicative.ofAdd (f i n)) (fun i ↦ Finset.mem_image_of_mem _ (hf i))
    rw [Set.mem_preimage, Semigroup.toAdd_finProd] at hmem
    have heq : (fun i : Fin (k : ℕ) ↦
        (Semigroup.combinatorialWord (m (toMulF (G i))) (α (toMulF (G i)))
          (τ (toMulF (G i))) (fun n ↦ Multiplicative.ofAdd (f i n))).toAdd) =
        (fun i : Fin (k : ℕ) ↦
          finSum (m (toMulF (G i)) + 1) (fun j ↦ (α (toMulF (G i)) (j.cast (by
            simp [PNat.add_coe] :
              ((m (toMulF (G i)) + 1 : ℕ+) : ℕ) = (m (toMulF (G i)) : ℕ) + 1))).toAdd) +
            (τ (toMulF (G i))).toNonemptyFinset.sum (f i)) := funext fun i ↦ by
      rw [Semigroup.toAdd_combinatorialWord]; rfl
    rwa [← heq]

end CommCSet
end AddSemigroup

/-! ### 2. Concrete `[Nontrivial]` Separation and Non-Vacuity Witnesses -/

section Witnesses

private theorem pnat_finSum_ge {n : ℕ+} (g : Fin (n : ℕ) → ℕ+) :
    (n : ℕ) ≤ ((AddSemigroup.finSum n g : ℕ+) : ℕ) := by
  induction n using PNat.recOn with
  | one => rw [AddSemigroup.finSum_one]; exact (g ⟨0, (1 : ℕ+).pos⟩).pos
  | succ n ih =>
    have hlen : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := by simp [PNat.add_coe]
    have h1 : 1 ≤ (g (Fin.cast hlen.symm 0) : ℕ) := (g (Fin.cast hlen.symm 0)).pos
    have h2 := ih (fun i ↦ g (Fin.cast hlen.symm i.succ))
    have hsum : ((AddSemigroup.finSum n (fun i ↦ g (Fin.cast hlen.symm i.succ)) : ℕ+) : ℕ) +
        (g (Fin.cast hlen.symm 0) : ℕ) = ((AddSemigroup.finSum (n + 1) g : ℕ+) : ℕ) := by
      rw [AddSemigroup.finSum_succ]; exact (add_comm _ _).trans (PNat.add_coe _ _).symm
    calc ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := hlen
      _ ≤ ((AddSemigroup.finSum n (fun i ↦ g (Fin.cast hlen.symm i.succ)) : ℕ+) : ℕ) +
            (g (Fin.cast hlen.symm 0) : ℕ) := by omega
      _ = ((AddSemigroup.finSum (n + 1) g : ℕ+) : ℕ) := hsum

private theorem pnat_combinatorialWord_ge (m : ℕ+)
    (a : Fin ((m : ℕ) + 1) → Multiplicative ℕ+) (t : Semigroup.IncreasingTuple m)
    (f : ℕ+ → Multiplicative ℕ+) :
    2 * (m : ℕ) + 1 ≤ ((Semigroup.combinatorialWord m a t f).toAdd : ℕ) := by
  rw [Semigroup.toAdd_combinatorialWord, PNat.add_coe]
  have hlen : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 := by simp [PNat.add_coe]
  have h1 := pnat_finSum_ge (n := m + 1) (fun i ↦ (a (i.cast hlen)).toAdd)
  have h2 : (m : ℕ) ≤ ((t.toNonemptyFinset.sum (fun x ↦ (f x).toAdd) : ℕ+) : ℕ) := by
    rw [← AddSemigroup.finSum_increasingTuple t (fun x ↦ (f x).toAdd)]; exact pnat_finSum_ge _
  have hge : (m : ℕ) + 1 ≤ ((m + 1 : ℕ+) : ℕ) := le_of_eq hlen.symm
  omega

/-- The universe `Set.univ : Set ℕ+` is a combinatorial $C$ set under multiplication. -/
theorem Semigroup.isCSet_univ_pnat_mul : Semigroup.IsCSet (Set.univ : Set ℕ+) :=
  Semigroup.isCSet_univ

/-- The universe `Set.univ : Set ℕ+` satisfies `AddSemigroup.IsCommCSet` under addition. -/
theorem AddSemigroup.isCommCSet_univ_pnat : AddSemigroup.IsCommCSet (Set.univ : Set ℕ+) :=
  AddSemigroup.isCommCSet_univ

/-- In `(ℕ+, +)`, the proper subset `{ x : Multiplicative ℕ+ | 3 ≤ (x.toAdd : ℕ) }` is a
combinatorial $C$ set. -/
theorem Semigroup.isCSet_Ici_three_pnat_add :
    Semigroup.IsCSet { x : Multiplicative ℕ+ | 3 ≤ (x.toAdd : ℕ) } := by
  classical
  refine Semigroup.isCSet_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ Multiplicative.ofAdd 1,
    fun F ↦ Semigroup.IncreasingTuple.singleton F.card, fun _ _ hFG ↦ Finset.card_lt_card hFG,
    fun k G _ f _ ↦ ?_⟩
  change 3 ≤ ((Semigroup.finProd k (fun i ↦
    Semigroup.combinatorialWord 1 (fun _ ↦ Multiplicative.ofAdd 1)
      (Semigroup.IncreasingTuple.singleton (G i).card) (f i))).toAdd : ℕ)
  rw [Semigroup.toAdd_finProd]
  cases k using PNat.recOn with
  | one =>
    rw [AddSemigroup.finSum_one]
    exact pnat_combinatorialWord_ge 1 (fun _ ↦ Multiplicative.ofAdd 1)
      (Semigroup.IncreasingTuple.singleton (G ⟨0, (1 : ℕ+).pos⟩).card) (f ⟨0, (1 : ℕ+).pos⟩)
  | succ k =>
    rw [AddSemigroup.finSum_succ, PNat.add_coe]
    have hlen : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := by simp [PNat.add_coe]
    have h0 := pnat_combinatorialWord_ge 1 (fun _ ↦ Multiplicative.ofAdd 1)
      (Semigroup.IncreasingTuple.singleton (G (Fin.cast hlen.symm 0)).card)
      (f (Fin.cast hlen.symm 0))
    have hc : ((1 : ℕ+) : ℕ) = 1 := PNat.one_coe
    have htail : 1 ≤ ((AddSemigroup.finSum k (fun i ↦ (Semigroup.combinatorialWord 1
        (fun _ ↦ Multiplicative.ofAdd 1)
        (Semigroup.IncreasingTuple.singleton (G (Fin.cast hlen.symm i.succ)).card)
        (f (Fin.cast hlen.symm i.succ))).toAdd) : ℕ+) : ℕ) := PNat.pos _
    omega

/-- In `(ℕ+, +)`, the singleton `{1}` is not a combinatorial $J$ set (and hence not a $C$ set). -/
theorem Semigroup.not_isJSet_singleton_one_pnat_add :
    ¬ Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' ({1} : Set ℕ+) : Set (Multiplicative ℕ+)) := by
  intro hJ
  obtain ⟨m, a, t, h⟩ := Semigroup.isJSet_iff.mp hJ (Semigroup.NonemptyFinset.singleton
    (fun _ : ℕ+ ↦ Multiplicative.ofAdd (1 : ℕ+)))
  have heq :
      (Semigroup.combinatorialWord m a t (fun _ ↦ Multiplicative.ofAdd (1 : ℕ+))).toAdd = 1 :=
    h _ (Finset.mem_singleton_self _)
  have hge := pnat_combinatorialWord_ge m a t (fun _ ↦ Multiplicative.ofAdd (1 : ℕ+))
  have hm : 1 ≤ (m : ℕ) := m.pos
  rw [heq, PNat.one_coe] at hge; omega

/-- In `(ℕ+, +)`, the singleton `{1}` does not satisfy `AddSemigroup.IsCommCSet`. -/
theorem AddSemigroup.not_isCommCSet_singleton_one_pnat :
    ¬ AddSemigroup.IsCommCSet ({1} : Set ℕ+) := by
  rw [AddSemigroup.isCommCSet_iff_isCSet]
  exact fun h ↦ Semigroup.not_isJSet_singleton_one_pnat_add h.isJSet

/-- In `(ℕ, *)`, the singleton `{0}` is a combinatorial $C$ set. -/
theorem Semigroup.isCSet_singleton_zero_nat_mul : Semigroup.IsCSet ({0} : Set ℕ) := by
  refine Semigroup.isCSet_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ 0,
    fun F ↦ Semigroup.IncreasingTuple.singleton F.card,
    fun _ _ hFG ↦ Finset.card_lt_card hFG, fun k G _ f _ ↦ ?_⟩
  have hzero : ∀ i : Fin (k : ℕ), Semigroup.combinatorialWord 1 (fun _ ↦ (0 : ℕ))
      (Semigroup.IncreasingTuple.singleton (G i).card) (f i) = 0 := fun i ↦ by
    simp only [Semigroup.combinatorialWord_def, Semigroup.finProd_one, mul_zero, zero_mul]
  cases k using PNat.recOn with
  | one => simp only [Semigroup.finProd_one, hzero]; rfl
  | succ k => rw [Semigroup.finProd_succ, hzero]; simp

/-- In `(ℕ, *)`, the singleton `{1}` is not a combinatorial $J$ set. -/
theorem Semigroup.not_isJSet_singleton_one_nat_mul : ¬ Semigroup.IsJSet ({1} : Set ℕ) := by
  intro hJ
  obtain ⟨m, a, t, h⟩ := Semigroup.isJSet_iff.mp hJ
    (Semigroup.NonemptyFinset.singleton (fun _ : ℕ+ ↦ (0 : ℕ)))
  have hmem : Semigroup.combinatorialWord m a t (fun _ ↦ (0 : ℕ)) ∈ ({1} : Set ℕ) :=
    h _ (Finset.mem_singleton_self _)
  have hzero : Semigroup.combinatorialWord m a t (fun _ ↦ (0 : ℕ)) = 0 := by
    rw [Semigroup.combinatorialWord_def]
    cases m using PNat.recOn with
    | one => simp only [Semigroup.finProd_one, mul_zero, zero_mul]
    | succ n => rw [Semigroup.finProd_succ]; simp
  rw [hzero] at hmem; simp at hmem

end Witnesses

end
