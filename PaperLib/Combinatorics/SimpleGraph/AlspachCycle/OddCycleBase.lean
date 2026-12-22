module

public import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.ZigZagOrbit
public import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Rosa Cyclic Starters, Halving Shifts, and Difference-Pool Lifting

This module establishes the shared constructions for odd-cycle decompositions in the base range
`3 ≤ m < n < 3 * m`: Rosa's cyclic starter decomposition of `K_{2m+1}`, the halving-shift
disjointness lemma, the three zero-sum odd base difference sequences, balanced representatives
modulo an odd integer, and the difference-pool lifting criterion reducing `K_{2bs+1}` to modular
pool lifts.

## Main definitions

* `PaperLib.SimpleGraph.oddBaseSign`, `PaperLib.SimpleGraph.oddBaseSeqA`,
  `PaperLib.SimpleGraph.oddBaseSeqB`, `PaperLib.SimpleGraph.oddBaseSeqC`: alternating sign pattern
  and the three zero-sum base difference sequences for odd lengths `a ≥ 3`.
* `PaperLib.SimpleGraph.halvingShiftF`, `PaperLib.SimpleGraph.halvingShiftG`,
  `PaperLib.SimpleGraph.halvingShiftC`: the halving-shift sequences and constant offset on
  `{0, ..., p - 1}`.
* `PaperLib.SimpleGraph.balRep`: balanced integer representative in `[-(b / 2), b / 2]` of a class
  in `ZMod b`.

## Main results

* `PaperLib.SimpleGraph.odd_cycle_decomp_two_mul_add_one`: Rosa's cyclic `C_m`-decomposition of
  `completeGraph V` when `Fintype.card V = 2 * m + 1` and `m ≥ 3` is odd.
* `PaperLib.SimpleGraph.halvingShift_sum`, `PaperLib.SimpleGraph.halvingShift_disjoint`:
  sum identity and disjointness of the halving-shift sequences in `{0, ..., 2 * p}`.
* `PaperLib.SimpleGraph.odd_cycle_decomp_completeGraph_of_pool_lifts`: reduces a `C_{ab}`-cycle
  decomposition of `completeGraph (Option (ZMod (2 * h)))` to `p` disjoint zero-sum base lifts
  whose net period shifts are units modulo `b`.

## References

* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory
  Ser. B **81** (2001), no. 1, 77–99.
* A. Rosa, *On cyclic decompositions of the complete graph into `(4m + 2)`-gons*, Mat.-Fyz.
  Časopis Sloven. Akad. Vied **16** (1966), 349–353.
* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Edge-Counting Cycle Decomposition Criterion -/

private lemma hasHDecomposition_cycleGraph_of_cover_card {ι V : Type*} [Fintype ι]
    {G : SimpleGraph V} [Fintype G.edgeSet] {m : ℕ} (hm : 3 ≤ m)
    (φ : ι → ZMod m ↪ V)
    (hadj : ∀ (i : ι) (r : ZMod m), G.Adj (φ i r) (φ i (r + 1)))
    (hcov : ∀ ⦃u v : V⦄, G.Adj u v →
      ∃ (i : ι) (r : ZMod m), s(u, v) = s(φ i r, φ i (r + 1)))
    (hcard : Fintype.card ι * m ≤ G.edgeFinset.card) :
    G.HasHDecomposition (cycleGraph m) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let E : ι → Finset (Sym2 V) := fun i ↦
    Finset.univ.image fun r : ZMod m ↦ s(φ i r, φ i (r + 1))
  have hE_le : ∀ i, (E i).card ≤ m := fun i ↦
    Finset.card_image_le.trans (by simp [ZMod.card])
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion E := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at he; obtain ⟨i, r, hr⟩ := hcov he
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr.symm⟩⟩
  have hsum_le : (Finset.univ : Finset ι).sum (fun i ↦ (E i).card) ≤ Fintype.card ι * m :=
    (Finset.sum_le_sum fun i _ ↦ hE_le i).trans (by simp)
  have hbi_eq : (Finset.univ.biUnion E).card =
      (Finset.univ : Finset ι).sum (fun i ↦ (E i).card) :=
    le_antisymm Finset.card_biUnion_le
      (hsum_le.trans (hcard.trans (Finset.card_le_card hsub)))
  apply hasHDecomposition_cycleGraph_of_embeddings hm φ hadj _ hcov
  intro i j hij r s hrs
  have hmem_i : s(φ i r, φ i (r + 1)) ∈ E i := Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩
  have hmem_er : s(φ i r, φ i (r + 1)) ∈ (Finset.univ.erase i).biUnion E :=
    Finset.mem_biUnion.2 ⟨j, Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩,
      Finset.mem_image.2 ⟨s, Finset.mem_univ s, hrs.symm⟩⟩
  have hsplit : Finset.univ.biUnion E = E i ∪ (Finset.univ.erase i).biUnion E := by
    rw [← Finset.biUnion_insert, Finset.insert_erase (Finset.mem_univ i)]
  have hinter_pos : 0 < (E i ∩ (Finset.univ.erase i).biUnion E).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_inter.2 ⟨hmem_i, hmem_er⟩⟩
  have hcard_lt : (Finset.univ.biUnion E).card <
      (E i).card + ((Finset.univ.erase i).biUnion E).card := by
    rw [hsplit]
    have := Finset.card_union_add_card_inter (E i) ((Finset.univ.erase i).biUnion E); omega
  have hsum_split : (Finset.univ : Finset ι).sum (fun k ↦ (E k).card) =
      (E i).card + (Finset.univ.erase i).sum (fun k ↦ (E k).card) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hle_er : ((Finset.univ.erase i).biUnion E).card ≤
      (Finset.univ.erase i).sum (fun k ↦ (E k).card) := Finset.card_biUnion_le
  omega

private lemma local_zmod_decomp_half {h : ℕ} (hh : 1 ≤ h) (z : ZMod (2 * h)) :
    ∃ j : Fin h, z = (j.val : ZMod (2 * h)) ∨ z = (h : ZMod (2 * h)) + (j.val : ZMod (2 * h)) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  by_cases hlt : z.val < h
  · exact ⟨⟨z.val, hlt⟩, Or.inl (ZMod.natCast_zmod_val z).symm⟩
  · refine ⟨⟨z.val - h, by have := z.val_lt; omega⟩, Or.inr ?_⟩
    rw [← Nat.cast_add, show h + (z.val - h) = z.val by omega, ZMod.natCast_zmod_val]

private lemma local_zmod_val_add_one {N : ℕ} (hN : 2 ≤ N) (r : ZMod N) :
    (r + 1).val = if r.val + 1 < N then r.val + 1 else 0 := by
  have : NeZero N := ⟨by omega⟩; have : Fact (1 < N) := ⟨by omega⟩
  have hlt : r.val < N := r.val_lt
  rw [ZMod.val_add, ZMod.val_one]
  split_ifs with hlt2
  · exact Nat.mod_eq_of_lt hlt2
  · rw [show r.val + 1 = N by omega, Nat.mod_self]

/-! ### Local Reflected Odd-Cycle Decomposition -/

private def baseReflectedOddGraph (h : ℕ) (T : Set ℕ) : SimpleGraph (Option (ZMod (2 * h))) where
  Adj u v :=
    match u, v with
    | some x, some y => (circulantGraph (2 * h) T).Adj x y ∨
        (x ≠ y ∧ y - x = (h : ZMod (2 * h)))
    | some _, none => True
    | none, some _ => True
    | none, none => False
  symm := ⟨fun u v huv ↦ by
    cases u <;> cases v
    · exact huv
    · exact huv
    · exact huv
    · simp only [circulantGraph_adj] at huv ⊢
      rcases huv with ⟨hne, d, hd, h1⟩ | ⟨hne, h1⟩
      · exact Or.inl ⟨hne.symm, d, hd, h1.symm⟩
      · refine Or.inr ⟨hne.symm, ?_⟩
        have hh0 : (h : ZMod (2 * h)) + (h : ZMod (2 * h)) = 0 := by
          have : ((2 * h : ℕ) : ZMod (2 * h)) = 0 := ZMod.natCast_self (2 * h)
          push_cast at this; linear_combination this
        linear_combination -h1 - hh0⟩
  loopless := ⟨fun u hu ↦ by
    cases u
    · exact hu
    · rcases hu with hu | ⟨hne, _⟩
      · exact (circulantGraph_adj.1 hu).1 rfl
      · exact hne rfl⟩

private lemma baseReflectedOddGraph_card_edges_ge {h ℓ : ℕ} (hh : 2 ≤ h) (hℓ : 1 ≤ ℓ)
    {T : Finset ℕ} (hT_sub : ∀ d ∈ T, 1 ≤ d ∧ d < h) (hT_card : T.card = ℓ - 1)
    [NeZero (2 * h)] [Fintype (baseReflectedOddGraph h (T : Set ℕ)).edgeSet] :
    h * (2 * ℓ + 1) ≤ (baseReflectedOddGraph h (T : Set ℕ)).edgeFinset.card := by
  classical
  set G := baseReflectedOddGraph h (T : Set ℕ)
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option] at hsum
  have hdeg_none : 2 * h ≤ G.degree none := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : Finset.univ.image (Option.some : ZMod (2 * h) → Option (ZMod (2 * h))) ⊆
        G.neighborFinset none := fun u hu ↦ by
      rcases Finset.mem_image.1 hu with ⟨x, _, rfl⟩; rw [mem_neighborFinset]; trivial
    calc 2 * h = (Finset.univ.image (Option.some : ZMod (2 * h) → _)).card := by
          rw [Finset.card_image_of_injective _ (Option.some_injective _),
            Finset.card_univ, ZMod.card]
      _ ≤ (G.neighborFinset none).card := Finset.card_le_card hsub
  have hd_val : ∀ {a b : ℕ}, 1 ≤ a → a < h → 1 ≤ b → b < h →
      ((a : ZMod (2 * h)) = (b : ZMod (2 * h)) → a = b) ∧
      ((a : ZMod (2 * h)) + (b : ZMod (2 * h)) ≠ 0) ∧
      ((a : ZMod (2 * h)) ≠ (h : ZMod (2 * h))) ∧
      ((a : ZMod (2 * h)) ≠ -(h : ZMod (2 * h))) ∧
      ((a : ZMod (2 * h)) ≠ 0) := fun {a b} ha1 ha2 hb1 hb2 ↦ by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
    · have hv := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    · have hs : ((a + b : ℕ) : ZMod (2 * h)) = 0 := by push_cast; exact e
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (a + b) (2 * h)).1 hs); omega
    · have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    · have hs : ((a + h : ℕ) : ZMod (2 * h)) = 0 := by push_cast; linear_combination e
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (a + h) (2 * h)).1 hs); omega
    · have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a (2 * h)).1 e); omega
  have hdeg_some : ∀ x : ZMod (2 * h), 2 * ℓ ≤ G.degree (some x) := fun x ↦ by
    rw [← card_neighborFinset_eq_degree]
    let nb : Fin 2 ⊕ (T × Bool) → Option (ZMod (2 * h)) :=
      Sum.elim (fun c ↦ if c = 0 then none else some (x + (h : ZMod (2 * h))))
        (fun p ↦ if p.2 then some (x + (p.1.val : ZMod (2 * h)))
          else some (x - (p.1.val : ZMod (2 * h))))
    have hnb_inj : Function.Injective nb := by
      intro a b hab
      rcases a with c₁ | ⟨d₁, s₁⟩ <;> rcases b with c₂ | ⟨d₂, s₂⟩
      · fin_cases c₁ <;> fin_cases c₂ <;> simp_all [nb]
      · have ⟨h1, h2⟩ := hT_sub d₂.val d₂.property; have hdv := hd_val h1 h2 h1 h2
        fin_cases c₁
        · cases s₂ <;> simp [nb] at hab
        · cases s₂
          · have hab' : x + (h : ZMod (2 * h)) = x - (d₂.val : ZMod (2 * h)) := by
              simpa [nb] using hab
            exact absurd (by linear_combination hab') hdv.2.2.2.1
          · have hab' : x + (h : ZMod (2 * h)) = x + (d₂.val : ZMod (2 * h)) := by
              simpa [nb] using hab
            exact absurd (by linear_combination -hab') hdv.2.2.1
      · have ⟨h1, h2⟩ := hT_sub d₁.val d₁.property; have hdv := hd_val h1 h2 h1 h2
        fin_cases c₂
        · cases s₁ <;> simp [nb] at hab
        · cases s₁
          · have hab' : x - (d₁.val : ZMod (2 * h)) = x + (h : ZMod (2 * h)) := by
              simpa [nb] using hab
            exact absurd (by linear_combination -hab') hdv.2.2.2.1
          · have hab' : x + (d₁.val : ZMod (2 * h)) = x + (h : ZMod (2 * h)) := by
              simpa [nb] using hab
            exact absurd (by linear_combination hab') hdv.2.2.1
      · have ⟨h1, h2⟩ := hT_sub d₁.val d₁.property; have ⟨h3, h4⟩ := hT_sub d₂.val d₂.property
        have hdv := hd_val h1 h2 h3 h4
        cases s₁ <;> cases s₂ <;> simp only [nb, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hab
        · exact congrArg Sum.inr (Prod.ext (Subtype.ext (hdv.1 (by linear_combination -hab))) rfl)
        · exact absurd (by linear_combination -hab) hdv.2.1
        · exact absurd (by linear_combination hab) hdv.2.1
        · exact congrArg Sum.inr (Prod.ext (Subtype.ext (hdv.1 (by linear_combination hab))) rfl)
    have hnb_sub : Finset.univ.image nb ⊆ G.neighborFinset (some x) := fun u hu ↦ by
      rcases Finset.mem_image.1 hu with ⟨a, _, rfl⟩; rw [mem_neighborFinset]
      rcases a with c | ⟨d, s⟩
      · fin_cases c
        · trivial
        · refine Or.inr ⟨fun e ↦ ?_, by ring⟩
          have hh0 : (h : ZMod (2 * h)) = 0 := by linear_combination -e
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff h (2 * h)).1 hh0); omega
      · have ⟨h1, h2⟩ := hT_sub d.val d.property; have hne0 := (hd_val h1 h2 h1 h2).2.2.2.2
        cases s
        · exact Or.inl (circulantGraph_adj.2
            ⟨fun e ↦ hne0 (by linear_combination e), d.val, d.property, Or.inr (by ring)⟩)
        · exact Or.inl (circulantGraph_adj.2
            ⟨fun e ↦ hne0 (by linear_combination -e), d.val, d.property, Or.inl (by ring)⟩)
    have hcard_nb : (Finset.univ.image nb).card = 2 * ℓ := by
      rw [Finset.card_image_of_injective _ hnb_inj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, hT_card]; omega
    exact hcard_nb ▸ Finset.card_le_card hnb_sub
  have h1 : (2 * h) * (2 * ℓ) ≤ ∑ x : ZMod (2 * h), G.degree (some x) :=
    (by simp [ZMod.card] : (2 * h) * (2 * ℓ) = ∑ _ : ZMod (2 * h), (2 * ℓ)).trans_le
      (Finset.sum_le_sum fun x _ ↦ hdeg_some x)
  have hlin : 2 * (h * (2 * ℓ + 1)) = 2 * h + (2 * h) * (2 * ℓ) := by ring
  have h2le : 2 * (h * (2 * ℓ + 1)) ≤ G.degree none + ∑ x : ZMod (2 * h), G.degree (some x) := by
    omega
  exact (Nat.le_of_mul_le_mul_left (h2le.trans_eq hsum) (by omega)).trans_eq
    (by congr 1; ext e; simp [G])

private lemma baseReflected_odd_decomp {h ℓ : ℕ} (hh : 2 ≤ h) (hℓ : 1 ≤ ℓ)
    {T : Finset ℕ} (hT_sub : ∀ d ∈ T, 1 ≤ d ∧ d < h) (hT_card : T.card = ℓ - 1) :
    (baseReflectedOddGraph h (T : Set ℕ)).HasHDecomposition (cycleGraph (2 * ℓ + 1)) := by
  classical
  have : NeZero (2 * h) := ⟨by omega⟩; have : NeZero (2 * ℓ + 1) := ⟨by omega⟩
  have : Fact (1 < 2 * ℓ + 1) := ⟨by omega⟩; let L := ℓ - 1
  let eT : Fin L ≃o T := T.orderIsoOfFin hT_card
  let t : ℕ → ℕ := fun i ↦ if hi : i < L then (eT ⟨i, hi⟩).val else 0
  have hpos : ∀ i < L, 0 < t i := fun i hi ↦ by
    simp only [t, hi, ↓reduceDIte]; exact (hT_sub _ (eT ⟨i, hi⟩).property).1
  have hlt : ∀ i < L, t i < h := fun i hi ↦ by
    simp only [t, hi, ↓reduceDIte]; exact (hT_sub _ (eT ⟨i, hi⟩).property).2
  have hmono : ∀ i j, i < j → j < L → t i < t j := fun i j hij hj ↦ by
    simp only [t, lt_trans hij hj, hj, ↓reduceDIte]; exact eT.strictMono (Fin.mk_lt_mk.2 hij)
  have ht_mem : ∀ i < L, t i ∈ (T : Set ℕ) := fun i hi ↦ by
    simp only [t, hi, ↓reduceDIte, Finset.mem_coe]; exact (eT ⟨i, hi⟩).property
  have ht_surj : ∀ d ∈ (T : Set ℕ), ∃ i < L, t i = d := fun d hd ↦
    ⟨(eT.symm ⟨d, hd⟩).val, (eT.symm ⟨d, hd⟩).isLt, by
      simp only [t, (eT.symm ⟨d, hd⟩).isLt, ↓reduceDIte, Fin.eta, OrderIso.apply_symm_apply]⟩
  have hv_inj : ∀ r ≤ L, ∀ s ≤ L,
      (zigZagVertex t r : ZMod (2 * h)) = (zigZagVertex t s : ZMod (2 * h)) → r = s :=
    fun r hr s hs heq ↦ zigZagVertex_injective_zmod (by omega) hpos hmono hlt hr hs
      (by simpa using congrArg (ZMod.castHom ⟨2, by ring⟩ (ZMod h)) heq)
  have hv_disj : ∀ r ≤ L, ∀ s ≤ L,
      (zigZagVertex t r : ZMod (2 * h)) ≠
        (zigZagVertex t s : ZMod (2 * h)) + (h : ZMod (2 * h)) :=
    fun r hr s hs ↦ zigZagVertex_disjoint_shift_zmod (by omega) hpos hmono hlt hr hs
  have hstep_adj : ∀ {i : ℕ}, i < L → ∀ (c : ZMod (2 * h)),
      (circulantGraph (2 * h) (T : Set ℕ)).Adj
        ((zigZagVertex t i : ZMod (2 * h)) + c)
        ((zigZagVertex t (i + 1) : ZMod (2 * h)) + c) := fun {i} hi c ↦ by
    have hti_pos := hpos i hi; have hti_lt := hlt i hi
    have hdiff : ((zigZagVertex t (i + 1) : ZMod (2 * h)) + c) -
        ((zigZagVertex t i : ZMod (2 * h)) + c) =
        if Even i then (t i : ZMod (2 * h)) else -(t i : ZMod (2 * h)) := by
      rw [zigZagVertex_succ]; split_ifs <;> push_cast <;> ring
    have hne : (t i : ZMod (2 * h)) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd hti_pos ((ZMod.natCast_eq_zero_iff (t i) (2 * h)).1 h0); omega
    rw [circulantGraph_adj]
    refine ⟨fun heq ↦ ?_, t i, ht_mem i hi, ?_⟩
    · have h0 : ((zigZagVertex t (i + 1) : ZMod (2 * h)) + c) -
          ((zigZagVertex t i : ZMod (2 * h)) + c) = 0 := by rw [heq, sub_self]
      rw [hdiff] at h0; split_ifs at h0
      · exact hne h0
      · exact hne (neg_eq_zero.1 h0)
    · split_ifs at hdiff
      · exact Or.inl hdiff
      · exact Or.inr (by linear_combination -hdiff)
  let f : Fin h → ZMod (2 * ℓ + 1) → Option (ZMod (2 * h)) := fun j r ↦
    if r.val = 0 then none
    else if r.val ≤ ℓ then
      some ((zigZagVertex t (r.val - 1) : ZMod (2 * h)) + (j.val : ZMod (2 * h)))
    else
      some ((zigZagVertex t (2 * ℓ - r.val) : ZMod (2 * h)) +
        (h : ZMod (2 * h)) + (j.val : ZMod (2 * h)))
  have hf_inj : ∀ j : Fin h, Function.Injective (f j) := by
    intro j r₁ r₂ heq; have hr₁ := r₁.val_lt; have hr₂ := r₂.val_lt
    apply ZMod.val_injective (2 * ℓ + 1); dsimp only [f] at heq
    split_ifs at heq
    all_goals try omega
    all_goals try cases heq
    · have := hv_inj (r₁.val - 1) (by omega) (r₂.val - 1) (by omega)
        (add_right_cancel (Option.some.inj heq)); omega
    · exact absurd (by linear_combination Option.some.inj heq)
        (hv_disj (r₁.val - 1) (by omega) (2 * ℓ - r₂.val) (by omega))
    · exact absurd (by linear_combination -(Option.some.inj heq))
        (hv_disj (r₂.val - 1) (by omega) (2 * ℓ - r₁.val) (by omega))
    · have := hv_inj (2 * ℓ - r₁.val) (by omega) (2 * ℓ - r₂.val) (by omega)
        (by linear_combination Option.some.inj heq); omega
  let φ : Fin h → ZMod (2 * ℓ + 1) ↪ Option (ZMod (2 * h)) := fun j ↦ ⟨f j, hf_inj j⟩
  have hφ0 : ∀ j, φ j 0 = none := fun j ↦ by simp [φ, f]
  have hφ_le : ∀ j (k : ℕ), 1 ≤ k → k ≤ ℓ →
      φ j (k : ZMod (2 * ℓ + 1)) =
        some ((zigZagVertex t (k - 1) : ZMod (2 * h)) + (j.val : ZMod (2 * h))) :=
            fun j k h1 h2 ↦ by
    have hv : ((k : ZMod (2 * ℓ + 1))).val = k := ZMod.val_natCast_of_lt (by omega)
    simp only [φ, Function.Embedding.coeFn_mk, f, hv, show k ≠ 0 by omega, h2, ↓reduceIte]
  have hφ_gt : ∀ j (k : ℕ), ℓ < k → k < 2 * ℓ + 1 →
      φ j (k : ZMod (2 * ℓ + 1)) =
        some ((zigZagVertex t (2 * ℓ - k) : ZMod (2 * h)) + (h : ZMod (2 * h)) +
          (j.val : ZMod (2 * h))) := fun j k h1 h2 ↦ by
    have hv : ((k : ZMod (2 * ℓ + 1))).val = k := ZMod.val_natCast_of_lt (by omega)
    simp only [φ, Function.Embedding.coeFn_mk, f, hv, show k ≠ 0 by omega,
      show ¬ k ≤ ℓ by omega, ↓reduceIte]
  have hh_ne0 : (h : ZMod (2 * h)) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff h (2 * h)).1 h0); omega
  have h2h_self : (h : ZMod (2 * h)) + (h : ZMod (2 * h)) = 0 := by
    have : ((2 * h : ℕ) : ZMod (2 * h)) = 0 := ZMod.natCast_self (2 * h)
    push_cast at this; linear_combination this
  have hval_s := local_zmod_val_add_one (by omega : 2 ≤ 2 * ℓ + 1)
  apply hasHDecomposition_cycleGraph_of_cover_card (by omega : 3 ≤ 2 * ℓ + 1) φ
  · intro j r; set k := r.val with hk_def; have hr : k < 2 * ℓ + 1 := r.val_lt
    have hrk : r = (k : ZMod (2 * ℓ + 1)) := (ZMod.natCast_zmod_val r).symm
    have hrs : r + 1 =
        if k + 1 < 2 * ℓ + 1 then ((k + 1 : ℕ) : ZMod (2 * ℓ + 1)) else 0 := by
      apply ZMod.val_injective (2 * ℓ + 1); rw [hval_s, ← hk_def]
      split_ifs with hlt2
      · exact (ZMod.val_natCast_of_lt hlt2).symm
      · simp
    by_cases h0 : k = 0
    · rw [hrs, hrk, h0]
      simp only [Nat.cast_zero, zero_add, show 1 < 2 * ℓ + 1 by omega, ↓reduceIte]
      rw [hφ0, hφ_le j 1 le_rfl hℓ]; trivial
    · by_cases h1 : k + 1 ≤ ℓ
      · rw [hrs, hrk]; simp only [show k + 1 < 2 * ℓ + 1 by omega, ↓reduceIte]
        rw [hφ_le j k (by omega) (by omega), hφ_le j (k + 1) (by omega) h1]
        rw [show k + 1 - 1 = (k - 1) + 1 by omega]
        exact Or.inl (hstep_adj (by omega) (j.val : ZMod (2 * h)))
      · by_cases h2 : k = ℓ
        · rw [hrs, hrk, h2]; simp only [show ℓ + 1 < 2 * ℓ + 1 by omega, ↓reduceIte]
          rw [hφ_le j ℓ hℓ le_rfl, hφ_gt j (ℓ + 1) (by omega) (by omega),
            show 2 * ℓ - (ℓ + 1) = ℓ - 1 by omega]
          exact Or.inr ⟨fun heq ↦ hh_ne0 (by linear_combination -heq), by ring⟩
        · by_cases h3 : k + 1 < 2 * ℓ + 1
          · rw [hrs, hrk]; simp only [h3, ↓reduceIte]
            rw [hφ_gt j k (by omega) hr, hφ_gt j (k + 1) (by omega) h3,
              show 2 * ℓ - k = (2 * ℓ - (k + 1)) + 1 by omega, add_assoc, add_assoc]
            exact Or.inl (hstep_adj (by omega) ((h : ZMod (2 * h)) + j.val)).symm
          · rw [hrs, hrk]; simp only [h3, ↓reduceIte]
            rw [hφ_gt j k (by omega) hr, hφ0]; trivial
  · have hcov_none : ∀ x : ZMod (2 * h),
        ∃ (j : Fin h) (r : ZMod (2 * ℓ + 1)), s(none, some x) = s(φ j r, φ j (r + 1)) := by
      intro x; obtain ⟨j, hj | hj⟩ := local_zmod_decomp_half (by omega) x
      · refine ⟨j, 0, ?_⟩
        rw [hφ0, zero_add, show (1 : ZMod (2 * ℓ + 1)) = ((1 : ℕ) : ZMod (2 * ℓ + 1)) by simp,
          hφ_le j 1 le_rfl hℓ, Nat.sub_self, zigZagVertex_zero, Int.cast_zero, zero_add, hj]
      · refine ⟨j, ((2 * ℓ : ℕ) : ZMod (2 * ℓ + 1)), ?_⟩
        have hadd : ((2 * ℓ : ℕ) : ZMod (2 * ℓ + 1)) + 1 = 0 := by
          rw [show ((2 * ℓ : ℕ) : ZMod (2 * ℓ + 1)) + 1 =
              ((2 * ℓ + 1 : ℕ) : ZMod (2 * ℓ + 1)) by push_cast; ring, ZMod.natCast_self]
        rw [hadd, hφ_gt j (2 * ℓ) (by omega) (by omega), hφ0, Nat.sub_self, zigZagVertex_zero,
          Int.cast_zero, zero_add, hj, Sym2.eq_swap]
    intro u v huv
    cases u with
    | none => cases v with | none => exact absurd huv id | some x => exact hcov_none x
    | some x =>
      cases v with
      | none => obtain ⟨j, r, hr⟩ := hcov_none x; exact ⟨j, r, by rw [Sym2.eq_swap, hr]⟩
      | some y =>
        simp only [baseReflectedOddGraph, circulantGraph_adj] at huv
        rcases huv with ⟨_, d, hd, hxy⟩ | ⟨_, hxy⟩
        · obtain ⟨i, hi, rfl⟩ := ht_surj d hd
          have horient : ∃ a b : ZMod (2 * h), s(x, y) = s(a, b) ∧
              b - a = (zigZagVertex t (i + 1) : ZMod (2 * h)) -
                (zigZagVertex t i : ZMod (2 * h)) := by
            rw [zigZagVertex_succ]; by_cases he : Even i
            · simp only [he, ↓reduceIte]
              exact hxy.elim (fun h1 ↦ ⟨x, y, rfl, by push_cast; linear_combination h1⟩)
                (fun h1 ↦ ⟨y, x, Sym2.eq_swap, by push_cast; linear_combination h1⟩)
            · simp only [he, ↓reduceIte]
              exact hxy.elim (fun h1 ↦ ⟨y, x, Sym2.eq_swap, by push_cast; linear_combination -h1⟩)
                (fun h1 ↦ ⟨x, y, rfl, by push_cast; linear_combination -h1⟩)
          obtain ⟨a, b, hsab, hba⟩ := horient
          obtain ⟨j, hj | hj⟩ :=
            local_zmod_decomp_half (by omega) (a - (zigZagVertex t i : ZMod (2 * h)))
          · refine ⟨j, ((i + 1 : ℕ) : ZMod (2 * ℓ + 1)), ?_⟩
            rw [show ((i + 1 : ℕ) : ZMod (2 * ℓ + 1)) + 1 = ((i + 2 : ℕ) : ZMod (2 * ℓ + 1)) by
                push_cast; ring,
              hφ_le j (i + 1) (by omega) (by omega), hφ_le j (i + 2) (by omega) (by omega),
              Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega]
            rw [show (zigZagVertex t i : ZMod (2 * h)) + j.val = a by linear_combination -hj,
              show (zigZagVertex t (i + 1) : ZMod (2 * h)) + j.val = b by
                linear_combination -hj - hba]
            exact congrArg (Sym2.map some) hsab
          · refine ⟨j, ((2 * ℓ - 1 - i : ℕ) : ZMod (2 * ℓ + 1)), ?_⟩
            rw [show ((2 * ℓ - 1 - i : ℕ) : ZMod (2 * ℓ + 1)) + 1 =
                ((2 * ℓ - i : ℕ) : ZMod (2 * ℓ + 1)) by
                simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod (2 * ℓ + 1)))
                  (show (2 * ℓ - 1 - i) + 1 = 2 * ℓ - i by omega),
              hφ_gt j (2 * ℓ - 1 - i) (by omega) (by omega),
              hφ_gt j (2 * ℓ - i) (by omega) (by omega),
              show 2 * ℓ - (2 * ℓ - 1 - i) = i + 1 by omega,
              show 2 * ℓ - (2 * ℓ - i) = i by omega]
            rw [show (zigZagVertex t (i + 1) : ZMod (2 * h)) + h + j.val = b by
                linear_combination -hj - hba,
              show (zigZagVertex t i : ZMod (2 * h)) + h + j.val = a by linear_combination -hj,
              Sym2.eq_swap (a := some b)]
            exact congrArg (Sym2.map some) hsab
        · obtain ⟨j, hj | hj⟩ :=
            local_zmod_decomp_half (by omega) (x - (zigZagVertex t L : ZMod (2 * h)))
          · refine ⟨j, (ℓ : ZMod (2 * ℓ + 1)), ?_⟩
            rw [show (ℓ : ZMod (2 * ℓ + 1)) + 1 = ((ℓ + 1 : ℕ) : ZMod (2 * ℓ + 1)) by
                push_cast; ring,
              hφ_le j ℓ hℓ le_rfl, hφ_gt j (ℓ + 1) (by omega) (by omega),
              show 2 * ℓ - (ℓ + 1) = L by omega]
            rw [show (zigZagVertex t (ℓ - 1) : ZMod (2 * h)) + j.val = x by linear_combination -hj,
              show (zigZagVertex t L : ZMod (2 * h)) + h + j.val = y by
                linear_combination -hj - hxy]
          · refine ⟨j, (ℓ : ZMod (2 * ℓ + 1)), ?_⟩
            rw [show (ℓ : ZMod (2 * ℓ + 1)) + 1 = ((ℓ + 1 : ℕ) : ZMod (2 * ℓ + 1)) by
                push_cast; ring,
              hφ_le j ℓ hℓ le_rfl, hφ_gt j (ℓ + 1) (by omega) (by omega),
              show 2 * ℓ - (ℓ + 1) = L by omega]
            rw [show (zigZagVertex t (ℓ - 1) : ZMod (2 * h)) + j.val = y by
                linear_combination -hj - hxy - h2h_self,
              show (zigZagVertex t L : ZMod (2 * h)) + h + j.val = x by linear_combination -hj,
              Sym2.eq_swap (a := some y)]
  · rw [Fintype.card_fin]; exact baseReflectedOddGraph_card_edges_ge hh hℓ hT_sub hT_card

private lemma completeGraph_option_eq_reflected {h : ℕ} (hh : 1 ≤ h) :
    completeGraph (Option (ZMod (2 * h))) =
      baseReflectedOddGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  ext u v; rw [top_adj]
  cases u with
  | none => cases v <;> simp [baseReflectedOddGraph]
  | some x =>
    cases v with
    | none => simp [baseReflectedOddGraph]
    | some y =>
      simp only [ne_eq, Option.some.injEq, baseReflectedOddGraph, circulantGraph_adj,
        Finset.mem_coe, Finset.mem_Ico]
      constructor
      · intro hne; set w := y - x
        have hw_ne0 : w.val ≠ 0 := fun h0 ↦ hne (sub_eq_zero.1 (by
          change w = 0; rw [← ZMod.natCast_zmod_val w, h0, Nat.cast_zero])).symm
        have hw_lt : w.val < 2 * h := w.val_lt
        rcases lt_trichotomy w.val h with hlt | heq | hgt
        · exact Or.inl ⟨hne, w.val, ⟨by omega, hlt⟩, Or.inl (ZMod.natCast_zmod_val w).symm⟩
        · exact Or.inr ⟨hne, (ZMod.natCast_zmod_val w).symm.trans (by rw [heq])⟩
        · refine Or.inl ⟨hne, 2 * h - w.val, ⟨by omega, by omega⟩, Or.inr ?_⟩
          have hsum : ((2 * h - w.val : ℕ) : ZMod (2 * h)) + (w.val : ZMod (2 * h)) = 0 := by
            rw [← Nat.cast_add, show 2 * h - w.val + w.val = 2 * h by omega, ZMod.natCast_self]
          rw [ZMod.natCast_zmod_val] at hsum; linear_combination -hsum
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne

private def optionSomeEmb (α : Type*) : α ↪ Option α :=
  ⟨Option.some, Option.some_injective α⟩

private lemma optionSomeEmb_apply {α : Type*} (x : α) : optionSomeEmb α x = some x := rfl

private lemma baseReflectedOddGraph_split {h : ℕ} {S : Finset ℕ}
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d < h) :
    baseReflectedOddGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ) =
      baseReflectedOddGraph h (((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ)) ⊔
        (circulantGraph (2 * h) (S : Set ℕ)).map (optionSomeEmb _) ∧
    Disjoint
      (baseReflectedOddGraph h (((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ)))
      ((circulantGraph (2 * h) (S : Set ℕ)).map (optionSomeEmb _)) := by
  have hsub : S ⊆ Finset.Ico 1 h := fun d hd ↦ Finset.mem_Ico.2 (hS d hd)
  have hunion : ((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ) ∪ (S : Set ℕ) =
      ((Finset.Ico 1 h : Finset ℕ) : Set ℕ) := by
    rw [← Finset.coe_union, Finset.sdiff_union_of_subset hsub]
  have hmap_none : ∀ (G : SimpleGraph (ZMod (2 * h))) (v : Option (ZMod (2 * h))),
      ¬ (G.map (optionSomeEmb _)).Adj none v := fun G v hv ↦ by
    rw [map_adj] at hv; rcases hv with ⟨_, _, _, ha, _⟩; simp [optionSomeEmb_apply] at ha
  have hmap_some : ∀ (G : SimpleGraph (ZMod (2 * h))) (x y : ZMod (2 * h)),
      (G.map (optionSomeEmb _)).Adj (some x) (some y) ↔ G.Adj x y := fun G x y ↦ by
    simp [optionSomeEmb_apply]
  refine ⟨?_, ?_⟩
  · ext u v; rw [sup_adj]
    cases u with
    | none => simp only [hmap_none, or_false]; cases v <;> simp [baseReflectedOddGraph]
    | some x =>
      cases v with
      | none =>
        have h' : ¬ ((circulantGraph (2 * h) (S : Set ℕ)).map (optionSomeEmb _)).Adj
            (some x) none := fun h ↦ hmap_none _ _ h.symm
        simp [baseReflectedOddGraph, h']
      | some y =>
        rw [hmap_some]
        change (circulantGraph (2 * h) ((Finset.Ico 1 h : Finset ℕ) : Set ℕ)).Adj x y ∨ _ ↔
          ((circulantGraph (2 * h) ((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ)).Adj x y ∨ _) ∨ _
        rw [← hunion, circulantGraph_union, sup_adj]; tauto
  · rw [disjoint_iff_inf_le]; intro u v ⟨h1, h2⟩
    cases u with
    | none => exact absurd h2 (hmap_none _ _)
    | some x =>
      cases v with
      | none => exact absurd h2.symm (hmap_none _ _)
      | some y =>
        rw [hmap_some] at h2
        rcases h1 with h1 | ⟨_, hxy⟩
        · have hdisj : Disjoint (circulantGraph (2 * h) ((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ))
              (circulantGraph (2 * h) (S : Set ℕ)) :=
            circulantGraph_disjoint
              (fun d hd ↦ by rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico] at hd; omega)
              (fun d hd ↦ by rw [Finset.mem_coe] at hd; have := hS d hd; omega)
              (Finset.disjoint_coe.2 disjoint_sdiff_self_left)
          exact (disjoint_iff_inf_le.1 hdisj) ⟨h1, h2⟩
        · rw [circulantGraph_adj] at h2; rcases h2 with ⟨_, d, hd, hpm⟩
          have ⟨hd1, hdh⟩ := hS d hd; have : NeZero (2 * h) := ⟨by omega⟩
          rcases hpm with hpm | hpm
          · have heq : (d : ZMod (2 * h)) = (h : ZMod (2 * h)) := by linear_combination -hpm + hxy
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
          · have hsum : ((d + h : ℕ) : ZMod (2 * h)) = 0 := by
              push_cast; linear_combination -hpm - hxy
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (d + h) (2 * h)).1 hsum)
            omega

private lemma odd_cycle_decomp_of_block_tuples {m h a b s p : ℕ}
    (hm_odd : Odd m) (hh : 2 ≤ h) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : 2 ≤ s)
    (hab : a * b = m) (hbs : b * s = h) (hap : a * p = h - 1 - (m - 3) / 2)
    (hm3 : 3 ≤ m) (hmlt : (m - 3) / 2 ≤ h - 1)
    (d : Fin p → Fin a → ℕ) (σ : Fin p → Fin a → ℤ) (u : Fin p → ℤ)
    (hσ : ∀ j i, σ j i = 1 ∨ σ j i = -1)
    (hd_range : ∀ j i, 1 ≤ d j i ∧ d j i < h)
    (hd_inj : Function.Injective (fun x : Fin p × Fin a ↦ d x.1 x.2))
    (hP_inj : ∀ j : Fin p, Function.Injective fun i : Fin a ↦
      (blockPartialSum (fun r ↦ σ j r * (d j r : ℤ)) i.val : ZMod (2 * s)))
    (hsum : ∀ j : Fin p,
      Finset.univ.sum (fun r : Fin a ↦ σ j r * (d j r : ℤ)) = u j * ((2 * s : ℕ) : ℤ))
    (hcop : ∀ j : Fin p, Nat.Coprime (u j).natAbs b) :
    (baseReflectedOddGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ)).HasHDecomposition
      (cycleGraph m) := by
  let S : Finset ℕ := Finset.univ.image (fun x : Fin p × Fin a ↦ d x.1 x.2)
  have hS_sub : ∀ x ∈ S, 1 ≤ x ∧ x < h := fun x hx ↦ by
    rcases Finset.mem_image.1 hx with ⟨⟨j, i⟩, _, rfl⟩; exact hd_range j i
  have hS_card : S.card = a * p := by
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  obtain ⟨hsplit, hdisj⟩ := baseReflectedOddGraph_split hS_sub
  rw [hsplit]
  apply hasHDecomposition_sup_of_disjoint hdisj
  · obtain ⟨ℓ, rfl⟩ := hm_odd
    have hS_le : S ⊆ Finset.Ico 1 h := fun x hx ↦ Finset.mem_Ico.2 (hS_sub x hx)
    exact baseReflected_odd_decomp hh (by omega)
      (fun x hx ↦ Finset.mem_Ico.1 (Finset.mem_sdiff.1 hx).1)
      (by rw [Finset.card_sdiff_of_subset hS_le, Nat.card_Ico, hS_card]; omega)
  · apply hasHDecomposition_map_embedding
    have h2h : 2 * h = b * (2 * s) := by rw [← hbs]; ring
    have hS_eq : circulantGraph (2 * h) (S : Set ℕ) =
        ⨆ j ∈ (Finset.univ : Finset (Fin p)), circulantGraph (2 * h) (Set.range (d j)) := by
      ext x y
      simp only [circulantGraph_adj, iSup_adj, Finset.mem_univ, iSup_pos, Set.mem_range,
        Finset.mem_coe, S, Finset.mem_image, true_and, Prod.exists]
      exact ⟨fun ⟨hne, _, ⟨j, i, rfl⟩, hpm⟩ ↦ ⟨j, hne, d j i, ⟨i, rfl⟩, hpm⟩,
        fun ⟨j, hne, _, ⟨i, rfl⟩, hpm⟩ ↦ ⟨hne, d j i, ⟨j, i, rfl⟩, hpm⟩⟩
    rw [hS_eq]
    apply hasHDecomposition_biSup_of_pairwiseDisjoint
    · intro j₁ _ j₂ _ hne
      apply circulantGraph_disjoint
      · rintro _ ⟨i, rfl⟩; have := hd_range j₁ i; omega
      · rintro _ ⟨i, rfl⟩; have := hd_range j₂ i; omega
      · rw [Set.disjoint_left]; rintro _ ⟨i₁, rfl⟩ ⟨i₂, h⟩
        exact hne (congrArg Prod.fst (hd_inj (a₁ := (j₁, i₁)) (a₂ := (j₂, i₂)) h.symm))
    · intro j _; rw [h2h, ← hab]
      exact blockOrbit_circulant_decomp ha hb (by omega : 2 ≤ 2 * s) (d j) (σ j) (hσ j)
        (fun i ↦ by have := hd_range j i; omega)
        (fun i₁ i₂ h ↦ congrArg Prod.snd (hd_inj (a₁ := (j, i₁)) (a₂ := (j, i₂)) h))
        (hP_inj j) (u j) (hsum j) (hcop j)

/-! ### Alternating-Sum Helpers and Odd Zero-Sum Base Sequences -/

private lemma sum_Ico_alt_linear (k n : ℕ) (c : ℤ) :
    (Finset.Ico k (k + 2 * n)).sum
      (fun i ↦ (if Even i then (1 : ℤ) else -1) * ((i : ℤ) + c)) =
      if Even k then -(n : ℤ) else (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : k + 2 * (n + 1) = (k + 2 * n) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih]
    by_cases hk : Even k
    · have h1 : Even (k + 2 * n) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t + n, by omega⟩
      have h2 : ¬ Even (k + 2 * n + 1) := by obtain ⟨t, rfl⟩ := hk; rw [Nat.even_iff]; omega
      simp only [hk, h1, h2, ↓reduceIte]; push_cast; ring
    · have h1 : ¬ Even (k + 2 * n) := by rw [Nat.even_iff] at hk ⊢; omega
      have h2 : Even (k + 2 * n + 1) := by rw [Nat.even_iff] at hk ⊢; omega
      simp only [hk, h1, h2, ↓reduceIte]; push_cast; ring

private lemma sum_Ico_alt_eq {k n : ℕ} {c : ℤ} {f : ℕ → ℤ}
    (hf : ∀ i, k ≤ i → i < k + 2 * n → f i = (i : ℤ) + c) :
    (Finset.Ico k (k + 2 * n)).sum (fun i ↦ (if Even i then (1 : ℤ) else -1) * f i) =
      if Even k then -(n : ℤ) else (n : ℤ) := by
  calc (Finset.Ico k (k + 2 * n)).sum (fun i ↦ (if Even i then (1 : ℤ) else -1) * f i)
      = (Finset.Ico k (k + 2 * n)).sum
          (fun i ↦ (if Even i then (1 : ℤ) else -1) * ((i : ℤ) + c)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [hf i hi.1 hi.2]
    _ = if Even k then -(n : ℤ) else (n : ℤ) := sum_Ico_alt_linear k n c

private lemma sum_Ico_alt_const (k n : ℕ) :
    (Finset.Ico k (k + 2 * n)).sum (fun i ↦ if Even i then (1 : ℤ) else -1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : k + 2 * (n + 1) = (k + 2 * n) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih]
    by_cases hk : Even (k + 2 * n)
    · have h2 : ¬ Even (k + 2 * n + 1) := by obtain ⟨t, ht⟩ := hk; rw [Nat.even_iff]; omega
      simp only [hk, h2, ↓reduceIte]; ring
    · have h2 : Even (k + 2 * n + 1) := by rw [Nat.even_iff] at hk ⊢; omega
      simp only [hk, h2, ↓reduceIte]; ring

private lemma zigZagVertex_eq_sum_Ico (t : ℕ → ℕ) (n : ℕ) :
    zigZagVertex t n =
      (Finset.Ico 0 n).sum (fun i ↦ (if Even i then (1 : ℤ) else -1) * (t i : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zigZagVertex_succ, Finset.sum_Ico_succ_top (Nat.zero_le n), ih]; split_ifs <;> ring

/-- Alternating sign pattern `(-1)^i` on `0 ≤ i < a - 1` with final entry `+1` at `i = a - 1`. -/
@[expose] def oddBaseSign (a : ℕ) (i : Fin a) : ℤ :=
  if i.val = a - 1 then 1 else if Even i.val then 1 else -1

/-- Every entry of `oddBaseSign` is `1` or `-1`. -/
theorem oddBaseSign_pm_one (a : ℕ) (i : Fin a) :
    oddBaseSign a i = 1 ∨ oddBaseSign a i = -1 := by
  unfold oddBaseSign; split_ifs <;> simp

/-- For every odd `a ≥ 3`, the sum of `oddBaseSign a` over `Fin a` equals `1`. -/
theorem oddBaseSign_sum {a : ℕ} (ha_odd : Odd a) (ha3 : 3 ≤ a) :
    Finset.univ.sum (oddBaseSign a) = 1 := by
  let g : ℕ → ℤ := fun i ↦ if hi : i < a then oddBaseSign a ⟨i, hi⟩ else 0
  have h1 : Finset.univ.sum (oddBaseSign a) = (Finset.range a).sum g := by
    rw [← Fin.sum_univ_eq_sum_range g a]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, i.isLt, ↓reduceDIte]
  have hrng : Finset.range a = Finset.range ((a - 1) + 1) := by congr 1; omega
  rw [h1, hrng, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range]
  obtain ⟨t, ht⟩ := ha_odd
  have hinit : (Finset.Ico 0 (a - 1)).sum g =
      (Finset.Ico 0 (0 + 2 * t)).sum (fun i ↦ if Even i then (1 : ℤ) else -1) := by
    rw [show 0 + 2 * t = a - 1 by omega]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    simp only [g, show i < a by omega, ↓reduceDIte, oddBaseSign,
      show i ≠ a - 1 by omega, ↓reduceIte]
  rw [hinit, sum_Ico_alt_const]
  simp only [show a - 1 < a by omega, ↓reduceDIte, oddBaseSign, ↓reduceIte, zero_add]

/-- Zero-sum base difference sequence for `a ≡ 3 (mod 4)`: `{1, ..., a} \ {2u + 2}` followed by
`2u + 2`. -/
@[expose] def oddBaseSeqA (a : ℕ) (i : Fin a) : ℕ :=
  let u := a / 4
  if i.val = a - 1 then 2 * u + 2 else if i.val < 2 * u + 1 then i.val + 1 else i.val + 2

/-- Zero-sum base difference sequence for `a ≡ 1 (mod 4)`: `{1, ..., a - 1, a + 1} \ {2u + 2}`
followed by `2u + 2`. -/
@[expose] def oddBaseSeqB (a : ℕ) (i : Fin a) : ℕ :=
  let u := a / 4
  if i.val = a - 1 then 2 * u + 2 else if i.val = a - 2 then a + 1
  else if i.val < 2 * u + 1 then i.val + 1 else i.val + 2

/-- Alternate zero-sum base difference sequence for `a ≡ 1 (mod 4)`: `{1, ..., a - 1}` followed by
`2u`. -/
@[expose] def oddBaseSeqC (a : ℕ) (i : Fin a) : ℕ :=
  if i.val = a - 1 then 2 * (a / 4) else i.val + 1

/-- Partial sums of any strictly increasing positive sequence on `0, ..., a - 2` below `M` weighted
by `oddBaseSign a` are pairwise distinct modulo `M`. -/
theorem oddBase_partialSums_inj {a M : ℕ} (ha : 3 ≤ a) (x : Fin a → ℕ)
    (hpos : ∀ i : Fin a, 1 ≤ x i) (hlt : ∀ i : Fin a, x i < M)
    (hmono : ∀ i j : ℕ, (hij : i < j) → (hj : j < a - 1) →
      x ⟨i, by omega⟩ < x ⟨j, by omega⟩) :
    Function.Injective fun i : Fin a ↦
      (blockPartialSum (fun r ↦ oddBaseSign a r * (x r : ℤ)) i.val : ZMod M) := by
  let t : ℕ → ℕ := fun k ↦ if hk : k < a then x ⟨k, hk⟩ else 0
  have heq_zz : ∀ k ≤ a - 1,
      blockPartialSum (fun r ↦ oddBaseSign a r * (x r : ℤ)) k = zigZagVertex t k := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [blockPartialSum_succ _ (by omega), ih (by omega), zigZagVertex_succ]
      simp only [oddBaseSign, show k ≠ a - 1 by omega, ↓reduceIte, t, show k < a by omega,
        ↓reduceDIte]
      split_ifs <;> ring
  intro i₁ i₂ heq; dsimp only at heq; apply Fin.ext
  have hi₁ : i₁.val ≤ a - 1 := by omega
  have hi₂ : i₂.val ≤ a - 1 := by omega
  rw [heq_zz i₁.val hi₁, heq_zz i₂.val hi₂] at heq
  have hM : 0 < M := by have := hpos ⟨0, by omega⟩; have := hlt ⟨0, by omega⟩; omega
  exact zigZagVertex_injective_zmod hM
    (fun k hk ↦ by simp only [t, show k < a by omega, ↓reduceDIte]; exact hpos ⟨k, by omega⟩)
    (fun j k hjk hk ↦ by
      simp only [t, show j < a by omega, show k < a by omega, ↓reduceDIte]; exact hmono j k hjk hk)
    (fun k hk ↦ by simp only [t, show k < a by omega, ↓reduceDIte]; exact hlt ⟨k, by omega⟩)
    hi₁ hi₂ heq

private lemma oddBase_sum_split {a : ℕ} (ha : 3 ≤ a) (x : Fin a → ℕ) :
    Finset.univ.sum (fun i : Fin a ↦ oddBaseSign a i * (x i : ℤ)) =
      (Finset.Ico 0 (a - 1)).sum (fun i ↦
        (if Even i then (1 : ℤ) else -1) * (if hi : i < a then (x ⟨i, hi⟩ : ℤ) else 0)) +
      (x ⟨a - 1, by omega⟩ : ℤ) := by
  let g : ℕ → ℤ := fun i ↦ if hi : i < a then oddBaseSign a ⟨i, hi⟩ * (x ⟨i, hi⟩ : ℤ) else 0
  have h1 : Finset.univ.sum (fun i : Fin a ↦ oddBaseSign a i * (x i : ℤ)) =
      (Finset.range a).sum g := by
    rw [← Fin.sum_univ_eq_sum_range g a]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, i.isLt, ↓reduceDIte]
  have hrng : Finset.range a = Finset.range ((a - 1) + 1) := by congr 1; omega
  rw [h1, hrng, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    simp only [show i < a by omega, ↓reduceDIte, oddBaseSign, show i ≠ a - 1 by omega, ↓reduceIte]
  · simp only [show a - 1 < a by omega, ↓reduceDIte, oddBaseSign, ↓reduceIte, one_mul]

/-- The signed sum of `oddBaseSeqA a` vanishes whenever `a ≥ 3` and `a % 4 = 3`. -/
theorem oddBaseSeqA_sum_zero {a : ℕ} (ha3 : 3 ≤ a) (hmod : a % 4 = 3) :
    Finset.univ.sum (fun i : Fin a ↦ oddBaseSign a i * (oddBaseSeqA a i : ℤ)) = 0 := by
  rw [oddBase_sum_split ha3]; set u := a / 4
  have hlast : oddBaseSeqA a ⟨a - 1, by omega⟩ = 2 * u + 2 := by simp [oddBaseSeqA, u]
  rw [hlast, show a - 1 = (4 * u + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    show Finset.Ico 0 (4 * u + 1) = Finset.Ico 0 (2 * u + 1) ∪
      Finset.Ico (2 * u + 1) (2 * u + 1 + 2 * u) by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; omega,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (2 * u + 1) _),
    Finset.sum_Ico_succ_top (by omega),
    show Finset.Ico 0 (2 * u) = Finset.Ico 0 (0 + 2 * u) by rw [zero_add],
    sum_Ico_alt_eq (c := 1) fun i _ hi ↦ by
      simp only [show i < a by omega, ↓reduceDIte, oddBaseSeqA, show i ≠ a - 1 by omega,
        show i < 2 * (a / 4) + 1 by omega, ↓reduceIte]; push_cast; ring,
    sum_Ico_alt_eq (c := 2) fun i h1 h2 ↦ by
      simp only [show i < a by omega, ↓reduceDIte, oddBaseSeqA, show i ≠ a - 1 by omega,
        show ¬ i < 2 * (a / 4) + 1 by omega, ↓reduceIte]; push_cast; ring]
  have hev : Even (2 * u) := ⟨u, by omega⟩
  have ho1 : ¬ Even (2 * u + 1) := by rw [Nat.even_iff]; omega
  have ho2 : ¬ Even (4 * u + 1) := by rw [Nat.even_iff]; omega
  simp only [Even.zero, hev, ho1, ho2, show 2 * u < a by omega, show 4 * u + 1 < a by omega,
    ↓reduceDIte, oddBaseSeqA, show 2 * u ≠ a - 1 by omega, show 4 * u + 1 ≠ a - 1 by omega,
    show 2 * u < 2 * (a / 4) + 1 by omega, show ¬ 4 * u + 1 < 2 * (a / 4) + 1 by omega,
    ↓reduceIte]
  push_cast; ring

/-- The signed sum of `oddBaseSeqB a` vanishes whenever `a ≥ 5` and `a % 4 = 1`. -/
theorem oddBaseSeqB_sum_zero {a : ℕ} (ha5 : 5 ≤ a) (hmod : a % 4 = 1) :
    Finset.univ.sum (fun i : Fin a ↦ oddBaseSign a i * (oddBaseSeqB a i : ℤ)) = 0 := by
  rw [oddBase_sum_split (by omega)]; set u := a / 4; have hu : 1 ≤ u := by omega
  have hlast : oddBaseSeqB a ⟨a - 1, by omega⟩ = 2 * u + 2 := by simp [oddBaseSeqB, u]
  rw [hlast, show a - 1 = (4 * u - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    show Finset.Ico 0 (4 * u - 1) = Finset.Ico 0 (2 * u + 1) ∪
      Finset.Ico (2 * u + 1) (2 * u + 1 + 2 * (u - 1)) by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; omega,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (2 * u + 1) _),
    Finset.sum_Ico_succ_top (by omega),
    show Finset.Ico 0 (2 * u) = Finset.Ico 0 (0 + 2 * u) by rw [zero_add],
    sum_Ico_alt_eq (c := 1) fun i _ hi ↦ by
      simp only [show i < a by omega, ↓reduceDIte, oddBaseSeqB, show i ≠ a - 1 by omega,
        show i ≠ a - 2 by omega, show i < 2 * (a / 4) + 1 by omega, ↓reduceIte]; push_cast; ring,
    sum_Ico_alt_eq (c := 2) fun i h1 h2 ↦ by
      simp only [show i < a by omega, ↓reduceDIte, oddBaseSeqB, show i ≠ a - 1 by omega,
        show i ≠ a - 2 by omega, show ¬ i < 2 * (a / 4) + 1 by omega, ↓reduceIte]; push_cast; ring]
  have hev : Even (2 * u) := ⟨u, by omega⟩
  have ho1 : ¬ Even (2 * u + 1) := by rw [Nat.even_iff]; omega
  have ho2 : ¬ Even (4 * u - 1) := by rw [Nat.even_iff]; omega
  have hterm1 : (if hi : 2 * u < a then (oddBaseSeqB a ⟨2 * u, hi⟩ : ℤ) else 0) =
      (2 * u + 1 : ℤ) := by
    simp only [show 2 * u < a by omega, ↓reduceDIte, oddBaseSeqB, show 2 * u ≠ a - 1 by omega,
      show 2 * u ≠ a - 2 by omega, show 2 * u < 2 * (a / 4) + 1 by omega, ↓reduceIte]
    push_cast; ring
  have hterm2 : (if hi : 4 * u - 1 < a then (oddBaseSeqB a ⟨4 * u - 1, hi⟩ : ℤ) else 0) =
      (4 * u + 2 : ℤ) := by
    have hval : oddBaseSeqB a ⟨4 * u - 1, by omega⟩ = 4 * u + 2 := by
      unfold oddBaseSeqB; dsimp only; split_ifs <;> omega
    simp only [show 4 * u - 1 < a by omega, ↓reduceDIte, hval]; push_cast; ring
  rw [hterm1, hterm2]; simp only [Even.zero, hev, ho1, ho2, ↓reduceIte]; zify [hu]; ring

/-- The signed sum of `oddBaseSeqC a` vanishes whenever `a ≥ 5` and `a % 4 = 1`. -/
theorem oddBaseSeqC_sum_zero {a : ℕ} (ha5 : 5 ≤ a) (hmod : a % 4 = 1) :
    Finset.univ.sum (fun i : Fin a ↦ oddBaseSign a i * (oddBaseSeqC a i : ℤ)) = 0 := by
  rw [oddBase_sum_split (by omega)]; set u := a / 4
  have hlast : oddBaseSeqC a ⟨a - 1, by omega⟩ = 2 * u := by simp [oddBaseSeqC, u]
  rw [hlast, show Finset.Ico 0 (a - 1) = Finset.Ico 0 (0 + 2 * (2 * u)) by congr 1; omega,
    sum_Ico_alt_eq (c := 1) fun i _ hi ↦ by
      simp only [show i < a by omega, ↓reduceDIte, oddBaseSeqC, show i ≠ a - 1 by omega, ↓reduceIte]
      push_cast; ring]
  simp only [Even.zero, ↓reduceIte]; push_cast; ring

/-! ### Rosa's Cyclic Starter for `n = 2 * m + 1` -/

private lemma cyclicStarter_completeGraph_decomp {m : ℕ} (hm : 3 ≤ m)
    (v : ℕ → ℤ) (d : Fin m → ℕ)
    (hv_inj : Function.Injective fun i : Fin m ↦ (v i.val : ZMod (2 * m + 1)))
    (hd_range : ∀ i : Fin m, 1 ≤ d i ∧ d i ≤ m)
    (hd_inj : Function.Injective d)
    (hstep : ∀ i : Fin m,
      (v ((i.val + 1) % m) : ZMod (2 * m + 1)) - (v i.val : ZMod (2 * m + 1)) =
        (d i : ZMod (2 * m + 1)) ∨
      (v ((i.val + 1) % m) : ZMod (2 * m + 1)) - (v i.val : ZMod (2 * m + 1)) =
        -(d i : ZMod (2 * m + 1))) :
    (completeGraph (ZMod (2 * m + 1))).HasHDecomposition (cycleGraph m) := by
  classical
  have : NeZero m := ⟨by omega⟩; have : NeZero (2 * m + 1) := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  let φ : ZMod (2 * m + 1) → ZMod m ↪ ZMod (2 * m + 1) := fun c ↦
    { toFun := fun r ↦ (v r.val : ZMod (2 * m + 1)) + c
      inj' := fun r₁ r₂ h ↦ ZMod.val_injective m <| congrArg Fin.val <|
        hv_inj (a₁ := ⟨r₁.val, r₁.val_lt⟩) (a₂ := ⟨r₂.val, r₂.val_lt⟩) (add_right_cancel h) }
  have hφ : ∀ c r, φ c r = (v r.val : ZMod (2 * m + 1)) + c := fun _ _ ↦ rfl
  have hval_succ : ∀ r : ZMod m, (r + 1).val = (r.val + 1) % m := fun r ↦ by
    rw [local_zmod_val_add_one (by omega)]; have hr := r.val_lt
    split_ifs with hlt
    · exact (Nat.mod_eq_of_lt hlt).symm
    · rw [show r.val + 1 = m by omega, Nat.mod_self]
  have hφ_diff : ∀ c r, φ c (r + 1) - φ c r =
      (v ((r.val + 1) % m) : ZMod (2 * m + 1)) - (v r.val : ZMod (2 * m + 1)) := fun c r ↦ by
    rw [hφ, hφ, hval_succ]; ring
  have hd_surj : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ i : Fin m, d i = k := by
    let g : Fin m → Fin m := fun i ↦ ⟨d i - 1, by have := hd_range i; omega⟩
    have hg_surj : Function.Surjective g :=
      Finite.injective_iff_surjective.1 fun i₁ i₂ h ↦ hd_inj (by
        have hv := congrArg Fin.val h; dsimp only [g] at hv
        have := hd_range i₁; have := hd_range i₂; omega)
    intro k hk1 hkm; obtain ⟨i, hi⟩ := hg_surj ⟨k - 1, by omega⟩
    have hv := congrArg Fin.val hi; dsimp only [g] at hv
    exact ⟨i, by have := hd_range i; omega⟩
  apply hasHDecomposition_cycleGraph_of_cover_card hm φ
  · intro c r; rw [top_adj]; intro heq
    have h0 : φ c (r + 1) - φ c r = 0 := by rw [heq, sub_self]
    rw [hφ_diff] at h0
    let idx : Fin m := ⟨r.val, r.val_lt⟩; have ⟨hp, hl⟩ := hd_range idx
    have hne0 : (d idx : ZMod (2 * m + 1)) ≠ 0 := fun hz ↦ by
      have := Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff (d idx) (2 * m + 1)).1 hz); omega
    rcases hstep idx with hs | hs
    · exact hne0 (hs.symm.trans h0)
    · exact hne0 (neg_eq_zero.1 (hs.symm.trans h0))
  · intro x y hxy; rw [top_adj] at hxy; set w := y - x
    have hw_ne0 : w.val ≠ 0 := fun h0 ↦ hxy (sub_eq_zero.1 (by
      change w = 0; rw [← ZMod.natCast_zmod_val w, h0, Nat.cast_zero])).symm
    have hw_lt : w.val < 2 * m + 1 := w.val_lt
    have hk_ex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
        (y - x = (k : ZMod (2 * m + 1)) ∨ x - y = (k : ZMod (2 * m + 1))) := by
      by_cases hle : w.val ≤ m
      · exact ⟨w.val, by omega, hle, Or.inl (ZMod.natCast_zmod_val w).symm⟩
      · refine ⟨2 * m + 1 - w.val, by omega, by omega, Or.inr ?_⟩
        have hsum : ((2 * m + 1 - w.val : ℕ) : ZMod (2 * m + 1)) +
            (w.val : ZMod (2 * m + 1)) = 0 := by
          rw [← Nat.cast_add, show 2 * m + 1 - w.val + w.val = 2 * m + 1 by omega,
            ZMod.natCast_self]
        rw [ZMod.natCast_zmod_val] at hsum; linear_combination -hsum
    obtain ⟨k, hk1, hkm, hpm⟩ := hk_ex; obtain ⟨i, rfl⟩ := hd_surj k hk1 hkm
    have horient : ∃ a₀ b₀ : ZMod (2 * m + 1), s(x, y) = s(a₀, b₀) ∧
        b₀ - a₀ = (v ((i.val + 1) % m) : ZMod (2 * m + 1)) - (v i.val : ZMod (2 * m + 1)) := by
      rcases hstep i with hs | hs
      · exact hpm.elim (fun h ↦ ⟨x, y, rfl, h.trans hs.symm⟩)
          (fun h ↦ ⟨y, x, Sym2.eq_swap, h.trans hs.symm⟩)
      · exact hpm.elim (fun h ↦ ⟨y, x, Sym2.eq_swap, by linear_combination -h - hs⟩)
          (fun h ↦ ⟨x, y, rfl, by linear_combination -h - hs⟩)
    obtain ⟨a₀, b₀, hsab, hba⟩ := horient
    let c : ZMod (2 * m + 1) := a₀ - (v i.val : ZMod (2 * m + 1))
    let r : ZMod m := (i.val : ZMod m)
    have hrv : r.val = i.val := ZMod.val_natCast_of_lt i.isLt
    have hφ1 : φ c r = a₀ := by rw [hφ, hrv]; ring
    have hφ2 : φ c (r + 1) = b₀ := by
      have hd := hφ_diff c r; rw [hrv, hφ1] at hd; linear_combination hd - hba
    exact ⟨c, r, by rw [hsab, hφ1, hφ2]⟩
  · rw [card_edgeFinset_top_eq_card_choose_two, ZMod.card, Nat.choose_two_right,
      Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
      Nat.mul_div_right _ (by omega)]

private lemma rosa_case_three {m : ℕ} (hm3 : 3 ≤ m) (hmod : m % 4 = 3) :
    (completeGraph (ZMod (2 * m + 1))).HasHDecomposition (cycleGraph m) := by
  set u := m / 4
  let t : ℕ → ℕ := fun j ↦ if hj : j < m then oddBaseSeqA m ⟨j, hj⟩ else 0
  have hpos : ∀ j < m - 1, 0 < t j := fun j hj ↦ by
    simp only [t, show j < m by omega, ↓reduceDIte, oddBaseSeqA]; split_ifs <;> omega
  have hmono : ∀ j k, j < k → k < m - 1 → t j < t k := fun j k hjk hk ↦ by
    simp only [t, show j < m by omega, show k < m by omega, ↓reduceDIte, oddBaseSeqA]
    split_ifs <;> omega
  have hlt : ∀ j < m - 1, t j < 2 * m + 1 := fun j hj ↦ by
    simp only [t, show j < m by omega, ↓reduceDIte, oddBaseSeqA]; split_ifs <;> omega
  have hv_last : zigZagVertex t (m - 1) = -((2 * u + 2 : ℕ) : ℤ) := by
    have hzero := oddBaseSeqA_sum_zero hm3 hmod
    rw [oddBase_sum_split hm3] at hzero
    have hlast : oddBaseSeqA m ⟨m - 1, by omega⟩ = 2 * u + 2 := by simp [oddBaseSeqA, u]
    have hzz : zigZagVertex t (m - 1) = (Finset.Ico 0 (m - 1)).sum (fun i ↦
        (if Even i then (1 : ℤ) else -1) *
          (if hi : i < m then (oddBaseSeqA m ⟨i, hi⟩ : ℤ) else 0)) := by
      rw [zigZagVertex_eq_sum_Ico]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Ico] at hi; simp only [t, show i < m by omega, ↓reduceDIte]
    linarith [hlast ▸ hzero]
  apply cyclicStarter_completeGraph_decomp hm3 (zigZagVertex t) (oddBaseSeqA m)
  · intro i₁ i₂ heq
    exact Fin.ext (zigZagVertex_injective_zmod (by omega) hpos hmono hlt (by omega) (by omega) heq)
  · intro i; have := i.isLt; unfold oddBaseSeqA; dsimp only; split_ifs <;> omega
  · intro i₁ i₂ heq; apply Fin.ext; have := i₁.isLt; have := i₂.isLt
    unfold oddBaseSeqA at heq; dsimp only at heq; split_ifs at heq <;> omega
  · intro i
    by_cases hlast : i.val = m - 1
    · left
      rw [show (i.val + 1) % m = 0 by rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self],
        hlast, hv_last, zigZagVertex_zero]
      have hdi : oddBaseSeqA m i = 2 * u + 2 := by
        unfold oddBaseSeqA; simp only [hlast, ↓reduceIte, u]
      rw [hdi]; push_cast; ring
    · rw [Nat.mod_eq_of_lt (by omega), zigZagVertex_succ]; simp only [t, i.isLt, ↓reduceDIte]
      by_cases he : Even i.val
      · left; simp only [he, ↓reduceIte]; push_cast; ring
      · right; simp only [he, ↓reduceIte]; push_cast; ring

private lemma rosa_case_one {m : ℕ} (hm5 : 5 ≤ m) (hmod : m % 4 = 1) :
    (completeGraph (ZMod (2 * m + 1))).HasHDecomposition (cycleGraph m) := by
  set u := m / 4; have hu : 1 ≤ u := by omega
  let t : ℕ → ℕ := fun j ↦ if j < 2 * u then j + 1 else j + 2
  let v : ℕ → ℤ := fun i ↦
    if i ≤ 4 * u - 2 then zigZagVertex t i
    else if i = 4 * u - 1 then ((2 * u + 1 : ℕ) : ℤ) else ((6 * u + 2 : ℕ) : ℤ)
  let d : Fin m → ℕ := fun i ↦
    if i.val < 4 * u - 2 then t i.val else if i.val = 4 * u - 2 then 4 * u
    else if i.val = 4 * u - 1 then 4 * u + 1 else 2 * u + 1
  have hpos : ∀ j < 4 * u - 2, 0 < t j := fun j _ ↦ by dsimp only [t]; split_ifs <;> omega
  have hmono : ∀ j k, j < k → k < 4 * u - 2 → t j < t k := fun j k hjk _ ↦ by
    dsimp only [t]; split_ifs <;> omega
  have hzz_end : zigZagVertex t (4 * u - 2) = -((2 * u - 1 : ℕ) : ℤ) := by
    rw [zigZagVertex_eq_sum_Ico,
      show Finset.Ico 0 (4 * u - 2) = Finset.Ico 0 (0 + 2 * u) ∪
        Finset.Ico (2 * u) (2 * u + 2 * (u - 1)) by
        rw [zero_add, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; omega,
      Finset.sum_union (by rw [zero_add]; exact Finset.Ico_disjoint_Ico_consecutive 0 (2 * u) _),
      sum_Ico_alt_eq (c := 1) fun i _ hi ↦ by
        simp only [t, show i < 2 * u by omega, ↓reduceIte]; push_cast; ring,
      sum_Ico_alt_eq (c := 2) fun i h1 _ ↦ by
        simp only [t, show ¬ i < 2 * u by omega, ↓reduceIte]; push_cast; ring]
    have hev : Even (2 * u) := ⟨u, by omega⟩
    simp only [Even.zero, hev, ↓reduceIte]; zify [hu, show 1 ≤ 2 * u by omega]; ring
  have hzz_bounds : ∀ i ≤ 4 * u - 2,
      -((2 * u - 1 : ℕ) : ℤ) ≤ zigZagVertex t i ∧ zigZagVertex t i ≤ (2 * u : ℤ) := fun i hi ↦ by
    have hmin : zigZagVertex t (4 * u - 2) ≤ zigZagVertex t i :=
      (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        le_of_lt (zigZagVertex_strictMin_even hpos hmono le_rfl ⟨2 * u - 1, by omega⟩ hlt)
    have hw := abs_le.1 (zigZagVertex_width_le (L := 4 * u - 2) (by omega) hpos hmono hi le_rfl)
    have ht_top : t (4 * u - 2 - 1) ≤ 4 * u - 1 := by dsimp only [t]; split_ifs <;> omega
    rw [hzz_end] at hmin hw; refine ⟨hmin, ?_⟩
    zify [show 1 ≤ 2 * u by omega, show 1 ≤ 4 * u by omega] at hmin hw ht_top ⊢; linarith
  have hv_bounds : ∀ i : Fin m, -((2 * u - 1 : ℕ) : ℤ) ≤ v i.val ∧
      v i.val ≤ ((6 * u + 2 : ℕ) : ℤ) :=
    fun i ↦ by
      dsimp only [v]; split_ifs with h1 <;> [have := hzz_bounds i.val h1; skip; skip] <;> omega
  have hv_inj_int : Function.Injective fun i : Fin m ↦ v i.val := by
    intro i₁ i₂ heq; apply Fin.ext; have h1 := i₁.isLt; have h2 := i₂.isLt
    dsimp only [v] at heq
    by_cases a1 : i₁.val ≤ 4 * u - 2 <;> by_cases b1 : i₂.val ≤ 4 * u - 2
    · simp only [a1, b1, ↓reduceIte] at heq; exact zigZagVertex_injective_int hpos hmono a1 b1 heq
    · simp only [a1, b1, ↓reduceIte] at heq; have :=
        hzz_bounds i₁.val a1; split_ifs at heq <;> omega
    · simp only [a1, b1, ↓reduceIte] at heq; have :=
        hzz_bounds i₂.val b1; split_ifs at heq <;> omega
    · simp only [a1, b1, ↓reduceIte] at heq; split_ifs at heq <;> omega
  apply cyclicStarter_completeGraph_decomp (by omega) v d
  · intro i₁ i₂ heq
    have hsub : ((v i₁.val - v i₂.val : ℤ) : ZMod (2 * m + 1)) = 0 := by
      push_cast; exact sub_eq_zero.2 heq
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * m + 1)).1 hsub with ⟨q, hq⟩
    have hb1 := hv_bounds i₁; have hb2 := hv_bounds i₂
    have hq0 : q = 0 := by
      by_contra hne; have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
      have habs : |v i₁.val - v i₂.val| < ((2 * m + 1 : ℕ) : ℤ) := by
        rw [abs_lt]; zify [show 1 ≤ 2 * u by omega] at hb1 hb2 ⊢; omega
      rw [hq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < ((2 * m + 1 : ℕ) : ℤ))] at habs; nlinarith
    exact hv_inj_int (sub_eq_zero.1 (by simp [hq, hq0]))
  · intro i; have := i.isLt; dsimp only [d, t]; split_ifs <;> omega
  · intro i₁ i₂ heq; apply Fin.ext; have := i₁.isLt; have := i₂.isLt
    dsimp only [d, t] at heq; split_ifs at heq <;> omega
  · intro i; have hi := i.isLt
    by_cases h1 : i.val < 4 * u - 2
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp only [v, show i.val + 1 ≤ 4 * u - 2 by omega, show i.val ≤
          4 * u - 2 by omega, ↓reduceIte,
        zigZagVertex_succ, d, h1]
      by_cases he : Even i.val
      · left; simp only [he, ↓reduceIte]; push_cast; ring
      · right; simp only [he, ↓reduceIte]; push_cast; ring
    · by_cases h2 : i.val = 4 * u - 2
      · left; rw [h2, show (4 * u - 2 + 1) % m = 4 * u - 1 by
          rw [show 4 * u - 2 + 1 = 4 * u - 1 by omega, Nat.mod_eq_of_lt (by omega)]]
        simp only [v, show ¬ 4 * u - 1 ≤ 4 * u - 2 by omega, le_rfl, ↓reduceIte, hzz_end, d, h2,
          lt_irrefl]
        have hnat : ((2 * u + 1 : ℕ) : ℤ) - -((2 * u - 1 : ℕ) : ℤ) = ((4 * u : ℕ) : ℤ) := by
          zify [show 1 ≤ 2 * u by omega]; ring
        simpa using congrArg (Int.cast (R := ZMod (2 * m + 1))) hnat
      · by_cases h3 : i.val = 4 * u - 1
        · left; rw [h3, show (4 * u - 1 + 1) % m = 4 * u by
            rw [show 4 * u - 1 + 1 = 4 * u by omega, Nat.mod_eq_of_lt (by omega)]]
          simp only [v, show ¬ 4 * u ≤ 4 * u - 2 by omega, show 4 * u ≠ 4 * u - 1 by omega,
            show ¬ 4 * u - 1 ≤ 4 * u - 2 by omega, ↓reduceIte, d, h3,
            show ¬ 4 * u - 1 < 4 * u - 2 by omega, show 4 * u - 1 ≠ 4 * u - 2 by omega]
          push_cast; ring
        · left; have h4 : i.val = 4 * u := by omega
          rw [h4, show (4 * u + 1) % m = 0 by rw [show 4 * u + 1 = m by omega, Nat.mod_self]]
          simp only [v, Nat.zero_le, show ¬ 4 * u ≤ 4 * u - 2 by omega,
            show 4 * u ≠ 4 * u - 1 by omega, ↓reduceIte, zigZagVertex_zero, Int.cast_zero,
            d, h4, show ¬ 4 * u < 4 * u - 2 by omega, show 4 * u ≠ 4 * u - 2 by omega]
          have h0 : ((8 * u + 3 : ℕ) : ZMod (2 * m + 1)) = 0 := by
            rw [show 8 * u + 3 = 2 * m + 1 by omega, ZMod.natCast_self]
          push_cast at h0 ⊢; linear_combination -h0

/-- **Rosa's cyclic decomposition of `K_{2m + 1}`**: for every odd integer `m ≥ 3` and every finite
vertex type `V` of cardinality `2 * m + 1`, the complete graph `completeGraph V` admits a
`C_m`-decomposition. -/
theorem odd_cycle_decomp_two_mul_add_one {V : Type*} [Fintype V] {m : ℕ}
    (hm_odd : Odd m) (hm3 : 3 ≤ m) (hcard : Fintype.card V = 2 * m + 1) :
    (completeGraph V).HasHDecomposition (cycleGraph m) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hcard' : Fintype.card (ZMod (2 * m + 1)) = Fintype.card V := by rw [ZMod.card, hcard]
  let eG : completeGraph (ZMod (2 * m + 1)) ≃g completeGraph V :=
    Iso.completeGraph (Fintype.equivOfCardEq hcard')
  suffices h : (completeGraph (ZMod (2 * m + 1))).HasHDecomposition (cycleGraph m) from
    h.congr eG Iso.refl
  obtain ⟨k, rfl⟩ := hm_odd
  by_cases hmod : (2 * k + 1) % 4 = 3
  · exact rosa_case_three hm3 hmod
  · exact rosa_case_one (by omega) (by omega)

/-! ### Halving-Shift Lemma -/

/-- First halving-shift sequence `f(j)` on `{0, ..., p - 1}`. -/
def halvingShiftF (p j : ℕ) : ℕ :=
  let h0 := (p + 1) / 2
  if Odd p then if Even j then j / 2 else j / 2 + h0
  else if Even j then j / 2 else j / 2 + h0 + 1

/-- Second halving-shift sequence `g(j)` on `{0, ..., p - 1}`. -/
def halvingShiftG (p j : ℕ) : ℕ :=
  let h0 := (p + 1) / 2
  if Odd p then if Even j then j / 2 + p + h0 else j / 2 + p + 1
  else if Even j then j / 2 + p + h0 + 1 else j / 2 + p + 1

/-- Constant sum offset `C` in `halvingShiftF p j + halvingShiftG p j = j + halvingShiftC p`. -/
def halvingShiftC (p : ℕ) : ℕ :=
  if Odd p then p + (p + 1) / 2 else p + (p + 1) / 2 + 1

/-- For every `p` and `j`, the two halving-shift sequences satisfy `f(j) + g(j) = j + C`. -/
@[simp] theorem halvingShift_sum (p j : ℕ) :
    halvingShiftF p j + halvingShiftG p j = j + halvingShiftC p := by
  unfold halvingShiftF halvingShiftG halvingShiftC; dsimp only
  by_cases hp : Odd p <;> by_cases hj : Even j
  all_goals simp only [hp, hj, ↓reduceIte]; rw [Nat.even_iff] at hj; omega

/-- The `2 * p` values `halvingShiftF p j` and `halvingShiftG p j` (`0 ≤ j < p`) are pairwise
distinct elements of `{0, ..., 2 * p}`. -/
theorem halvingShift_disjoint (p : ℕ) :
    Function.Injective (Sum.elim (fun j : Fin p ↦ halvingShiftF p j.val)
      (fun j : Fin p ↦ halvingShiftG p j.val)) ∧
    ∀ j : Fin p, halvingShiftF p j.val ≤ 2 * p ∧ halvingShiftG p j.val ≤ 2 * p := by
  refine ⟨fun x y heq ↦ ?_, fun j ↦ ?_⟩
  · rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr, halvingShiftF, halvingShiftG] at heq
    · congr 1; apply Fin.ext; have := j₁.isLt; have := j₂.isLt
      by_cases hp : Odd p <;> by_cases e1 : Even j₁.val <;> by_cases e2 : Even j₂.val <;>
        (simp only [hp, e1, e2, ↓reduceIte] at heq; rw [Nat.odd_iff] at hp;
          rw [Nat.even_iff] at e1 e2; omega)
    · exfalso; have := j₁.isLt; have := j₂.isLt
      by_cases hp : Odd p <;> by_cases e1 : Even j₁.val <;> by_cases e2 : Even j₂.val <;>
        (simp only [hp, e1, e2, ↓reduceIte] at heq; rw [Nat.odd_iff] at hp;
          rw [Nat.even_iff] at e1 e2; omega)
    · exfalso; have := j₁.isLt; have := j₂.isLt
      by_cases hp : Odd p <;> by_cases e1 : Even j₁.val <;> by_cases e2 : Even j₂.val <;>
        (simp only [hp, e1, e2, ↓reduceIte] at heq; rw [Nat.odd_iff] at hp;
          rw [Nat.even_iff] at e1 e2; omega)
    · congr 1; apply Fin.ext; have := j₁.isLt; have := j₂.isLt
      by_cases hp : Odd p <;> by_cases e1 : Even j₁.val <;> by_cases e2 : Even j₂.val <;>
        (simp only [hp, e1, e2, ↓reduceIte] at heq; rw [Nat.odd_iff] at hp;
          rw [Nat.even_iff] at e1 e2; omega)
  · have hj := j.isLt; unfold halvingShiftF halvingShiftG; dsimp only
    by_cases hp : Odd p <;> by_cases ej : Even j.val <;>
      (simp only [hp, ej, ↓reduceIte]; rw [Nat.odd_iff] at hp; rw [Nat.even_iff] at ej; omega)

/-! ### Difference-Pool Parameterization and Lifting Combinator -/

/-- Balanced integer representative of `z : ZMod b` in `[-(b / 2), b / 2]`. -/
def balRep (b : ℕ) (z : ZMod b) : ℤ :=
  if z.val ≤ b / 2 then (z.val : ℤ) else (z.val : ℤ) - (b : ℤ)

/-- For odd `b`, `balRep b z` lies in `[-(b / 2), b / 2]`. -/
theorem balRep_bounds {b : ℕ} (hb : Odd b) (z : ZMod b) :
    -((b / 2 : ℕ) : ℤ) ≤ balRep b z ∧ balRep b z ≤ (b / 2 : ℕ) := by
  obtain ⟨β, rfl⟩ := hb; have : NeZero (2 * β + 1) := ⟨by omega⟩; have hz := z.val_lt
  unfold balRep; split_ifs <;> omega

/-- Casting `balRep b z` back to `ZMod b` recovers `z`. -/
theorem balRep_cast {b : ℕ} (hb : 0 < b) (z : ZMod b) :
    (balRep b z : ZMod b) = z := by
  have : NeZero b := ⟨by omega⟩; unfold balRep; split_ifs <;> simp

/-- For `0 < b`, `balRep b` is injective. -/
theorem balRep_inj {b : ℕ} (hb : 0 < b) : Function.Injective (balRep b) := fun z₁ z₂ h ↦ by
  have := congrArg (Int.cast (R := ZMod b)) h; rwa [balRep_cast hb, balRep_cast hb] at this

private lemma isUnit_zmod_imp_coprime {b : ℕ} {u : ℤ}
    (hu : IsUnit (u : ZMod b)) : Nat.Coprime u.natAbs b := by
  have hpm : (u : ZMod b) = (u.natAbs : ZMod b) ∨ (u : ZMod b) = -(u.natAbs : ZMod b) := by
    rcases Int.natAbs_eq u with h | h
    · exact Or.inl (by have := congrArg (Int.cast (R := ZMod b)) h; simpa using this)
    · exact Or.inr (by have := congrArg (Int.cast (R := ZMod b)) h; simpa using this)
  rcases hpm with h | h
  · rw [h] at hu; exact (ZMod.isUnit_iff_coprime u.natAbs b).1 hu
  · rw [h] at hu; have h' := hu.neg; rw [neg_neg] at h'
    exact (ZMod.isUnit_iff_coprime u.natAbs b).1 h'

/-- For odd `b`, `2` is a unit in `ZMod b`. -/
theorem isUnit_two_zmod_of_odd {b : ℕ} (hb : Odd b) : IsUnit (2 : ZMod b) := by
  have h : IsUnit ((2 : ℕ) : ZMod b) := (ZMod.isUnit_iff_coprime 2 b).2 (Nat.coprime_two_left.2 hb)
  simpa using h

private lemma pool_abs_bounds {b s r : ℕ} (hb : Odd b) (hs : 2 ≤ s) {w : ℤ}
    (hr : 1 ≤ r ∧ r ≤ s)
    (hw : if r < s then -((b / 2 : ℕ) : ℤ) ≤ w ∧ w ≤ (b / 2 : ℕ)
          else 0 ≤ w ∧ w < (b / 2 : ℕ)) :
    1 ≤ (w * ((2 * s : ℕ) : ℤ) + (r : ℤ)).natAbs ∧
    (w * ((2 * s : ℕ) : ℤ) + (r : ℤ)).natAbs < b * s := by
  obtain ⟨β, rfl⟩ := hb; rw [show (2 * β + 1) / 2 = β by omega] at hw
  set val : ℤ := w * ((2 * s : ℕ) : ℤ) + (r : ℤ)
  have hne0 : val ≠ 0 := by
    split_ifs at hw with hlt
    · rcases le_or_gt 0 w with hw0 | hw0
      · have : 0 ≤ w * ((2 * s : ℕ) : ℤ) := by nlinarith
        dsimp only [val]; omega
      · have : w * ((2 * s : ℕ) : ℤ) ≤ -((2 * s : ℕ) : ℤ) := by nlinarith
        dsimp only [val]; omega
    · have : 0 ≤ w * ((2 * s : ℕ) : ℤ) := by nlinarith
      dsimp only [val]; omega
  have habs_lt : |val| < (((2 * β + 1) * s : ℕ) : ℤ) := by
    rw [abs_lt]; dsimp only [val]; push_cast
    split_ifs at hw <;> constructor <;> nlinarith
  refine ⟨Int.natAbs_pos.2 hne0, ?_⟩
  have : (val.natAbs : ℤ) < (((2 * β + 1) * s : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact habs_lt
  exact_mod_cast this

private lemma pool_abs_inj {s : ℕ} (hs : 2 ≤ s) {r₁ r₂ : ℕ} {w₁ w₂ : ℤ}
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ s) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ s)
    (hw₁ : r₁ = s → 0 ≤ w₁) (hw₂ : r₂ = s → 0 ≤ w₂)
    (heq : (w₁ * ((2 * s : ℕ) : ℤ) + (r₁ : ℤ)).natAbs =
      (w₂ * ((2 * s : ℕ) : ℤ) + (r₂ : ℤ)).natAbs) :
    r₁ = r₂ ∧ w₁ = w₂ := by
  rcases Int.natAbs_eq_natAbs_iff.1 heq with h | h
  · have hM : (2 * (s : ℤ)) ∣ (r₁ : ℤ) - (r₂ : ℤ) := ⟨w₂ - w₁, by push_cast at h; linarith⟩
    rcases hM with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne; have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
      have habs : |(r₁ : ℤ) - (r₂ : ℤ)| < 2 * (s : ℤ) := by rw [abs_lt]; omega
      rw [hq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (s : ℤ))] at habs; nlinarith
    have hr_eq : r₁ = r₂ := by
      have : (r₁ : ℤ) - (r₂ : ℤ) = 0 := by simp [hq, hq0]
      omega
    subst hr_eq
    exact ⟨rfl, mul_right_cancel₀ (by omega : ((2 * s : ℕ) : ℤ) ≠ 0) (by linarith)⟩
  · exfalso
    have hM : (2 * (s : ℤ)) ∣ (r₁ : ℤ) + (r₂ : ℤ) := ⟨-(w₁ + w₂), by push_cast at h; linarith⟩
    rcases hM with ⟨q, hq⟩
    have hq1 : q = 1 := by
      have : 2 ≤ (r₁ : ℤ) + (r₂ : ℤ) ∧ (r₁ : ℤ) + (r₂ : ℤ) ≤ 2 * (s : ℤ) := by omega
      nlinarith
    have hrs : r₁ = s ∧ r₂ = s := by
      have : (r₁ : ℤ) + (r₂ : ℤ) = 2 * (s : ℤ) := by rw [hq, hq1, mul_one]
      omega
    have hw1p := hw₁ hrs.1; have hw2p := hw₂ hrs.2
    push_cast at h; nlinarith

/-- Difference-pool lifting criterion: given `p` zero-sum base `a`-tuples `(x j, σ j)` modulo
`2 * s` with pairwise distinct modular partial sums and integer pool lifts `w j i` yielding
disjoint `(pool, w)` pairs and unit net period shifts modulo `b`,
`completeGraph (Option (ZMod (2 * h)))` admits a `C_m`-decomposition. -/
theorem odd_cycle_decomp_completeGraph_of_pool_lifts {m h a b s p : ℕ}
    (hm_odd : Odd m) (hb_odd : Odd b) (hh : 2 ≤ h) (ha : 3 ≤ a) (hb : 3 ≤ b) (hs : 2 ≤ s)
    (hab : a * b = m) (hbs : b * s = h) (hap : a * p = h - 1 - (m - 3) / 2)
    (hm3 : 3 ≤ m) (hmlt : (m - 3) / 2 ≤ h - 1)
    (x : Fin p → Fin a → ℕ) (σ : Fin p → Fin a → ℤ) (w : Fin p → Fin a → ℤ)
    (hσ : ∀ j i, σ j i = 1 ∨ σ j i = -1)
    (hx : ∀ j i, 1 ≤ x j i ∧ x j i < 2 * s)
    (hzero : ∀ j, Finset.univ.sum (fun i : Fin a ↦ σ j i * (x j i : ℤ)) = 0)
    (hP_inj : ∀ j, Function.Injective fun i : Fin a ↦
      (blockPartialSum (fun r ↦ σ j r * (x j r : ℤ)) i.val : ZMod (2 * s)))
    (hw_bounds : ∀ j i,
      if min (x j i) (2 * s - x j i) < s then
        -((b / 2 : ℕ) : ℤ) ≤ w j i ∧ w j i ≤ (b / 2 : ℕ)
      else 0 ≤ w j i ∧ w j i < (b / 2 : ℕ))
    (hpw_inj : Function.Injective fun ji : Fin p × Fin a ↦
      (min (x ji.1 ji.2) (2 * s - x ji.1 ji.2), w ji.1 ji.2))
    (hu_unit : ∀ j : Fin p, IsUnit ((Finset.univ.sum fun i : Fin a ↦
      (if x j i ≤ s then σ j i else -σ j i) * w j i +
      (if x j i ≤ s then 0 else -σ j i) : ℤ) : ZMod b)) :
    (completeGraph (Option (ZMod (2 * h)))).HasHDecomposition (cycleGraph m) := by
  rw [completeGraph_option_eq_reflected (by omega)]
  let pool : Fin p → Fin a → ℕ := fun j i ↦ min (x j i) (2 * s - x j i)
  let eps : Fin p → Fin a → ℤ := fun j i ↦ if x j i ≤ s then σ j i else -σ j i
  let c0 : Fin p → Fin a → ℤ := fun j i ↦ if x j i ≤ s then 0 else -σ j i
  let raw : Fin p → Fin a → ℤ := fun j i ↦ w j i * ((2 * s : ℕ) : ℤ) + (pool j i : ℤ)
  let d : Fin p → Fin a → ℕ := fun j i ↦ (raw j i).natAbs
  let σ' : Fin p → Fin a → ℤ := fun j i ↦ eps j i * (if 0 ≤ raw j i then 1 else -1)
  let u : Fin p → ℤ := fun j ↦ Finset.univ.sum fun i : Fin a ↦ eps j i * w j i + c0 j i
  have hstep_eq : ∀ j i, σ' j i * (d j i : ℤ) =
      (eps j i * w j i + c0 j i) * ((2 * s : ℕ) : ℤ) + σ j i * (x j i : ℤ) := by
    intro j i
    have hraw : (if 0 ≤ raw j i then (1 : ℤ) else -1) * (d j i : ℤ) = raw j i := by
      dsimp only [d]; rw [Int.natCast_natAbs]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h0), neg_neg]
    have hmul : σ' j i * (d j i : ℤ) = eps j i * raw j i := by dsimp only [σ']; rw [mul_assoc, hraw]
    rw [hmul]; dsimp only [raw, eps, c0, pool]; have hxi := hx j i
    by_cases hle : x j i ≤ s
    · simp only [hle, min_eq_left (by omega : x j i ≤ 2 * s - x j i), ↓reduceIte]; ring
    · simp only [hle, min_eq_right (by omega : 2 * s - x j i ≤ x j i), ↓reduceIte]
      have hcast : ((2 * s - x j i : ℕ) : ℤ) = ((2 * s : ℕ) : ℤ) - (x j i : ℤ) := by
        zify [show x j i ≤ 2 * s by omega]
      rw [hcast]; ring
  apply odd_cycle_decomp_of_block_tuples hm_odd hh (by omega) (by omega) hs hab hbs hap hm3 hmlt
    d σ' u
  · intro j i; rcases hσ j i with h1 | h1 <;> dsimp only [σ', eps] <;> split_ifs <;> simp [h1]
  · intro j i; have hxi := hx j i
    have hpool : 1 ≤ pool j i ∧ pool j i ≤ s := by dsimp only [pool]; omega
    rw [← hbs]; exact pool_abs_bounds hb_odd hs hpool (hw_bounds j i)
  · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
    have hxi1 := hx j₁ i₁; have hxi2 := hx j₂ i₂
    have hp1 : 1 ≤ pool j₁ i₁ ∧ pool j₁ i₁ ≤ s := by dsimp only [pool]; omega
    have hp2 : 1 ≤ pool j₂ i₂ ∧ pool j₂ i₂ ≤ s := by dsimp only [pool]; omega
    have hw1 : pool j₁ i₁ = s → 0 ≤ w j₁ i₁ := fun hs1 ↦ by
      have h := hw_bounds j₁ i₁; change if pool j₁ i₁ < s then _ else _ at h
      rw [hs1] at h; simp only [lt_irrefl, ↓reduceIte] at h; exact h.1
    have hw2 : pool j₂ i₂ = s → 0 ≤ w j₂ i₂ := fun hs2 ↦ by
      have h := hw_bounds j₂ i₂; change if pool j₂ i₂ < s then _ else _ at h
      rw [hs2] at h; simp only [lt_irrefl, ↓reduceIte] at h; exact h.1
    obtain ⟨hpeq, hweq⟩ := pool_abs_inj hs hp1 hp2 hw1 hw2 heq
    exact hpw_inj (Prod.ext hpeq hweq)
  · intro j
    have hM0 : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
    have hmod : ∀ k ≤ a - 1,
        (blockPartialSum (fun r ↦ σ' j r * (d j r : ℤ)) k : ZMod (2 * s)) =
          (blockPartialSum (fun r ↦ σ j r * (x j r : ℤ)) k : ZMod (2 * s)) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [blockPartialSum_succ _ (by omega), blockPartialSum_succ _ (by omega), hstep_eq]
        push_cast at hM0 ⊢; rw [ih (by omega)]
        linear_combination ((eps j ⟨k, by omega⟩ : ZMod (2 * s)) * w j ⟨k, by omega⟩ +
          c0 j ⟨k, by omega⟩) * hM0
    intro i₁ i₂ heq; dsimp only at heq
    rw [hmod i₁.val (by omega), hmod i₂.val (by omega)] at heq
    exact hP_inj j heq
  · intro j
    have hexp : Finset.univ.sum (fun i : Fin a ↦ σ' j i * (d j i : ℤ)) =
        u j * ((2 * s : ℕ) : ℤ) + Finset.univ.sum (fun i : Fin a ↦ σ j i * (x j i : ℤ)) := by
      dsimp only [u]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hstep_eq j i
    rw [hexp, hzero j, add_zero]
  · intro j; exact isUnit_zmod_imp_coprime (hu_unit j)

end PaperLib.SimpleGraph
