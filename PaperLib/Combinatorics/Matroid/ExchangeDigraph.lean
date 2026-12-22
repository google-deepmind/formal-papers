module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Matroid.BasisExchange

import PaperLib.Combinatorics.Digraph.Acyclic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.GroupTheory.Perm.List

/-!
# Directed Matroid Exchange Digraphs and Schrijver's Matching Exchange Theorem

This module develops the directed matroid exchange graph `Matroid.exchangeDigraph M I` on arbitrary
universe-polymorphic ground carriers `α : Type*`, its fundamental-circuit in-neighbor closure
properties at a base, exchange matchings in the bipartite subgraph induced on `I ∆ J`, Schrijver's
Matching Exchange Theorem (*Combinatorial Optimization*, Ch. 39, Cor. 39.12a and Thm. 39.13)
under standard Lean axioms, base specializations for infinite matroids with finite symmetric
difference, and concrete positive and negative separation witnesses on `Fin 2` and `Fin 4`.

1. **Directed matroid exchange graph (`def:matroid_exchange_digraph`)**:
   `Matroid.exchangeDigraph M I` has directed arc `x → y` whenever `x ∈ I`, `y ∈ M.E \ I`, and
   `M.Indep (insert y (I \ {x}))`. It is universally loopless and specializes at a base `B` to the
   basis-exchange condition `M.IsBase (insert y (B \ {x}))`.
2. **Fundamental circuit and in-neighbor closure (`prop:matroid_fund_circuit_exchange`)**:
   for a base `B` and `e ∈ M.E \ B`, membership `f ∈ M.fundCircuit e B` holds iff
   `f ∈ insert e B` and `M.IsBase (insert e B \ {f})`, giving
   `M.fundCircuit e B = insert e {f ∈ B | M.IsBase (insert e (B \ {f}))}` and placing `e` inside
   the closure of its in-neighbors in `M.exchangeDigraph B` (and more generally for `M.Indep I`
   whenever `e ∈ M.closure I \ I`).
3. **Exchange matchings (`def:matroid_exchange_matching`)**:
   an exchange matching `f : ↑(I \ J) ≃ ↑(J \ I)` pairs each `x ∈ I \ J` with an out-neighbor
   `f x ∈ J \ I` in `M.exchangeDigraph I`, and `M.IsUniqueExchangeMatching I J` asserts existence
   and uniqueness of such a bijection.
4. **Schrijver's Matching Exchange Theorem (`thm:matroid_schrijver_matching_exchange`)**:
   - **Existence**: any two finite independent sets `I, J` of equal cardinality admit an exchange
     matching (`Matroid.Indep.exists_exchangeMatching_of_indep`, proved via Hall's marriage
     theorem; note that `J.Finite` is explicitly required alongside `I.ncard = J.ncard` to guard
     against the `Set.Infinite.ncard = 0` convention when `I = ∅` and `J` is infinite, and an
     `encard` variant without `J.Finite` is also provided).
   - **Independence from uniqueness**: if `M.Indep I`, `(I \ J).Finite`, and
     `M.IsUniqueExchangeMatching I J`, then `M.Indep J` (proved by showing the auxiliary
     shortcut digraph on `↑(I \ J)` is acyclic via permutation cycle-switching and inducting along a
     topological ordering using fundamental circuits).
   - **Base specializations**: both directions specialize directly to arbitrary bases `B, B'`
     with `(B \ B').Finite` (`Matroid.IsBase.exists_exchangeMatching_of_isBase` and
     `Matroid.IsBase.isBase_of_unique_exchangeMatching`).
5. **Concrete separation witnesses (`rem:matroid_exchange_digraph_witnesses`)**:
   witnesses on `U_{1,2}` (`Fin 2`), `U_{2,4}` (`Fin 4`), and rank-`2` parallel-pair pullbacks
   on `Fin 4` demonstrating non-vacuity of `IsUniqueExchangeMatching`, failure of the converse for
   disjoint bases in `U_{2,4}`, failure of `M.Indep J` when uniqueness fails (`K_{2,2}` with a
   parallel pair), and a nontrivial size-`2` asymmetric DAG unique matching.

## Main declarations

- `Matroid.exchangeDigraph`, `Matroid.exchangeDigraph_def`, `Matroid.exchangeDigraph_adj`,
  `Matroid.exchangeDigraph_isLoopless`, `Matroid.IsBase.exchangeDigraph_adj_iff_isBase`
- `Matroid.IsBase.mem_fundCircuit_iff_isBase`, `Matroid.IsBase.fundCircuit_eq_insert_filter`,
  `Matroid.Indep.mem_closure_inNeighbors_exchangeDigraph`,
  `Matroid.IsBase.mem_closure_inNeighbors_exchangeDigraph`
- `Matroid.IsExchangeMatching`, `Matroid.isExchangeMatching_def`,
  `Matroid.isExchangeMatching_iff`, `Matroid.IsExchangeMatching.adj`,
  `Matroid.IsUniqueExchangeMatching`, `Matroid.isUniqueExchangeMatching_def`,
  `Matroid.isUniqueExchangeMatching_iff`
- `Matroid.Indep.exists_exchangeMatching_of_indep`,
  `Matroid.Indep.exists_exchangeMatching_of_indep_encard`,
  `Matroid.Indep.indep_of_sdiff_finite_unique_exchangeMatching`,
  `Matroid.Indep.indep_of_unique_exchangeMatching`,
  `Matroid.IsBase.exists_exchangeMatching_of_isBase`,
  `Matroid.IsBase.isBase_of_unique_exchangeMatching`
- `Matroid.exchangeDigraph_unif_one_two_adj`,
  `Matroid.isUniqueExchangeMatching_unif_two_four`,
  `Matroid.exists_exchangeMatching_and_not_unique_unif_two_four`,
  `Matroid.exists_rankTwo_parallel_exchangeMatching_dep`,
  `Matroid.exists_rankTwo_nontrivial_unique_exchangeMatching`

## References

* Hannaneh Akrami, Siyue Liu, Roshan Raj, László A. Végh, *Matroids are Equitable*,
  arXiv:2507.12100 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Function

namespace Matroid

/-! ### 1. The Directed Matroid Exchange Graph -/

section ExchangeDigraph

variable {α : Type*} {M : Matroid α} {I B : Set α} {x y : α}

/-- The directed matroid exchange graph `M.exchangeDigraph I`: there is a directed arc from `x`
to `y` if and only if `x ∈ I`, `y ∈ M.E \ I`, and `insert y (I \ {x})` is independent in `M`. -/
def exchangeDigraph (M : Matroid α) (I : Set α) : Digraph α where
  Adj x y := x ∈ I ∧ y ∈ M.E \ I ∧ M.Indep (insert y (I \ {x}))

/-- Unfolded definition of `Matroid.exchangeDigraph`. -/
theorem exchangeDigraph_def (M : Matroid α) (I : Set α) :
    M.exchangeDigraph I =
      ⟨fun x y ↦ x ∈ I ∧ y ∈ M.E \ I ∧ M.Indep (insert y (I \ {x}))⟩ := by
  rfl

/-- Adjacency characterization of `Matroid.exchangeDigraph`. -/
@[simp, grind =]
theorem exchangeDigraph_adj {M : Matroid α} {I : Set α} {x y : α} :
    (M.exchangeDigraph I).Adj x y ↔ x ∈ I ∧ y ∈ M.E \ I ∧ M.Indep (insert y (I \ {x})) :=
  Iff.rfl

/-- The directed matroid exchange graph `M.exchangeDigraph I` is loopless for every `I`. -/
theorem exchangeDigraph_isLoopless (M : Matroid α) (I : Set α) :
    (M.exchangeDigraph I).IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ h ↦ h.2.1.2 h.1

/-- At a base `B` of `M`, for `x ∈ B` and `y ∈ M.E \ B`, there is an arc `x → y` in
`M.exchangeDigraph B` if and only if `insert y (B \ {x})` is a base of `M`. -/
theorem IsBase.exchangeDigraph_adj_iff_isBase (hB : M.IsBase B) (hx : x ∈ B) (hy : y ∈ M.E \ B) :
    (M.exchangeDigraph B).Adj x y ↔ M.IsBase (insert y (B \ {x})) := by
  rw [exchangeDigraph_adj, and_iff_right hx, and_iff_right hy]
  exact ⟨hB.exchange_isBase_of_indep hy.2, IsBase.indep⟩

end ExchangeDigraph

/-! ### 2. Fundamental Circuit and In-Neighbor Closure -/

section FundCircuit

variable {α : Type*} {M : Matroid α} {I B : Set α} {e f : α}

/-- For a base `B` of `M` and `e ∈ M.E \ B`, an element `f` belongs to the fundamental circuit
`M.fundCircuit e B` if and only if `f ∈ insert e B` and `insert e B \ {f}` is a base of `M`. -/
theorem IsBase.mem_fundCircuit_iff_isBase (hB : M.IsBase B) (he : e ∈ M.E \ B) :
    f ∈ M.fundCircuit e B ↔ f ∈ insert e B ∧ M.IsBase (insert e B \ {f}) := by
  have hecl : e ∈ M.closure B := hB.closure_eq ▸ he.1
  rw [hB.indep.mem_fundCircuit_iff hecl he.2]
  refine ⟨fun hI ↦ ?_, fun h ↦ h.2.indep⟩
  have hmem : f ∈ insert e B := by
    by_contra hf
    have heq : insert e B \ {f} = insert e B := sdiff_singleton_eq_self hf
    rw [heq] at hI
    exact (hB.indep.insert_dep_iff.mpr ⟨hecl, he.2⟩).not_indep hI
  refine ⟨hmem, ?_⟩
  rcases mem_insert_iff.mp hmem with rfl | hfB
  · simpa [sdiff_singleton_eq_self he.2] using hB
  · exact hB.exchange_isBase_of_indep' hfB he.2 hI

/-- For a base `B` of `M` and `e ∈ M.E \ B`, the fundamental circuit `M.fundCircuit e B` equals
`insert e {f ∈ B | M.IsBase (insert e (B \ {f}))}`. -/
theorem IsBase.fundCircuit_eq_insert_filter (hB : M.IsBase B) (he : e ∈ M.E \ B) :
    M.fundCircuit e B = insert e {f ∈ B | M.IsBase (insert e (B \ {f}))} := by
  ext f
  rw [hB.mem_fundCircuit_iff_isBase he, mem_insert_iff, mem_insert_iff, mem_sep_iff]
  by_cases hfe : f = e
  · subst hfe
    simp [sdiff_singleton_eq_self he.2, hB]
  · simp only [hfe, false_or]
    refine and_congr_right fun _ ↦ ?_
    have hne : e ≠ f := fun h ↦ hfe h.symm
    rw [insert_sdiff_singleton_comm hne]

/-- For an independent set `I` of `M` and `e ∈ M.closure I \ I`, `e` lies in the closure of its
in-neighbors `{x : α | (M.exchangeDigraph I).Adj x e}` in `M.exchangeDigraph I`. -/
theorem Indep.mem_closure_inNeighbors_exchangeDigraph (hI : M.Indep I) (hecl : e ∈ M.closure I)
    (heI : e ∉ I) :
    e ∈ M.closure {x : α | (M.exchangeDigraph I).Adj x e} := by
  have hC : M.IsCircuit (M.fundCircuit e I) := hI.fundCircuit_isCircuit hecl heI
  have hcl : e ∈ M.closure (M.fundCircuit e I \ {e}) :=
    hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e I)
  refine M.closure_subset_closure (fun x hx ↦ ?_) hcl
  have hxI : x ∈ I := (M.fundCircuit_subset_insert e I hx.1).resolve_left hx.2
  have hInd : M.Indep (insert e (I \ {x})) := by
    rw [insert_sdiff_singleton_comm (Ne.symm hx.2)]
    exact (hI.mem_fundCircuit_iff hecl heI).mp hx.1
  exact ⟨hxI, ⟨M.mem_ground_of_mem_closure hecl, heI⟩, hInd⟩

/-- For a base `B` of `M` and `e ∈ M.E \ B`, `e` belongs to the closure of its in-neighbors
`{x : α | (M.exchangeDigraph B).Adj x e}` in `M.exchangeDigraph B`. -/
theorem IsBase.mem_closure_inNeighbors_exchangeDigraph (hB : M.IsBase B) (he : e ∈ M.E \ B) :
    e ∈ M.closure {x : α | (M.exchangeDigraph B).Adj x e} :=
  hB.indep.mem_closure_inNeighbors_exchangeDigraph (hB.closure_eq ▸ he.1) he.2

end FundCircuit

/-! ### 3. Exchange Matchings in `D(I)[I ∆ J]` -/

section ExchangeMatching

variable {α : Type*}

/-- A bijection `f : ↑(I \ J) ≃ ↑(J \ I)` is an exchange matching for `(I, J)` in `M` if every
`x : ↑(I \ J)` has an arc `x.1 → (f x).1` in `M.exchangeDigraph I`. -/
def IsExchangeMatching (M : Matroid α) (I J : Set α) (f : ↑(I \ J) ≃ ↑(J \ I)) : Prop :=
  ∀ x : ↑(I \ J), (M.exchangeDigraph I).Adj x.val (f x).val

/-- Unfolded definition of `Matroid.IsExchangeMatching`. -/
theorem isExchangeMatching_def (M : Matroid α) (I J : Set α) (f : ↑(I \ J) ≃ ↑(J \ I)) :
    M.IsExchangeMatching I J f = ∀ x : ↑(I \ J), (M.exchangeDigraph I).Adj x.val (f x).val := by
  rfl

/-- Characterization of `Matroid.IsExchangeMatching`. -/
@[simp, grind =]
theorem isExchangeMatching_iff {M : Matroid α} {I J : Set α} {f : ↑(I \ J) ≃ ↑(J \ I)} :
    M.IsExchangeMatching I J f ↔ ∀ x : ↑(I \ J), (M.exchangeDigraph I).Adj x.val (f x).val :=
  Iff.rfl

/-- Every exchange matching `f` sends `x : ↑(I \ J)` to an out-neighbor `(f x).1` of `x.1` in
`M.exchangeDigraph I`. -/
theorem IsExchangeMatching.adj {M : Matroid α} {I J : Set α} {f : ↑(I \ J) ≃ ↑(J \ I)}
    (hf : M.IsExchangeMatching I J f) (x : ↑(I \ J)) :
    (M.exchangeDigraph I).Adj x.val (f x).val :=
  hf x

/-- Predicate asserting that `M.exchangeDigraph I` admits a unique exchange matching between
`I \ J` and `J \ I`. -/
def IsUniqueExchangeMatching (M : Matroid α) (I J : Set α) : Prop :=
  ∃! f : ↑(I \ J) ≃ ↑(J \ I), M.IsExchangeMatching I J f

/-- Unfolded definition of `Matroid.IsUniqueExchangeMatching`. -/
theorem isUniqueExchangeMatching_def (M : Matroid α) (I J : Set α) :
    M.IsUniqueExchangeMatching I J = ∃! f : ↑(I \ J) ≃ ↑(J \ I), M.IsExchangeMatching I J f := by
  rfl

/-- Characterization of `Matroid.IsUniqueExchangeMatching`. -/
@[simp, grind =]
theorem isUniqueExchangeMatching_iff {M : Matroid α} {I J : Set α} :
    M.IsUniqueExchangeMatching I J ↔ ∃! f : ↑(I \ J) ≃ ↑(J \ I), M.IsExchangeMatching I J f :=
  Iff.rfl

end ExchangeMatching

/-! ### 4. Schrijver's Matching Exchange Theorem -/

section Schrijver

variable {α : Type*} {M : Matroid α} {I J B₁ B₂ B B' : Set α}

/-- **Schrijver's Matching Exchange Theorem (Existence, Cor. 39.12a)**: if `I` and `J` are finite
independent sets of `M` with `I.ncard = J.ncard`, then there exists an exchange matching
`f : ↑(I \ J) ≃ ↑(J \ I)` in `M.exchangeDigraph I`. Note that `hJfin` guards against Mathlib's
`Set.Infinite.ncard = 0` convention when `I = ∅` and `J` is infinite. -/
theorem Indep.exists_exchangeMatching_of_indep (hI : M.Indep I) (hJ : M.Indep J)
    (hIfin : I.Finite) (hJfin : J.Finite) (hcard : I.ncard = J.ncard) :
    ∃ f : ↑(I \ J) ≃ ↑(J \ I), M.IsExchangeMatching I J f := by
  classical
  have hfin₁ : (I \ J).Finite := hIfin.sdiff
  have hfin₂ : (J \ I).Finite := hJfin.sdiff
  let _ : Fintype ↑(I \ J) := hfin₁.fintype
  let _ : Fintype ↑(J \ I) := hfin₂.fintype
  let t : ↑(I \ J) → Finset ↑(J \ I) :=
    fun x ↦ Finset.univ.filter fun y ↦ (M.exchangeDigraph I).Adj x.val y.val
  have hHall : ∀ s : Finset ↑(I \ J), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp
    let S : Set α := Subtype.val '' (s : Set ↑(I \ J))
    let T : Set α := Subtype.val '' ((s.biUnion t : Finset ↑(J \ I)) : Set ↑(J \ I))
    have hSI : S ⊆ I := by rintro _ ⟨x, _, rfl⟩; exact x.property.1
    have hSJ : Disjoint S J := Set.disjoint_left.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.property.2)
    have hcl : J ⊆ M.closure ((I \ S) ∪ T) := by
      intro y hyJ
      by_cases hyI : y ∈ I
      · refine M.mem_closure_of_mem' (Or.inl ⟨hyI, ?_⟩) (hJ.subset_ground hyJ)
        exact fun hyS ↦ (Set.disjoint_left.mp hSJ hyS) hyJ
      by_cases hyT : y ∈ T
      · exact M.mem_closure_of_mem' (Or.inr hyT) (hJ.subset_ground hyJ)
      have hyE : y ∈ M.E := hJ.subset_ground hyJ
      have hycl : y ∈ M.closure I := by
        by_contra hyncl
        obtain ⟨x₀, hx₀s⟩ := hsne
        have hyncl' : y ∉ M.closure (I \ {x₀.val}) :=
          fun h ↦ hyncl (M.closure_subset_closure sdiff_subset h)
        have hInd : M.Indep (insert y (I \ {x₀.val})) :=
          (hI.subset sdiff_subset).insert_indep_iff_of_notMem (fun h ↦ hyI h.1) |>.mpr
            ⟨hyE, hyncl'⟩
        have hadj : (M.exchangeDigraph I).Adj x₀.val y := ⟨x₀.property.1, ⟨hyE, hyI⟩, hInd⟩
        apply hyT
        refine ⟨⟨y, hyJ, hyI⟩, ?_, rfl⟩
        simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe]
        exact ⟨x₀, hx₀s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
      have hC : M.IsCircuit (M.fundCircuit y I) := hI.fundCircuit_isCircuit hycl hyI
      refine M.closure_subset_closure ?_
        (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit y I))
      intro z hz
      have hzI : z ∈ I := (M.fundCircuit_subset_insert y I hz.1).resolve_left hz.2
      refine Or.inl ⟨hzI, ?_⟩
      rintro ⟨x, hxs, rfl⟩
      have hInd : M.Indep (insert y (I \ {x.val})) := by
        rw [insert_sdiff_singleton_comm (Ne.symm hz.2)]
        exact (hI.mem_fundCircuit_iff hycl hyI).mp hz.1
      have hadj : (M.exchangeDigraph I).Adj x.val y := ⟨x.property.1, ⟨hyE, hyI⟩, hInd⟩
      apply hyT
      refine ⟨⟨y, hyJ, hyI⟩, ?_, rfl⟩
      simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe]
      exact ⟨x, hxs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    have hsp : I.encard ≤ ((I \ S) ∪ T).encard := by
      calc I.encard = J.encard := by rw [← hIfin.cast_ncard_eq, hcard, hJfin.cast_ncard_eq]
        _ = M.eRk J := hJ.eRk_eq_encard.symm
        _ ≤ M.eRk (M.closure ((I \ S) ∪ T)) := M.eRk_mono hcl
        _ = M.eRk ((I \ S) ∪ T) := M.eRk_closure_eq _
        _ ≤ ((I \ S) ∪ T).encard := M.eRk_le_encard _
    have hadd : (I \ S).encard + S.encard = I.encard := encard_sdiff_add_encard_of_subset hSI
    have hunion : ((I \ S) ∪ T).encard ≤ (I \ S).encard + T.encard := encard_union_le _ _
    have hS_card : S.encard = s.card := by
      rw [Subtype.val_injective.encard_image, encard_coe_eq_coe_finsetCard]
    have hT_card : T.encard = (s.biUnion t).card := by
      rw [Subtype.val_injective.encard_image, encard_coe_eq_coe_finsetCard]
    have hfin_sdiff : (I \ S).encard ≠ ⊤ := hIfin.sdiff.encard_lt_top.ne
    have hle_encard : (I \ S).encard + s.card ≤ (I \ S).encard + (s.biUnion t).card := by
      calc (I \ S).encard + (s.card : ℕ∞)
          = I.encard := by rw [← hS_card, hadd]
        _ ≤ ((I \ S) ∪ T).encard := hsp
        _ ≤ (I \ S).encard + T.encard := hunion
        _ = (I \ S).encard + ((s.biUnion t).card : ℕ∞) := by rw [hT_card]
    exact Nat.cast_le.mp ((ENat.add_le_add_iff_left hfin_sdiff).mp hle_encard)
  obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hcard_eq : Fintype.card ↑(I \ J) = Fintype.card ↑(J \ I) := by
    have h1 : (I ∩ J).encard + (I \ J).encard = I.encard := by
      rw [add_comm]; exact encard_sdiff_add_encard_inter I J
    have h2 : (I ∩ J).encard + (J \ I).encard = J.encard := by
      rw [add_comm, inter_comm]; exact encard_sdiff_add_encard_inter J I
    have henc : (I \ J).encard = (J \ I).encard := by
      have hIJ_fin : (I ∩ J).encard ≠ ⊤ := (hIfin.inter_of_left J).encard_lt_top.ne
      have heq_I : I.encard = J.encard := by
        rw [← hIfin.cast_ncard_eq, hcard, hJfin.cast_ncard_eq]
      have hsum : (I ∩ J).encard + (I \ J).encard = (I ∩ J).encard + (J \ I).encard :=
        h1.trans (heq_I.trans h2.symm)
      exact le_antisymm ((ENat.add_le_add_iff_left hIJ_fin).mp hsum.le)
        ((ENat.add_le_add_iff_left hIJ_fin).mp hsum.ge)
    have hc₁ : (I \ J).ncard = Fintype.card ↑(I \ J) :=
      (ncard_eq_toFinset_card _ hfin₁).trans (by simp)
    have hc₂ : (J \ I).ncard = Fintype.card ↑(J \ I) :=
      (ncard_eq_toFinset_card _ hfin₂).trans (by simp)
    rw [← hc₁, ← hc₂, ncard_def, henc, ← ncard_def]
  let f : ↑(I \ J) ≃ ↑(J \ I) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩)
  exact ⟨f, fun x ↦ (Finset.mem_filter.mp (hgt x)).2⟩

/-- **Schrijver's Matching Exchange Theorem (`encard` form)**: for independent sets `I, J` with
`I.Finite` and `I.encard = J.encard`, `J.Finite` follows automatically and an exchange matching
exists. -/
theorem Indep.exists_exchangeMatching_of_indep_encard (hI : M.Indep I) (hJ : M.Indep J)
    (hIfin : I.Finite) (hcard : I.encard = J.encard) :
    ∃ f : ↑(I \ J) ≃ ↑(J \ I), M.IsExchangeMatching I J f := by
  have hJfin : J.Finite := Set.encard_lt_top_iff.mp (hcard ▸ hIfin.encard_lt_top)
  have hncard : I.ncard = J.ncard := by rw [ncard_def, hcard, ← ncard_def]
  exact hI.exists_exchangeMatching_of_indep hJ hIfin hJfin hncard

private lemma exists_closed_chain_of_transGen_self {V : Type*} {D : Digraph V} {v : V}
    (hvv : Relation.TransGen D.Adj v v) :
    ∃ (w : List V) (h : w ≠ []), w.IsChain D.Adj ∧ D.Adj (w.getLast h) (w.head h) := by
  have hpath : ∀ {a b : V}, Relation.TransGen D.Adj a b →
      ∃ (w : List V) (h : w ≠ []), w.head h = a ∧ w.IsChain D.Adj ∧ D.Adj (w.getLast h) b := by
    intro a b hab
    induction hab with
    | @single b h =>
      exact ⟨[a], List.cons_ne_nil a [], rfl, List.isChain_singleton a, h⟩
    | @tail b c _ hbc ih =>
      obtain ⟨w, hne, hhead, hchain, hlast⟩ := ih
      have hne' : w ++ [b] ≠ [] := by simp
      have hchain' : (w ++ [b]).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton b, fun x hx y hy ↦ ?_⟩
        have hx' : w.getLast hne = x := by
          simpa [List.getLast?_eq_some_getLast hne] using hx
        have hy' : b = y := by simpa using hy
        rw [← hx', ← hy']
        exact hlast
      refine ⟨w ++ [b], hne', ?_, hchain', ?_⟩
      · rw [List.head_append_of_ne_nil hne, hhead]
      · rw [List.getLast_append_singleton]; exact hbc
  obtain ⟨w, hne, hhead, hchain, hlast⟩ := hpath hvv
  exact ⟨w, hne, hchain, hhead.symm ▸ hlast⟩

private lemma exists_directedCycle_of_transGen_self {V : Type*} {D : Digraph V} {v : V}
    (hvv : Relation.TransGen D.Adj v v) :
    ∃ (C : List V) (h : C ≠ []), C.Nodup ∧ C.IsChain D.Adj ∧ D.Adj (C.getLast h) (C.head h) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ (w : List V) (h : w ≠ []), w.length = n ∧ w.IsChain D.Adj ∧ D.Adj (w.getLast h) (w.head h)
  have hex : ∃ n, P n := by
    obtain ⟨w, hne, hchain, hclose⟩ := exists_closed_chain_of_transGen_self hvv
    exact ⟨w.length, w, hne, rfl, hchain, hclose⟩
  let n := Nat.find hex
  obtain ⟨w, hne, hlen, hchain, hclose⟩ := Nat.find_spec hex
  have hnd : w.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    have hex_dup : ∃ i j : Fin w.length, w[i.val] = w[j.val] ∧ i ≠ j := by
      by_contra hall
      push Not at hall
      exact hdup fun i j h ↦ hall i j h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hij⟩ := hex_dup
    have hsub : ∀ {a b : ℕ} (ha : a < w.length) (hb : b < w.length),
        a < b → w[a]'ha = w[b]'hb → False := by
      intro a b ha hb hab hEq
      let w' : List V := (w.drop a).take (b - a)
      have hlen' : w'.length = b - a := by simp only [w', List.length_take, List.length_drop]; omega
      have hne' : w' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hchain' : w'.IsChain D.Adj := (hchain.drop a).take (b - a)
      have hhead' : w'.head hne' = w[a]'ha := by
        rw [List.head_eq_getElem_zero]
        simp [w']
      have hlast' : w'.getLast hne' = w[b - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        simp only [w', hlen', List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hclose' : D.Adj (w'.getLast hne') (w'.head hne') := by
        rw [hlast', hhead', hEq]
        have hstep := List.isChain_iff_getElem.mp hchain (b - 1) (by omega)
        simpa [show b - 1 + 1 = b by omega] using hstep
      exact Nat.find_min hex (show b - a < n by omega) ⟨w', hne', hlen', hchain', hclose'⟩
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with h | h
    · exact hsub hi hj h heq
    · exact hsub hj hi h heq.symm
  exact ⟨w, hne, hnd, hchain, hclose⟩

private lemma indep_and_closure_of_unique_exchangeMatching {α : Type*} {M : Matroid α}
    {I J : Set α} (hI : M.Indep I) (hfin : (I \ J).Finite)
    (huniq : M.IsUniqueExchangeMatching I J) :
    M.Indep J ∧ ((∀ y ∈ J \ I, y ∈ M.closure I) → M.closure J = M.closure I) := by
  classical
  obtain ⟨f, hf, hf_uniq⟩ := huniq
  let V := ↑(I \ J)
  let H : Digraph V := ⟨fun u v ↦ u ≠ v ∧ (M.exchangeDigraph I).Adj u.val (f v).val⟩
  have hHloop : H.IsLoopless := Digraph.isLoopless_iff.mpr fun _ h ↦ h.1 rfl
  have hHacyc : H.IsAcyclic := by
    intro v hvv
    obtain ⟨C, hCne, hCnd, hCchain, hCclose⟩ := exists_directedCycle_of_transGen_self hvv
    have hlen2 : 2 ≤ C.length := by
      cases C with
      | nil => exact absurd rfl hCne
      | cons a t =>
        cases t with
        | nil => exact (hHloop.not_adj_self a hCclose).elim
        | cons b t' => simp
    let π : Equiv.Perm V := C.formPerm
    let f' : V ≃ ↑(J \ I) := π.trans f
    have hf' : M.IsExchangeMatching I J f' := by
      intro u
      by_cases huC : u ∈ C
      · obtain ⟨i, hi, hCi⟩ := List.mem_iff_getElem.mp huC
        have hπu : π u = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
          simpa [π, hCi] using List.formPerm_apply_getElem C hCnd i hi
        have hadj_C : H.Adj u (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
          by_cases hlast : i + 1 < C.length
          · have hstep := List.isChain_iff_getElem.mp hCchain i hlast
            rw [← hCi]
            convert hstep using 2
            exact Nat.mod_eq_of_lt hlast
          · have heq : i + 1 = C.length := by omega
            have hmod : (i + 1) % C.length = 0 := by simp [heq]
            have hgetLast : C[i]'hi = C.getLast hCne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            have hhead : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C.head hCne := by
              rw [List.head_eq_getElem_zero]; simp [hmod]
            rw [← hCi, hgetLast, hhead]
            exact hCclose
        have hadj_H : H.Adj u (π u) := hπu ▸ hadj_C
        exact hadj_H.2
      · have hπu : π u = u := List.formPerm_apply_of_notMem huC
        change (M.exchangeDigraph I).Adj u.val (f (π u)).val
        rw [hπu]
        exact hf u
    have hfeq : f' = f := hf_uniq f' hf'
    let u₀ : V := C.head hCne
    have hπu₀ : π u₀ = u₀ := by
      apply f.injective
      exact congrFun (congrArg DFunLike.coe hfeq) u₀
    exact (List.formPerm_apply_mem_ne_self_iff C hCnd u₀ (List.head_mem hCne)).mpr hlen2 hπu₀
  let _ : Fintype V := hfin.fintype
  let k : ℕ := Fintype.card V
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hHacyc
  let x : Fin k → α := fun j ↦ (σ.symm j).val
  let y : Fin k → α := fun j ↦ (f (σ.symm j)).val
  let X : ℕ → Set α := fun m ↦ (I ∩ J) ∪ {z : α | ∃ j : Fin k, j.val < m ∧ x j = z}
  let Y : ℕ → Set α := fun m ↦ (I ∩ J) ∪ {z : α | ∃ j : Fin k, j.val < m ∧ y j = z}
  have hX0 : X 0 = I ∩ J := by ext z; simp [X]
  have hY0 : Y 0 = I ∩ J := by ext z; simp [Y]
  have hX_succ : ∀ (m : ℕ) (hm : m < k), X (m + 1) = insert (x ⟨m, hm⟩) (X m) := by
    intro m hm
    ext z
    simp only [X, mem_union, mem_inter_iff, mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro (hz | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl hz)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
        · exact Or.inr (Or.inr ⟨j, hjlt, rfl⟩)
        · exact Or.inl (congrArg x (Fin.ext hjeq))
    · rintro (rfl | (hz | ⟨j, hj, rfl⟩))
      · exact Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  have hY_succ : ∀ (m : ℕ) (hm : m < k), Y (m + 1) = insert (y ⟨m, hm⟩) (Y m) := by
    intro m hm
    ext z
    simp only [Y, mem_union, mem_inter_iff, mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro (hz | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl hz)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
        · exact Or.inr (Or.inr ⟨j, hjlt, rfl⟩)
        · exact Or.inl (congrArg y (Fin.ext hjeq))
    · rintro (rfl | (hz | ⟨j, hj, rfl⟩))
      · exact Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  have hX_sub : ∀ (m : ℕ) (hm : m < k), X m ⊆ I \ {x ⟨m, hm⟩} := by
    intro m hm z hz
    rcases hz with hzIJ | ⟨j, hj, rfl⟩
    · refine ⟨hzIJ.1, fun hzx ↦ ?_⟩
      have hzx' : z = (σ.symm ⟨m, hm⟩).val := mem_singleton_iff.mp hzx
      exact (σ.symm ⟨m, hm⟩).property.2 (hzx' ▸ hzIJ.2)
    · refine ⟨(σ.symm j).property.1, fun hzx ↦ ?_⟩
      have hjeq : j = ⟨m, hm⟩ := σ.symm.injective (Subtype.ext (mem_singleton_iff.mp hzx))
      have : j.val = m := congrArg Fin.val hjeq
      omega
  have hX_sub_I : ∀ m : ℕ, X m ⊆ I := by
    intro m z hz
    rcases hz with hzIJ | ⟨j, -, rfl⟩
    · exact hzIJ.1
    · exact (σ.symm j).property.1
  have hY_sub_ground : ∀ m : ℕ, Y m ⊆ M.E := by
    intro m z hz
    rcases hz with hzIJ | ⟨j, -, rfl⟩
    · exact hI.subset_ground hzIJ.1
    · exact (hf (σ.symm j)).2.1.1
  have hy_last_of_notMem_closure : ∀ (m : ℕ) (hm : m < k),
      y ⟨m, hm⟩ ∉ M.closure I → m + 1 = k := by
    intro m hm hyncl
    by_contra hne
    have hm1 : m + 1 < k := by omega
    let jm : Fin k := ⟨m, hm⟩
    let jm1 : Fin k := ⟨m + 1, hm1⟩
    have hne_idx : σ.symm jm1 ≠ σ.symm jm := by
      intro heq
      have := congrArg Fin.val (σ.symm.injective heq)
      simp [jm, jm1] at this
    have hadj_I : (M.exchangeDigraph I).Adj (x jm1) (y jm) := by
      have hyE : y jm ∈ M.E := (hf (σ.symm jm)).2.1.1
      have hyI : y jm ∉ I := (hf (σ.symm jm)).2.1.2
      have hyncl' : y jm ∉ M.closure (I \ {x jm1}) :=
        fun h ↦ hyncl (M.closure_subset_closure sdiff_subset h)
      have hInd : M.Indep (insert (y jm) (I \ {x jm1})) :=
        (hI.subset sdiff_subset).insert_indep_iff_of_notMem (fun h ↦ hyI h.1) |>.mpr
          ⟨hyE, hyncl'⟩
      exact ⟨(σ.symm jm1).property.1, ⟨hyE, hyI⟩, hInd⟩
    have hlt : σ (σ.symm jm1) < σ (σ.symm jm) := hσ ⟨hne_idx, hadj_I⟩
    simp [jm, jm1] at hlt
  have hind_inv : ∀ m : ℕ, m ≤ k →
      M.Indep (Y m) ∧
        ((m < k ∨ ∀ z ∈ J \ I, z ∈ M.closure I) → M.closure (Y m) = M.closure (X m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hY0, hX0]
      exact ⟨hI.subset inter_subset_left, fun _ ↦ rfl⟩
    | succ m ih =>
      intro hm_succ
      have hm : m < k := by omega
      obtain ⟨hYm_ind, hYm_cl_fn⟩ := ih hm.le
      have hYm_cl : M.closure (Y m) = M.closure (X m) := hYm_cl_fn (Or.inl hm)
      let jm : Fin k := ⟨m, hm⟩
      have hadj_m : (M.exchangeDigraph I).Adj (x jm) (y jm) := hf (σ.symm jm)
      have hyE : y jm ∈ M.E := hadj_m.2.1.1
      have hyI : y jm ∉ I := hadj_m.2.1.2
      have hyncl_X : y jm ∉ M.closure (X m) := by
        intro hycl
        have hycl' : y jm ∈ M.closure (I \ {x jm}) :=
          M.closure_subset_closure (hX_sub m hm) hycl
        have hmem_not : y jm ∉ I \ {x jm} := fun h ↦ hyI h.1
        have hdep : M.Dep (insert (y jm) (I \ {x jm})) :=
          (hI.subset sdiff_subset).insert_dep_iff.mpr ⟨hycl', hmem_not⟩
        exact hdep.not_indep hadj_m.2.2
      have hyncl_Y : y jm ∉ M.closure (Y m) := hYm_cl ▸ hyncl_X
      have hYsucc_ind : M.Indep (Y (m + 1)) := by
        rw [hY_succ m hm]
        exact hYm_ind.insert_indep_iff.mpr (Or.inl ⟨hyE, hyncl_Y⟩)
      refine ⟨hYsucc_ind, fun hcond ↦ ?_⟩
      have hycl_I : y jm ∈ M.closure I := by
        rcases hcond with hm1 | hall
        · by_contra hyncl_I
          have := hy_last_of_notMem_closure m hm hyncl_I
          omega
        · exact hall (y jm) (f (σ.symm jm)).property
      have hC : M.IsCircuit (M.fundCircuit (y jm) I) := hI.fundCircuit_isCircuit hycl_I hyI
      have hxm_mem : x jm ∈ M.fundCircuit (y jm) I := by
        rw [hI.mem_fundCircuit_iff hycl_I hyI,
          ← insert_sdiff_singleton_comm (fun h : y jm = x jm ↦ hyI (h ▸ (σ.symm jm).property.1))]
        exact hadj_m.2.2
      have hC_sdiff_y : M.fundCircuit (y jm) I \ {y jm} ⊆ insert (x jm) (X m) := by
        intro z hz
        have hzI : z ∈ I := (M.fundCircuit_subset_insert (y jm) I hz.1).resolve_left hz.2
        by_cases hzx : z = x jm
        · exact mem_insert_iff.mpr (Or.inl hzx)
        · refine mem_insert_of_mem _ ?_
          by_cases hzJ : z ∈ J
          · exact Or.inl ⟨hzI, hzJ⟩
          · let u : V := ⟨z, ⟨hzI, hzJ⟩⟩
            have hu_ne : u ≠ σ.symm jm := fun h ↦ hzx (congrArg Subtype.val h)
            have hInd : M.Indep (insert (y jm) (I \ {z})) := by
              rw [insert_sdiff_singleton_comm (Ne.symm hz.2)]
              exact (hI.mem_fundCircuit_iff hycl_I hyI).mp hz.1
            have hadj_u : (M.exchangeDigraph I).Adj u.val (y jm) := ⟨hzI, ⟨hyE, hyI⟩, hInd⟩
            have hlt : (σ u).val < m := by
              have h := hσ ⟨hu_ne, hadj_u⟩
              rw [σ.apply_symm_apply] at h
              exact h
            exact Or.inr ⟨σ u, hlt, congrArg Subtype.val (σ.symm_apply_apply u)⟩
      have hC_sdiff_x : M.fundCircuit (y jm) I \ {x jm} ⊆ insert (y jm) (X m) := by
        intro z hz
        by_cases hzy : z = y jm
        · exact mem_insert_iff.mpr (Or.inl hzy)
        · have hz_in : z ∈ insert (x jm) (X m) := hC_sdiff_y ⟨hz.1, hzy⟩
          rcases mem_insert_iff.mp hz_in with hzx | hzXm
          · exact absurd hzx hz.2
          · exact mem_insert_of_mem _ hzXm
      have hy_in_clX : y jm ∈ M.closure (insert (x jm) (X m)) :=
        M.closure_subset_closure hC_sdiff_y
          (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit (y jm) I))
      have hx_in_clY : x jm ∈ M.closure (insert (y jm) (Y m)) := by
        have hcl_eq : M.closure (insert (y jm) (X m)) = M.closure (insert (y jm) (Y m)) :=
          M.closure_insert_congr_right hYm_cl.symm
        rw [← hcl_eq]
        exact M.closure_subset_closure hC_sdiff_x
          (hC.mem_closure_sdiff_singleton_of_mem hxm_mem)
      rw [hY_succ m hm, hX_succ m hm]
      refine le_antisymm (M.closure_subset_closure_of_subset_closure ?_)
        (M.closure_subset_closure_of_subset_closure ?_)
      · intro z hz
        rcases mem_insert_iff.mp hz with rfl | hzYm
        · exact hy_in_clX
        · have hzcl : z ∈ M.closure (Y m) := M.mem_closure_of_mem hzYm (hY_sub_ground m)
          rw [hYm_cl] at hzcl
          exact M.closure_subset_closure (subset_insert (x jm) (X m)) hzcl
      · intro z hz
        rcases mem_insert_iff.mp hz with rfl | hzXm
        · exact hx_in_clY
        · have hzcl : z ∈ M.closure (X m) :=
            M.mem_closure_of_mem hzXm ((hX_sub_I m).trans hI.subset_ground)
          rw [← hYm_cl] at hzcl
          exact M.closure_subset_closure (subset_insert (y jm) (Y m)) hzcl
  have hYk_eq_J : Y k = J := by
    ext z
    simp only [Y, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨_, hzJ⟩ | ⟨j, -, rfl⟩)
      · exact hzJ
      · exact (f (σ.symm j)).property.1
    · intro hzJ
      by_cases hzI : z ∈ I
      · exact Or.inl ⟨hzI, hzJ⟩
      · refine Or.inr ⟨σ (f.symm ⟨z, ⟨hzJ, hzI⟩⟩), (σ _).isLt, ?_⟩
        simp [y]
  have hXk_eq_I : X k = I := by
    ext z
    simp only [X, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨hzI, _⟩ | ⟨j, -, rfl⟩)
      · exact hzI
      · exact (σ.symm j).property.1
    · intro hzI
      by_cases hzJ : z ∈ J
      · exact Or.inl ⟨hzI, hzJ⟩
      · refine Or.inr ⟨σ ⟨z, ⟨hzI, hzJ⟩⟩, (σ _).isLt, ?_⟩
        simp [x]
  obtain ⟨hYk_ind, hYk_cl⟩ := hind_inv k le_rfl
  rw [hYk_eq_J] at hYk_ind hYk_cl
  rw [hXk_eq_I] at hYk_cl
  exact ⟨hYk_ind, fun hall ↦ hYk_cl (Or.inr hall)⟩

/-- **Schrijver's Matching Exchange Theorem (Uniqueness implies independence, finite-difference
form)**: if `M.Indep I`, `(I \ J).Finite`, and `M.exchangeDigraph I` has a unique exchange matching
between `I \ J` and `J \ I`, then `M.Indep J`. -/
theorem Indep.indep_of_sdiff_finite_unique_exchangeMatching (hI : M.Indep I) (hfin : (I \ J).Finite)
    (huniq : M.IsUniqueExchangeMatching I J) : M.Indep J :=
  (indep_and_closure_of_unique_exchangeMatching hI hfin huniq).1

/-- **Schrijver's Matching Exchange Theorem (Uniqueness implies independence, Thm. 39.13)**: if `I`
is a finite independent set, `J ⊆ M.E` is a finite subset of the same cardinality, and
`M.exchangeDigraph I` has a unique exchange matching between `I \ J` and `J \ I`, then
`M.Indep J`. -/
theorem Indep.indep_of_unique_exchangeMatching (hI : M.Indep I) (_hJE : J ⊆ M.E)
    (hIfin : I.Finite) (_hJfin : J.Finite) (_hcard : I.ncard = J.ncard)
    (huniq : M.IsUniqueExchangeMatching I J) : M.Indep J :=
  hI.indep_of_sdiff_finite_unique_exchangeMatching hIfin.sdiff huniq

/-- Base specialization of existence: any two bases `B₁, B₂` of `M` with `(B₁ \ B₂).Finite`
admit an exchange matching `f : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)` in `M.exchangeDigraph B₁`. -/
theorem IsBase.exists_exchangeMatching_of_isBase (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) :
    ∃ f : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁), M.IsExchangeMatching B₁ B₂ f := by
  obtain ⟨φ, hφ⟩ := hB₁.exists_exchange_equiv hB₂ hfin
  refine ⟨φ, fun x ↦ ?_⟩
  exact ⟨x.property.1, ⟨hB₂.subset_ground (φ x).property.1, (φ x).property.2⟩, (hφ x).indep⟩

/-- Base specialization of uniqueness: if `B` is a base of `M` (possibly infinite),
`(B \ B').Finite`, and `M.exchangeDigraph B` has a unique exchange matching between `B \ B'` and
`B' \ B`, then `B'` is also a base of `M`. -/
theorem IsBase.isBase_of_unique_exchangeMatching (hB : M.IsBase B) (hfin : (B \ B').Finite)
    (huniq : M.IsUniqueExchangeMatching B B') : M.IsBase B' := by
  obtain ⟨hInd, hcl_fn⟩ := indep_and_closure_of_unique_exchangeMatching hB.indep hfin huniq
  obtain ⟨f, hf, -⟩ := huniq
  have hcl_sdiff : ∀ y ∈ B' \ B, y ∈ M.closure B := by
    intro y hy
    rw [hB.closure_eq]
    have hadj := hf (f.symm ⟨y, hy⟩)
    simpa using hadj.2.1.1
  exact isBase_iff_indep_closure_eq.mpr ⟨hInd, (hcl_fn hcl_sdiff).trans hB.closure_eq⟩

end Schrijver

/-! ### 5. Concrete Positive and Negative Witnesses on `Fin 2` and `Fin 4` -/

section Witnesses

private lemma fin4_two_four_base_pair {a b : Fin 4} (hab : a ≠ b) :
    (unif 2 4).IsBase ({a, b} : Set (Fin 4)) := by
  rw [unif_isBase_iff (by decide)]
  rw [encard_insert_of_notMem (by simp [hab]), encard_singleton]
  rfl

private lemma fin4_card_sdiff_one_equiv_unique {A B : Set (Fin 4)}
    (hA : ∃ a, A = {a}) (hB : ∃ b, B = {b}) :
    Subsingleton (↑A ≃ ↑B) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  refine ⟨fun f g ↦ ?_⟩
  ext ⟨x, hx⟩
  have hfx : (f ⟨x, hx⟩).val = b := mem_singleton_iff.mp (f ⟨x, hx⟩).property
  have hgx : (g ⟨x, hx⟩).val = b := mem_singleton_iff.mp (g ⟨x, hx⟩).property
  rw [hfx, hgx]

/-- Positive arc and looplessness witness in `U_{1,2} = unifOn Set.univ 1` on `Fin 2`. -/
theorem exchangeDigraph_unif_one_two_adj :
    ((unif 1 2).exchangeDigraph ({(0 : Fin 2)} : Set (Fin 2))).Adj 0 1 ∧
      ¬ ((unif 1 2).exchangeDigraph ({(0 : Fin 2)} : Set (Fin 2))).Adj 0 0 := by
  refine ⟨⟨mem_singleton 0, ⟨mem_univ 1, by decide⟩, ?_⟩,
    fun h ↦ (exchangeDigraph_isLoopless (unif 1 2) {0}).not_adj_self 0 h⟩
  rw [unif_indep_iff]
  have hset : insert (1 : Fin 2) (({(0 : Fin 2)} : Set (Fin 2)) \ {(0 : Fin 2)}) = {1} := by
    ext x; simp
  rw [hset, encard_singleton]
  simp

/-- Positive `IsUniqueExchangeMatching` witness in `U_{2,4} = unifOn Set.univ 2`: `{0, 1}` and
`{0, 2}` have a unique exchange matching (and `{0, 2}` is a base). -/
theorem isUniqueExchangeMatching_unif_two_four :
    (unif 2 4).IsUniqueExchangeMatching ({0, 1} : Set (Fin 4)) {0, 2} := by
  have hs1 : ({0, 1} : Set (Fin 4)) \ {0, 2} = {1} := by
    ext x; fin_cases x <;> simp
  have hs2 : ({0, 2} : Set (Fin 4)) \ {0, 1} = {2} := by
    ext x; fin_cases x <;> simp
  have hB₁ : (unif 2 4).IsBase ({0, 1} : Set (Fin 4)) := fin4_two_four_base_pair (by decide)
  have hB₂ : (unif 2 4).IsBase ({0, 2} : Set (Fin 4)) := fin4_two_four_base_pair (by decide)
  obtain ⟨f, hf⟩ := hB₁.exists_exchangeMatching_of_isBase hB₂ (Set.toFinite _)
  have : Subsingleton (↑(({0, 1} : Set (Fin 4)) \ {0, 2}) ≃
      ↑(({0, 2} : Set (Fin 4)) \ {0, 1})) :=
    fin4_card_sdiff_one_equiv_unique ⟨1, hs1⟩ ⟨2, hs2⟩
  exact ⟨f, hf, fun g _ ↦ Subsingleton.elim g f⟩

/-- Converse failure in `U_{2,4}`: the disjoint bases `{0, 1}` and `{2, 3}` admit an exchange
matching (in fact two), so uniqueness is not necessary for `Indep J`. -/
theorem exists_exchangeMatching_and_not_unique_unif_two_four :
    (∃ f : ↑(({0, 1} : Set (Fin 4)) \ {2, 3}) ≃ ↑(({2, 3} : Set (Fin 4)) \ {0, 1}),
        (unif 2 4).IsExchangeMatching ({0, 1} : Set (Fin 4)) {2, 3} f) ∧
      ¬ (unif 2 4).IsUniqueExchangeMatching ({0, 1} : Set (Fin 4)) {2, 3} := by
  have hB₁ : (unif 2 4).IsBase ({0, 1} : Set (Fin 4)) := fin4_two_four_base_pair (by decide)
  have hB₂ : (unif 2 4).IsBase ({2, 3} : Set (Fin 4)) := fin4_two_four_base_pair (by decide)
  refine ⟨hB₁.exists_exchangeMatching_of_isBase hB₂ (Set.toFinite _), ?_⟩
  have hInd : ∀ x ∈ ({0, 1} : Set (Fin 4)), ∀ y ∈ ({2, 3} : Set (Fin 4)),
      ((unif 2 4).exchangeDigraph {0, 1}).Adj x y := by
    intro x hx y hy
    refine ⟨hx, ⟨mem_univ y, ?_⟩, ?_⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    · rw [unif_indep_iff]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have : insert (2 : Fin 4) (({0, 1} : Set (Fin 4)) \ {(0 : Fin 4)}) = {2, 1} := by
          ext z; fin_cases z <;> simp
        rw [this, encard_insert_of_notMem (by decide), encard_singleton]; decide
      · have : insert (3 : Fin 4) (({0, 1} : Set (Fin 4)) \ {(0 : Fin 4)}) = {3, 1} := by
          ext z; fin_cases z <;> simp
        rw [this, encard_insert_of_notMem (by decide), encard_singleton]; decide
      · have : insert (2 : Fin 4) (({0, 1} : Set (Fin 4)) \ {(1 : Fin 4)}) = {2, 0} := by
          ext z; fin_cases z <;> simp
        rw [this, encard_insert_of_notMem (by decide), encard_singleton]; decide
      · have : insert (3 : Fin 4) (({0, 1} : Set (Fin 4)) \ {(1 : Fin 4)}) = {3, 0} := by
          ext z; fin_cases z <;> simp
        rw [this, encard_insert_of_notMem (by decide), encard_singleton]; decide
  rintro ⟨f, _, hf_uniq⟩
  let τ : ↑(({0, 1} : Set (Fin 4)) \ {2, 3}) ≃ ↑(({0, 1} : Set (Fin 4)) \ {2, 3}) :=
    Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
  let g := τ.trans f
  have hg : (unif 2 4).IsExchangeMatching ({0, 1} : Set (Fin 4)) {2, 3} g :=
    fun x ↦ hInd x.val x.property.1 (g x).val (g x).property.1
  have hgf : g = f := hf_uniq g hg
  have h01 : (⟨1, by decide⟩ : ↑(({0, 1} : Set (Fin 4)) \ {2, 3})) = ⟨0, by decide⟩ := by
    apply f.injective
    have := congrFun (congrArg DFunLike.coe hgf) ⟨0, by decide⟩
    simp [g, τ] at this
  exact absurd (congrArg Subtype.val h01) (by decide)

/-- Sharpness witness for Schrijver's uniqueness hypothesis: in the rank-`2` matroid on `Fin 4`
with parallel pair `{2, 3}`, `I = {0, 1}` is a base, `J = {2, 3}` is dependent with
`I.ncard = J.ncard = 2`, the bipartite exchange graph between `I` and `J` is complete `K_{2,2}`
(admitting `2` exchange matchings), and `¬ M.IsUniqueExchangeMatching I J`. -/
theorem exists_rankTwo_parallel_exchangeMatching_dep :
    ∃ (M : Matroid (Fin 4)) (I J : Set (Fin 4)),
      M.IsBase I ∧ ¬ M.Indep J ∧ I.ncard = J.ncard ∧
        (∃ f : ↑(I \ J) ≃ ↑(J \ I), M.IsExchangeMatching I J f) ∧
        ¬ M.IsUniqueExchangeMatching I J := by
  let φ : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  let M : Matroid (Fin 4) := (unif 2 3).comap φ
  let I : Set (Fin 4) := {0, 1}
  let J : Set (Fin 4) := {2, 3}
  have hI_ind : M.Indep I := by
    rw [comap_indep_iff, unif_indep_iff]
    refine ⟨(encard_image_le _ _).trans ?_, ?_⟩
    · rw [encard_insert_of_notMem (by decide), encard_singleton]; decide
    · intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [φ]
  have hI_base : M.IsBase I := by
    refine hI_ind.isBase_of_ground_subset_closure fun z _ ↦ ?_
    have hz_mem : z ∈ ({0, 1, 2, 3} : Set (Fin 4)) := by fin_cases z <;> simp
    rcases hz_mem with rfl | rfl | rfl | rfl
    · exact M.mem_closure_of_mem' (Or.inl rfl) (by simp [M, comap_ground_eq])
    · exact M.mem_closure_of_mem' (Or.inr rfl) (by simp [M, comap_ground_eq])
    · refine (hI_ind.mem_closure_iff_of_notMem (by decide)).mpr ?_
      rw [dep_iff, comap_indep_iff, comap_ground_eq, unif_indep_iff]
      refine ⟨fun ⟨hc, _⟩ ↦ ?_, insert_subset (by simp) (hI_ind.subset_ground)⟩
      have him : φ '' insert (2 : Fin 4) I = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ by
          fin_cases w <;> [exact ⟨0, by simp [I], rfl⟩; exact ⟨1, by simp [I], rfl⟩;
            exact ⟨2, by simp [I], rfl⟩]
      rw [him, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hc
      exact absurd hc (by decide)
    · refine (hI_ind.mem_closure_iff_of_notMem (by decide)).mpr ?_
      rw [dep_iff, comap_indep_iff, comap_ground_eq, unif_indep_iff]
      refine ⟨fun ⟨hc, _⟩ ↦ ?_, insert_subset (by simp) (hI_ind.subset_ground)⟩
      have him : φ '' insert (3 : Fin 4) I = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ by
          fin_cases w <;> [exact ⟨0, by simp [I], rfl⟩; exact ⟨1, by simp [I], rfl⟩;
            exact ⟨3, by simp [I], rfl⟩]
      rw [him, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hc
      exact absurd hc (by decide)
  have hJ_dep : ¬ M.Indep J := by
    rw [comap_indep_iff]
    intro ⟨_, hinj⟩
    have h23 : (2 : Fin 4) = 3 := hinj (by simp [J]) (by simp [J]) (by simp [φ])
    exact absurd h23 (by decide)
  have hcard : I.ncard = J.ncard := by
    rw [ncard_pair (by decide), ncard_pair (by decide)]
  have hadj_all : ∀ x ∈ I, ∀ y ∈ J, (M.exchangeDigraph I).Adj x y := by
    intro x hx y hy
    refine ⟨hx, ⟨by simp [M, comap_ground_eq], ?_⟩, ?_⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    · rw [comap_indep_iff, unif_indep_iff]
      have hpair : ∃ a b : Fin 4, insert y (I \ {x}) = {a, b} ∧ φ a ≠ φ b := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact ⟨2, 1, by ext z; fin_cases z <;> simp [I], by decide⟩
        · exact ⟨3, 1, by ext z; fin_cases z <;> simp [I], by decide⟩
        · exact ⟨2, 0, by ext z; fin_cases z <;> simp [I], by decide⟩
        · exact ⟨3, 0, by ext z; fin_cases z <;> simp [I], by decide⟩
      obtain ⟨a, b, hset, hne⟩ := hpair
      rw [hset]
      refine ⟨(encard_image_le _ _).trans ?_, ?_⟩
      · rw [encard_insert_of_notMem (by intro h; exact hne (by simp_all)), encard_singleton]
        decide
      · intro u hu v hv huv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  let fFun : ↑(I \ J) → ↑(J \ I) := fun x ↦
    if x.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
  let gFun : ↑(I \ J) → ↑(J \ I) := fun x ↦
    if x.val = 0 then ⟨3, by decide⟩ else ⟨2, by decide⟩
  have hf_bij : Function.Bijective fFun := by
    refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
    · rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      have ha01 : a = 0 ∨ a = 1 := ha.1
      have hb01 : b = 0 ∨ b = 1 := hb.1
      rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> simp_all [fFun]
    · rcases b with ⟨b, hb⟩
      have hb23 : b = 2 ∨ b = 3 := hb.1
      rcases hb23 with rfl | rfl
      · exact ⟨⟨0, by decide⟩, by simp [fFun]⟩
      · exact ⟨⟨1, by decide⟩, by simp [fFun]⟩
  have hg_bij : Function.Bijective gFun := by
    refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
    · rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      have ha01 : a = 0 ∨ a = 1 := ha.1
      have hb01 : b = 0 ∨ b = 1 := hb.1
      rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> simp_all [gFun]
    · rcases b with ⟨b, hb⟩
      have hb23 : b = 2 ∨ b = 3 := hb.1
      rcases hb23 with rfl | rfl
      · exact ⟨⟨1, by decide⟩, by simp [gFun]⟩
      · exact ⟨⟨0, by decide⟩, by simp [gFun]⟩
  let f : ↑(I \ J) ≃ ↑(J \ I) := Equiv.ofBijective fFun hf_bij
  let g : ↑(I \ J) ≃ ↑(J \ I) := Equiv.ofBijective gFun hg_bij
  have hf_match : M.IsExchangeMatching I J f :=
      fun x ↦ hadj_all x.val x.property.1 (f x).val (f x).property.1
  have hg_match : M.IsExchangeMatching I J g :=
      fun x ↦ hadj_all x.val x.property.1 (g x).val (g x).property.1
  refine ⟨M, I, J, hI_base, hJ_dep, hcard, ⟨f, hf_match⟩, ?_⟩
  rintro ⟨h, -, hh_uniq⟩
  have heq : f = g := (hh_uniq f hf_match).trans (hh_uniq g hg_match).symm
  have hval : (f ⟨0, by decide⟩).val = (g ⟨0, by decide⟩).val :=
    congrArg Subtype.val (congrFun (congrArg DFunLike.coe heq) ⟨0, by decide⟩)
  simp [f, g, fFun, gFun] at hval

/-- Nontrivial size-`2` positive witness for `IsUniqueExchangeMatching`: in the rank-`2` matroid
on `Fin 4` with parallel pair `{0, 2}`, the disjoint bases `I = {0, 1}` and `J = {2, 3}` have
`|(I \ J)| = 2`, three arcs (`0 → 2`, `0 → 3`, `1 → 3`, missing `1 → 2`) in
`M.exchangeDigraph I`, and a unique exchange matching `0 ↦ 2, 1 ↦ 3`. -/
theorem exists_rankTwo_nontrivial_unique_exchangeMatching :
    ∃ (M : Matroid (Fin 4)) (I J : Set (Fin 4)),
      M.IsBase I ∧ M.IsBase J ∧ (I \ J).ncard = 2 ∧ M.IsUniqueExchangeMatching I J := by
  let φ : Fin 4 → Fin 3 := ![0, 1, 0, 2]
  let M : Matroid (Fin 4) := (unif 2 3).comap φ
  let I : Set (Fin 4) := {0, 1}
  let J : Set (Fin 4) := {2, 3}
  have hpair_base : ∀ {a b : Fin 4}, φ a ≠ φ b → M.IsBase {a, b} := by
    intro a b hab
    have hInd : M.Indep {a, b} := by
      rw [comap_indep_iff, unif_indep_iff]
      refine ⟨(encard_image_le _ _).trans ?_, ?_⟩
      · rw [encard_insert_of_notMem (by intro h; exact hab (by simp_all)), encard_singleton]
        decide
      · intro u hu v hv huv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · rfl
        · exact absurd huv hab
        · exact absurd huv.symm hab
        · rfl
    refine hInd.isBase_of_ground_subset_closure fun z _ ↦ ?_
    by_cases hz : z ∈ ({a, b} : Set (Fin 4))
    · exact M.mem_closure_of_mem' hz (by simp [M, comap_ground_eq])
    · refine (hInd.mem_closure_iff_of_notMem hz).mpr ?_
      rw [dep_iff, comap_indep_iff, comap_ground_eq, unif_indep_iff]
      refine ⟨fun ⟨hc, hinj⟩ ↦ ?_, insert_subset (by simp) hInd.subset_ground⟩
      have hcard3 : (insert z {a, b} : Set (Fin 4)).encard = 3 := by
        rw [encard_insert_of_notMem hz,
          encard_insert_of_notMem (fun h ↦ hab (congrArg φ (mem_singleton_iff.mp h))),
          encard_singleton]
        rfl
      have him_card : (φ '' insert z {a, b}).encard = 3 := by
        rw [hinj.encard_image, hcard3]
      rw [him_card] at hc
      exact absurd hc (by decide)
  have hI_base : M.IsBase I := hpair_base (by decide)
  have hJ_base : M.IsBase J := hpair_base (by decide)
  have hsdiff_eq : I \ J = I := by ext z; fin_cases z <;> simp [I, J]
  have hcard : (I \ J).ncard = 2 := by rw [hsdiff_eq, ncard_pair (by decide)]
  let fFun : ↑(I \ J) → ↑(J \ I) := fun x ↦
    if x.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
  have hf_bij : Function.Bijective fFun := by
    refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
    · rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      have ha01 : a = 0 ∨ a = 1 := ha.1
      have hb01 : b = 0 ∨ b = 1 := hb.1
      rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> simp_all [fFun]
    · rcases b with ⟨b, hb⟩
      have hb23 : b = 2 ∨ b = 3 := hb.1
      rcases hb23 with rfl | rfl
      · exact ⟨⟨0, by decide⟩, by simp [fFun]⟩
      · exact ⟨⟨1, by decide⟩, by simp [fFun]⟩
  let f : ↑(I \ J) ≃ ↑(J \ I) := Equiv.ofBijective fFun hf_bij
  have hf0 : (f ⟨0, by decide⟩).val = 2 := by simp [f, fFun]
  have hf1 : (f ⟨1, by decide⟩).val = 3 := by simp [f, fFun]
  have hf_match : M.IsExchangeMatching I J f := by
    intro x
    rcases x with ⟨x, hx⟩
    have hx01 : x = 0 ∨ x = 1 := hx.1
    rcases hx01 with rfl | rfl
    · have hfx : (f ⟨0, hx⟩).val = 2 := hf0
      refine ⟨hx.1, ⟨by simp [M, comap_ground_eq], ?_⟩, ?_⟩
      · rw [hfx]; decide
      · rw [hfx]
        have hset : insert (2 : Fin 4) (I \ {(0 : Fin 4)}) = {2, 1} := by
          ext z; fin_cases z <;> simp [I]
        rw [hset]
        exact (hpair_base (a := 2) (b := 1) (by decide)).indep
    · have hfx : (f ⟨1, hx⟩).val = 3 := hf1
      refine ⟨hx.1, ⟨by simp [M, comap_ground_eq], ?_⟩, ?_⟩
      · rw [hfx]; decide
      · rw [hfx]
        have hset : insert (3 : Fin 4) (I \ {(1 : Fin 4)}) = {3, 0} := by
          ext z; fin_cases z <;> simp [I]
        rw [hset]
        exact (hpair_base (a := 3) (b := 0) (by decide)).indep
  have hno_arc_12 : ¬ (M.exchangeDigraph I).Adj 1 2 := by
    intro h
    have hInd := h.2.2
    rw [comap_indep_iff] at hInd
    have h02 : (0 : Fin 4) = 2 := hInd.2 (by simp [I]) (by simp) (by decide)
    exact absurd h02 (by decide)
  refine ⟨M, I, J, hI_base, hJ_base, hcard, f, hf_match, fun g hg ↦ ?_⟩
  ext ⟨x, hx⟩
  have hx01 : x = 0 ∨ x = 1 := hx.1
  have hg1_ne2 : (g ⟨1, by decide⟩).val ≠ 2 := fun heq ↦
    hno_arc_12 (heq ▸ hg ⟨1, by decide⟩)
  have hg1_eq3 : (g ⟨1, by decide⟩).val = 3 := by
    have h23 : (g ⟨1, by decide⟩).val = 2 ∨ (g ⟨1, by decide⟩).val = 3 :=
        (g ⟨1, by decide⟩).property.1
    exact h23.resolve_left hg1_ne2
  have hg0_eq2 : (g ⟨0, by decide⟩).val = 2 := by
    have h23 : (g ⟨0, by decide⟩).val = 2 ∨ (g ⟨0, by decide⟩).val = 3 :=
        (g ⟨0, by decide⟩).property.1
    refine h23.resolve_right fun hg0_eq3 ↦ ?_
    have heq : (⟨0, by decide⟩ : ↑(I \ J)) = ⟨1, by decide⟩ :=
      g.injective (Subtype.ext (hg0_eq3.trans hg1_eq3.symm))
    exact absurd (congrArg Subtype.val heq) (by decide)
  rcases hx01 with rfl | rfl
  · simp [f, fFun, hg0_eq2]
  · simp [f, fFun, hg1_eq3]

end Witnesses

end Matroid
