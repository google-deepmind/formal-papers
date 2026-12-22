module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Kernel
public import PaperLib.Combinatorics.SimpleGraph.PathCycleIndep
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Digraph Independent Sets, Loop-Deletion Bridge, Functional Digraphs, and Möbius Cycle Counting

This module develops the theory of finite stable (independent) sets and Merrifield–Simmons indices
for directed graphs (`Digraph V`, permitting self-loops unless excluded explicitly), connects looped
digraphs to induced simple graphs via loop deletion, computes the Merrifield–Simmons index of
functional digraphs of permutations as a product of Lucas numbers over cycle orbits, and derives
Möbius inversion formulas for permutation cycle-length multiplicities (including fixed points):

1. **Digraph independent finsets and Merrifield–Simmons index (`Basic`)**:
   `Digraph.indepFinsets` collects all finite stable vertex subsets `I : Finset V`
   (`D.IsStableSet (I : Set V)` from `PaperLib.Combinatorics.Digraph.Kernel`, forbidding all
   directed arcs between vertices of `I`, including self-loops `D.Adj v v`—unlike
   `Digraph.IsSimpleIndepSet` and `SimpleGraph.indepFinsets`).
   `Digraph.merrifieldSimmonsIndex` satisfies antitone monotonicity under `D₁ ≤ D₂`, isomorphism
   invariance, exact values `2 ^ Fintype.card V` on `⊥` and `1` on `⊤`, and block-partition
   factorization `Digraph.merrifieldSimmonsIndex_eq_prod_of_partition` when no arcs cross distinct
   blocks.
2. **Loop-deletion and `SimpleGraph` bridge (`SimpleGraphBridge`)**:
   independent vertex subsets of `D` are precisely subsets of the loopless locus
   `{v | ¬ D.Adj v v}` whose preimage is independent in the induced inclusive underlying simple
   graph `D.toSimpleGraphInclusive.induce {v | ¬ D.Adj v v}`
   (`Digraph.mem_indepFinsets_iff_toSimpleGraphInclusive_induce`), giving
   `Digraph.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive_induce` and, when `D.IsLoopless`,
   `Digraph.IsLoopless.mem_indepFinsets_iff_toSimpleGraphInclusive` and
   `Digraph.IsLoopless.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive`.
3. **Functional digraphs of permutations and Möbius cycle counting (`FunctionalDigraph`)**:
   for `σ : Equiv.Perm V` on a finite vertex type, the functional digraph `Digraph.ofFun σ`
   (`(ofFun σ).Adj u v ↔ v = σ u`) decomposes along the orbits of `Subgroup.zpowers σ`. Each orbit
   of cardinality `m ≥ 1` has `m` equal to the minimal period of its vertices and contributes a
   factor `Nat.lucas m` (`1` for fixed points, `i(C_m) = Nat.lucas m` for `m ≥ 2`), yielding
   `Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_orbit`. Letting `Digraph.permCycleLengthCount σ m`
   count orbits of length `m` (including `m = 1` fixed points), we prove
   `m * permCycleLengthCount σ m = #{x : V | Function.minimalPeriod σ x = m}`, divisor sums for
   fixed-point counts of iterates, Möbius inversion
   `Digraph.mul_permCycleLengthCount_eq_sum_moebius` (with its `Field R` `[CharZero R]` corollary),
   and the divisor-power product `Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_divisors`.
4. **Concrete witnesses (`Witnesses`)**:
   evaluations on the `Fin 3` `3`-cycle `Equiv.swap 0 1 * Equiv.swap 1 2` (`i = 4`), the
   transposition `Equiv.swap (0 : Fin 3) 1` (`1`-cycle at `2` plus `2`-cycle `{0, 1}`, giving
   `i = 3` vs `6` for its underlying simple graph), and `(⊥ : Digraph (Fin 3))` (`8`) /
   `(⊤ : Digraph (Fin 3))` (`1`).

## Main declarations

- `Digraph.indepFinsets`, `Digraph.mem_indepFinsets_iff_isStableSet`,
  `Digraph.indepFinsets_def`, `Digraph.mem_indepFinsets`,
  `Digraph.empty_mem_indepFinsets`, `Digraph.merrifieldSimmonsIndex`,
  `Digraph.merrifieldSimmonsIndex_def`, `Digraph.one_le_merrifieldSimmonsIndex`,
  `Digraph.merrifieldSimmonsIndex_antitone`, `Digraph.Iso.merrifieldSimmonsIndex_eq`,
  `Digraph.merrifieldSimmonsIndex_bot`, `Digraph.merrifieldSimmonsIndex_top`,
  `Digraph.merrifieldSimmonsIndex_eq_prod_of_partition`.
- `Digraph.mem_indepFinsets_iff_toSimpleGraphInclusive_induce`,
  `Digraph.IsLoopless.mem_indepFinsets_iff_toSimpleGraphInclusive`,
  `Digraph.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive_induce`,
  `Digraph.IsLoopless.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive`.
- `Digraph.ofFun`, `Digraph.ofFun_def`, `Digraph.ofFun_adj`,
  `Digraph.natCard_orbit_zpowers_eq_minimalPeriod`,
  `Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_orbit`, `Digraph.sum_card_permOrbit_eq_card`,
  `Digraph.permCycleLengthCount`, `Digraph.permCycleLengthCount_def`,
  `Digraph.mul_permCycleLengthCount_eq`, `Digraph.card_iterate_eq_self_eq_sum_divisors`,
  `Digraph.mul_permCycleLengthCount_eq_sum_moebius`,
  `Digraph.permCycleLengthCount_eq_inv_mul_sum_moebius`,
  `Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_divisors`,
  `Digraph.ofFun_merrifieldSimmonsIndex_of_forall_minimalPeriod_eq`.
- Witnesses: `Digraph.ofFun_cycleShift_fin_three`, `Digraph.ofFun_swap_fin_three`,
  `Digraph.merrifieldSimmonsIndex_bot_fin_three`, `Digraph.merrifieldSimmonsIndex_top_fin_three`.

## References

* Yuval Amit, Lucas Chen, Christopher Housholder, Joshua Im, Joshua Khan, et al., *Product and
  Quotient Set Dominance in Finite Groups*, arXiv:2610.12912 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function

namespace Digraph

/-! ### 1. Digraph Independent Sets and Merrifield–Simmons Index -/

section Basic
variable {V W : Type*}

/-- The finset of all stable (independent) finite vertex subsets of a finite digraph `D`
(subsets satisfying `D.IsStableSet`, i.e., containing no directed arc of `D`, including
self-loops `D.Adj v v`). -/
noncomputable def indepFinsets [Fintype V] (D : Digraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun I : Finset V ↦ D.IsStableSet (I : Set V)

/-- A finset `I` belongs to `D.indepFinsets` if and only if `(I : Set V)` is stable in `D`. -/
theorem mem_indepFinsets_iff_isStableSet [Fintype V] (D : Digraph V) (I : Finset V) :
    I ∈ D.indepFinsets ↔ D.IsStableSet (I : Set V) := by
  classical simp [indepFinsets]

/-- Definitional characterization of `Digraph.indepFinsets` for decidable independence. -/
lemma indepFinsets_def [Fintype V] (D : Digraph V)
    [DecidablePred fun I : Finset V ↦ ∀ ⦃u v : V⦄, u ∈ I → v ∈ I → ¬ D.Adj u v] :
    D.indepFinsets =
      Finset.univ.filter fun I : Finset V ↦ ∀ ⦃u v : V⦄, u ∈ I → v ∈ I → ¬ D.Adj u v := by
  classical
  ext I
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ I), mem_indepFinsets_iff_isStableSet,
    isStableSet_iff]
  exact ⟨fun h u v hu hv ↦ h hu hv, fun h u hu v hv ↦ h hu hv⟩

/-- Membership characterization for `Digraph.indepFinsets`. -/
@[simp, grind =]
theorem mem_indepFinsets [Fintype V] (D : Digraph V) (I : Finset V) :
    I ∈ D.indepFinsets ↔ ∀ ⦃u v : V⦄, u ∈ I → v ∈ I → ¬ D.Adj u v := by
  rw [mem_indepFinsets_iff_isStableSet, isStableSet_iff]
  exact ⟨fun h u v hu hv ↦ h hu hv, fun h u hu v hv ↦ h hu hv⟩

/-- The empty finset `∅` is always a member of `D.indepFinsets`. -/
theorem empty_mem_indepFinsets [Fintype V] (D : Digraph V) : ∅ ∈ D.indepFinsets := by
  simp

/-- The Merrifield–Simmons index $i(D)$ of a finite digraph `D`, counting all independent vertex
subsets of `D` (including `∅`). -/
@[expose] noncomputable def merrifieldSimmonsIndex [Fintype V] (D : Digraph V) : ℕ :=
  D.indepFinsets.card

/-- Definitional unfolding of `Digraph.merrifieldSimmonsIndex`. -/
lemma merrifieldSimmonsIndex_def [Fintype V] (D : Digraph V) :
    D.merrifieldSimmonsIndex = D.indepFinsets.card := rfl

/-- Every finite digraph has Merrifield–Simmons index at least `1` (contributed by `∅`). -/
theorem one_le_merrifieldSimmonsIndex [Fintype V] (D : Digraph V) :
    1 ≤ D.merrifieldSimmonsIndex :=
  Finset.card_pos.mpr ⟨∅, D.empty_mem_indepFinsets⟩

/-- Adding arcs can only decrease or preserve the Merrifield–Simmons index of a digraph. -/
theorem merrifieldSimmonsIndex_antitone [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    D₂.merrifieldSimmonsIndex ≤ D₁.merrifieldSimmonsIndex := by
  rw [merrifieldSimmonsIndex_def, merrifieldSimmonsIndex_def]
  exact Finset.card_le_card fun I hI ↦
    (D₁.mem_indepFinsets_iff_isStableSet I).mpr
      (((D₂.mem_indepFinsets_iff_isStableSet I).mp hI).anti hle)

/-- Isomorphic finite digraphs have the same Merrifield–Simmons index. -/
theorem Iso.merrifieldSimmonsIndex_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (e : D.Iso E) : D.merrifieldSimmonsIndex = E.merrifieldSimmonsIndex := by
  classical
  rw [merrifieldSimmonsIndex_def, merrifieldSimmonsIndex_def]
  refine Finset.card_bij (fun I _ ↦ I.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro I hI
    rw [mem_indepFinsets_iff_isStableSet, Finset.coe_map, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv]
    exact e.isStableSet_image_iff.mpr ((D.mem_indepFinsets_iff_isStableSet I).mp hI)
  · intro _ _ _ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro J hJ
    refine ⟨J.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_indepFinsets_iff_isStableSet, Finset.coe_map, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv]
      exact (Iso.isStableSet_image_iff (D := E) (E := D) e.symm).mpr
        ((E.mem_indepFinsets_iff_isStableSet J).mp hJ)
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨z, hz, hzx⟩, hxz⟩ ↦ (by
        rw [← hxz, ← hzx, RelIso.apply_symm_apply]; exact hz),
        fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

/-- The empty digraph `⊥` on `V` has `2 ^ Fintype.card V` independent sets. -/
@[simp]
theorem merrifieldSimmonsIndex_bot [Fintype V] :
    (⊥ : Digraph V).merrifieldSimmonsIndex = 2 ^ Fintype.card V := by
  rw [merrifieldSimmonsIndex_def]
  have heq : (⊥ : Digraph V).indepFinsets = Finset.univ := by
    ext I; simp
  rw [heq, Finset.card_univ, Fintype.card_finset]

/-- The complete digraph `⊤` on `V` (which has self-loops at every vertex) has only `∅` as an
independent set, so its Merrifield–Simmons index equals `1`. -/
@[simp]
theorem merrifieldSimmonsIndex_top [Fintype V] :
    (⊤ : Digraph V).merrifieldSimmonsIndex = 1 := by
  rw [merrifieldSimmonsIndex_def]
  have heq : (⊤ : Digraph V).indepFinsets = {∅} := by
    ext I
    simp only [mem_indepFinsets_iff_isStableSet, isStableSet_iff, Finset.mem_coe,
      Finset.mem_singleton]
    constructor
    · intro hI
      ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hv
      exact hI hv hv trivial
    · rintro rfl
      simp
  rw [heq, Finset.card_singleton]

/-- Block-partition factorization: if `P : ι → Set V` partitions `V` into pairwise disjoint blocks
with no directed arcs between distinct blocks, then the Merrifield–Simmons index of `D` factors as
the product of the Merrifield–Simmons indices of the induced subdigraphs `D.induce (P i)`. -/
theorem merrifieldSimmonsIndex_eq_prod_of_partition {ι : Type*} [Fintype V] [Fintype ι]
    (D : Digraph V) (P : ι → Set V) [∀ i, Fintype (P i)]
    (hcov : ∀ v : V, ∃ i : ι, v ∈ P i)
    (hdisj : ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (P i) (P j))
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ P i → v ∈ P j → ¬ D.Adj u v) :
    D.merrifieldSimmonsIndex = ∏ i : ι, (D.induce (P i)).merrifieldSimmonsIndex := by
  classical
  simp only [merrifieldSimmonsIndex_def]
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij
    (fun S _ i ↦ S.preimage (Subtype.val : P i → V) Subtype.val_injective.injOn) ?_ ?_ ?_
  · intro S hS
    have hSind := (D.mem_indepFinsets_iff_isStableSet S).mp hS
    refine Fintype.mem_piFinset.mpr fun i ↦
      ((D.induce (P i)).mem_indepFinsets_iff_isStableSet _).mpr ?_
    exact isStableSet_induce_iff.mpr (hSind.subset (by simp))
  · intro S₁ _ S₂ _ heq
    ext v
    obtain ⟨i, hvi⟩ := hcov v
    simpa using Finset.ext_iff.mp (congrFun heq i) ⟨v, hvi⟩
  · intro f hf
    have hfc := Fintype.mem_piFinset.mp hf
    let S : Finset V := Finset.univ.biUnion fun i : ι ↦ (f i).map (Function.Embedding.subtype _)
    have hmemS : ∀ v : V, v ∈ S ↔ ∃ i : ι, ∃ hv : v ∈ P i, (⟨v, hv⟩ : P i) ∈ f i := by
      intro v
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨S, (D.mem_indepFinsets_iff_isStableSet S).mpr ?_, ?_⟩
    · intro u hu v hv hadj
      obtain ⟨i, hui, hufi⟩ := (hmemS u).mp hu
      obtain ⟨j, hvj, hvfj⟩ := (hmemS v).mp hv
      by_cases hij : i = j
      · subst hij
        have hind := ((D.induce (P i)).mem_indepFinsets_iff_isStableSet _).mp (hfc i)
        exact hind hufi hvfj (induce_adj.mpr hadj)
      · exact hno hij hui hvj hadj
    · funext j
      ext x
      simp only [Finset.mem_preimage, hmemS]
      refine ⟨fun ⟨i, hxi, hfi⟩ ↦ ?_, fun hx ↦ ⟨j, x.property, hx⟩⟩
      by_cases hij : i = j
      · subst hij; exact hfi
      · exact (Set.disjoint_left.mp (hdisj hij) hxi x.property).elim

end Basic

/-! ### 2. Loop-Deletion and `SimpleGraph` Bridge -/

section SimpleGraphBridge
variable {V : Type*}

/-- Independent vertex subsets of a finite digraph `D` are precisely subsets of the loopless locus
`{v | ¬ D.Adj v v}` whose preimage is independent in the induced inclusive underlying simple graph
`D.toSimpleGraphInclusive.induce {v | ¬ D.Adj v v}`. -/
theorem mem_indepFinsets_iff_toSimpleGraphInclusive_induce [Fintype V] (D : Digraph V)
    [Fintype {v : V | ¬ D.Adj v v}] (I : Finset V) :
    I ∈ D.indepFinsets ↔
      (I : Set V) ⊆ {v | ¬ D.Adj v v} ∧
        I.preimage (Subtype.val : {v : V | ¬ D.Adj v v} → V) Subtype.val_injective.injOn ∈
          (D.toSimpleGraphInclusive.induce {v | ¬ D.Adj v v}).indepFinsets := by
  rw [mem_indepFinsets_iff_isStableSet, isStableSet_iff, SimpleGraph.mem_indepFinsets]
  constructor
  · intro hI
    refine ⟨fun v hv ↦ hI hv hv, ?_⟩
    intro a ha b hb _ hadj
    simp only [Finset.mem_coe, Finset.mem_preimage] at ha hb
    simp only [SimpleGraph.induce_adj, toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    exact hadj.2.elim (hI ha hb) (hI hb ha)
  · rintro ⟨hsub, hind⟩ u hu v hv hadj
    by_cases huv : u = v
    · subst huv; exact hsub hu hadj
    · have hu' : (⟨u, hsub hu⟩ : {w : V | ¬ D.Adj w w}) ∈
          I.preimage (Subtype.val : {w : V | ¬ D.Adj w w} → V) Subtype.val_injective.injOn :=
        Finset.mem_preimage.mpr hu
      have hv' : (⟨v, hsub hv⟩ : {w : V | ¬ D.Adj w w}) ∈
          I.preimage (Subtype.val : {w : V | ¬ D.Adj w w} → V) Subtype.val_injective.injOn :=
        Finset.mem_preimage.mpr hv
      have hne : (⟨u, hsub hu⟩ : {w : V | ¬ D.Adj w w}) ≠ ⟨v, hsub hv⟩ :=
        fun h ↦ huv (congrArg Subtype.val h)
      refine hind hu' hv' hne ?_
      simp only [SimpleGraph.induce_adj, toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨huv, Or.inl hadj⟩

/-- In a finite loopless digraph, independent vertex subsets coincide with independent vertex
subsets of the inclusive underlying simple graph `D.toSimpleGraphInclusive`. -/
theorem IsLoopless.mem_indepFinsets_iff_toSimpleGraphInclusive [Fintype V] {D : Digraph V}
    (h : D.IsLoopless) (I : Finset V) :
    I ∈ D.indepFinsets ↔ I ∈ D.toSimpleGraphInclusive.indepFinsets := by
  rw [mem_indepFinsets_iff_isStableSet, h.isStableSet_iff_isIndepSet_toSimpleGraphInclusive,
    SimpleGraph.mem_indepFinsets]

/-- Loop-deletion bridge for the Merrifield–Simmons index: `D.merrifieldSimmonsIndex` equals the
undirected Merrifield–Simmons index of `D.toSimpleGraphInclusive.induce {v | ¬ D.Adj v v}`. -/
theorem merrifieldSimmonsIndex_eq_toSimpleGraphInclusive_induce [Fintype V] (D : Digraph V)
    [Fintype {v : V | ¬ D.Adj v v}] :
    D.merrifieldSimmonsIndex =
      (D.toSimpleGraphInclusive.induce {v | ¬ D.Adj v v}).merrifieldSimmonsIndex := by
  classical
  rw [merrifieldSimmonsIndex_def, SimpleGraph.merrifieldSimmonsIndex_def]
  refine Finset.card_bij
    (fun I _ ↦ I.preimage (Subtype.val : {v : V | ¬ D.Adj v v} → V) Subtype.val_injective.injOn)
    ?_ ?_ ?_
  · intro I hI
    exact ((D.mem_indepFinsets_iff_toSimpleGraphInclusive_induce I).mp hI).2
  · intro I₁ hI₁ I₂ hI₂ heq
    have hsub₁ := ((D.mem_indepFinsets_iff_toSimpleGraphInclusive_induce I₁).mp hI₁).1
    have hsub₂ := ((D.mem_indepFinsets_iff_toSimpleGraphInclusive_induce I₂).mp hI₂).1
    ext v
    by_cases hv : ¬ D.Adj v v
    · simpa using Finset.ext_iff.mp heq ⟨v, hv⟩
    · exact ⟨fun hv₁ ↦ (hv (hsub₁ hv₁)).elim, fun hv₂ ↦ (hv (hsub₂ hv₂)).elim⟩
  · intro J hJ
    let I : Finset V := J.map (Function.Embedding.subtype _)
    have hIsub : (I : Set V) ⊆ {v | ¬ D.Adj v v} := by
      intro v hv
      simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe,
        Subtype.exists, exists_and_right, exists_eq_right] at hv
      exact hv.1
    have hpre : I.preimage (Subtype.val : {v : V | ¬ D.Adj v v} → V) Subtype.val_injective.injOn =
        J := by
      ext ⟨v, hv⟩
      simp only [I, Finset.mem_preimage, Finset.mem_map, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩
    refine ⟨I, (D.mem_indepFinsets_iff_toSimpleGraphInclusive_induce I).mpr
      ⟨hIsub, hpre.symm ▸ hJ⟩, hpre⟩

/-- For every finite loopless digraph `D`, `D.merrifieldSimmonsIndex` equals
`D.toSimpleGraphInclusive.merrifieldSimmonsIndex`. -/
theorem IsLoopless.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive [Fintype V] {D : Digraph V}
    (h : D.IsLoopless) :
    D.merrifieldSimmonsIndex = D.toSimpleGraphInclusive.merrifieldSimmonsIndex := by
  classical
  rw [merrifieldSimmonsIndex_def, SimpleGraph.merrifieldSimmonsIndex_def]
  congr 1
  ext I
  exact h.mem_indepFinsets_iff_toSimpleGraphInclusive I

end SimpleGraphBridge

/-! ### 3. Functional Digraphs of Permutations and Möbius Cycle Counting -/

section FunctionalDigraph
variable {V : Type*}

/-- The functional digraph of `f : V → V`, with an arc `(u, v)` whenever `v = f u`. -/
@[expose] def ofFun (f : V → V) : Digraph V where
  Adj u v := v = f u

/-- Definitional unfolding of `Digraph.ofFun`. -/
lemma ofFun_def (f : V → V) : ofFun f = ⟨fun u v ↦ v = f u⟩ := rfl

/-- Adjacency characterization for `Digraph.ofFun`. -/
@[simp, grind =]
theorem ofFun_adj (f : V → V) (u v : V) : (ofFun f).Adj u v ↔ v = f u := .rfl

private lemma one_le_minimalPeriod_perm [Finite V] (σ : Equiv.Perm V) (x : V) :
    1 ≤ Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

private lemma zpow_perm_smul_eq_iterate_toNat [Finite V] (σ : Equiv.Perm V) (x : V) (k : ℤ) :
    (σ ^ k) x =
      (σ^[((k % (Function.minimalPeriod σ x : ℤ)).toNat)]) x := by
  have hm_pos : 0 < Function.minimalPeriod σ x := one_le_minimalPeriod_perm σ x
  have hnonneg : 0 ≤ k % (Function.minimalPeriod σ x : ℤ) :=
    Int.emod_nonneg k (Int.natCast_pos.mpr hm_pos).ne'
  have hmod : σ ^ (k % (Function.minimalPeriod σ x : ℤ)) • x = σ ^ k • x :=
    MulAction.zpow_smul_mod_minimalPeriod σ x k
  rw [Equiv.Perm.smul_def, Equiv.Perm.smul_def] at hmod
  conv_rhs =>
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  exact hmod.symm

private lemma minimalPeriod_perm_zpow [Finite V] (σ : Equiv.Perm V) (x : V) (k : ℤ) :
    Function.minimalPeriod σ ((σ ^ k) x) = Function.minimalPeriod σ x := by
  have hper : x ∈ Function.periodicPts σ := σ.injective.mem_periodicPts x
  rw [zpow_perm_smul_eq_iterate_toNat]
  exact Function.minimalPeriod_apply_iterate hper _

/-- Bijection between `Fin (Function.minimalPeriod σ x)` and the `Subgroup.zpowers σ`-orbit of `x`
for a permutation `σ` on a finite type `V`. -/
private noncomputable def finMinimalPeriodEquivOrbit [Finite V] (σ : Equiv.Perm V) (x : V) :
    Fin (Function.minimalPeriod σ x) ≃ MulAction.orbit (Subgroup.zpowers σ) x :=
  Equiv.ofBijective
    (fun i ↦ ⟨(σ^[i.val]) x,
      ⟨⟨σ ^ (i.val : ℤ), Subgroup.zpow_mem_zpowers σ i.val⟩, by
        simp [Subgroup.smul_def, Equiv.Perm.smul_def, zpow_natCast, Equiv.Perm.coe_pow]⟩⟩)
    ⟨fun i j hij ↦ Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
      (congrArg Subtype.val hij)),
     fun ⟨y, ⟨g, hg⟩⟩ ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
      have hm_pos : 0 < Function.minimalPeriod σ x := one_le_minimalPeriod_perm σ x
      have hlt : (k % (Function.minimalPeriod σ x : ℤ)).toNat < Function.minimalPeriod σ x := by
        have hlt_z := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hm_pos)
        exact_mod_cast (Int.toNat_of_nonneg
          (Int.emod_nonneg k (Int.natCast_pos.mpr hm_pos).ne')).symm ▸ hlt_z
      refine ⟨⟨(k % (Function.minimalPeriod σ x : ℤ)).toNat, hlt⟩, Subtype.ext ?_⟩
      dsimp only at hg ⊢
      rw [Subgroup.smul_def, Equiv.Perm.smul_def, ← hk] at hg
      rw [← zpow_perm_smul_eq_iterate_toNat, hg]⟩

private lemma mem_orbitFiber_iff_mem_orbit (σ : Equiv.Perm V) (x v : V) :
    Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v =
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) x ↔
      v ∈ MulAction.orbit (Subgroup.zpowers σ) x :=
  Quotient.eq (r := MulAction.orbitRel (Subgroup.zpowers σ) V)

/-- On a finite type, the `Subgroup.zpowers σ`-orbit of `x` has cardinality
`Function.minimalPeriod σ x`. -/
theorem natCard_orbit_zpowers_eq_minimalPeriod [Finite V] (σ : Equiv.Perm V) (x : V) :
    Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) = Function.minimalPeriod σ x := by
  simpa using (Nat.card_congr (finMinimalPeriodEquivOrbit σ x).symm).trans (Nat.card_fin _)

private lemma minimalPeriod_eq_of_mem_orbitFiber [Finite V] (σ : Equiv.Perm V)
    {c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V)} {v : V}
    (hv : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c) :
    Function.minimalPeriod σ v = Function.minimalPeriod σ c.out := by
  have hrel : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v =
      Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) c.out :=
    hv.trans c.out_eq.symm
  obtain ⟨g, hg⟩ := (mem_orbitFiber_iff_mem_orbit σ c.out v).mp hrel
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
  dsimp only at hg
  rw [Subgroup.smul_def, Equiv.Perm.smul_def, ← hk] at hg
  rw [← hg]
  exact minimalPeriod_perm_zpow σ c.out k

private lemma card_permOrbit_eq_minimalPeriod [Finite V] (σ : Equiv.Perm V)
    {c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V)} {x : V}
    (hx : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) x = c)
    [inst : Fintype {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}] :
    Fintype.card {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} =
      Function.minimalPeriod σ x := by
  have heq : {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} ≃
      MulAction.orbit (Subgroup.zpowers σ) x :=
    { toFun := fun v ↦ ⟨v.val, (mem_orbitFiber_iff_mem_orbit σ x v.val).mp
        (v.property.trans hx.symm)⟩
      invFun := fun v ↦ ⟨v.val, ((mem_orbitFiber_iff_mem_orbit σ x v.val).mpr v.property).trans hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_eq_fintype_card, ← natCard_orbit_zpowers_eq_minimalPeriod σ x]
  exact Nat.card_congr heq

private noncomputable def permOrbitToSimpleGraphIsoCycleGraph [Finite V] (σ : Equiv.Perm V)
    (c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V))
    (hm : 2 ≤ Function.minimalPeriod σ c.out) :
    ((ofFun σ).induce {v : V |
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}).toSimpleGraphInclusive
      ≃g SimpleGraph.cycleGraph (Function.minimalPeriod σ c.out) := by
  let m : ℕ := Function.minimalPeriod σ c.out
  let S : Set V := {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}
  let ψ : MulAction.orbit (Subgroup.zpowers σ) c.out ≃ S :=
    { toFun := fun v ↦
        ⟨v.val, ((mem_orbitFiber_iff_mem_orbit σ c.out v.val).mpr v.property).trans c.out_eq⟩
      invFun := fun v ↦
        ⟨v.val, (mem_orbitFiber_iff_mem_orbit σ c.out v.val).mp (v.property.trans c.out_eq.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ : Fin m ≃ S := (finMinimalPeriodEquivOrbit σ c.out).trans ψ
  have hφ_val : ∀ i : Fin m, (φ i).val = (σ^[i.val]) c.out := fun _ ↦ rfl
  refine SimpleGraph.Iso.symm ⟨φ, ?_⟩
  intro i j
  change ((ofFun σ).induce S).toSimpleGraphInclusive.Adj (φ i) (φ j) ↔
    (SimpleGraph.cycleGraph m).Adj i j
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, induce_adj, ofFun_adj,
    hφ_val, SimpleGraph.cycleGraph_adj']
  have hit : ∀ a b : Fin m,
      (σ^[b.val]) c.out = σ ((σ^[a.val]) c.out) ↔ (b - a).val = 1 := by
    intro a b
    let s : Fin m := ⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hsucc : σ ((σ^[a.val]) c.out) = (σ^[s.val]) c.out := by
      rw [← Function.iterate_succ_apply' σ a.val c.out]
      exact (Function.iterate_mod_minimalPeriod_eq (n := a.val + 1)).symm
    rw [hsucc, Function.iterate_eq_iterate_iff_of_lt_minimalPeriod b.isLt s.isLt]
    have hs : s.val = if a.val + 1 < m then a.val + 1 else 0 := by
      change (a.val + 1) % m = _
      have ha := a.isLt
      split_ifs with ha1
      · exact Nat.mod_eq_of_lt ha1
      · rw [show a.val + 1 = m by omega, Nat.mod_self]
    rw [hs]
    have ha := a.isLt
    have hb := b.isLt
    rcases le_or_gt a b with hab | hba
    · rw [Fin.sub_val_of_le hab]; split_ifs <;> omega
    · rw [Fin.coe_sub_iff_lt.mpr hba]; split_ifs <;> omega
  rw [hit i j, hit j i]
  refine ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ h.elim
    (fun h ↦ ⟨fun hij ↦ by
      have hij' : i = j := φ.injective hij
      rw [hij', Fin.sub_val_of_le le_rfl] at h; omega, Or.inr h⟩)
    (fun h ↦ ⟨fun hij ↦ by
      have hij' : i = j := φ.injective hij
      rw [hij', Fin.sub_val_of_le le_rfl] at h; omega, Or.inl h⟩)⟩

private lemma merrifieldSimmonsIndex_induce_ofFun_permOrbit [Finite V] (σ : Equiv.Perm V)
    (c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V))
    [inst : Fintype {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}] :
    ((ofFun σ).induce {v : V |
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}).merrifieldSimmonsIndex =
      Nat.lucas (Fintype.card
        {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}) := by
  let S : Set V := {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}
  have hcard : Fintype.card S = Function.minimalPeriod σ c.out :=
    card_permOrbit_eq_minimalPeriod σ c.out_eq
  rw [hcard]
  have hm1 : 1 ≤ Function.minimalPeriod σ c.out := one_le_minimalPeriod_perm σ c.out
  rcases eq_or_lt_of_le hm1 with hm_eq | hm_gt
  · rw [← hm_eq, Nat.lucas_one, merrifieldSimmonsIndex_def]
    have heq : ((ofFun σ).induce S).indepFinsets = {∅} := by
      ext I
      simp only [mem_indepFinsets, induce_adj, ofFun_adj, Finset.mem_singleton]
      constructor
      · intro hI
        ext ⟨v, hv⟩
        simp only [Finset.notMem_empty, iff_false]
        intro hvI
        have hvc : Function.minimalPeriod σ v = 1 :=
          (minimalPeriod_eq_of_mem_orbitFiber σ hv).trans hm_eq.symm
        have hvfix : σ v = v := Function.minimalPeriod_eq_one_iff_isFixedPt.mp hvc
        exact hI hvI hvI hvfix.symm
      · rintro rfl
        simp
    rw [heq, Finset.card_singleton]
  · have hm2 : 2 ≤ Function.minimalPeriod σ c.out := hm_gt
    have hloop : ((ofFun σ).induce S).IsLoopless := by
      intro ⟨v, hv⟩ hadj
      have hvc : Function.minimalPeriod σ v = Function.minimalPeriod σ c.out :=
        minimalPeriod_eq_of_mem_orbitFiber σ hv
      have hvfix : Function.minimalPeriod σ v = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
          ((ofFun_adj σ v v).mp (induce_adj.mp hadj)).symm
      omega
    rw [hloop.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive,
      (permOrbitToSimpleGraphIsoCycleGraph σ c hm2).merrifieldSimmonsIndex_eq,
      SimpleGraph.merrifieldSimmonsIndex_cycleGraph hm2]

/-- Orbit-Lucas factorization of the Merrifield–Simmons index of a permutation functional digraph:
`i(ofFun σ) = ∏ c, Nat.lucas |O_c|` over all `Subgroup.zpowers σ`-orbits `c`. -/
theorem ofFun_merrifieldSimmonsIndex_eq_prod_orbit [Fintype V] (σ : Equiv.Perm V)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V))]
    [∀ c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V),
      Fintype {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}] :
    (ofFun σ).merrifieldSimmonsIndex =
      ∏ c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V),
        Nat.lucas (Fintype.card
          {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}) := by
  rw [merrifieldSimmonsIndex_eq_prod_of_partition (ofFun σ)
    (fun c ↦ {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c})
    (fun v ↦ ⟨Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v, rfl⟩)
    (fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦ hij (hvi.symm.trans hvj))
    (fun i j hij u v hui hvj hadj ↦ by
      have huv : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v =
          Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) u := by
        rw [(ofFun_adj σ u v).mp hadj, mem_orbitFiber_iff_mem_orbit]
        exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
      exact hij (hui.symm.trans (huv.symm.trans hvj)))]
  exact Finset.prod_congr rfl fun c _ ↦ merrifieldSimmonsIndex_induce_ofFun_permOrbit σ c

/-- Summing the cardinalities of the `Subgroup.zpowers σ`-orbits equals `Fintype.card V`. -/
theorem sum_card_permOrbit_eq_card [Fintype V] (σ : Equiv.Perm V)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V))]
    [∀ c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V),
      Fintype {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}] :
    ∑ c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V),
      Fintype.card {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} =
        Fintype.card V := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨_, x⟩ ↦ x.val
      invFun := fun v ↦ ⟨Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨c, x⟩ ↦ by
        obtain ⟨v, hv⟩ := x
        have h : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c := hv
        subst h
        rfl
      right_inv := fun _ ↦ rfl }

/-- The number of `Subgroup.zpowers σ`-orbits (cycles) of `σ : Equiv.Perm V` having cardinality `m`
(including `m = 1` fixed points). -/
noncomputable def permCycleLengthCount [Fintype V] (σ : Equiv.Perm V) (m : ℕ) : ℕ := by
  classical
  exact #{c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V) |
    Nat.card {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} = m}

/-- Definitional `Set.ncard` characterization of `Digraph.permCycleLengthCount`. -/
lemma permCycleLengthCount_def [Fintype V] (σ : Equiv.Perm V) (m : ℕ) :
    permCycleLengthCount σ m =
      ({c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V) |
        Nat.card {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} = m} :
          Set _).ncard := by
  classical
  rw [permCycleLengthCount, ← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

/-- Filtered-finset cardinality formula for `Digraph.permCycleLengthCount`. -/
theorem permCycleLengthCount_eq_card_filter [Fintype V] (σ : Equiv.Perm V) (m : ℕ)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V))]
    [∀ c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V),
      Fintype {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}] :
    permCycleLengthCount σ m =
      #{c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V) |
        Fintype.card
          {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} = m} := by
  classical
  rw [permCycleLengthCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext c
  simp [Nat.card_eq_fintype_card]

/-- Each `m`-cycle contributes `m` vertices of minimal period `m`, so
`m * permCycleLengthCount σ m = #{x : V | Function.minimalPeriod σ x = m}`. -/
theorem mul_permCycleLengthCount_eq [Fintype V] (σ : Equiv.Perm V) (m : ℕ) :
    m * permCycleLengthCount σ m = #{x : V | Function.minimalPeriod σ x = m} := by
  classical
  rw [permCycleLengthCount_eq_card_filter]
  let Qm : Finset (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V)) :=
    Finset.univ.filter fun c ↦
      Fintype.card {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} = m
  have hsum : #{c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V) |
      Fintype.card {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} = m} *
        m =
      ∑ c ∈ Qm, Fintype.card
        {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2).symm
  rw [mul_comm, hsum]
  simp only [← Finset.card_univ]
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun c _ ↦ c.2.val)
    (fun ⟨c, x⟩ hcx ↦ by
      rcases Finset.mem_sigma.mp hcx with ⟨hc, _⟩
      have hcm := (Finset.mem_filter.mp hc).2
      have hxper : Function.minimalPeriod σ x.val = m :=
        (card_permOrbit_eq_minimalPeriod σ x.property).symm.trans hcm
      simp [hxper])
    (fun ⟨c₁, x₁⟩ _ ⟨c₂, x₂⟩ _ hval ↦ by
      have hc : c₁ = c₂ := x₁.property.symm.trans (by rw [hval]; exact x₂.property)
      subst hc
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval)))
    (fun x hx ↦ by
      have hxm : Function.minimalPeriod σ x = m := (Finset.mem_filter.mp hx).2
      let c := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) x
      have hc : c ∈ Qm := Finset.mem_filter.mpr
        ⟨Finset.mem_univ c, (card_permOrbit_eq_minimalPeriod σ rfl).trans hxm⟩
      exact ⟨⟨c, ⟨x, rfl⟩⟩, Finset.mem_sigma.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩)

/-- Fixed points of the `d`-th iterate (`1 ≤ d`) decompose over divisors `m ∣ d` according to
minimal period: `#{x : V | (σ^[d]) x = x} = ∑ m ∈ d.divisors, m * permCycleLengthCount σ m`. -/
theorem card_iterate_eq_self_eq_sum_divisors [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    {d : ℕ} (hd : 1 ≤ d) :
    #{x : V | (σ^[d]) x = x} = ∑ m ∈ d.divisors, m * permCycleLengthCount σ m := by
  have hd0 : d ≠ 0 := by omega
  have hfilt : (Finset.univ.filter fun x : V ↦ (σ^[d]) x = x) =
      Finset.univ.filter fun x : V ↦ Function.minimalPeriod σ x ∈ d.divisors := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mem_divisors, and_iff_left hd0]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd
  rw [hfilt]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun x : V ↦ Function.minimalPeriod σ x ∈ d.divisors)
    (t := d.divisors) (f := Function.minimalPeriod σ) fun x hx ↦ (Finset.mem_filter.mp hx).2]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [mul_permCycleLengthCount_eq]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hm, h⟩⟩

/-- **Möbius inversion cycle-length formula (integral form)**: for every `m ≥ 1`,
`m * permCycleLengthCount σ m = ∑ d ∣ m, μ(m / d) * #{x : V | (σ^[d]) x = x}` in `ℤ`. -/
theorem mul_permCycleLengthCount_eq_sum_moebius [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    {m : ℕ} (hm : 1 ≤ m) :
    ((m * permCycleLengthCount σ m : ℕ) : ℤ) =
      ∑ d ∈ m.divisors,
        ArithmeticFunction.moebius (m / d) * (#{x : V | (σ^[d]) x = x} : ℤ) := by
  let f : ℕ → ℤ := fun k ↦ ((k * permCycleLengthCount σ k : ℕ) : ℤ)
  let g : ℕ → ℤ := fun d ↦ (#{x : V | (σ^[d]) x = x} : ℤ)
  have hsum : ∀ n > 0, ∑ k ∈ n.divisors, f k = g n := fun n hn ↦ by
    dsimp only [f, g]
    rw [← Nat.cast_sum, card_iterate_eq_self_eq_sum_divisors σ hn]
  have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum m hm
  simp only [Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b ↦ ArithmeticFunction.moebius a * g b)] at hinv
  exact hinv.symm

/-- **Möbius inversion cycle-length formula (field form)**: over any field `R` of characteristic
zero (`ℚ`, `ℝ`, etc.) and any `m ≥ 1`,
`permCycleLengthCount σ m = (1 / m) * ∑ d ∣ m, μ(m / d) * #{x : V | (σ^[d]) x = x}`. -/
theorem permCycleLengthCount_eq_inv_mul_sum_moebius {R : Type*} [Field R] [CharZero R]
    [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) {m : ℕ} (hm : 1 ≤ m) :
    (permCycleLengthCount σ m : R) =
      (1 / (m : R)) * ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius (m / d) : R) * (#{x : V | (σ^[d]) x = x} : R) := by
  have hm_ne : (m : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz := congrArg (Int.cast (R := R)) (mul_permCycleLengthCount_eq_sum_moebius σ hm)
  push_cast at hz
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hm_ne, hz]

/-- Divisor-power Lucas product formula: if `1 ≤ k` and `σ^[k] = id`, then
`(ofFun σ).merrifieldSimmonsIndex = ∏ m ∈ k.divisors, Nat.lucas m ^ permCycleLengthCount σ m`. -/
theorem ofFun_merrifieldSimmonsIndex_eq_prod_divisors [Fintype V] (σ : Equiv.Perm V)
    {k : ℕ} (hk : 1 ≤ k) (hpow : ∀ x : V, (σ^[k]) x = x) :
    (ofFun σ).merrifieldSimmonsIndex =
      ∏ m ∈ k.divisors, Nat.lucas m ^ permCycleLengthCount σ m := by
  classical
  have hk0 : k ≠ 0 := by omega
  rw [ofFun_merrifieldSimmonsIndex_eq_prod_orbit]
  let f : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V) → ℕ :=
    fun c ↦ Fintype.card {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c}
  have hmaps : ∀ c ∈
      (Finset.univ : Finset (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V))),
      f c ∈ k.divisors := fun c _ ↦ by
    rw [Nat.mem_divisors, and_iff_left hk0]
    dsimp only [f]
    rw [card_permOrbit_eq_minimalPeriod σ c.out_eq]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (hpow c.out)
  change ∏ c, Nat.lucas (f c) = _
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (f := fun c ↦ Nat.lucas (f c)) hmaps]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.prod_const,
    permCycleLengthCount_eq_card_filter]

/-- Uniform minimal-period divisibility: if every vertex has minimal period `d` under `σ`, then
`d ∣ Fintype.card V`. -/
theorem dvd_card_of_forall_minimalPeriod_eq [Fintype V] (σ : Equiv.Perm V) {d : ℕ}
    (hper : ∀ x : V, Function.minimalPeriod σ x = d) :
    d ∣ Fintype.card V := by
  classical
  have hsum := sum_card_permOrbit_eq_card σ
  have hcon : ∑ _c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V), d = Fintype.card V := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun c _ ↦
      ((card_permOrbit_eq_minimalPeriod σ c.out_eq).trans (hper c.out)).symm
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hcon
  exact ⟨_, hcon.symm⟩

/-- Uniform-period Lucas power formula: if `1 ≤ d` and every vertex has minimal period `d` under
`σ`, then `(ofFun σ).merrifieldSimmonsIndex = Nat.lucas d ^ (Fintype.card V / d)`. -/
theorem ofFun_merrifieldSimmonsIndex_of_forall_minimalPeriod_eq [Fintype V] (σ : Equiv.Perm V)
    {d : ℕ} (hd : 1 ≤ d) (hper : ∀ x : V, Function.minimalPeriod σ x = d) :
    (ofFun σ).merrifieldSimmonsIndex = Nat.lucas d ^ (Fintype.card V / d) := by
  classical
  rw [ofFun_merrifieldSimmonsIndex_eq_prod_orbit]
  have hq : Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V)) =
      Fintype.card V / d := by
    have hsum := sum_card_permOrbit_eq_card σ
    have hcon : Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) V)) * d =
        Fintype.card V := by
      rw [← hsum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact ((card_permOrbit_eq_minimalPeriod σ c.out_eq).trans (hper c.out)).symm
    rw [← hcon, Nat.mul_div_left _ hd]
  rw [← hq, Finset.prod_congr rfl fun c _ ↦ by
      rw [card_permOrbit_eq_minimalPeriod σ c.out_eq, hper c.out],
    Finset.prod_const, Finset.card_univ]

end FunctionalDigraph

/-! ### 4. Concrete Witnesses and Sharpness Checks -/

section Witnesses

/-- Concrete `3`-cycle witness on `Fin 3`: `Equiv.swap 0 1 * Equiv.swap 1 2` has one cycle of
length `3`, zero fixed points, and Merrifield–Simmons index `Nat.lucas 3 = 4`. -/
theorem ofFun_cycleShift_fin_three :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    permCycleLengthCount σ 3 = 1 ∧
      permCycleLengthCount σ 1 = 0 ∧
      (ofFun σ).merrifieldSimmonsIndex = 4 := by
  intro σ
  have hper : ∀ x : Fin 3, Function.minimalPeriod σ x = 3 := by
    intro x
    have h1 : σ x ≠ x := by
      dsimp only [σ]
      fin_cases x <;> decide
    have h2 : (σ^[2]) x ≠ x := by
      dsimp only [σ]
      fin_cases x <;> simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        id_eq] <;> decide
    have h3 : (σ^[3]) x = x := by
      dsimp only [σ]
      fin_cases x <;> simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        id_eq] <;> decide
    have hpos : 0 < Function.minimalPeriod σ x := one_le_minimalPeriod_perm σ x
    have hle : Function.minimalPeriod σ x ≤ 3 :=
      Function.IsPeriodicPt.minimalPeriod_le (by decide) h3
    by_contra hne
    have hlt : Function.minimalPeriod σ x < 3 := by omega
    rcases (show Function.minimalPeriod σ x = 1 ∨ Function.minimalPeriod σ x = 2 by omega) with
      h | h
    · exact h1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
    · exact h2 (h ▸ Function.iterate_minimalPeriod)
  have hc3 : 3 * permCycleLengthCount σ 3 = 3 := by
    rw [mul_permCycleLengthCount_eq]
    have hfilt : (Finset.univ.filter fun x : Fin 3 ↦ Function.minimalPeriod σ x = 3) =
        Finset.univ := by
      ext x; simp [hper x]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hc1 : 1 * permCycleLengthCount σ 1 = 0 := by
    rw [mul_permCycleLengthCount_eq]
    have hfilt : (Finset.univ.filter fun x : Fin 3 ↦ Function.minimalPeriod σ x = 1) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hper x]
      decide
    rw [hfilt, Finset.card_empty]
  have hms : (ofFun σ).merrifieldSimmonsIndex = 4 := by
    rw [ofFun_merrifieldSimmonsIndex_of_forall_minimalPeriod_eq σ (by decide) hper,
      Fintype.card_fin, Nat.div_self (by decide), pow_one,
      show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  exact ⟨by omega, by omega, hms⟩

private lemma minimalPeriod_eq_two_of_ne {V : Type*} [Finite V] (σ : Equiv.Perm V) {x : V}
    (h1 : σ x ≠ x) (h2 : (σ^[2]) x = x) : Function.minimalPeriod σ x = 2 := by
  have hpos : 0 < Function.minimalPeriod σ x := one_le_minimalPeriod_perm σ x
  have hle : Function.minimalPeriod σ x ≤ 2 :=
    Function.IsPeriodicPt.minimalPeriod_le (by decide) h2
  by_contra hne
  have h1' : Function.minimalPeriod σ x = 1 := by omega
  exact h1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1')

/-- Concrete transposition witness on `Fin 3`: `Equiv.swap (0 : Fin 3) 1` has one fixed point
(`2`) and one `2`-cycle (`{0, 1}`), giving `i(ofFun σ) = L₁ * L₂ = 3` whereas the underlying
simple graph (which erases the self-loop at `2`) has `i = 6`. -/
theorem ofFun_swap_fin_three :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    permCycleLengthCount σ 1 = 1 ∧
      permCycleLengthCount σ 2 = 1 ∧
      (ofFun σ).merrifieldSimmonsIndex = 3 ∧
      (ofFun σ).toSimpleGraphInclusive.merrifieldSimmonsIndex = 6 := by
  intro σ
  have hp0 : Function.minimalPeriod σ 0 = 2 := minimalPeriod_eq_two_of_ne σ
    (by dsimp only [σ]; decide)
    (by dsimp only [σ]; simp only [Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq]; decide)
  have hp1 : Function.minimalPeriod σ 1 = 2 := minimalPeriod_eq_two_of_ne σ
    (by dsimp only [σ]; decide)
    (by dsimp only [σ]; simp only [Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq]; decide)
  have hp2 : Function.minimalPeriod σ 2 = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (by dsimp only [σ]; decide)
  have hper : ∀ x : Fin 3, Function.minimalPeriod σ x = if x = 2 then 1 else 2 := fun x ↦ by
    fin_cases x <;> first | exact hp0 | exact hp1 | exact hp2
  have hc1 : permCycleLengthCount σ 1 = 1 := by
    have h := mul_permCycleLengthCount_eq σ 1
    have hfilt : (Finset.univ.filter fun x : Fin 3 ↦ Function.minimalPeriod σ x = 1) = {2} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hper x]; fin_cases x <;> decide
    rw [hfilt, Finset.card_singleton, one_mul] at h; exact h
  have hc2 : permCycleLengthCount σ 2 = 1 := by
    have h := mul_permCycleLengthCount_eq σ 2
    have hfilt : (Finset.univ.filter fun x : Fin 3 ↦ Function.minimalPeriod σ x = 2) =
        {0, 1} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hper x]; fin_cases x <;> decide
    rw [hfilt, Finset.card_pair (by decide)] at h; omega
  have hpow2 : ∀ x : Fin 3, (σ^[2]) x = x := fun x ↦ by
    dsimp only [σ]; fin_cases x <;>
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] <;>
      decide
  have hms : (ofFun σ).merrifieldSimmonsIndex = 3 := by
    rw [ofFun_merrifieldSimmonsIndex_eq_prod_divisors σ (by decide) hpow2,
      show (2 : ℕ).divisors = {1, 2} from by decide, Finset.prod_pair (by decide), hc1, hc2,
      pow_one, pow_one, Nat.lucas_one, Nat.lucas_two]
    norm_num
  have hsg : (ofFun σ).toSimpleGraphInclusive.merrifieldSimmonsIndex = 6 := by
    classical
    rw [SimpleGraph.merrifieldSimmonsIndex_def]
    have hind : (ofFun σ).toSimpleGraphInclusive.indepFinsets =
        {∅, {0}, {1}, {2}, {0, 2}, {1, 2}} := by
      ext I
      simp only [SimpleGraph.mem_indepFinsets, SimpleGraph.isIndepSet_iff, Set.Pairwise,
        Finset.mem_coe, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ofFun_adj,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hI
        by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
          by_cases h2 : (2 : Fin 3) ∈ I
        · exact (hI h0 h1 (by decide) ⟨by decide, Or.inl (by dsimp [σ]; decide)⟩).elim
        · exact (hI h0 h1 (by decide) ⟨by decide, Or.inl (by dsimp [σ]; decide)⟩).elim
        · right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
        · right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
        · right; right; right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
        · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
        · right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
        · left; ext x; fin_cases x <;> simp [h0, h1, h2]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) a ha b hb hab hadj
        · simp at ha
        · simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hab rfl
          · dsimp only [σ] at hadj; revert hadj; decide
          · dsimp only [σ] at hadj; revert hadj; decide
          · exact hab rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hab rfl
          · dsimp only [σ] at hadj; revert hadj; decide
          · dsimp only [σ] at hadj; revert hadj; decide
          · exact hab rfl
    rw [hind]; decide
  exact ⟨hc1, hc2, hms, hsg⟩

/-- The empty digraph on `Fin 3` has Merrifield–Simmons index `8 = 2 ^ 3`. -/
theorem merrifieldSimmonsIndex_bot_fin_three :
    (⊥ : Digraph (Fin 3)).merrifieldSimmonsIndex = 8 := by
  rw [merrifieldSimmonsIndex_bot, Fintype.card_fin]
  norm_num

/-- The complete digraph on `Fin 3` has Merrifield–Simmons index `1` (only `∅`). -/
theorem merrifieldSimmonsIndex_top_fin_three :
    (⊤ : Digraph (Fin 3)).merrifieldSimmonsIndex = 1 :=
  merrifieldSimmonsIndex_top

end Witnesses

end Digraph
