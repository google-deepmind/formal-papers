module

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Isoperimetry

/-!
# Strict-Digraph Turán Extremal Numbers and Parallel Two-Paths

This module develops foundational Turán-type extremal theory for loopless (strict) directed graphs
(`Digraph V`, where antiparallel arcs are permitted and self-loops are excluded) together with the
combinatorial and counting API of the parallel `2`-paths digraph `multiTwoPath k` ($P_{k, 2}$):

1. **Maximum-degree attainment and loopless degree/arc bounds**:
   attainment of `Digraph.maxOutDegree` and `Digraph.maxInDegree` on finite nonempty vertex types,
   the loopless degree bounds `d^+(v) ≤ |V| - 1` and `d^-(v) ≤ |V| - 1`, and the loopless complete
   arc bound `|A(D)| ≤ |V| * (|V| - 1)`.
2. **Property-relative arc extremality and strict `H`-free Turán numbers**:
   `Digraph.IsExtremal`, `Digraph.IsStrictFreeExtremal` (modeling $D \in \mathrm{EX}_{\to}(V, H)$),
   and `Digraph.extremalNumber` ($\mathrm{ex}_{\to}(n, H)$), with existence, spanning-maximality,
   arbitrary-`Fintype` transport (`extremalNumber_of_fintypeCard_eq`), copy-forcing above
   `extremalNumber`, order characterizations, isomorphism and converse invariance, and existence of
   extremal loopless `H`-free hosts whenever `H` has at least one arc.
3. **Parallel `2`-paths `multiTwoPath k` ($P_{k, 2}$) and `2`-step counting bounds**:
   orientation, looplessness, acyclicity, arc count `2 * k`, self-converse isomorphism
   `multiTwoPathReverseIso`, common two-step intermediate sets `Digraph.commonTwoStepSet`,
   exact copy/freeness characterizations in loopless digraphs (via `Set.ncard`, `Finset.filter`,
   and `Digraph.IsDirectedPathFromTo`), exact containment among `multiTwoPath`s, and reusable
   cut-arc and common-neighborhood counting bounds in `multiTwoPath (t + 1)`-free loopless
   digraphs (`arcCountBetween_le_mul_of_isFree_multiTwoPath`,
   `ncard_inter_outNeighborSet_le_of_isFree_multiTwoPath`,
   `ncard_inter_inNeighborSet_le_of_isFree_multiTwoPath`).
4. **Exact Turán formula for `multiTwoPath 1` and concrete witnesses**:
   the balanced source-to-sink bipartite digraph `Digraph.bipartiteHalfDigraph`, exact evaluation
   `extremalNumber n (multiTwoPath 1) = if n = 2 then 2 else (n / 2) * ((n + 1) / 2)` for all
   `n: ℕ`, and positive/negative witnesses on `Fin 2`, `Fin 4`, `Fin 5`, and `multiTwoPath`.

### Boundary regimes
When `H` has no arcs and `|U| ≤ n`, every digraph on `n` vertices contains a copy of `H`, so the
set of loopless `H`-free digraphs on `Fin n` is empty and `extremalNumber n H = 0` by the empty
`Finset.sup` / `csSup_empty` convention (matching `SimpleGraph.extremalNumber`). Both
`containsCopy_of_extremalNumber_lt_arcCount` and `containsCopy_multiTwoPath_iff` require
`D.IsLoopless`, since self-loops contribute to `D.arcCount` and `D.commonTwoStepSet u v` without
providing distinct vertices for an injective copy.

## Main declarations

- `Digraph.exists_outDegree_eq_maxOutDegree`, `Digraph.exists_inDegree_eq_maxInDegree`,
  `Digraph.outDegree_le_card_sub_one_of_isLoopless`,
  `Digraph.inDegree_le_card_sub_one_of_isLoopless`, `Digraph.IsLoopless.arcCount_le_mul_pred`
- `Digraph.IsExtremal`, `Digraph.IsStrictFreeExtremal`, `Digraph.extremalNumber`,
  `Digraph.extremalNumber_of_fintypeCard_eq`, `Digraph.arcCount_le_extremalNumber`,
  `Digraph.containsCopy_of_extremalNumber_lt_arcCount`, `Digraph.extremalNumber_le_iff`,
  `Digraph.lt_extremalNumber_iff`, `Digraph.isStrictFreeExtremal_iff`,
  `Digraph.extremalNumber_congr`, `Digraph.extremalNumber_reverse`,
  `Digraph.extremalNumber_le_mul_pred`, `Digraph.exists_isStrictFreeExtremal_of_arc`
- `Digraph.multiTwoPath`, `Digraph.multiTwoPathReverseIso`, `Digraph.commonTwoStepSet`,
  `Digraph.containsCopy_multiTwoPath_iff`, `Digraph.isFree_multiTwoPath_iff`,
  `Digraph.isFree_multiTwoPath_iff_card_filter`,
  `Digraph.isFree_multiTwoPath_iff_isDirectedPathFromTo`,
  `Digraph.isFree_multiTwoPath_reverse_iff`,
  `Digraph.arcCountBetween_le_mul_of_isFree_multiTwoPath`,
  `Digraph.ncard_inter_outNeighborSet_le_of_isFree_multiTwoPath`,
  `Digraph.ncard_inter_inNeighborSet_le_of_isFree_multiTwoPath`
- `Digraph.bipartiteHalfDigraph`, `Digraph.extremalNumber_multiTwoPath_one`,
  `Digraph.extremalNumber_two_multiTwoPath_one`, `Digraph.extremalNumber_four_multiTwoPath_one`,
  `Digraph.extremalNumber_five_multiTwoPath_one`,
  `Digraph.isStrictFreeExtremal_multiTwoPath_one_bipartiteHalfDigraph_four`,
  `Digraph.not_isStrictFreeExtremal_multiTwoPath_one_top_loopless_four`,
  `Digraph.EvenParityTwoPathTuranConjectureAt`, `Digraph.EvenParityTwoPathTuranConjecture`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Maximum-Degree Attainment and Loopless Degree/Arc Bounds -/

section MaxDegreeAndLooplessBounds
variable {V : Type*} [Fintype V]

/-- On a finite nonempty vertex type, some vertex attains the maximum outdegree `D.maxOutDegree`. -/
theorem exists_outDegree_eq_maxOutDegree [Nonempty V] (D : Digraph V) :
    ∃ v : V, D.outDegree v = D.maxOutDegree := by
  rw [maxOutDegree_def]
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty D.outDegree
  exact ⟨v, hv.symm⟩

/-- On a finite nonempty vertex type, some vertex attains the maximum indegree `D.maxInDegree`. -/
theorem exists_inDegree_eq_maxInDegree [Nonempty V] (D : Digraph V) :
    ∃ v : V, D.inDegree v = D.maxInDegree := by
  simpa only [outDegree_reverse, maxOutDegree_reverse] using
    exists_outDegree_eq_maxOutDegree D.reverse

/-- In a finite loopless digraph `D`, every vertex `v` satisfies
`D.outDegree v ≤ Fintype.card V - 1`. -/
theorem outDegree_le_card_sub_one_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    D.outDegree v ≤ Fintype.card V - 1 := by
  rw [outDegree_def]
  have hsub : D.outNeighborSet v ⊆ ({v} : Set V)ᶜ :=
    fun w hw hvw ↦ hD.not_adj_self v (Set.mem_singleton_iff.mp hvw ▸ hw)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hadd := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hadd; omega

/-- In a finite loopless digraph `D`, every vertex `v` satisfies
`D.inDegree v ≤ Fintype.card V - 1`. -/
theorem inDegree_le_card_sub_one_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    D.inDegree v ≤ Fintype.card V - 1 := by
  simpa only [outDegree_reverse] using
    outDegree_le_card_sub_one_of_isLoopless (isLoopless_reverse_iff.mpr hD) v

/-- Every finite loopless digraph `D` on `V` has at most
`Fintype.card V * (Fintype.card V - 1)` directed arcs. -/
theorem IsLoopless.arcCount_le_mul_pred {D : Digraph V} (hD : D.IsLoopless) :
    D.arcCount ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← D.sum_outDegree_eq_arcCount]
  calc
    ∑ v : V, D.outDegree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
      Finset.sum_le_sum fun v _ ↦ outDegree_le_card_sub_one_of_isLoopless hD v
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

end MaxDegreeAndLooplessBounds

/-! ### Section 2: Strict-Digraph Turán Extremal Predicates and Numbers -/

section IsExtremal
variable {U V W : Type*} [Fintype V]

/-- A finite digraph `D` on `V` is arc-extremal for a property `p : Digraph V → Prop` if `p D` holds
and every digraph `D'` on `V` satisfying `p D'` has `D'.arcCount ≤ D.arcCount`. -/
def IsExtremal (D : Digraph V) (p : Digraph V → Prop) : Prop :=
  p D ∧ ∀ ⦃D' : Digraph V⦄, p D' → D'.arcCount ≤ D.arcCount

/-- Definitional unfolding of `Digraph.IsExtremal`. -/
lemma isExtremal_def (D : Digraph V) (p : Digraph V → Prop) :
    D.IsExtremal p = (p D ∧ ∀ ⦃D' : Digraph V⦄, p D' → D'.arcCount ≤ D.arcCount) := rfl

@[grind =] theorem isExtremal_iff {D : Digraph V} {p : Digraph V → Prop} :
    D.IsExtremal p ↔ p D ∧ ∀ ⦃D' : Digraph V⦄, p D' → D'.arcCount ≤ D.arcCount := .rfl

/-- An extremal digraph for `p` satisfies `p`. -/
theorem IsExtremal.prop {D : Digraph V} {p : Digraph V → Prop} (h : D.IsExtremal p) : p D := h.1

/-- Every digraph on `V` satisfying `p` has arc count at most that of an extremal digraph for `p`.
-/
theorem IsExtremal.arcCount_le {D D' : Digraph V} {p : Digraph V → Prop} (h : D.IsExtremal p)
    (hD' : p D') : D'.arcCount ≤ D.arcCount := h.2 hD'

/-- An extremal digraph on `V` satisfying `p` exists if and only if at least one digraph on `V`
satisfies `p`. -/
theorem exists_isExtremal_iff_exists (p : Digraph V → Prop) :
    (∃ D : Digraph V, D.IsExtremal p) ↔ ∃ D : Digraph V, p D := by
  classical
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨D, hD.prop⟩, fun ⟨D₀, hD₀⟩ ↦ ?_⟩
  let S : Finset (Digraph V) := Finset.univ.filter p
  obtain ⟨D, hDS, hmax⟩ := S.exists_max_image (·.arcCount)
    ⟨D₀, Finset.mem_filter.mpr ⟨Finset.mem_univ D₀, hD₀⟩⟩
  exact ⟨D, (Finset.mem_filter.mp hDS).2,
    fun D' hD' ↦ hmax D' (Finset.mem_filter.mpr ⟨Finset.mem_univ D', hD'⟩)⟩

/-- Any spanning superdigraph `D' ≥ D` satisfying `p` of an extremal digraph `D` for `p` equals `D`.
-/
theorem IsExtremal.le_iff_eq {D D' : Digraph V} {p : Digraph V → Prop} (hD : D.IsExtremal p)
    (hD' : p D') : D ≤ D' ↔ D = D' := by
  refine ⟨fun hle ↦ ?_, le_of_eq⟩
  have hsub : D.arcSet ⊆ D'.arcSet := fun _ hp ↦ hle hp
  have hcard : D'.arcSet.ncard ≤ D.arcSet.ncard := by
    simpa only [← arcCount_def] using hD.arcCount_le hD'
  have heq : D.arcSet = D'.arcSet := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
  ext u v; exact Set.ext_iff.mp heq (u, v)

/-- `H.IsStrictFreeExtremal D` holds when `D` is an arc-maximum loopless `H`-free digraph on `V`
($D \in \mathrm{EX}_{\to}(V, H)$). -/
def IsStrictFreeExtremal (H : Digraph U) (D : Digraph V) : Prop :=
  D.IsExtremal fun D' ↦ D'.IsLoopless ∧ H.IsFree D'

/-- Definitional unfolding of `Digraph.IsStrictFreeExtremal`. -/
lemma isStrictFreeExtremal_def (H : Digraph U) (D : Digraph V) :
    H.IsStrictFreeExtremal D = D.IsExtremal (fun D' ↦ D'.IsLoopless ∧ H.IsFree D') := rfl

@[grind =] theorem isStrictFreeExtremal_iff' {H : Digraph U} {D : Digraph V} :
    H.IsStrictFreeExtremal D ↔
      D.IsLoopless ∧ H.IsFree D ∧
        ∀ ⦃D' : Digraph V⦄, D'.IsLoopless → H.IsFree D' → D'.arcCount ≤ D.arcCount := by
  rw [isStrictFreeExtremal_def, isExtremal_iff, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h _ hl hf ↦ h ⟨hl, hf⟩, fun h _ ⟨hl, hf⟩ ↦ h hl hf⟩

/-- A strict `H`-free extremal digraph is loopless. -/
theorem IsStrictFreeExtremal.isLoopless {H : Digraph U} {D : Digraph V}
    (h : H.IsStrictFreeExtremal D) : D.IsLoopless := h.1.1

/-- A strict `H`-free extremal digraph is `H`-free. -/
theorem IsStrictFreeExtremal.isFree {H : Digraph U} {D : Digraph V}
    (h : H.IsStrictFreeExtremal D) : H.IsFree D := h.1.2

/-- Isomorphic forbidden digraphs determine the same strict-free extremal host digraphs. -/
theorem Iso.isStrictFreeExtremal_iff_left {H₁ : Digraph U} {H₂ : Digraph W} {D : Digraph V}
    (φ : H₁.Iso H₂) : H₁.IsStrictFreeExtremal D ↔ H₂.IsStrictFreeExtremal D := by
  have hfree : ∀ D' : Digraph V, H₁.IsFree D' ↔ H₂.IsFree D' :=
    fun _ ↦ not_congr (Iso.containsCopy_iff_left φ)
  simp only [isStrictFreeExtremal_iff', hfree]

/-- Strict `H`-free extremality is invariant under isomorphism of the host digraph. -/
theorem Iso.isStrictFreeExtremal_iff_right [Fintype W] {H : Digraph U} {D₁ : Digraph V}
    {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    H.IsStrictFreeExtremal D₁ ↔ H.IsStrictFreeExtremal D₂ := by
  simp only [isStrictFreeExtremal_iff']
  refine ⟨fun ⟨hl, hf, hmax⟩ ↦ ⟨φ.isLoopless_iff.mp hl,
      isFree_iff.mpr (mt (Iso.containsCopy_iff_right φ).mpr (isFree_iff.mp hf)),
      fun D₂' hl' hf' ↦ ?_⟩,
    fun ⟨hl, hf, hmax⟩ ↦ ⟨φ.isLoopless_iff.mpr hl,
      isFree_iff.mpr (mt (Iso.containsCopy_iff_right φ).mp (isFree_iff.mp hf)),
      fun D₁' hl' hf' ↦ ?_⟩⟩
  · let ψ := D₂'.isoMapEquiv φ.symm.toEquiv
    have hle := hmax (ψ.isLoopless_iff.mp hl')
      (isFree_iff.mpr (mt (Iso.containsCopy_iff_right ψ).mpr (isFree_iff.mp hf')))
    rwa [ψ.arcCount_eq, ← φ.arcCount_eq] at hle
  · let ψ := D₁'.isoMapEquiv φ.toEquiv
    have hle := hmax (ψ.isLoopless_iff.mp hl')
      (isFree_iff.mpr (mt (Iso.containsCopy_iff_right ψ).mpr (isFree_iff.mp hf')))
    rwa [ψ.arcCount_eq, φ.arcCount_eq] at hle

/-- Simultaneous arc reversal of pattern and host preserves strict-free extremality. -/
@[simp] theorem isStrictFreeExtremal_reverse_iff {H : Digraph U} {D : Digraph V} :
    H.reverse.IsStrictFreeExtremal D.reverse ↔ H.IsStrictFreeExtremal D := by
  simp only [isStrictFreeExtremal_iff', isLoopless_reverse_iff, isFree_iff,
    containsCopy_reverse_iff, arcCount_reverse]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h D' hl hf ↦ ?_, fun h D' hl hf ↦ ?_⟩
  · simpa only [arcCount_reverse] using h (D' := D'.reverse)
      (isLoopless_reverse_iff.mpr hl) (mt containsCopy_reverse_iff.mp hf)
  · simpa only [arcCount_reverse] using h (D' := D'.reverse)
      (isLoopless_reverse_iff.mpr hl) (mt containsCopy_reverse_iff.mpr hf)

end IsExtremal

section ExtremalNumber

private lemma finset_sup_eq_sSup_image {α : Type*} (F : Finset α) (f : α → ℕ) :
    F.sup f = sSup (f '' (F : Set α)) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [sSup_empty]
  · refine le_antisymm
      (Finset.sup_le fun x hx ↦
        le_csSup (F.finite_toSet.image f).bddAbove ⟨x, Finset.mem_coe.mpr hx, rfl⟩)
      (csSup_le (hne.to_set.image f) fun _ ⟨x, hx, hm⟩ ↦ hm ▸ Finset.le_sup (Finset.mem_coe.mp hx))

private lemma bddAbove_arcCount_strictFree {U V : Type*} [Fintype V] (H : Digraph U) :
    BddAbove (arcCount '' {D : Digraph V | D.IsLoopless ∧ H.IsFree D}) :=
  ⟨Fintype.card V * Fintype.card V,
    fun _ ⟨_, _, hm⟩ ↦ hm ▸ (arcCount_mono le_top).trans_eq arcCount_top⟩

/-- The strict-digraph Turán extremal number `extremalNumber n H` ($\mathrm{ex}_{\to}(n, H)$): the
maximum number of directed arcs in a loopless `H`-free digraph on `Fin n` (equal to `0` if every
loopless digraph on `Fin n` contains a copy of `H`). -/
noncomputable def extremalNumber (n : ℕ) {U : Type*} (H : Digraph U) : ℕ := by
  classical exact Finset.sup {D : Digraph (Fin n) | D.IsLoopless ∧ H.IsFree D} (·.arcCount)

/-- `Set`/`sSup` characterization of `Digraph.extremalNumber`. -/
lemma extremalNumber_def (n : ℕ) {U : Type*} (H : Digraph U) :
    extremalNumber n H =
      sSup (arcCount '' {D : Digraph (Fin n) | D.IsLoopless ∧ H.IsFree D}) := by
  classical rw [extremalNumber, finset_sup_eq_sSup_image]; congr 2; ext D; simp

/-- For any finite vertex type `V` with `Fintype.card V = n`, `extremalNumber n H` equals the
supremum of `D.arcCount` over all loopless `H`-free digraphs `D : Digraph V`. -/
theorem extremalNumber_of_fintypeCard_eq {n : ℕ} {U V : Type*} [Fintype V] {H : Digraph U}
    (hc : Fintype.card V = n) :
    extremalNumber n H = sSup (arcCount '' {D : Digraph V | D.IsLoopless ∧ H.IsFree D}) := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hc
  rw [extremalNumber_def]; congr 1; ext m; constructor
  · rintro ⟨D, ⟨hl, hf⟩, rfl⟩
    let ψ := D.isoMapEquiv e.symm
    exact ⟨D.mapEquiv e.symm, ⟨ψ.isLoopless_iff.mp hl,
      isFree_iff.mpr (mt (Iso.containsCopy_iff_right ψ).mpr (isFree_iff.mp hf))⟩, ψ.arcCount_eq⟩
  · rintro ⟨D, ⟨hl, hf⟩, rfl⟩
    let ψ := D.isoMapEquiv e
    exact ⟨D.mapEquiv e, ⟨ψ.isLoopless_iff.mp hl,
      isFree_iff.mpr (mt (Iso.containsCopy_iff_right ψ).mpr (isFree_iff.mp hf))⟩, ψ.arcCount_eq⟩

/-- Every loopless `H`-free digraph `D` on a finite type `V` satisfies
`D.arcCount ≤ extremalNumber (Fintype.card V) H`. -/
theorem arcCount_le_extremalNumber {U V : Type*} [Fintype V] {H : Digraph U} {D : Digraph V}
    (hloop : D.IsLoopless) (hfree : H.IsFree D) :
    D.arcCount ≤ extremalNumber (Fintype.card V) H := by
  rw [extremalNumber_of_fintypeCard_eq (V := V) rfl]
  exact le_csSup (bddAbove_arcCount_strictFree H) ⟨D, ⟨hloop, hfree⟩, rfl⟩

/-- Any loopless digraph `D` on `V` with strictly more than `extremalNumber (Fintype.card V) H`
arcs contains a copy of `H`. -/
theorem containsCopy_of_extremalNumber_lt_arcCount {U V : Type*} [Fintype V] {H : Digraph U}
    {D : Digraph V} (hloop : D.IsLoopless) (hlt : extremalNumber (Fintype.card V) H < D.arcCount) :
    H.ContainsCopy D := by
  by_contra hnot
  exact (arcCount_le_extremalNumber hloop (isFree_iff.mpr hnot)).not_gt hlt

/-- `extremalNumber (Fintype.card V) H ≤ m` holds if and only if every loopless `H`-free digraph on
`V` has at most `m` arcs. -/
theorem extremalNumber_le_iff {U V : Type*} [Fintype V] (H : Digraph U) (m : ℕ) :
    extremalNumber (Fintype.card V) H ≤ m ↔
      ∀ ⦃D : Digraph V⦄, D.IsLoopless → H.IsFree D → D.arcCount ≤ m := by
  refine ⟨fun h D hl hf ↦ (arcCount_le_extremalNumber hl hf).trans h, fun h ↦ ?_⟩
  rw [extremalNumber_of_fintypeCard_eq (V := V) rfl]
  rcases (arcCount '' {D : Digraph V | D.IsLoopless ∧ H.IsFree D}).eq_empty_or_nonempty with
    hemp | hne
  · rw [hemp, sSup_empty]; exact bot_le
  · exact csSup_le hne fun _ ⟨_, ⟨hl, hf⟩, hm⟩ ↦ hm ▸ h hl hf

/-- `m < extremalNumber (Fintype.card V) H` holds if and only if there exists a loopless `H`-free
digraph on `V` with strictly more than `m` arcs. -/
theorem lt_extremalNumber_iff {U V : Type*} [Fintype V] (H : Digraph U) (m : ℕ) :
    m < extremalNumber (Fintype.card V) H ↔
      ∃ D : Digraph V, D.IsLoopless ∧ H.IsFree D ∧ m < D.arcCount := by
  rw [← not_le, extremalNumber_le_iff]; push Not; rfl

/-- A digraph `D` on `V` is strict `H`-free extremal if and only if `D` is loopless, `H`-free, and
has `extremalNumber (Fintype.card V) H` arcs. -/
theorem isStrictFreeExtremal_iff {U V : Type*} [Fintype V] {H : Digraph U} {D : Digraph V} :
    H.IsStrictFreeExtremal D ↔
      D.IsLoopless ∧ H.IsFree D ∧ D.arcCount = extremalNumber (Fintype.card V) H := by
  rw [isStrictFreeExtremal_iff', ← extremalNumber_le_iff]
  exact and_congr_right fun hl ↦ and_congr_right fun hf ↦
    ⟨fun hge ↦ le_antisymm (arcCount_le_extremalNumber hl hf) hge, ge_of_eq⟩

/-- Every strict `H`-free extremal digraph `D` on `V` has `extremalNumber (Fintype.card V) H` arcs.
-/
theorem arcCount_of_isStrictFreeExtremal {U V : Type*} [Fintype V] {H : Digraph U} {D : Digraph V}
    (h : H.IsStrictFreeExtremal D) : D.arcCount = extremalNumber (Fintype.card V) H :=
  (isStrictFreeExtremal_iff.mp h).2.2

/-- Monotonicity of `extremalNumber` in the forbidden digraph: if `H` contains a copy of `H'`, then
`extremalNumber n H' ≤ extremalNumber n H`. -/
theorem ContainsCopy.extremalNumber_le {n : ℕ} {U₁ U₂ : Type*} {H' : Digraph U₁} {H : Digraph U₂}
    (h : H'.ContainsCopy H) : extremalNumber n H' ≤ extremalNumber n H := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  exact fun _ hl hf ↦
    arcCount_le_extremalNumber hl (isFree_iff.mpr fun hc ↦ isFree_iff.mp hf (h.trans hc))

/-- Congruence of `Digraph.extremalNumber` under equality of orders and digraph isomorphism. -/
@[congr] theorem extremalNumber_congr {n₁ n₂ : ℕ} {U₁ U₂ : Type*} {H₁ : Digraph U₁}
    {H₂ : Digraph U₂} (hn : n₁ = n₂) (e : H₁.Iso H₂) :
    extremalNumber n₁ H₁ = extremalNumber n₂ H₂ := by
  subst hn
  exact le_antisymm (ContainsCopy.extremalNumber_le ⟨Copy.ofIso e⟩)
    (ContainsCopy.extremalNumber_le ⟨Copy.ofIso e.symm⟩)

/-- Isomorphic forbidden digraphs have equal strict-digraph Turán extremal numbers. -/
theorem extremalNumber_congr_right {n : ℕ} {U₁ U₂ : Type*} {H₁ : Digraph U₁} {H₂ : Digraph U₂}
    (e : H₁.Iso H₂) : extremalNumber n H₁ = extremalNumber n H₂ :=
  extremalNumber_congr rfl e

/-- Reversing all arcs of the forbidden digraph preserves `extremalNumber`. -/
@[simp] theorem extremalNumber_reverse (n : ℕ) {U : Type*} (H : Digraph U) :
    H.reverse.extremalNumber n = H.extremalNumber n := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro D hl hf; rw [← arcCount_reverse D]
    exact arcCount_le_extremalNumber (isLoopless_reverse_iff.mpr hl)
      (isFree_iff.mpr fun hc ↦ isFree_iff.mp hf (containsCopy_reverse_iff.mpr hc))
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro D hl hf; rw [← arcCount_reverse D]
    exact arcCount_le_extremalNumber (isLoopless_reverse_iff.mpr hl)
      (isFree_iff.mpr fun hc ↦ isFree_iff.mp hf (containsCopy_reverse_iff.mp hc))

/-- Universal upper bound `extremalNumber n H ≤ n * (n - 1)` for every `n : ℕ` and `H`. -/
theorem extremalNumber_le_mul_pred (n : ℕ) {U : Type*} (H : Digraph U) :
    extremalNumber n H ≤ n * (n - 1) := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  exact fun _ hl _ ↦ hl.arcCount_le_mul_pred

/-- Whenever `H` has at least one directed arc, there exists a strict `H`-free extremal digraph on
every finite vertex type `V`. -/
theorem exists_isStrictFreeExtremal_of_arc {U V : Type*} [Fintype V] {H : Digraph U}
    (harc : ∃ x y : U, H.Adj x y) : ∃ D : Digraph V, H.IsStrictFreeExtremal D := by
  simp_rw [isStrictFreeExtremal_def]
  exact (exists_isExtremal_iff_exists _).mpr
    ⟨⊥, isLoopless_bot, isFree_iff.mpr fun ⟨f⟩ ↦ let ⟨x, y, hxy⟩ := harc; f.map_adj hxy⟩

end ExtremalNumber

/-! ### Section 3: Parallel `2`-Paths `multiTwoPath k` ($P_{k, 2}$) and Counting Bounds -/

section MultiTwoPath
variable {V : Type*}

/-- The parallel `2`-paths digraph `multiTwoPath k` ($P_{k, 2}$) on `Bool ⊕ Fin k`, consisting of a
source `.inl false`, a sink `.inl true`, and `k` internally disjoint directed `2`-paths
`.inl false → .inr i → .inl true` (`i : Fin k`). -/
def multiTwoPath (k : ℕ) : Digraph (Bool ⊕ Fin k) where
  Adj u v := (u = .inl false ∧ ∃ i, v = .inr i) ∨ (v = .inl true ∧ ∃ i, u = .inr i)

/-- Definitional unfolding of `Digraph.multiTwoPath`. -/
lemma multiTwoPath_def (k : ℕ) :
    multiTwoPath k =
      ⟨fun u v ↦ (u = .inl false ∧ ∃ i, v = .inr i) ∨ (v = .inl true ∧ ∃ i, u = .inr i)⟩ := rfl

@[simp, grind =] theorem multiTwoPath_adj (k : ℕ) (u v : Bool ⊕ Fin k) :
    (multiTwoPath k).Adj u v ↔
      (u = .inl false ∧ ∃ i, v = .inr i) ∨ (v = .inl true ∧ ∃ i, u = .inr i) := .rfl

/-- Decidable adjacency instance for `Digraph.multiTwoPath`. -/
instance instDecidableRelMultiTwoPathAdj (k : ℕ) : DecidableRel (multiTwoPath k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = .inl false ∧ ∃ i, v = .inr i) ∨ (v = .inl true ∧ ∃ i, u = .inr i)))

/-- `multiTwoPath k` is oriented (asymmetric). -/
theorem isOriented_multiTwoPath (k : ℕ) : (multiTwoPath k).IsOriented := by
  rintro u v (⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩) (⟨h1, j, h2⟩ | ⟨h1, j, h2⟩) <;> simp at h1 h2

/-- `multiTwoPath k` is loopless. -/
theorem isLoopless_multiTwoPath (k : ℕ) : (multiTwoPath k).IsLoopless :=
  (isOriented_multiTwoPath k).isLoopless

/-- `multiTwoPath k` is acyclic. -/
theorem isAcyclic_multiTwoPath (k : ℕ) : (multiTwoPath k).IsAcyclic := by
  let rank : Bool ⊕ Fin k → ℕ | .inl false => 0 | .inr _ => 1 | .inl true => 2
  have hstep : ∀ {u v}, (multiTwoPath k).Adj u v → rank u < rank v := by
    rintro _ _ (⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩) <;> simp [rank]
  have htrans : ∀ {u v}, TransGen (multiTwoPath k).Adj u v → rank u < rank v := by
    intro u v h; induction h with
    | single huv => exact hstep huv | tail _ hyz ih => exact ih.trans (hstep hyz)
  exact fun _ hvv ↦ (htrans hvv).false

/-- `multiTwoPath k` has `2 * k` directed arcs. -/
@[simp] theorem arcCount_multiTwoPath (k : ℕ) : (multiTwoPath k).arcCount = 2 * k := by
  rw [← sum_outDegree_eq_arcCount, Fintype.sum_sum_type, Fintype.sum_bool]
  have htrue : (multiTwoPath k).outDegree (.inl true) = 0 :=
    outDegree_eq_zero_iff.mpr fun w ↦ by simp
  have hfalse : (multiTwoPath k).outDegree (.inl false) = k := by
    rw [outDegree_def]
    have hset : (multiTwoPath k).outNeighborSet (.inl false) =
        Sum.inr '' (Set.univ : Set (Fin k)) := by ext x; cases x <;> simp
    rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_fin]
  have hinr : ∀ i : Fin k, (multiTwoPath k).outDegree (.inr i) = 1 := fun i ↦ by
    rw [outDegree_def]
    have hset : (multiTwoPath k).outNeighborSet (.inr i) = {.inl true} := by
      ext x; cases x <;> simp
    rw [hset, Set.ncard_singleton]
  simp [htrue, hfalse, hinr, two_mul]

/-- Self-converse digraph isomorphism `(multiTwoPath k).reverse.Iso (multiTwoPath k)` swapping
`.inl false` and `.inl true` via `Bool.not` and fixing every internal vertex `.inr i`. -/
def multiTwoPathReverseIso (k : ℕ) : (multiTwoPath k).reverse.Iso (multiTwoPath k) where
  toFun := Sum.map Bool.not _root_.id
  invFun := Sum.map Bool.not _root_.id
  left_inv x := by cases x with | inl b => simp | inr i => rfl
  right_inv x := by cases x with | inl b => simp | inr i => rfl
  map_rel_iff' := by
    intro u v; cases u with
    | inl b₁ => cases v with | inl b₂ => cases b₁ <;> cases b₂ <;> simp | inr _ => cases b₁ <;> simp
    | inr _ => cases v with | inl b₂ => cases b₂ <;> simp | inr _ => simp

@[simp] theorem multiTwoPathReverseIso_apply_inl (k : ℕ) (b : Bool) :
    multiTwoPathReverseIso k (.inl b) = .inl (!b) := rfl

@[simp] theorem multiTwoPathReverseIso_apply_inr (k : ℕ) (i : Fin k) :
    multiTwoPathReverseIso k (.inr i) = .inr i := rfl

@[simp] theorem multiTwoPathReverseIso_symm_apply_inl (k : ℕ) (b : Bool) :
    (multiTwoPathReverseIso k).symm (.inl b) = .inl (!b) := rfl

@[simp] theorem multiTwoPathReverseIso_symm_apply_inr (k : ℕ) (i : Fin k) :
    (multiTwoPathReverseIso k).symm (.inr i) = .inr i := rfl

/-- Reversing all arcs of a host digraph preserves and reflects containment of `multiTwoPath k`. -/
@[simp] theorem containsCopy_multiTwoPath_reverse_iff {D : Digraph V} {k : ℕ} :
    (multiTwoPath k).ContainsCopy D.reverse ↔ (multiTwoPath k).ContainsCopy D := by
  rw [← containsCopy_reverse_iff, reverse_reverse]
  exact Iso.containsCopy_iff_left (multiTwoPathReverseIso k)

/-- Reversing all arcs of a host digraph preserves and reflects `multiTwoPath k`-freeness. -/
@[simp] theorem isFree_multiTwoPath_reverse_iff {D : Digraph V} {k : ℕ} :
    (multiTwoPath k).IsFree D.reverse ↔ (multiTwoPath k).IsFree D :=
  not_congr containsCopy_multiTwoPath_reverse_iff

/-- The set `{w | D.Adj u w ∧ D.Adj w v}` of intermediate vertices of two-step directed walks from
`u` to `v` in `D`. -/
def commonTwoStepSet (D : Digraph V) (u v : V) : Set V := {w | D.Adj u w ∧ D.Adj w v}

/-- Definitional unfolding of `Digraph.commonTwoStepSet`. -/
lemma commonTwoStepSet_def (D : Digraph V) (u v : V) :
    D.commonTwoStepSet u v = {w | D.Adj u w ∧ D.Adj w v} := rfl

@[simp, grind =] theorem mem_commonTwoStepSet_iff {D : Digraph V} {u v w : V} :
    w ∈ D.commonTwoStepSet u v ↔ D.Adj u w ∧ D.Adj w v := .rfl

/-- `D.commonTwoStepSet u v` equals `D.outNeighborSet u ∩ D.inNeighborSet v`. -/
theorem commonTwoStepSet_eq_inter (D : Digraph V) (u v : V) :
    D.commonTwoStepSet u v = D.outNeighborSet u ∩ D.inNeighborSet v := rfl

/-- Reversing all arcs swaps the endpoints of `commonTwoStepSet`. -/
@[simp] theorem commonTwoStepSet_reverse (D : Digraph V) (u v : V) :
    D.reverse.commonTwoStepSet u v = D.commonTwoStepSet v u := by ext w; simp [and_comm]

private lemma containsCopy_multiTwoPath_of_subset {D : Digraph V} (hD : D.IsLoopless)
    {u v : V} (hne : u ≠ v) {T : Finset V} (hT : (T : Set V) ⊆ D.commonTwoStepSet u v)
    {k : ℕ} (hk : k ≤ #T) : (multiTwoPath k).ContainsCopy D := by
  obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq hk
  let e : Fin k ≃ T' := (Fintype.equivFinOfCardEq (by simp [hT'card])).symm
  have hmem : ∀ i : Fin k, D.Adj u (e i).val ∧ D.Adj (e i).val v := fun i ↦ hT (hT'T (e i).property)
  let f : Bool ⊕ Fin k → V | .inl false => u | .inl true => v | .inr i => (e i).val
  have hinj : Injective f := by
    intro x y hxy; cases x with
    | inl b₁ => cases y with
      | inl b₂ => cases b₁ <;> cases b₂; exacts [rfl, (hne hxy).elim, (hne hxy.symm).elim, rfl]
      | inr j =>
        cases b₁
        exacts [(hD.ne_of_adj (hmem j).1 hxy).elim, (hD.ne_of_adj (hmem j).2 hxy.symm).elim]
    | inr i => cases y with
      | inl b₂ =>
        cases b₂
        exacts [(hD.ne_of_adj (hmem i).1 hxy.symm).elim, (hD.ne_of_adj (hmem i).2 hxy).elim]
      | inr _ => exact congrArg Sum.inr (e.injective (Subtype.ext hxy))
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  rintro _ _ (⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩); exacts [(hmem i).1, (hmem i).2]

/-- A finite loopless digraph `D` contains a copy of `multiTwoPath k` if and only if there exist
distinct vertices `u ≠ v` with at least `k` common two-step intermediates. -/
theorem containsCopy_multiTwoPath_iff [Finite V] {D : Digraph V} (hD : D.IsLoopless) {k : ℕ} :
    (multiTwoPath k).ContainsCopy D ↔
      ∃ u v : V, u ≠ v ∧ k ≤ (D.commonTwoStepSet u v).ncard := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f (.inl false), f (.inl true), f.injective.ne (by simp), ?_⟩
    have hinj : Injective (fun i : Fin k ↦ f (.inr i)) := f.injective.comp Sum.inr_injective
    have hsub : Set.range (fun i : Fin k ↦ f (.inr i)) ⊆
        D.commonTwoStepSet (f (.inl false)) (f (.inl true)) := by
      rintro _ ⟨i, rfl⟩; exact ⟨f.map_adj (.inl ⟨rfl, i, rfl⟩), f.map_adj (.inr ⟨rfl, i, rfl⟩)⟩
    calc
      k = (Set.univ : Set (Fin k)).ncard := by rw [Set.ncard_univ, Nat.card_fin]
      _ = (Set.range fun i : Fin k ↦ f (.inr i)).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj]
      _ ≤ (D.commonTwoStepSet (f (.inl false)) (f (.inl true))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
  · rintro ⟨u, v, hne, hk⟩
    let T : Finset V := (Set.toFinite (D.commonTwoStepSet u v)).toFinset
    have hTcard : #T = (D.commonTwoStepSet u v).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact containsCopy_multiTwoPath_of_subset hD hne
      (by rw [Set.Finite.coe_toFinset]) (hTcard.symm ▸ hk)

/-- A finite loopless digraph `D` is `multiTwoPath k`-free if and only if every pair of distinct
vertices `u ≠ v` has strictly fewer than `k` common two-step intermediates. -/
theorem isFree_multiTwoPath_iff [Finite V] {D : Digraph V} (hD : D.IsLoopless) {k : ℕ} :
    (multiTwoPath k).IsFree D ↔
      ∀ u v : V, u ≠ v → (D.commonTwoStepSet u v).ncard < k := by
  rw [isFree_iff, containsCopy_multiTwoPath_iff hD]; push Not; rfl

/-- `Finset.filter` characterization of `multiTwoPath k`-freeness on a finite loopless digraph with
decidable adjacency. -/
theorem isFree_multiTwoPath_iff_card_filter [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {k : ℕ} :
    (multiTwoPath k).IsFree D ↔
      ∀ u v : V, u ≠ v → #{w : V | D.Adj u w ∧ D.Adj w v} < k := by
  rw [isFree_multiTwoPath_iff hD]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  have hnc : (D.commonTwoStepSet u v).ncard = #{w : V | D.Adj u w ∧ D.Adj w v} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  rw [hnc]

/-- In a loopless digraph `D`, for distinct vertices `u ≠ v`, `[u, w, v]` is a directed path from
`u` to `v` if and only if `w ∈ D.commonTwoStepSet u v`. -/
theorem isDirectedPathFromTo_three_iff {D : Digraph V} (hD : D.IsLoopless) {u v : V}
    (hne : u ≠ v) (w : V) :
    D.IsDirectedPathFromTo [u, w, v] u v ↔ w ∈ D.commonTwoStepSet u v := by
  simp only [isDirectedPathFromTo_iff, isDirectedPath_iff, ne_eq, List.cons_ne_nil,
    not_false_eq_true, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    and_true, List.isChain_cons_cons, List.isChain_singleton, List.head?_cons,
    List.getLast?_cons_cons, List.getLast?_singleton, true_and, mem_commonTwoStepSet_iff]
  exact ⟨fun ⟨_, huw, hwv⟩ ↦ ⟨huw, hwv⟩,
    fun ⟨huw, hwv⟩ ↦ ⟨⟨⟨hD.ne_of_adj huw, hne⟩, hD.ne_of_adj hwv⟩, huw, hwv⟩⟩

/-- Characterization of `multiTwoPath k`-freeness in a finite loopless digraph via `3`-vertex
directed paths `D.IsDirectedPathFromTo [u, w, v] u v`. -/
theorem isFree_multiTwoPath_iff_isDirectedPathFromTo [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} :
    (multiTwoPath k).IsFree D ↔
      ∀ u v : V, u ≠ v → {w : V | D.IsDirectedPathFromTo [u, w, v] u v}.ncard < k := by
  rw [isFree_multiTwoPath_iff hD]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ imp_congr_right fun hne ↦ ?_
  have hset : {w : V | D.IsDirectedPathFromTo [u, w, v] u v} = D.commonTwoStepSet u v := by
    ext w; exact isDirectedPathFromTo_three_iff hD hne w
  rw [hset]

/-- Exact containment classification among parallel `2`-paths digraphs: `multiTwoPath k₂` contains
a copy of `multiTwoPath k₁` if and only if `k₁ ≤ k₂`. -/
@[simp] theorem containsCopy_multiTwoPath_multiTwoPath_iff {k₁ k₂ : ℕ} :
    (multiTwoPath k₁).ContainsCopy (multiTwoPath k₂) ↔ k₁ ≤ k₂ := by
  constructor
  · intro hc
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · exact Nat.zero_le k₂
    · obtain ⟨u, v, _, hle⟩ := (containsCopy_multiTwoPath_iff (isLoopless_multiTwoPath k₂)).mp hc
      obtain ⟨w, huw, hwv⟩ :=
        (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le hk₁ hle)
      rcases (multiTwoPath_adj k₂ u w).mp huw with ⟨rfl, i, rfl⟩ | ⟨rfl, _, _⟩
      · rcases (multiTwoPath_adj k₂ (.inr i) v).mp hwv with ⟨h, _⟩ | ⟨rfl, _⟩
        · simp at h
        · have hset : (multiTwoPath k₂).commonTwoStepSet (.inl false) (.inl true) =
              Set.range Sum.inr := by ext x; cases x <;> simp
          rwa [hset, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
            Set.ncard_univ, Nat.card_fin] at hle
      · simp at hwv
  · intro hle
    let emb : Bool ⊕ Fin k₁ → Bool ⊕ Fin k₂ := Sum.map _root_.id (Fin.castLE hle)
    have hinj : Injective emb :=
      Function.Injective.sumMap injective_id (Fin.castLE_injective hle)
    refine ⟨⟨⟨emb, ?_⟩, hinj⟩⟩
    rintro _ _ (⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩)
    exacts [.inl ⟨rfl, Fin.castLE hle i, rfl⟩, .inr ⟨rfl, Fin.castLE hle i, rfl⟩]

/-- `multiTwoPath k₂` is `multiTwoPath k₁`-free if and only if `k₂ < k₁`. -/
@[simp] theorem isFree_multiTwoPath_multiTwoPath_iff {k₁ k₂ : ℕ} :
    (multiTwoPath k₁).IsFree (multiTwoPath k₂) ↔ k₂ < k₁ := by
  rw [isFree_iff, containsCopy_multiTwoPath_multiTwoPath_iff, not_le]

/-- **Cut-arc bound from `multiTwoPath (t + 1)`-freeness**: in a loopless
`multiTwoPath (t + 1)`-free digraph `D`, if `u ∉ S` and `(W : Set V) ⊆ D.outNeighborSet u`, then
`D.arcCountBetween W S ≤ t * #S`. -/
theorem arcCountBetween_le_mul_of_isFree_multiTwoPath {D : Digraph V} (hD : D.IsLoopless)
    {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D) {u : V} {S W : Finset V}
    (hu : u ∉ S) (hW : (W : Set V) ⊆ D.outNeighborSet u) :
    D.arcCountBetween W S ≤ t * #S := by
  classical
  rw [D.arcCountBetween_eq_sum_inNeighbor W S]
  have hterm : ∀ v ∈ S, (D.inNeighborSet v ∩ (W : Set V)).ncard ≤ t := by
    intro v hv
    have hne : u ≠ v := fun heq ↦ hu (heq ▸ hv)
    let T : Finset V := W.filter fun w ↦ D.Adj w v
    have hTcoe : (T : Set V) = D.inNeighborSet v ∩ (W : Set V) := by ext w; simp [T, and_comm]
    have hTsub : (T : Set V) ⊆ D.commonTwoStepSet u v := fun w hw ↦ by
      rw [hTcoe] at hw; exact ⟨hW hw.2, hw.1⟩
    have hcard_lt : #T < t + 1 := by
      by_contra hge
      exact isFree_iff.mp hfree
        (containsCopy_multiTwoPath_of_subset hD hne hTsub (Nat.not_lt.mp hge))
    rw [← hTcoe, Set.ncard_coe_finset]; omega
  calc
    ∑ v ∈ S, (D.inNeighborSet v ∩ (W : Set V)).ncard ≤ ∑ _v ∈ S, t := Finset.sum_le_sum hterm
    _ = t * #S := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The number of bidirected neighbors of `v` is at most `D.outDegree v`. -/
theorem ncard_outNeighborSet_inter_inNeighborSet_le_outDegree [Fintype V] (D : Digraph V)
    (v : V) :
    (D.outNeighborSet v ∩ D.inNeighborSet v).ncard ≤ D.outDegree v := by
  rw [outDegree_def]; exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- **Common out-neighborhood bound in `multiTwoPath (t + 1)`-free loopless digraphs**: for any
distinct vertices `u ≠ v`, `(D.outNeighborSet u ∩ D.outNeighborSet v).ncard` is at most
`D.outDegree v - (D.outNeighborSet v ∩ D.inNeighborSet v).ncard + t`. -/
theorem ncard_inter_outNeighborSet_le_of_isFree_multiTwoPath [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D) {u v : V}
    (hne : u ≠ v) :
    (D.outNeighborSet u ∩ D.outNeighborSet v).ncard ≤
      D.outDegree v - (D.outNeighborSet v ∩ D.inNeighborSet v).ncard + t := by
  let A : Set V := D.outNeighborSet u ∩ D.outNeighborSet v
  let B : Set V := D.outNeighborSet v ∩ D.inNeighborSet v
  have hsplit : A = (A \ D.inNeighborSet v) ∪ (A ∩ D.inNeighborSet v) :=
    (Set.sdiff_union_inter A (D.inNeighborSet v)).symm
  have h1 : (A \ D.inNeighborSet v).ncard ≤ D.outDegree v - B.ncard := by
    have hsub : A \ D.inNeighborSet v ⊆ D.outNeighborSet v \ B :=
      fun w ⟨⟨_, hvw⟩, hwv⟩ ↦ ⟨hvw, fun ⟨_, hwv'⟩ ↦ hwv hwv'⟩
    calc
      (A \ D.inNeighborSet v).ncard ≤ (D.outNeighborSet v \ B).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (D.outNeighborSet v).ncard - B.ncard :=
        Set.ncard_sdiff Set.inter_subset_left (Set.toFinite _)
      _ = D.outDegree v - B.ncard := by rw [outDegree_def]
  have h2 : (A ∩ D.inNeighborSet v).ncard ≤ t := by
    have hsub : A ∩ D.inNeighborSet v ⊆ D.commonTwoStepSet u v :=
      fun w ⟨⟨huw, _⟩, hwv⟩ ↦ ⟨huw, hwv⟩
    have hlt : (D.commonTwoStepSet u v).ncard < t + 1 :=
      (isFree_multiTwoPath_iff hD).mp hfree u v hne
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  calc
    A.ncard ≤ (A \ D.inNeighborSet v).ncard + (A ∩ D.inNeighborSet v).ncard := by
      conv_lhs => rw [hsplit]
      exact Set.ncard_union_le _ _
    _ ≤ (D.outDegree v - B.ncard) + t := Nat.add_le_add h1 h2

/-- **Common in-neighborhood bound in `multiTwoPath (t + 1)`-free loopless digraphs**: for any
distinct vertices `u ≠ v`, `(D.inNeighborSet u ∩ D.inNeighborSet v).ncard` is at most
`D.inDegree v - (D.inNeighborSet v ∩ D.outNeighborSet v).ncard + t`. -/
theorem ncard_inter_inNeighborSet_le_of_isFree_multiTwoPath [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D) {u v : V}
    (hne : u ≠ v) :
    (D.inNeighborSet u ∩ D.inNeighborSet v).ncard ≤
      D.inDegree v - (D.inNeighborSet v ∩ D.outNeighborSet v).ncard + t := by
  simpa only [outNeighborSet_reverse, inNeighborSet_reverse, outDegree_reverse] using
    ncard_inter_outNeighborSet_le_of_isFree_multiTwoPath
      (isLoopless_reverse_iff.mpr hD) (isFree_multiTwoPath_reverse_iff.mpr hfree) hne

end MultiTwoPath

/-! ### Section 4: Exact Turán Formula for `multiTwoPath 1` and Concrete Witnesses -/

section ExactFormulaAndWitnesses

/-- The balanced source-to-sink complete bipartite digraph on `Fin n`, directing every vertex
`< n / 2` to every vertex `≥ n / 2`. -/
def bipartiteHalfDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val < n / 2 ∧ n / 2 ≤ v.val

/-- Definitional unfolding of `Digraph.bipartiteHalfDigraph`. -/
lemma bipartiteHalfDigraph_def (n : ℕ) :
    bipartiteHalfDigraph n = ⟨fun u v ↦ u.val < n / 2 ∧ n / 2 ≤ v.val⟩ := rfl

@[simp, grind =] theorem bipartiteHalfDigraph_adj (n : ℕ) (u v : Fin n) :
    (bipartiteHalfDigraph n).Adj u v ↔ u.val < n / 2 ∧ n / 2 ≤ v.val := .rfl

/-- Decidable adjacency instance for `Digraph.bipartiteHalfDigraph`. -/
instance instDecidableRelBipartiteHalfDigraphAdj (n : ℕ) :
    DecidableRel (bipartiteHalfDigraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < n / 2 ∧ n / 2 ≤ v.val))

/-- `bipartiteHalfDigraph n` is oriented. -/
theorem isOriented_bipartiteHalfDigraph (n : ℕ) : (bipartiteHalfDigraph n).IsOriented :=
  fun _ _ ⟨h1, _⟩ ⟨_, h2⟩ ↦ (Nat.not_lt.mpr h2) h1

/-- `bipartiteHalfDigraph n` is acyclic. -/
theorem isAcyclic_bipartiteHalfDigraph (n : ℕ) : (bipartiteHalfDigraph n).IsAcyclic :=
  isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ ⟨h1, h2⟩ ↦ Fin.lt_def.mpr (lt_of_lt_of_le h1 h2)⟩

/-- `bipartiteHalfDigraph n` is `multiTwoPath 1`-free for every `n : ℕ`. -/
theorem isFree_multiTwoPath_one_bipartiteHalfDigraph (n : ℕ) :
    (multiTwoPath 1).IsFree (bipartiteHalfDigraph n) := by
  rw [isFree_multiTwoPath_iff (isOriented_bipartiteHalfDigraph n).isLoopless]
  intro u v _
  have hemp : (bipartiteHalfDigraph n).commonTwoStepSet u v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨_, hw1⟩, ⟨hw2, _⟩⟩ ↦ (Nat.not_lt.mpr hw1) hw2
  simp [hemp]

/-- `bipartiteHalfDigraph n` has `(n / 2) * ((n + 1) / 2)` directed arcs. -/
@[simp] theorem arcCount_bipartiteHalfDigraph (n : ℕ) :
    (bipartiteHalfDigraph n).arcCount = (n / 2) * ((n + 1) / 2) := by
  rw [arcCount_eq_card_filter]
  let L : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.val < n / 2
  let R : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ n / 2 ≤ v.val
  have hprod : (Finset.univ.filter fun p : Fin n × Fin n ↦
      (bipartiteHalfDigraph n).Adj p.1 p.2) = L ×ˢ R := by ext ⟨u, v⟩; simp [L, R]
  have hL : #L = n / 2 := by
    rw [← Fintype.card_fin (n / 2), ← Finset.card_univ]
    exact (Finset.card_bij (fun (i : Fin (n / 2)) _ ↦ (⟨i.val, by omega⟩ : Fin n))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun u hu ↦ ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)).symm
  have hLR : #L + #R = n := by
    have hdisj : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have huniv : L ∪ R = Finset.univ := by
      ext u; by_cases hu : u.val < n / 2 <;> simp [L, R, hu, Nat.le_of_not_lt]
    have hc := congrArg Finset.card huniv
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
  have hR : #R = (n + 1) / 2 := by omega
  rw [hprod, Finset.card_product, hL, hR]

private lemma mul_le_half_mul_succ_half (x y : ℕ) :
    x * y ≤ ((x + y) / 2) * ((x + y + 1) / 2) := by
  let k := x + y; let q := k / 2; let r := k % 2
  have hk : k = 2 * q + r := (Nat.div_add_mod k 2).symm
  have hr : r = 0 ∨ r = 1 := Nat.mod_two_eq_zero_or_one k
  rw [show x + y = k from rfl, show k / 2 = q from rfl, show (k + 1) / 2 = q + r by omega]
  have hsq : (r : ℤ) ≤ (2 * (x : ℤ) - k) ^ 2 := by
    rcases hr with hr0 | hr1
    · rw [hr0]; positivity
    · have hpos : 0 < (2 * (x : ℤ) - k) ^ 2 := sq_pos_of_ne_zero (by omega); omega
  have hid : 4 * ((x : ℤ) * y) = (k : ℤ) ^ 2 - (2 * (x : ℤ) - k) ^ 2 := by
    have hkxy : (k : ℤ) = x + y := by exact_mod_cast (rfl : k = x + y)
    rw [hkxy]; ring
  have hr2 : (r : ℤ) ^ 2 = r := by rcases hr with hr0 | hr1 <;> [simp [hr0]; simp [hr1]]
  have h4 : 4 * ((x : ℤ) * y) ≤ 4 * ((q : ℤ) * (q + r)) := by
    have hkZ : (k : ℤ) = 2 * q + r := by exact_mod_cast hk
    calc 4 * ((x : ℤ) * y) = (k : ℤ) ^ 2 - (2 * (x : ℤ) - k) ^ 2 := hid
      _ ≤ (k : ℤ) ^ 2 - r := by linarith
      _ = (2 * (q : ℤ) + r) ^ 2 - r := by rw [hkZ]
      _ = 4 * ((q : ℤ) * (q + r)) + ((r : ℤ) ^ 2 - r) := by ring
      _ = 4 * ((q : ℤ) * (q + r)) := by rw [hr2, sub_self, add_zero]
  have h4N : 4 * (x * y) ≤ 4 * (q * (q + r)) := by exact_mod_cast h4
  omega

private lemma half_mul_step (m : ℕ) :
    ((m + 1) / 2) * ((m + 2) / 2) = (m / 2) * ((m + 1) / 2) + (m + 1) / 2 := by
  let q := m / 2; let r := m % 2
  have hm : m = 2 * q + r := (Nat.div_add_mod m 2).symm
  rcases Nat.mod_two_eq_zero_or_one m with hr0 | hr1
  · rw [show m / 2 = q from rfl, show (m + 1) / 2 = q by omega, show (m + 2) / 2 = q + 1 by omega]
    ring
  · rw [show m / 2 = q from rfl, show (m + 1) / 2 = q + 1 by omega,
      show (m + 2) / 2 = q + 1 by omega]; ring

private lemma half_mul_add_sub_le {n k : ℕ} (hn : 4 ≤ n) (hkn : k ≤ n) :
    (k / 2) * ((k + 1) / 2) + (n - k) ≤ (n / 2) * ((n + 1) / 2) := by
  induction n, hn using Nat.le_induction with
  | base => interval_cases k <;> decide
  | succ m hm ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · rw [show m + 1 + 1 = m + 2 from rfl, half_mul_step m]
      have hih := ih (Nat.lt_succ_iff.mp hlt); omega

private lemma arcCount_le_of_isFree_multiTwoPath_one {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsLoopless) (hfree : (multiTwoPath 1).IsFree D) :
    D.arcCount ≤ (n / 2) * ((n + 1) / 2) := by
  classical
  have hno2 : ∀ {x w y : Fin n}, D.Adj x w → D.Adj w y → x = y := fun {x w y} hxw hwy ↦ by
    by_contra hne
    have hlt := (isFree_multiTwoPath_iff hD).mp hfree x y hne
    have hpos : 0 < (D.commonTwoStepSet x y).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hxw, hwy⟩
    omega
  have hB_unique : ∀ w : Fin n, 0 < D.inDegree w → 0 < D.outDegree w →
      D.inNeighborSet w = D.outNeighborSet w ∧ D.outDegree w = 1 := fun w hin hout ↦ by
    obtain ⟨u, huw⟩ := inDegree_pos_iff.mp hin; obtain ⟨v, hwv⟩ := outDegree_pos_iff.mp hout
    obtain rfl : u = v := hno2 huw hwv
    have hin_eq : D.inNeighborSet w = {u} := Set.Subset.antisymm
      (fun x hx ↦ Set.mem_singleton_iff.mpr (hno2 hx hwv)) (Set.singleton_subset_iff.mpr huw)
    have hout_eq : D.outNeighborSet w = {u} := Set.Subset.antisymm
      (fun y hy ↦ Set.mem_singleton_iff.mpr (hno2 huw hy).symm) (Set.singleton_subset_iff.mpr hwv)
    exact ⟨hin_eq.trans hout_eq.symm, by rw [outDegree_def, hout_eq, Set.ncard_singleton]⟩
  let X : Finset (Fin n) := Finset.univ.filter fun w ↦ D.inDegree w = 0
  let Y : Finset (Fin n) := Finset.univ.filter fun w ↦ 0 < D.inDegree w ∧ D.outDegree w = 0
  let B : Finset (Fin n) := Finset.univ.filter fun w ↦ 0 < D.inDegree w ∧ 0 < D.outDegree w
  have hXY : Disjoint X Y := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hXYB : Disjoint (X ∪ Y) B := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have huniv : X ∪ Y ∪ B = Finset.univ := by
    ext w; by_cases h1 : D.inDegree w = 0 <;> by_cases h2 : D.outDegree w = 0 <;>
      simp [X, Y, B, h1, h2, Nat.pos_iff_ne_zero]
  have hsum_card : #X + #Y + #B = n := by
    have hc := congrArg Finset.card huniv
    rwa [Finset.card_union_of_disjoint hXYB, Finset.card_union_of_disjoint hXY,
      Finset.card_univ, Fintype.card_fin] at hc
  have hdegX : ∀ w ∈ X, D.outDegree w ≤ #Y := fun w hw ↦ by
    have hwin : D.inDegree w = 0 := (Finset.mem_filter.mp hw).2
    rw [outDegree_def, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, inDegree_pos_iff.mpr ⟨w, hz⟩, ?_⟩)) (Set.toFinite _)
    by_contra hz_pos
    have heq := (hB_unique z (inDegree_pos_iff.mpr ⟨w, hz⟩) (Nat.pos_of_ne_zero hz_pos)).1
    exact (inDegree_eq_zero_iff.mp hwin z) ((Set.ext_iff.mp heq w).mp hz)
  have harc : D.arcCount ≤ #X * #Y + #B := by
    rw [← D.sum_outDegree_eq_arcCount, ← huniv, Finset.sum_union hXYB, Finset.sum_union hXY]
    have hsX : ∑ w ∈ X, D.outDegree w ≤ #X * #Y := (Finset.sum_le_sum hdegX).trans_eq (by simp)
    have hsY : ∑ w ∈ Y, D.outDegree w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ (Finset.mem_filter.mp hw).2.2
    have hsB : ∑ w ∈ B, D.outDegree w = #B := (Finset.sum_congr rfl fun w hw ↦
      (hB_unique w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2).2).trans (by simp)
    omega
  have hxy_le := mul_le_half_mul_succ_half #X #Y
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hB_lt : #B < 3 := by
      by_contra hB3
      have hB_eq : #B = Fintype.card (Fin 3) := by
        have hB_le : #B ≤ 3 := by simpa using Finset.card_le_univ B
        rw [Fintype.card_fin]; omega
      have hBu : B = Finset.univ := Finset.eq_univ_of_card B hB_eq
      have hallB : ∀ w : Fin 3, 0 < D.inDegree w ∧ 0 < D.outDegree w := fun w ↦ by
        have hw : w ∈ B := by rw [hBu]; exact Finset.mem_univ w
        exact (Finset.mem_filter.mp hw).2
      obtain ⟨u, h0u⟩ := outDegree_pos_iff.mp (hallB 0).2
      have hu_ne0 : u ≠ 0 := (hD.ne_of_adj h0u).symm
      have hu0 : D.Adj u 0 := (Set.ext_iff.mp (hB_unique u (hallB u).1 (hallB u).2).1 0).mp h0u
      let z : Fin 3 := if u = 1 then 2 else 1
      have hz0 : z ≠ 0 := by fin_cases u <;> decide
      have hzu : z ≠ u := by fin_cases u; exacts [(hu_ne0 rfl).elim, by decide, by decide]
      obtain ⟨q, hzq⟩ := outDegree_pos_iff.mp (hallB z).2
      have hqz : q ≠ z := (hD.ne_of_adj hzq).symm
      have hq_or : q = 0 ∨ q = u := by fin_cases u <;> fin_cases q <;> simp [z] at hu_ne0 hqz ⊢
      rcases hq_or with rfl | rfl
      · exact hzu (hno2 hzq h0u)
      · exact hz0 (hno2 hzq hu0)
    have hk_le : #X + #Y ≤ 3 := by omega
    have hk_pos : 1 ≤ #X + #Y := by omega
    interval_cases (#X + #Y) <;> omega
  · have hbound := half_mul_add_sub_le (Nat.succ_le_of_lt hn4) (show #X + #Y ≤ n by omega)
    rw [show n - (#X + #Y) = #B by omega] at hbound; omega

/-- **Exact strict-digraph Turán number of `multiTwoPath 1` ($P_{1, 2}$)**: for every `n : ℕ`,
`extremalNumber n (multiTwoPath 1)` equals `2` when `n = 2` and `(n / 2) * ((n + 1) / 2)`
otherwise. -/
theorem extremalNumber_multiTwoPath_one (n : ℕ) :
    extremalNumber n (multiTwoPath 1) = if n = 2 then 2 else (n / 2) * ((n + 1) / 2) := by
  rcases n with _ | _ | _ | m
  · simpa using extremalNumber_le_mul_pred 0 (multiTwoPath 1)
  · simpa using extremalNumber_le_mul_pred 1 (multiTwoPath 1)
  · simp only [↓reduceIte]; refine le_antisymm (extremalNumber_le_mul_pred 2 (multiTwoPath 1)) ?_
    have hfree : (multiTwoPath 1).IsFree (⊤ : Digraph (Fin 2)).loopless :=
      isFree_iff.mpr fun ⟨f⟩ ↦ by have hcard := f.card_le; simp at hcard
    have harc : (⊤ : Digraph (Fin 2)).loopless.arcCount = 2 := by
      rw [arcCount_def]
      have hset : (⊤ : Digraph (Fin 2)).loopless.arcSet = {(0, 1), (1, 0)} := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
      rw [hset, Set.ncard_pair (by decide)]
    simpa [harc] using arcCount_le_extremalNumber (isLoopless_loopless ⊤) hfree
  · have hn : 3 ≤ m + 3 := by omega
    have hne2 : m + 3 ≠ 2 := by omega
    simp only [hne2, ↓reduceIte]; refine le_antisymm ?_ ?_
    · have hle : extremalNumber (Fintype.card (Fin (m + 3))) (multiTwoPath 1) ≤
          ((m + 3) / 2) * ((m + 3 + 1) / 2) := (extremalNumber_le_iff _ _).mpr fun _ hl hf ↦
        arcCount_le_of_isFree_multiTwoPath_one hn hl hf
      simpa only [Fintype.card_fin] using hle
    · simpa [arcCount_bipartiteHalfDigraph] using arcCount_le_extremalNumber
        (isOriented_bipartiteHalfDigraph (m + 3)).isLoopless
        (isFree_multiTwoPath_one_bipartiteHalfDigraph (m + 3))

/-- Positive witness: `multiTwoPath 2` ($P_{2, 2}$ on `4` vertices) contains a copy of itself. -/
theorem containsCopy_multiTwoPath_two_self :
    (multiTwoPath 2).ContainsCopy (multiTwoPath 2) := ContainsCopy.refl (multiTwoPath 2)

/-- Positive witness: `multiTwoPath 3` ($P_{3, 2}$ on `5` vertices) contains a copy of
`multiTwoPath 2`. -/
theorem containsCopy_multiTwoPath_two_three :
    (multiTwoPath 2).ContainsCopy (multiTwoPath 3) :=
  containsCopy_multiTwoPath_multiTwoPath_iff.mpr (by decide)

/-- Negative witness: `multiTwoPath 2` ($4$ vertices) is `multiTwoPath 3`-free ($5$ vertices). -/
theorem isFree_multiTwoPath_three_two : (multiTwoPath 3).IsFree (multiTwoPath 2) :=
  isFree_multiTwoPath_multiTwoPath_iff.mpr (by decide)

/-- Exact evaluation `extremalNumber 2 (multiTwoPath 1) = 2` (attained by the bidirected `2`-cycle).
-/
theorem extremalNumber_two_multiTwoPath_one : extremalNumber 2 (multiTwoPath 1) = 2 := by
  rw [extremalNumber_multiTwoPath_one]; decide

/-- Exact evaluation `extremalNumber 4 (multiTwoPath 1) = 4`. -/
theorem extremalNumber_four_multiTwoPath_one : extremalNumber 4 (multiTwoPath 1) = 4 := by
  rw [extremalNumber_multiTwoPath_one]; decide

/-- Exact evaluation `extremalNumber 5 (multiTwoPath 1) = 6`. -/
theorem extremalNumber_five_multiTwoPath_one : extremalNumber 5 (multiTwoPath 1) = 6 := by
  rw [extremalNumber_multiTwoPath_one]; decide

/-- Positive witness on `Fin 4`: `bipartiteHalfDigraph 4` is a strict `multiTwoPath 1`-free
extremal digraph with `4` arcs. -/
theorem isStrictFreeExtremal_multiTwoPath_one_bipartiteHalfDigraph_four :
    (multiTwoPath 1).IsStrictFreeExtremal (bipartiteHalfDigraph 4) := by
  rw [isStrictFreeExtremal_iff, Fintype.card_fin, extremalNumber_four_multiTwoPath_one]
  exact ⟨(isOriented_bipartiteHalfDigraph 4).isLoopless,
    isFree_multiTwoPath_one_bipartiteHalfDigraph 4, by rw [arcCount_bipartiteHalfDigraph]⟩

/-- Positive witness on `Fin 5`: `bipartiteHalfDigraph 5` is a strict `multiTwoPath 1`-free
extremal digraph with `6` arcs. -/
theorem isStrictFreeExtremal_multiTwoPath_one_bipartiteHalfDigraph_five :
    (multiTwoPath 1).IsStrictFreeExtremal (bipartiteHalfDigraph 5) := by
  rw [isStrictFreeExtremal_iff, Fintype.card_fin, extremalNumber_five_multiTwoPath_one]
  exact ⟨(isOriented_bipartiteHalfDigraph 5).isLoopless,
    isFree_multiTwoPath_one_bipartiteHalfDigraph 5, by rw [arcCount_bipartiteHalfDigraph]⟩

/-- Negative witness on `Fin 4`: the complete loopless digraph `(⊤ : Digraph (Fin 4)).loopless`
contains `multiTwoPath 1` (`0 → 1 → 2`) and therefore fails `IsStrictFreeExtremal`. -/
theorem not_isStrictFreeExtremal_multiTwoPath_one_top_loopless_four :
    ¬ (multiTwoPath 1).IsStrictFreeExtremal (⊤ : Digraph (Fin 4)).loopless := by
  intro h
  have hlt := (isFree_multiTwoPath_iff (isLoopless_loopless ⊤)).mp h.isFree 0 2 (by decide)
  have hpos : 0 < ((⊤ : Digraph (Fin 4)).loopless.commonTwoStepSet 0 2).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, by simp⟩
  omega

/-- The **Huang–Lyu even-parity parallel two-path Turán conjecture** at parameters `(n, t)` (Zejun
Huang and Zhenhua Lyu, *Extremal digraphs containing at most $t$ paths of length 2 with the same
endpoints*, `arXiv:2406.16101v1`, 2024): `extremalNumber n (multiTwoPath (t + 1))` equals
`((n + t + 1) / 2) * ((n - t) / 2) + t * n`. -/
def EvenParityTwoPathTuranConjectureAt (n t : ℕ) : Prop :=
  extremalNumber n (multiTwoPath (t + 1)) = ((n + t + 1) / 2) * ((n - t) / 2) + t * n

/-- Definitional unfolding of `Digraph.EvenParityTwoPathTuranConjectureAt`. -/
lemma evenParityTwoPathTuranConjectureAt_def (n t : ℕ) :
    EvenParityTwoPathTuranConjectureAt n t =
      (extremalNumber n (multiTwoPath (t + 1)) = ((n + t + 1) / 2) * ((n - t) / 2) + t * n) := rfl

@[grind =] theorem evenParityTwoPathTuranConjectureAt_iff {n t : ℕ} :
    EvenParityTwoPathTuranConjectureAt n t ↔
      extremalNumber n (multiTwoPath (t + 1)) = ((n + t + 1) / 2) * ((n - t) / 2) + t * n := .rfl

/-- The **Huang–Lyu even-parity parallel two-path Turán conjecture** (Zejun Huang and Zhenhua Lyu,
*Extremal digraphs containing at most $t$ paths of length 2 with the same endpoints*,
`arXiv:2406.16101v1`, 2024): for all integers `t ≥ 2` and
`n ≥ max {t^3 + 4 t^2 + 3 t + 4, 17 t^2 / 2 + 30 t + 27}` with `⌊(n - t) / 2⌋` even,
`extremalNumber n (multiTwoPath (t + 1)) = ((n + t + 1) / 2) * ((n - t) / 2) + t * n`. -/
def EvenParityTwoPathTuranConjecture : Prop :=
  ∀ n t : ℕ, 2 ≤ t → t ^ 3 + 4 * t ^ 2 + 3 * t + 4 ≤ n →
    17 * t ^ 2 + 60 * t + 54 ≤ 2 * n → Even ((n - t) / 2) → EvenParityTwoPathTuranConjectureAt n t

/-- Definitional unfolding of `Digraph.EvenParityTwoPathTuranConjecture`. -/
lemma evenParityTwoPathTuranConjecture_def :
    EvenParityTwoPathTuranConjecture =
      (∀ n t : ℕ, 2 ≤ t → t ^ 3 + 4 * t ^ 2 + 3 * t + 4 ≤ n → 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n →
        Even ((n - t) / 2) → EvenParityTwoPathTuranConjectureAt n t) := rfl

@[grind =] theorem evenParityTwoPathTuranConjecture_iff :
    EvenParityTwoPathTuranConjecture ↔
      ∀ n t : ℕ, 2 ≤ t → t ^ 3 + 4 * t ^ 2 + 3 * t + 4 ≤ n → 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n →
        Even ((n - t) / 2) → EvenParityTwoPathTuranConjectureAt n t := .rfl

end ExactFormulaAndWitnesses

end Digraph
