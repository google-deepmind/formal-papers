module

public import PaperLib.Combinatorics.Hypergraph.Defs

/-!
# Critical Sets, Sudoku Numbers, and Latin-Square and Sudoku Hypergraphs

This module develops determining sets, critical sets, fixed vertices, critical-set size
invariants, weak chromatic numbers, and the canonical Latin-square and Sudoku hypergraphs
on `Hypergraph V`.

## Main declarations

- `Hypergraph.IsDeterminingSet`, `Hypergraph.IsCriticalSet`: determining sets and inclusion-minimal
  determining (critical) sets for a proper vertex coloring, together with finite existence of
  critical subsets (`Hypergraph.IsDeterminingSet.exists_isCriticalSet_subset`).
- `Hypergraph.IsFixedVertex`, `Hypergraph.IsDeterminingSet.mem_of_not_isFixedVertex`,
  `Hypergraph.isFixedVertex_fin_two_iff`: fixed-vertex characterization showing every unfixed
  vertex belongs to every determining set, its `Fin 2` specialization, and the unique-critical-set
  criterion `Hypergraph.isCriticalSet_iff_eq_unfixed_of_isDeterminingSet`.
- `Hypergraph.scs`, `Hypergraph.lcs`, `Hypergraph.sudokuNumberK`, `Hypergraph.minLcsK`,
  `Hypergraph.maxScsK`, `Hypergraph.maxLcsK`: smallest and largest critical set sizes for a fixed
  coloring and their extrema over proper `k`-colorings, with finite bounds, attainment, and
  ordering inequalities.
- `Hypergraph.weakChromaticNumber`, `Hypergraph.sudokuNumber`, `Hypergraph.minLcs`,
  `Hypergraph.maxScs`, `Hypergraph.maxLcs`: the weak chromatic number and the four chromatic
  critical-set parameters evaluated at `H.weakChromaticNumber`.
- `Hypergraph.latinSquareHypergraph`, `Hypergraph.sudokuHypergraph`: canonical row-column and
  row-column-box hypergraphs on `Fin n × Fin n` and `Fin (m ^ 2) × Fin (m ^ 2)`, their orders,
  uniformity, chessboard `2`-colorings, weak chromatic numbers `2` for `n, m ≥ 2`, and the
  concrete witness `Hypergraph.sudokuNumber_latinSquareHypergraph_two`.

## References

* Stijn Cambie, *Extremal and monotone behaviour of the Sudoku number and related critical set
  parameters*, arXiv:2207.14275 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Hypergraph

section DeterminingAndCriticalSets

variable {V C C' : Type*}

/-- Composition of a proper vertex coloring with an injective color map is proper. -/
theorem IsProperColoring.comp_of_injective {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hc : H.IsProperColoring c) (hf : Function.Injective f) : H.IsProperColoring (f ∘ c) := by
  intro e he
  obtain ⟨u, hu, v, hv, huv⟩ := hc e he
  exact ⟨u, hu, v, hv, fun h ↦ huv (hf h)⟩

/-- A vertex subset `S ⊆ V(H)` is a *determining set* for a proper coloring `c : V → C` of `H` if
`c` is proper and every proper coloring `c' : V → C` agreeing with `c` on `S` agrees with `c` on
all of `V(H)`. -/
def IsDeterminingSet (H : Hypergraph V) (c : V → C) (S : Set V) : Prop :=
  H.IsProperColoring c ∧ S ⊆ V(H) ∧
    ∀ c' : V → C, H.IsProperColoring c' → Set.EqOn c' c S → Set.EqOn c' c V(H)

/-- Definitional unfolding of `Hypergraph.IsDeterminingSet`. -/
lemma isDeterminingSet_def (H : Hypergraph V) (c : V → C) (S : Set V) :
    H.IsDeterminingSet c S ↔
      H.IsProperColoring c ∧ S ⊆ V(H) ∧
        ∀ c' : V → C, H.IsProperColoring c' → Set.EqOn c' c S → Set.EqOn c' c V(H) :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsDeterminingSet`. -/
@[simp]
theorem isDeterminingSet_iff {H : Hypergraph V} {c : V → C} {S : Set V} :
    H.IsDeterminingSet c S ↔
      H.IsProperColoring c ∧ S ⊆ V(H) ∧
        ∀ c' : V → C, H.IsProperColoring c' → Set.EqOn c' c S → Set.EqOn c' c V(H) :=
  Iff.rfl

/-- The coloring underlying a determining set is proper. -/
theorem IsDeterminingSet.isProperColoring {H : Hypergraph V} {c : V → C} {S : Set V}
    (h : H.IsDeterminingSet c S) : H.IsProperColoring c := h.1

/-- Every determining set is contained in the vertex set `V(H)`. -/
theorem IsDeterminingSet.subset_vertexSet {H : Hypergraph V} {c : V → C} {S : Set V}
    (h : H.IsDeterminingSet c S) : S ⊆ V(H) := h.2.1

/-- A proper coloring agreeing with `c` on a determining set `S` agrees with `c` on `V(H)`. -/
theorem IsDeterminingSet.eqOn_of_eqOn {H : Hypergraph V} {c c' : V → C} {S : Set V}
    (h : H.IsDeterminingSet c S) (hc' : H.IsProperColoring c') (heq : Set.EqOn c' c S) :
    Set.EqOn c' c V(H) := h.2.2 c' hc' heq

/-- The full vertex set `V(H)` is a determining set for any proper coloring of `H`. -/
theorem isDeterminingSet_vertexSet {H : Hypergraph V} {c : V → C} (hc : H.IsProperColoring c) :
    H.IsDeterminingSet c V(H) := ⟨hc, Set.Subset.rfl, fun _ _ h ↦ h⟩

/-- Any subset of `V(H)` containing a determining set is itself a determining set. -/
theorem IsDeterminingSet.mono {H : Hypergraph V} {c : V → C} {S T : Set V}
    (hS : H.IsDeterminingSet c S) (hST : S ⊆ T) (hTV : T ⊆ V(H)) :
    H.IsDeterminingSet c T := ⟨hS.1, hTV, fun c' hc' heq ↦ hS.2.2 c' hc' (heq.mono hST)⟩

/-- Simplified characterization of `Hypergraph.IsDeterminingSet` when `V(H) = Set.univ`. -/
theorem isDeterminingSet_iff_of_vertexSet_eq_univ {H : Hypergraph V} {c : V → C} {S : Set V}
    (hV : V(H) = Set.univ) :
    H.IsDeterminingSet c S ↔
      H.IsProperColoring c ∧ ∀ c' : V → C, H.IsProperColoring c' → Set.EqOn c' c S → c' = c := by
  simp only [isDeterminingSet_iff, hV, Set.subset_univ, true_and]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun c' hc' heq ↦ funext fun v ↦ h c' hc' heq (Set.mem_univ v)⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun c' hc' heq v _ ↦ congrFun (h c' hc' heq) v⟩⟩

/-- If `v ∈ V(H)` and some color `a ≠ c v` exists, then `∅` is not determining for `(H, c)`. -/
theorem not_isDeterminingSet_empty_of_exists_ne {H : Hypergraph V} {c : V → C} {v : V}
    (hv : v ∈ V(H)) {a : C} (ha : a ≠ c v) : ¬ H.IsDeterminingSet c ∅ := by
  classical
  intro hdet
  let σ : Equiv.Perm C := Equiv.swap (c v) a
  have hv_eq : σ (c v) = c v :=
    hdet.eqOn_of_eqOn (hdet.isProperColoring.comp_of_injective σ.injective)
      (fun _ h ↦ False.elim h) hv
  rw [Equiv.swap_apply_left] at hv_eq
  exact ha hv_eq

/-- A vertex subset `S` is a *critical set* for `(H, c)` if it is an inclusion-minimal
determining set for `(H, c)`. -/
def IsCriticalSet (H : Hypergraph V) (c : V → C) (S : Set V) : Prop :=
  H.IsDeterminingSet c S ∧ ∀ S' ⊂ S, ¬ H.IsDeterminingSet c S'

/-- Definitional unfolding of `Hypergraph.IsCriticalSet`. -/
lemma isCriticalSet_def (H : Hypergraph V) (c : V → C) (S : Set V) :
    H.IsCriticalSet c S ↔ H.IsDeterminingSet c S ∧ ∀ S' ⊂ S, ¬ H.IsDeterminingSet c S' :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsCriticalSet`. -/
@[simp]
theorem isCriticalSet_iff {H : Hypergraph V} {c : V → C} {S : Set V} :
    H.IsCriticalSet c S ↔ H.IsDeterminingSet c S ∧ ∀ S' ⊂ S, ¬ H.IsDeterminingSet c S' :=
  Iff.rfl

/-- Every critical set is a determining set. -/
theorem IsCriticalSet.isDeterminingSet {H : Hypergraph V} {c : V → C} {S : Set V}
    (h : H.IsCriticalSet c S) : H.IsDeterminingSet c S := h.1

/-- No proper subset of a critical set is determining. -/
theorem IsCriticalSet.not_isDeterminingSet_of_ssubset {H : Hypergraph V} {c : V → C} {S S' : Set V}
    (h : H.IsCriticalSet c S) (hss : S' ⊂ S) : ¬ H.IsDeterminingSet c S' := h.2 S' hss

/-- The coloring underlying a critical set is proper. -/
theorem IsCriticalSet.isProperColoring {H : Hypergraph V} {c : V → C} {S : Set V}
    (h : H.IsCriticalSet c S) : H.IsProperColoring c := h.1.1

/-- Every critical set is contained in `V(H)`. -/
theorem IsCriticalSet.subset_vertexSet {H : Hypergraph V} {c : V → C} {S : Set V}
    (h : H.IsCriticalSet c S) : S ⊆ V(H) := h.1.2.1

private theorem exists_isCriticalSet_subset_aux {H : Hypergraph V} {c : V → C} :
    ∀ n : ℕ, ∀ S : Set V, S.Finite → S.ncard = n → H.IsDeterminingSet c S →
      ∃ T ⊆ S, H.IsCriticalSet c T := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSf hcard hdet
    by_cases hcrit : ∀ S' ⊂ S, ¬ H.IsDeterminingSet c S'
    · exact ⟨S, Set.Subset.rfl, hdet, hcrit⟩
    · push Not at hcrit
      obtain ⟨S', hss, hdet'⟩ := hcrit
      have hlt : S'.ncard < n := hcard ▸ Set.ncard_lt_ncard hss hSf
      obtain ⟨T, hTS', hTcrit⟩ := ih S'.ncard hlt S' (hSf.subset hss.1) rfl hdet'
      exact ⟨T, hTS'.trans hss.1, hTcrit⟩

/-- When `V(H)` is finite, every determining set contains a critical set. -/
theorem IsDeterminingSet.exists_isCriticalSet_subset {H : Hypergraph V} {c : V → C} {S : Set V}
    (hdet : H.IsDeterminingSet c S) (hV : V(H).Finite) :
    ∃ T ⊆ S, H.IsCriticalSet c T :=
  exists_isCriticalSet_subset_aux S.ncard S (hV.subset hdet.subset_vertexSet) rfl hdet

end DeterminingAndCriticalSets

section FixedVertices

variable {V C : Type*}

/-- A vertex `v ∈ V(H)` is *fixed* under `(H, c)` if every color `a ≠ c v` is forbidden at `v` by
some incident hyperedge `e ∈ E(H)` whose remaining vertices all have color `a`. -/
def IsFixedVertex (H : Hypergraph V) (c : V → C) (v : V) : Prop :=
  v ∈ V(H) ∧ ∀ a : C, a ≠ c v → ∃ e ∈ E(H), v ∈ e ∧ ∀ u ∈ e, u ≠ v → c u = a

/-- Definitional unfolding of `Hypergraph.IsFixedVertex`. -/
lemma isFixedVertex_def (H : Hypergraph V) (c : V → C) (v : V) :
    H.IsFixedVertex c v ↔
      v ∈ V(H) ∧ ∀ a : C, a ≠ c v → ∃ e ∈ E(H), v ∈ e ∧ ∀ u ∈ e, u ≠ v → c u = a :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsFixedVertex`. -/
@[simp]
theorem isFixedVertex_iff {H : Hypergraph V} {c : V → C} {v : V} :
    H.IsFixedVertex c v ↔
      v ∈ V(H) ∧ ∀ a : C, a ≠ c v → ∃ e ∈ E(H), v ∈ e ∧ ∀ u ∈ e, u ≠ v → c u = a :=
  Iff.rfl

/-- Every fixed vertex belongs to `V(H)`. -/
theorem IsFixedVertex.mem_vertexSet {H : Hypergraph V} {c : V → C} {v : V}
    (h : H.IsFixedVertex c v) : v ∈ V(H) := h.1

/-- Every unfixed vertex `v ∈ V(H)` belongs to every determining set for `(H, c)`. -/
theorem IsDeterminingSet.mem_of_not_isFixedVertex {H : Hypergraph V} {c : V → C} {S : Set V}
    (hdet : H.IsDeterminingSet c S) {v : V} (hv : v ∈ V(H)) (hnf : ¬ H.IsFixedVertex c v) :
    v ∈ S := by
  classical
  have hnot : ∃ a : C, a ≠ c v ∧ ∀ e ∈ E(H), v ∈ e → ∃ u ∈ e, u ≠ v ∧ c u ≠ a := by
    simpa [isFixedVertex_iff, hv] using hnf
  obtain ⟨a, ha, hforb⟩ := hnot
  let c' : V → C := Function.update c v a
  have hc' : H.IsProperColoring c' := by
    intro e he
    by_cases hve : v ∈ e
    · obtain ⟨u, hue, huv, hcu⟩ := hforb e he hve
      refine ⟨u, hue, v, hve, ?_⟩
      simpa [c', Function.update_of_ne huv] using hcu
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hdet.isProperColoring e he
      have h1 : u₁ ≠ v := fun h ↦ hve (h ▸ hu₁)
      have h2 : u₂ ≠ v := fun h ↦ hve (h ▸ hu₂)
      refine ⟨u₁, hu₁, u₂, hu₂, ?_⟩
      simpa [c', Function.update_of_ne h1, Function.update_of_ne h2] using hne
  by_contra hvS
  have heq : Set.EqOn c' c S := fun u hu ↦ by
    have huv : u ≠ v := fun h ↦ hvS (h ▸ hu)
    simp [c', Function.update_of_ne huv]
  have hvv : c' v = c v := hdet.eqOn_of_eqOn hc' heq hv
  simp only [c', Function.update_self] at hvv
  exact ha hvv

/-- Specialization of `Hypergraph.IsFixedVertex` to `Fin 2`-colorings. -/
theorem isFixedVertex_fin_two_iff {H : Hypergraph V} {c : V → Fin 2} {v : V} :
    H.IsFixedVertex c v ↔
      v ∈ V(H) ∧ ∃ e ∈ E(H), v ∈ e ∧ ∀ u ∈ e, u ≠ v → c u ≠ c v := by
  rw [isFixedVertex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨e, he, hve, hcol⟩ a ha ↦ ?_⟩
  · have hne : c v + 1 ≠ c v := by
      generalize c v = x; fin_cases x <;> decide
    obtain ⟨e, he, hve, hcol⟩ := h (c v + 1) hne
    exact ⟨e, he, hve, fun u hue huv ↦ (hcol u hue huv).symm ▸ hne⟩
  · refine ⟨e, he, hve, fun u hue huv ↦ ?_⟩
    have hcu := hcol u hue huv
    generalize c v = x at ha hcu; generalize c u = y at hcu
    fin_cases x <;> fin_cases y <;> fin_cases a <;> simp_all

/-- If the set `U = {v ∈ V(H) | ¬ H.IsFixedVertex c v}` of unfixed vertices is determining for
`(H, c)`, then `U` is the unique critical set for `(H, c)`. -/
theorem isCriticalSet_iff_eq_unfixed_of_isDeterminingSet {H : Hypergraph V} {c : V → C}
    (hU : H.IsDeterminingSet c {v ∈ V(H) | ¬ H.IsFixedVertex c v}) (S : Set V) :
    H.IsCriticalSet c S ↔ S = {v ∈ V(H) | ¬ H.IsFixedVertex c v} := by
  set U : Set V := {v ∈ V(H) | ¬ H.IsFixedVertex c v}
  constructor
  · intro hcrit
    have hUS : U ⊆ S := fun v hv ↦ hcrit.isDeterminingSet.mem_of_not_isFixedVertex hv.1 hv.2
    by_contra hne
    exact hcrit.not_isDeterminingSet_of_ssubset
      (ssubset_iff_subset_ne.mpr ⟨hUS, fun h ↦ hne h.symm⟩) hU
  · rintro rfl
    refine ⟨hU, fun S' hss hdet' ↦ ?_⟩
    obtain ⟨v, hvU, hvS'⟩ := Set.exists_of_ssubset hss
    exact hvS' (hdet'.mem_of_not_isFixedVertex hvU.1 hvU.2)

end FixedVertices

section CriticalSetParameters

variable {V C : Type*}

/-- The *smallest critical set size* `scs(H, c)` for a coloring `c : V → C` of `H`. -/
noncomputable def scs (H : Hypergraph V) (c : V → C) : ℕ :=
  sInf {n : ℕ | ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = n}

/-- Definitional unfolding of `Hypergraph.scs`. -/
lemma scs_def (H : Hypergraph V) (c : V → C) :
    H.scs c = sInf {n : ℕ | ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = n} := by
  rfl

/-- The *largest critical set size* `lcs(H, c)` for a coloring `c : V → C` of `H`. -/
noncomputable def lcs (H : Hypergraph V) (c : V → C) : ℕ :=
  sSup {n : ℕ | ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = n}

/-- Definitional unfolding of `Hypergraph.lcs`. -/
lemma lcs_def (H : Hypergraph V) (c : V → C) :
    H.lcs c = sSup {n : ℕ | ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = n} := by
  rfl

private theorem bddAbove_critical_ncards {H : Hypergraph V} {c : V → C} (hV : V(H).Finite) :
    BddAbove {n : ℕ | ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = n} :=
  ⟨H.order, fun _ ⟨_, hcrit, hn⟩ ↦ hn ▸ Set.ncard_le_ncard hcrit.subset_vertexSet hV⟩

private theorem nonempty_critical_ncards {H : Hypergraph V} {c : V → C} (hV : V(H).Finite)
    (hc : H.IsProperColoring c) :
    {n : ℕ | ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = n}.Nonempty := by
  obtain ⟨T, -, hT⟩ := (isDeterminingSet_vertexSet hc).exists_isCriticalSet_subset hV
  exact ⟨T.ncard, T, hT, rfl⟩

/-- `H.scs c` is at most the cardinality of any critical set for `(H, c)`. -/
theorem scs_le_of_isCriticalSet {H : Hypergraph V} {c : V → C} {S : Set V}
    (hcrit : H.IsCriticalSet c S) : H.scs c ≤ S.ncard := by
  rw [scs_def]; exact Nat.sInf_le ⟨S, hcrit, rfl⟩

/-- When `V(H)` is finite, `H.scs c` is at most the cardinality of any determining set. -/
theorem scs_le_of_isDeterminingSet {H : Hypergraph V} {c : V → C} {S : Set V}
    (hV : V(H).Finite) (hdet : H.IsDeterminingSet c S) : H.scs c ≤ S.ncard := by
  obtain ⟨T, hTS, hTcrit⟩ := hdet.exists_isCriticalSet_subset hV
  exact (scs_le_of_isCriticalSet hTcrit).trans
    (Set.ncard_le_ncard hTS (hV.subset hdet.subset_vertexSet))

/-- When `V(H)` is finite, every critical set has cardinality at most `H.lcs c`. -/
theorem le_lcs_of_isCriticalSet {H : Hypergraph V} {c : V → C} {S : Set V}
    (hV : V(H).Finite) (hcrit : H.IsCriticalSet c S) : S.ncard ≤ H.lcs c := by
  rw [lcs_def]; exact le_csSup (bddAbove_critical_ncards hV) ⟨S, hcrit, rfl⟩

/-- When `V(H)` is finite, `H.lcs c ≤ H.order`. -/
theorem lcs_le_order {H : Hypergraph V} {c : V → C} (hV : V(H).Finite) :
    H.lcs c ≤ H.order := by
  rw [lcs_def]
  exact csSup_le' fun _ ⟨_, hcrit, hn⟩ ↦ hn ▸ Set.ncard_le_ncard hcrit.subset_vertexSet hV

/-- When `V(H)` is finite, `H.scs c ≤ H.order`. -/
theorem scs_le_order {H : Hypergraph V} {c : V → C} (hV : V(H).Finite) :
    H.scs c ≤ H.order := by
  by_cases hc : H.IsProperColoring c
  · exact scs_le_of_isDeterminingSet hV (isDeterminingSet_vertexSet hc)
  · have hemp : {n : ℕ | ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hcrit, _⟩ ↦ hc hcrit.isProperColoring
    rw [scs_def, hemp, Nat.sInf_empty]; exact Nat.zero_le _

/-- When `V(H)` is finite and `c` is proper, `H.scs c ≤ H.lcs c`. -/
theorem scs_le_lcs {H : Hypergraph V} {c : V → C} (hV : V(H).Finite)
    (hc : H.IsProperColoring c) : H.scs c ≤ H.lcs c := by
  obtain ⟨T, -, hTcrit⟩ := (isDeterminingSet_vertexSet hc).exists_isCriticalSet_subset hV
  exact (scs_le_of_isCriticalSet hTcrit).trans (le_lcs_of_isCriticalSet hV hTcrit)

/-- When `V(H)` is finite and `c` is proper, some critical set attains `H.scs c`. -/
theorem exists_isCriticalSet_ncard_eq_scs {H : Hypergraph V} {c : V → C} (hV : V(H).Finite)
    (hc : H.IsProperColoring c) :
    ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = H.scs c := by
  rw [scs_def]; exact Nat.sInf_mem (nonempty_critical_ncards hV hc)

/-- When `V(H)` is finite and `c` is proper, some critical set attains `H.lcs c`. -/
theorem exists_isCriticalSet_ncard_eq_lcs {H : Hypergraph V} {c : V → C} (hV : V(H).Finite)
    (hc : H.IsProperColoring c) :
    ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = H.lcs c := by
  rw [lcs_def]; exact Nat.sSup_mem (nonempty_critical_ncards hV hc) (bddAbove_critical_ncards hV)

private theorem critical_ncards_eq_singleton_unfixed {H : Hypergraph V} {c : V → C}
    (hU : H.IsDeterminingSet c {v ∈ V(H) | ¬ H.IsFixedVertex c v}) :
    {n : ℕ | ∃ S : Set V, H.IsCriticalSet c S ∧ S.ncard = n} =
      {{v ∈ V(H) | ¬ H.IsFixedVertex c v}.ncard} := by
  set U : Set V := {v ∈ V(H) | ¬ H.IsFixedVertex c v}
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
    isCriticalSet_iff_eq_unfixed_of_isDeterminingSet hU]
  exact ⟨fun ⟨_, rfl, hn⟩ ↦ hn.symm, fun hn ↦ ⟨U, rfl, hn.symm⟩⟩

/-- When the unfixed vertex set `U` is determining for `(H, c)`, `H.scs c = U.ncard`. -/
theorem scs_eq_ncard_unfixed_of_isDeterminingSet {H : Hypergraph V} {c : V → C}
    (hU : H.IsDeterminingSet c {v ∈ V(H) | ¬ H.IsFixedVertex c v}) :
    H.scs c = {v ∈ V(H) | ¬ H.IsFixedVertex c v}.ncard := by
  rw [scs_def, critical_ncards_eq_singleton_unfixed hU, csInf_singleton]

/-- When the unfixed vertex set `U` is determining for `(H, c)`, `H.lcs c = U.ncard`. -/
theorem lcs_eq_ncard_unfixed_of_isDeterminingSet {H : Hypergraph V} {c : V → C}
    (hU : H.IsDeterminingSet c {v ∈ V(H) | ¬ H.IsFixedVertex c v}) :
    H.lcs c = {v ∈ V(H) | ¬ H.IsFixedVertex c v}.ncard := by
  rw [lcs_def, critical_ncards_eq_singleton_unfixed hU, csSup_singleton]

/-- The `k`-coloring *Sudoku number* (minimum `scs(H, c)` over proper `k`-colorings). -/
noncomputable def sudokuNumberK (H : Hypergraph V) (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n}

/-- Definitional unfolding of `Hypergraph.sudokuNumberK`. -/
lemma sudokuNumberK_def (H : Hypergraph V) (k : ℕ) :
    H.sudokuNumberK k = sInf {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n} := by
  rfl

/-- The minimum `lcs(H, c)` over proper `k`-colorings of `H`. -/
noncomputable def minLcsK (H : Hypergraph V) (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = n}

/-- Definitional unfolding of `Hypergraph.minLcsK`. -/
lemma minLcsK_def (H : Hypergraph V) (k : ℕ) :
    H.minLcsK k = sInf {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = n} := by
  rfl

/-- The maximum `scs(H, c)` over proper `k`-colorings of `H`. -/
noncomputable def maxScsK (H : Hypergraph V) (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n}

/-- Definitional unfolding of `Hypergraph.maxScsK`. -/
lemma maxScsK_def (H : Hypergraph V) (k : ℕ) :
    H.maxScsK k = sSup {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n} := by
  rfl

/-- The maximum `lcs(H, c)` over proper `k`-colorings of `H`. -/
noncomputable def maxLcsK (H : Hypergraph V) (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = n}

/-- Definitional unfolding of `Hypergraph.maxLcsK`. -/
lemma maxLcsK_def (H : Hypergraph V) (k : ℕ) :
    H.maxLcsK k = sSup {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = n} := by
  rfl

private theorem bddAbove_scs_set {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) :
    BddAbove {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n} :=
  ⟨H.order, fun _ ⟨_, _, hn⟩ ↦ hn ▸ scs_le_order hV⟩

private theorem bddAbove_lcs_set {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) :
    BddAbove {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = n} :=
  ⟨H.order, fun _ ⟨_, _, hn⟩ ↦ hn ▸ lcs_le_order hV⟩

/-- `H.sudokuNumberK k ≤ H.scs c` for every proper `k`-coloring `c`. -/
theorem sudokuNumberK_le_scs {H : Hypergraph V} {k : ℕ} {c : V → Fin k}
    (hc : H.IsProperColoring c) : H.sudokuNumberK k ≤ H.scs c := by
  rw [sudokuNumberK_def]; exact Nat.sInf_le ⟨c, hc, rfl⟩

/-- `H.minLcsK k ≤ H.lcs c` for every proper `k`-coloring `c`. -/
theorem minLcsK_le_lcs {H : Hypergraph V} {k : ℕ} {c : V → Fin k}
    (hc : H.IsProperColoring c) : H.minLcsK k ≤ H.lcs c := by
  rw [minLcsK_def]; exact Nat.sInf_le ⟨c, hc, rfl⟩

/-- When `V(H)` is finite, `H.scs c ≤ H.maxScsK k` for every proper `k`-coloring `c`. -/
theorem scs_le_maxScsK {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) {c : V → Fin k}
    (hc : H.IsProperColoring c) : H.scs c ≤ H.maxScsK k := by
  rw [maxScsK_def]; exact le_csSup (bddAbove_scs_set hV) ⟨c, hc, rfl⟩

/-- When `V(H)` is finite, `H.lcs c ≤ H.maxLcsK k` for every proper `k`-coloring `c`. -/
theorem lcs_le_maxLcsK {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) {c : V → Fin k}
    (hc : H.IsProperColoring c) : H.lcs c ≤ H.maxLcsK k := by
  rw [maxLcsK_def]; exact le_csSup (bddAbove_lcs_set hV) ⟨c, hc, rfl⟩

/-- Whenever `H` admits a proper `k`-coloring, some proper `k`-coloring attains
`H.sudokuNumberK k`. -/
theorem exists_coloring_scs_eq_sudokuNumberK {H : Hypergraph V} {k : ℕ}
    (hne : ∃ c : V → Fin k, H.IsProperColoring c) :
    ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = H.sudokuNumberK k := by
  obtain ⟨c, hc⟩ := hne
  rw [sudokuNumberK_def]
  exact Nat.sInf_mem (s := {n | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n})
    ⟨H.scs c, c, hc, rfl⟩

/-- Whenever `H` admits a proper `k`-coloring, some proper `k`-coloring attains `H.minLcsK k`. -/
theorem exists_coloring_lcs_eq_minLcsK {H : Hypergraph V} {k : ℕ}
    (hne : ∃ c : V → Fin k, H.IsProperColoring c) :
    ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = H.minLcsK k := by
  obtain ⟨c, hc⟩ := hne
  rw [minLcsK_def]
  exact Nat.sInf_mem (s := {n | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = n})
    ⟨H.lcs c, c, hc, rfl⟩

/-- When `V(H)` is finite and `H` admits a proper `k`-coloring, some proper `k`-coloring attains
`H.maxScsK k`. -/
theorem exists_coloring_scs_eq_maxScsK {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    (hne : ∃ c : V → Fin k, H.IsProperColoring c) :
    ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = H.maxScsK k := by
  obtain ⟨c, hc⟩ := hne
  rw [maxScsK_def]
  exact Nat.sSup_mem (s := {n | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n})
    ⟨H.scs c, c, hc, rfl⟩ (bddAbove_scs_set hV)

/-- When `V(H)` is finite and `H` admits a proper `k`-coloring, some proper `k`-coloring attains
`H.maxLcsK k`. -/
theorem exists_coloring_lcs_eq_maxLcsK {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    (hne : ∃ c : V → Fin k, H.IsProperColoring c) :
    ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = H.maxLcsK k := by
  obtain ⟨c, hc⟩ := hne
  rw [maxLcsK_def]
  exact Nat.sSup_mem (s := {n | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = n})
    ⟨H.lcs c, c, hc, rfl⟩ (bddAbove_lcs_set hV)

/-- When `V(H)` is finite, `H.sudokuNumberK k ≤ H.minLcsK k`. -/
theorem sudokuNumberK_le_minLcsK {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) :
    H.sudokuNumberK k ≤ H.minLcsK k := by
  by_cases hne : ∃ c : V → Fin k, H.IsProperColoring c
  · obtain ⟨c, hc, hce⟩ := exists_coloring_lcs_eq_minLcsK hne
    exact hce ▸ (sudokuNumberK_le_scs hc).trans (scs_le_lcs hV hc)
  · have h1 : {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨c, hc, _⟩ ↦ hne ⟨c, hc⟩
    rw [sudokuNumberK_def, h1, Nat.sInf_empty]; exact Nat.zero_le _

/-- When `V(H)` is finite, `H.sudokuNumberK k ≤ H.maxScsK k`. -/
theorem sudokuNumberK_le_maxScsK {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) :
    H.sudokuNumberK k ≤ H.maxScsK k := by
  by_cases hne : ∃ c : V → Fin k, H.IsProperColoring c
  · obtain ⟨c, hc⟩ := hne
    exact (sudokuNumberK_le_scs hc).trans (scs_le_maxScsK hV hc)
  · have h1 : {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨c, hc, _⟩ ↦ hne ⟨c, hc⟩
    rw [sudokuNumberK_def, h1, Nat.sInf_empty]; exact Nat.zero_le _

/-- When `V(H)` is finite, `H.minLcsK k ≤ H.maxLcsK k`. -/
theorem minLcsK_le_maxLcsK {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) :
    H.minLcsK k ≤ H.maxLcsK k := by
  by_cases hne : ∃ c : V → Fin k, H.IsProperColoring c
  · obtain ⟨c, hc⟩ := hne
    exact (minLcsK_le_lcs hc).trans (lcs_le_maxLcsK hV hc)
  · have h1 : {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.lcs c = n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨c, hc, _⟩ ↦ hne ⟨c, hc⟩
    rw [minLcsK_def, h1, Nat.sInf_empty]; exact Nat.zero_le _

/-- When `V(H)` is finite, `H.maxScsK k ≤ H.maxLcsK k`. -/
theorem maxScsK_le_maxLcsK {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) :
    H.maxScsK k ≤ H.maxLcsK k := by
  by_cases hne : ∃ c : V → Fin k, H.IsProperColoring c
  · obtain ⟨c, hc, hce⟩ := exists_coloring_scs_eq_maxScsK hV hne
    exact hce ▸ (scs_le_lcs hV hc).trans (lcs_le_maxLcsK hV hc)
  · have h1 : {n : ℕ | ∃ c : V → Fin k, H.IsProperColoring c ∧ H.scs c = n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨c, hc, _⟩ ↦ hne ⟨c, hc⟩
    rw [maxScsK_def, h1, sSup_empty]; exact Nat.zero_le _

/-- When `V(H)` is finite, `H.maxScsK k ≤ H.order`. -/
theorem maxScsK_le_order {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) :
    H.maxScsK k ≤ H.order := by
  rw [maxScsK_def]; exact csSup_le' fun _ ⟨_, _, hn⟩ ↦ hn ▸ scs_le_order hV

/-- When `V(H)` is finite, `H.maxLcsK k ≤ H.order`. -/
theorem maxLcsK_le_order {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite) :
    H.maxLcsK k ≤ H.order := by
  rw [maxLcsK_def]; exact csSup_le' fun _ ⟨_, _, hn⟩ ↦ hn ▸ lcs_le_order hV

/-- The *weak chromatic number* `χ(H)` of `H`: the least `k : ℕ` for which `H` admits a proper
coloring `c : V → Fin k` (`0` if none exists). -/
noncomputable def weakChromaticNumber (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : V → Fin k, H.IsProperColoring c}

/-- Definitional unfolding of `Hypergraph.weakChromaticNumber`. -/
lemma weakChromaticNumber_def (H : Hypergraph V) :
    H.weakChromaticNumber = sInf {k : ℕ | ∃ c : V → Fin k, H.IsProperColoring c} := by
  rfl

/-- If `H` admits a proper `k`-coloring, then `H.weakChromaticNumber ≤ k`. -/
theorem weakChromaticNumber_le {H : Hypergraph V} {k : ℕ}
    (h : ∃ c : V → Fin k, H.IsProperColoring c) : H.weakChromaticNumber ≤ k := by
  rw [weakChromaticNumber_def]; exact Nat.sInf_le h

/-- If `H` admits a finite proper coloring, then `H` admits a proper coloring with
`H.weakChromaticNumber` colors. -/
theorem exists_isProperColoring_weakChromaticNumber {H : Hypergraph V}
    (h : ∃ k : ℕ, ∃ c : V → Fin k, H.IsProperColoring c) :
    ∃ c : V → Fin H.weakChromaticNumber, H.IsProperColoring c := by
  rw [weakChromaticNumber_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ c : V → Fin k, H.IsProperColoring c}) h

/-- Any finitely colorable hypergraph with at least one hyperedge has weak chromatic number
at least `2`. -/
theorem two_le_weakChromaticNumber_of_nonempty_edgeSet {H : Hypergraph V}
    (hE : E(H).Nonempty) (hcol : ∃ k : ℕ, ∃ c : V → Fin k, H.IsProperColoring c) :
    2 ≤ H.weakChromaticNumber := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨c, hc⟩ := exists_isProperColoring_weakChromaticNumber hcol
  obtain ⟨u, -, v, -, huv⟩ := hc e he
  by_contra hlt
  have hle : H.weakChromaticNumber ≤ 1 := by omega
  exact huv (Fin.ext (by omega))

/-- The *Sudoku number* `sn(H)`: minimum `scs(H, c)` over proper `χ(H)`-colorings. -/
noncomputable def sudokuNumber (H : Hypergraph V) : ℕ :=
  H.sudokuNumberK H.weakChromaticNumber

/-- Definitional unfolding of `Hypergraph.sudokuNumber`. -/
lemma sudokuNumber_def (H : Hypergraph V) :
    H.sudokuNumber = H.sudokuNumberK H.weakChromaticNumber := by rfl

/-- Minimum `lcs(H, c)` over proper `χ(H)`-colorings of `H`. -/
noncomputable def minLcs (H : Hypergraph V) : ℕ :=
  H.minLcsK H.weakChromaticNumber

/-- Definitional unfolding of `Hypergraph.minLcs`. -/
lemma minLcs_def (H : Hypergraph V) :
    H.minLcs = H.minLcsK H.weakChromaticNumber := by rfl

/-- Maximum `scs(H, c)` over proper `χ(H)`-colorings of `H`. -/
noncomputable def maxScs (H : Hypergraph V) : ℕ :=
  H.maxScsK H.weakChromaticNumber

/-- Definitional unfolding of `Hypergraph.maxScs`. -/
lemma maxScs_def (H : Hypergraph V) :
    H.maxScs = H.maxScsK H.weakChromaticNumber := by rfl

/-- Maximum `lcs(H, c)` over proper `χ(H)`-colorings of `H`. -/
noncomputable def maxLcs (H : Hypergraph V) : ℕ :=
  H.maxLcsK H.weakChromaticNumber

/-- Definitional unfolding of `Hypergraph.maxLcs`. -/
lemma maxLcs_def (H : Hypergraph V) :
    H.maxLcs = H.maxLcsK H.weakChromaticNumber := by rfl

/-- When `V(H)` is finite, `H.sudokuNumber ≤ H.minLcs`. -/
theorem sudokuNumber_le_minLcs {H : Hypergraph V} (hV : V(H).Finite) :
    H.sudokuNumber ≤ H.minLcs := sudokuNumberK_le_minLcsK hV

/-- When `V(H)` is finite, `H.sudokuNumber ≤ H.maxScs`. -/
theorem sudokuNumber_le_maxScs {H : Hypergraph V} (hV : V(H).Finite) :
    H.sudokuNumber ≤ H.maxScs := sudokuNumberK_le_maxScsK hV

/-- When `V(H)` is finite, `H.minLcs ≤ H.maxLcs`. -/
theorem minLcs_le_maxLcs {H : Hypergraph V} (hV : V(H).Finite) :
    H.minLcs ≤ H.maxLcs := minLcsK_le_maxLcsK hV

/-- When `V(H)` is finite, `H.maxScs ≤ H.maxLcs`. -/
theorem maxScs_le_maxLcs {H : Hypergraph V} (hV : V(H).Finite) :
    H.maxScs ≤ H.maxLcs := maxScsK_le_maxLcsK hV

/-- When `V(H)` is finite, `H.maxLcs ≤ H.order`. -/
theorem maxLcs_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.maxLcs ≤ H.order := maxLcsK_le_order hV

end CriticalSetParameters

section LatinSquareAndSudokuHypergraphs

/-- The *Latin-square hypergraph* on `Fin n × Fin n`, whose hyperedges are the `n` rows
`{p | p.1 = i}` and the `n` columns `{p | p.2 = j}`. -/
def latinSquareHypergraph (n : ℕ) : Hypergraph (Fin n × Fin n) where
  vertexSet := Set.univ
  edgeSet :=
    {e : Set (Fin n × Fin n) |
      (∃ i : Fin n, e = {p | p.1 = i}) ∨ (∃ j : Fin n, e = {p | p.2 = j})}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `latinSquareHypergraph n` is `Set.univ`. -/
@[simp]
theorem latinSquareHypergraph_vertexSet (n : ℕ) :
    V(latinSquareHypergraph n) = Set.univ := by rfl

/-- Membership characterization for the hyperedges of `latinSquareHypergraph n`. -/
@[simp, grind =]
theorem mem_latinSquareHypergraph_edgeSet_iff {n : ℕ} {e : Set (Fin n × Fin n)} :
    e ∈ E(latinSquareHypergraph n) ↔
      (∃ i : Fin n, e = {p | p.1 = i}) ∨ (∃ j : Fin n, e = {p | p.2 = j}) := by rfl

/-- The order of `latinSquareHypergraph n` is `n ^ 2`. -/
theorem latinSquareHypergraph_order (n : ℕ) :
    (latinSquareHypergraph n).order = n ^ 2 := by
  rw [order_def, latinSquareHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, sq]

private theorem ncard_row_eq (n : ℕ) (i : Fin n) :
    ({p : Fin n × Fin n | p.1 = i} : Set (Fin n × Fin n)).ncard = n := by
  have hset : ({p : Fin n × Fin n | p.1 = i} : Set (Fin n × Fin n)) =
      (fun j : Fin n ↦ (i, j)) '' Set.univ := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem ncard_col_eq (n : ℕ) (j : Fin n) :
    ({p : Fin n × Fin n | p.2 = j} : Set (Fin n × Fin n)).ncard = n := by
  have hset : ({p : Fin n × Fin n | p.2 = j} : Set (Fin n × Fin n)) =
      (fun i : Fin n ↦ (i, j)) '' Set.univ := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `latinSquareHypergraph n` is `n`-uniform. -/
theorem isUniform_latinSquareHypergraph (n : ℕ) :
    (latinSquareHypergraph n).IsUniform n := by
  rintro e (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact ⟨Set.toFinite _, ncard_row_eq n i⟩
  · exact ⟨Set.toFinite _, ncard_col_eq n j⟩

/-- The chessboard `2`-coloring `(i, j) ↦ (i + j) mod 2` is proper for
`latinSquareHypergraph n` whenever `n ≥ 2`. -/
theorem isProperColoring_chessboard_latinSquareHypergraph {n : ℕ} (hn : 2 ≤ n) :
    (latinSquareHypergraph n).IsProperColoring
      (fun p : Fin n × Fin n ↦ (⟨(p.1.val + p.2.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) := by
  rintro e (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · refine ⟨(i, ⟨0, by omega⟩), rfl, (i, ⟨1, by omega⟩), rfl, fun h ↦ ?_⟩
    have hval := congrArg Fin.val h; simp only [Nat.add_zero] at hval; omega
  · refine ⟨(⟨0, by omega⟩, j), rfl, (⟨1, by omega⟩, j), rfl, fun h ↦ ?_⟩
    have hval := congrArg Fin.val h; simp only [Nat.zero_add] at hval; omega

/-- For `n ≥ 2`, the weak chromatic number of `latinSquareHypergraph n` equals `2`. -/
theorem weakChromaticNumber_latinSquareHypergraph {n : ℕ} (hn : 2 ≤ n) :
    (latinSquareHypergraph n).weakChromaticNumber = 2 := by
  have hcol2 : ∃ c : Fin n × Fin n → Fin 2, (latinSquareHypergraph n).IsProperColoring c :=
    ⟨_, isProperColoring_chessboard_latinSquareHypergraph hn⟩
  have hE : E(latinSquareHypergraph n).Nonempty :=
    ⟨{p | p.1 = ⟨0, by omega⟩}, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩
  exact le_antisymm (weakChromaticNumber_le hcol2)
    (two_le_weakChromaticNumber_of_nonempty_edgeSet hE ⟨2, hcol2⟩)

/-- The *Sudoku hypergraph* on `Fin (m ^ 2) × Fin (m ^ 2)`, whose hyperedges are the `m ^ 2` rows,
the `m ^ 2` columns, and the `m ^ 2` boxes `{p | p.1.val / m = a.val ∧ p.2.val / m = b.val}`. -/
def sudokuHypergraph (m : ℕ) : Hypergraph (Fin (m ^ 2) × Fin (m ^ 2)) where
  vertexSet := Set.univ
  edgeSet :=
    {e : Set (Fin (m ^ 2) × Fin (m ^ 2)) |
      (∃ i : Fin (m ^ 2), e = {p | p.1 = i}) ∨
      (∃ j : Fin (m ^ 2), e = {p | p.2 = j}) ∨
      (∃ a b : Fin m, e = {p | p.1.val / m = a.val ∧ p.2.val / m = b.val})}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `sudokuHypergraph m` is `Set.univ`. -/
@[simp]
theorem sudokuHypergraph_vertexSet (m : ℕ) :
    V(sudokuHypergraph m) = Set.univ := by rfl

/-- Membership characterization for the hyperedges of `sudokuHypergraph m`. -/
@[simp, grind =]
theorem mem_sudokuHypergraph_edgeSet_iff {m : ℕ} {e : Set (Fin (m ^ 2) × Fin (m ^ 2))} :
    e ∈ E(sudokuHypergraph m) ↔
      (∃ i : Fin (m ^ 2), e = {p | p.1 = i}) ∨
      (∃ j : Fin (m ^ 2), e = {p | p.2 = j}) ∨
      (∃ a b : Fin m, e = {p | p.1.val / m = a.val ∧ p.2.val / m = b.val}) := by rfl

/-- The order of `sudokuHypergraph m` is `m ^ 4`. -/
theorem sudokuHypergraph_order (m : ℕ) :
    (sudokuHypergraph m).order = m ^ 4 := by
  rw [order_def, sudokuHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, ← pow_add]

private lemma mul_add_lt_sq {m : ℕ} (a q : Fin m) : m * a.val + q.val < m ^ 2 := by
  calc
    m * a.val + q.val < m * a.val + m := Nat.add_lt_add_left q.isLt _
    _ = m * (a.val + 1) := (Nat.mul_succ m a.val).symm
    _ ≤ m * m := Nat.mul_le_mul_left m a.isLt
    _ = m ^ 2 := (sq m).symm

private lemma two_le_sq_of_two_le {m : ℕ} (hm : 2 ≤ m) : 2 ≤ m ^ 2 := by
  calc
    2 ≤ m := hm
    _ = m * 1 := (Nat.mul_one m).symm
    _ ≤ m * m := Nat.mul_le_mul_left m (by omega)
    _ = m ^ 2 := (sq m).symm

private theorem ncard_box_eq (m : ℕ) (a b : Fin m) :
    ({p : Fin (m ^ 2) × Fin (m ^ 2) |
      p.1.val / m = a.val ∧ p.2.val / m = b.val} : Set (Fin (m ^ 2) × Fin (m ^ 2))).ncard =
      m ^ 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 ↦ by have := a.isLt; omega)
  let f : Fin m × Fin m → Fin (m ^ 2) × Fin (m ^ 2) := fun q ↦
    (⟨m * a.val + q.1.val, mul_add_lt_sq a q.1⟩, ⟨m * b.val + q.2.val, mul_add_lt_sq b q.2⟩)
  have hf_inj : Function.Injective f := by
    rintro ⟨q₁, q₂⟩ ⟨r₁, r₂⟩ h
    exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg (fun x ↦ x.1.val) h)))
      (Fin.ext (Nat.add_left_cancel (congrArg (fun x ↦ x.2.val) h)))
  have hset : ({p : Fin (m ^ 2) × Fin (m ^ 2) |
      p.1.val / m = a.val ∧ p.2.val / m = b.val} : Set (Fin (m ^ 2) × Fin (m ^ 2))) =
      f '' Set.univ := by
    ext ⟨p₁, p₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨hp₁, hp₂⟩
      refine ⟨(⟨p₁.val % m, Nat.mod_lt _ hm⟩, ⟨p₂.val % m, Nat.mod_lt _ hm⟩),
        Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · dsimp [f]; rw [← hp₁, Nat.div_add_mod]
      · dsimp [f]; rw [← hp₂, Nat.div_add_mod]
    · rintro ⟨⟨q₁, q₂⟩, h⟩
      have h1 : p₁.val = m * a.val + q₁.val := (congrArg (fun x ↦ x.1.val) h).symm
      have h2 : p₂.val = m * b.val + q₂.val := (congrArg (fun x ↦ x.2.val) h).symm
      exact ⟨by rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt q₁.isLt, Nat.add_zero],
        by rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt q₂.isLt, Nat.add_zero]⟩
  rw [hset, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- `sudokuHypergraph m` is `m ^ 2`-uniform. -/
theorem isUniform_sudokuHypergraph (m : ℕ) :
    (sudokuHypergraph m).IsUniform (m ^ 2) := by
  rintro e (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨a, b, rfl⟩)
  · exact ⟨Set.toFinite _, ncard_row_eq (m ^ 2) i⟩
  · exact ⟨Set.toFinite _, ncard_col_eq (m ^ 2) j⟩
  · exact ⟨Set.toFinite _, ncard_box_eq m a b⟩

/-- The chessboard `2`-coloring `(i, j) ↦ (i + j) mod 2` is proper for `sudokuHypergraph m`
whenever `m ≥ 2`. -/
theorem isProperColoring_chessboard_sudokuHypergraph {m : ℕ} (hm : 2 ≤ m) :
    (sudokuHypergraph m).IsProperColoring
      (fun p : Fin (m ^ 2) × Fin (m ^ 2) ↦
        (⟨(p.1.val + p.2.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) := by
  have hm2 : 2 ≤ m ^ 2 := two_le_sq_of_two_le hm
  have hmpos : 0 < m := by omega
  rintro e (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨a, b, rfl⟩)
  · refine ⟨(i, ⟨0, by omega⟩), rfl, (i, ⟨1, by omega⟩), rfl, fun h ↦ ?_⟩
    have hval := congrArg Fin.val h; simp only [Nat.add_zero] at hval; omega
  · refine ⟨(⟨0, by omega⟩, j), rfl, (⟨1, by omega⟩, j), rfl, fun h ↦ ?_⟩
    have hval := congrArg Fin.val h; simp only [Nat.zero_add] at hval; omega
  · let q0 : Fin m := ⟨0, hmpos⟩
    let q1 : Fin m := ⟨1, by omega⟩
    let u : Fin (m ^ 2) × Fin (m ^ 2) :=
      (⟨m * a.val + q0.val, mul_add_lt_sq a q0⟩, ⟨m * b.val + q0.val, mul_add_lt_sq b q0⟩)
    let v : Fin (m ^ 2) × Fin (m ^ 2) :=
      (⟨m * a.val + q0.val, mul_add_lt_sq a q0⟩, ⟨m * b.val + q1.val, mul_add_lt_sq b q1⟩)
    refine ⟨u, ?_, v, ?_, fun h ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, u, q0]
      exact ⟨by rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hmpos, Nat.add_zero],
        by rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hmpos, Nat.add_zero]⟩
    · simp only [Set.mem_ofPred_eq, v, q0, q1]
      exact ⟨by rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hmpos, Nat.add_zero],
        by rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt (show 1 < m by omega), Nat.add_zero]⟩
    · have hval := congrArg Fin.val h; simp only [u, v, q0, q1, Nat.add_zero] at hval; omega

/-- For `m ≥ 2`, the weak chromatic number of `sudokuHypergraph m` equals `2`. -/
theorem weakChromaticNumber_sudokuHypergraph {m : ℕ} (hm : 2 ≤ m) :
    (sudokuHypergraph m).weakChromaticNumber = 2 := by
  have hm2 : 2 ≤ m ^ 2 := two_le_sq_of_two_le hm
  have hcol2 : ∃ c : Fin (m ^ 2) × Fin (m ^ 2) → Fin 2, (sudokuHypergraph m).IsProperColoring c :=
    ⟨_, isProperColoring_chessboard_sudokuHypergraph hm⟩
  have hE : E(sudokuHypergraph m).Nonempty :=
    ⟨{p | p.1 = ⟨0, by omega⟩}, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩
  exact le_antisymm (weakChromaticNumber_le hcol2)
    (two_le_weakChromaticNumber_of_nonempty_edgeSet hE ⟨2, hcol2⟩)

private lemma row_ne_two {c' : Fin 2 × Fin 2 → Fin 2}
    (hc' : (latinSquareHypergraph 2).IsProperColoring c') (i : Fin 2) :
    c' (i, 0) ≠ c' (i, 1) := by
  obtain ⟨⟨u1, u2⟩, hu, ⟨v1, v2⟩, hv, huv⟩ := hc' {p | p.1 = i} (Or.inl ⟨i, rfl⟩)
  simp only [Set.mem_ofPred_eq] at hu hv
  subst hu; subst hv
  fin_cases u2 <;> fin_cases v2
  · exact (huv rfl).elim
  · exact huv
  · exact huv.symm
  · exact (huv rfl).elim

private lemma col_ne_two {c' : Fin 2 × Fin 2 → Fin 2}
    (hc' : (latinSquareHypergraph 2).IsProperColoring c') (j : Fin 2) :
    c' (0, j) ≠ c' (1, j) := by
  obtain ⟨⟨u1, u2⟩, hu, ⟨v1, v2⟩, hv, huv⟩ := hc' {p | p.2 = j} (Or.inr ⟨j, rfl⟩)
  simp only [Set.mem_ofPred_eq] at hu hv
  subst hu; subst hv
  fin_cases u1 <;> fin_cases v1
  · exact (huv rfl).elim
  · exact huv
  · exact huv.symm
  · exact (huv rfl).elim

/-- Concrete witness: the `2 × 2` Latin-square hypergraph has Sudoku number `1`. -/
theorem sudokuNumber_latinSquareHypergraph_two :
    (latinSquareHypergraph 2).sudokuNumber = 1 := by
  rw [sudokuNumber_def, weakChromaticNumber_latinSquareHypergraph (by decide : 2 ≤ 2)]
  apply le_antisymm
  · let c0 : Fin 2 × Fin 2 → Fin 2 :=
      fun p ↦ ⟨(p.1.val + p.2.val) % 2, Nat.mod_lt _ (by decide)⟩
    have hc0 : (latinSquareHypergraph 2).IsProperColoring c0 :=
      isProperColoring_chessboard_latinSquareHypergraph (by decide)
    have hdet : (latinSquareHypergraph 2).IsDeterminingSet c0 {(0, 0)} := by
      rw [isDeterminingSet_iff_of_vertexSet_eq_univ (latinSquareHypergraph_vertexSet 2)]
      refine ⟨hc0, fun c' hc' heq ↦ ?_⟩
      have h00 : c' (0, 0) = 0 := by simpa [c0] using heq (Set.mem_singleton (0, 0))
      have hr0 : c' (0, 0) ≠ c' (0, 1) := row_ne_two hc' 0
      have hc0' : c' (0, 0) ≠ c' (1, 0) := col_ne_two hc' 0
      have hr1 : c' (1, 0) ≠ c' (1, 1) := row_ne_two hc' 1
      have h01 : c' (0, 1) = 1 := by
        rw [h00] at hr0; revert hr0; generalize c' (0, 1) = x; fin_cases x <;> decide
      have h10 : c' (1, 0) = 1 := by
        rw [h00] at hc0'; revert hc0'; generalize c' (1, 0) = x; fin_cases x <;> decide
      have h11 : c' (1, 1) = 0 := by
        rw [h10] at hr1; revert hr1; generalize c' (1, 1) = x; fin_cases x <;> decide
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [c0, h00, h01, h10, h11]
    calc
      (latinSquareHypergraph 2).sudokuNumberK 2 ≤ (latinSquareHypergraph 2).scs c0 :=
        sudokuNumberK_le_scs hc0
      _ ≤ ({(0, 0)} : Set (Fin 2 × Fin 2)).ncard :=
        scs_le_of_isDeterminingSet (Set.toFinite _) hdet
      _ = 1 := Set.ncard_singleton _
  · have hcol2 : ∃ c : Fin 2 × Fin 2 → Fin 2, (latinSquareHypergraph 2).IsProperColoring c :=
      ⟨_, isProperColoring_chessboard_latinSquareHypergraph (by decide)⟩
    obtain ⟨c, hc, hce⟩ := exists_coloring_scs_eq_sudokuNumberK hcol2
    obtain ⟨S, hScrit, hSncard⟩ := exists_isCriticalSet_ncard_eq_scs (Set.toFinite _) hc
    rw [← hce, ← hSncard]
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have hne : c (0, 0) + 1 ≠ c (0, 0) := by
        generalize c (0, 0) = x; fin_cases x <;> decide
      exact not_isDeterminingSet_empty_of_exists_ne (Set.mem_univ (0, 0)) hne
        hScrit.isDeterminingSet
    exact (Set.ncard_pos (Set.toFinite S)).mpr hSne

end LatinSquareAndSudokuHypergraphs

end Hypergraph
