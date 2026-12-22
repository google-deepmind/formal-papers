module

public import PaperLib.Combinatorics.Ramsey.SizeRamsey
public import PaperLib.Combinatorics.Ramsey.StahlMatching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import PaperLib.Combinatorics.Ramsey.DistanceThreeColoring
import PaperLib.Combinatorics.Ramsey.MulticolorSparseRegularity
import PaperLib.Combinatorics.Ramsey.SparseBadSubsets
import PaperLib.Combinatorics.Ramsey.SparseClassEmbedding
import PaperLib.Combinatorics.Ramsey.SparseHostGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Partition-Universal Graphs for Bounded-Degree Graphs

This module develops the multicolor partition-universality predicate
`SimpleGraph.IsPartitionUniversal` for families of simple graphs, establishes its standard-axioms
functoriality and size-Ramsey bridge, proves the exact linear base case for maximum degree at most
`1`, proves hypothesis-sharpness lower bounds and concrete `Fin 3` separation witnesses, and proves
the Kohayakawa–Rödl–Schacht–Szemerédi (2011) partition-universality theorem for bounded-degree
graphs together with its bounded-degree size-Ramsey consequences.

1. **Partition-universality predicate and standard-axioms API**:
   `SimpleGraph.IsPartitionUniversal` (`∀ C : F.EdgeLabeling κ, ∃ i : κ, ∀ H ∈ ℋ,
   H ⊑ C.labelGraph i`), unfolding lemmas (`SimpleGraph.isPartitionUniversal_def`,
   `SimpleGraph.isPartitionUniversal_iff`), target and host monotonicity, host and target
   isomorphism transport, single-color (`[Unique κ]`) characterization, two-color
   edge-Ramsey bridge (`SimpleGraph.IsPartitionUniversal.isEdgeRamsey₂`,
   `SimpleGraph.isPartitionUniversal_fin_two_singleton_iff`), and the size Ramsey upper bound
   `H.sizeRamseyNumber₂ H ≤ F.edgeSet.ncard`.
2. **Base case (`Δ = 1`), unbounded-degree sharpness, and `Fin 3` witnesses (Lean with standard
   axioms)**:
   - `SimpleGraph.exists_isPartitionUniversal_maxDegree_le_one`: every `n`-vertex family of graphs
     with degree at most `1` admits an `r`-partition-universal host graph (`1 ≤ r`) with at most
     `r * (n / 2)` edges, constructed from a matching of `r * (n / 2)` disjoint edges and isolated
     vertices.
   - `SimpleGraph.not_exists_sizeRamseyNumber₂_polylog_without_degree_bound` and
     `SimpleGraph.not_exists_isPartitionUniversal_without_degree_bound`: Chvátal's clique theorem
     and Erdős's exponential diagonal lower bound refute any `O(n ^ (2 - 1 / Δ) * (log n) ^ (1 /
     Δ))` bound without a degree hypothesis.
   - `SimpleGraph.isPartitionUniversal_top_fin_three_top_fin_two` and
     `SimpleGraph.not_isPartitionUniversal_bot_fin_three_top_fin_two`: positive and negative
     witnesses on `Fin 3`.
3. **Kohayakawa–Rödl–Schacht–Szemerédi (2011) partition-universality theorem and corollaries**:
   - `SimpleGraph.exists_isPartitionUniversal_maxDegree_le`: for `2 ≤ Δ` and `2 ≤ r`, existence of
     `C > 0` such that every `n : ℕ` admits an `r`-partition-universal graph `F : SimpleGraph
     (Fin N)` for all `n`-vertex graphs of maximum degree at most `Δ` with at most
     `C * n ^ (2 - 1 / Δ) * (Real.log n) ^ (1 / Δ)` edges.
   - `SimpleGraph.exists_isPartitionUniversal_maxDegree_le_of_one_le`,
     `SimpleGraph.sizeRamseyNumber₂_le_of_forall_degree_le`, and
     `SimpleGraph.sizeRamseyNumber₂_le_of_maxDegree_le`: extension to `1 ≤ r` and Beck-type
     bounded-degree size-Ramsey upper bounds.

## Main declarations

- `SimpleGraph.IsPartitionUniversal`, `SimpleGraph.isPartitionUniversal_def`,
  `SimpleGraph.isPartitionUniversal_iff`, `SimpleGraph.IsPartitionUniversal.mono_target`,
  `SimpleGraph.IsContained.isPartitionUniversal`, `SimpleGraph.IsPartitionUniversal.of_iso_host`,
  `SimpleGraph.Iso.isPartitionUniversal_iff`,
  `SimpleGraph.IsPartitionUniversal.mono_target_isContained`,
  `SimpleGraph.isPartitionUniversal_equiv_target_iff`,
  `SimpleGraph.IsPartitionUniversal.isEdgeRamsey`,
  `SimpleGraph.IsPartitionUniversal.isEdgeRamsey₂`,
  `SimpleGraph.isPartitionUniversal_fin_two_singleton_iff`,
  `SimpleGraph.sizeRamseyNumber₂_le_of_isPartitionUniversal`.
- `SimpleGraph.exists_isPartitionUniversal_maxDegree_le_one`,
  `SimpleGraph.exists_top_sizeRamseyNumber₂_gt_polylog`,
  `SimpleGraph.not_exists_sizeRamseyNumber₂_polylog_without_degree_bound`,
  `SimpleGraph.not_exists_isPartitionUniversal_without_degree_bound`,
  `SimpleGraph.isPartitionUniversal_top_fin_three_top_fin_two`,
  `SimpleGraph.not_isPartitionUniversal_bot_fin_three_top_fin_two`,
  `SimpleGraph.exists_nontrivial_isPartitionUniversal_separation`.
- `SimpleGraph.exists_isPartitionUniversal_maxDegree_le`.
- `SimpleGraph.exists_isPartitionUniversal_maxDegree_le_of_one_le`,
  `SimpleGraph.sizeRamseyNumber₂_le_of_forall_degree_le`,
  `SimpleGraph.sizeRamseyNumber₂_le_of_maxDegree_le`.

## References

* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*, arXiv:2604.16012 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Partition Universality Predicate and Standard-Axioms API -/

section DefsAndAPI

variable {V V' W W' : Type*}

/-- A simple graph `F` on `V` is `κ`-partition-universal for a target family `ℋ` of simple graphs
on `W` if every `κ`-edge-labeling `C : F.EdgeLabeling κ` admits a color `i : κ` whose
monochromatic subgraph `C.labelGraph i` contains a copy of every `H ∈ ℋ`. -/
def IsPartitionUniversal (F : SimpleGraph V) (κ : Type*) (ℋ : Set (SimpleGraph W)) : Prop :=
  ∀ C : F.EdgeLabeling κ, ∃ i : κ, ∀ H ∈ ℋ, H ⊑ C.labelGraph i

/-- Definitional unfolding of `SimpleGraph.IsPartitionUniversal`. -/
lemma isPartitionUniversal_def (F : SimpleGraph V) (κ : Type*) (ℋ : Set (SimpleGraph W)) :
    F.IsPartitionUniversal κ ℋ =
      (∀ C : F.EdgeLabeling κ, ∃ i : κ, ∀ H ∈ ℋ, H ⊑ C.labelGraph i) := by
  rfl

/-- Characterization of `SimpleGraph.IsPartitionUniversal` via monochromatic copies of all
members of `ℋ`. -/
@[simp, grind =]
lemma isPartitionUniversal_iff {F : SimpleGraph V} {κ : Type*} {ℋ : Set (SimpleGraph W)} :
    F.IsPartitionUniversal κ ℋ ↔
      ∀ C : F.EdgeLabeling κ, ∃ i : κ, ∀ H ∈ ℋ, H ⊑ C.labelGraph i := by
  rfl

/-- Downward monotonicity of `SimpleGraph.IsPartitionUniversal` in the target graph family `ℋ`. -/
theorem IsPartitionUniversal.mono_target {F : SimpleGraph V} {κ : Type*}
    {ℋ ℋ' : Set (SimpleGraph W)} (h : F.IsPartitionUniversal κ ℋ) (hsub : ℋ' ⊆ ℋ) :
    F.IsPartitionUniversal κ ℋ' := by
  rw [isPartitionUniversal_iff] at h ⊢
  intro C
  obtain ⟨i, hi⟩ := h C
  exact ⟨i, fun H hH ↦ hi H (hsub hH)⟩

/-- Upward monotonicity of `SimpleGraph.IsPartitionUniversal` in the host graph under `F ⊑ F'`. -/
theorem IsContained.isPartitionUniversal {F : SimpleGraph V} {F' : SimpleGraph V'}
    {κ : Type*} {ℋ : Set (SimpleGraph W)}
    (hFF' : F ⊑ F') (h : F.IsPartitionUniversal κ ℋ) :
    F'.IsPartitionUniversal κ ℋ := by
  obtain ⟨g⟩ := hFF'
  rw [isPartitionUniversal_iff] at h ⊢
  intro C
  obtain ⟨i, hi⟩ := h (C.pullback g.toHom)
  exact ⟨i, fun H hH ↦ (hi H hH).trans (g.isContained_labelGraph_pullback C i)⟩

/-- Transport of `SimpleGraph.IsPartitionUniversal` along a host graph isomorphism `e : F ≃g F'`. -/
theorem IsPartitionUniversal.of_iso_host {F : SimpleGraph V} {F' : SimpleGraph V'}
    {κ : Type*} {ℋ : Set (SimpleGraph W)}
    (h : F.IsPartitionUniversal κ ℋ) (e : F ≃g F') :
    F'.IsPartitionUniversal κ ℋ :=
  e.isContained.isPartitionUniversal h

/-- Invariance of `SimpleGraph.IsPartitionUniversal` under host graph isomorphism. -/
theorem Iso.isPartitionUniversal_iff {F : SimpleGraph V} {F' : SimpleGraph V'}
    {κ : Type*} {ℋ : Set (SimpleGraph W)} (e : F ≃g F') :
    F.IsPartitionUniversal κ ℋ ↔ F'.IsPartitionUniversal κ ℋ :=
  ⟨fun h ↦ h.of_iso_host e, fun h ↦ h.of_iso_host e.symm⟩

/-- Containment transport of `SimpleGraph.IsPartitionUniversal` across target families. -/
theorem IsPartitionUniversal.mono_target_isContained {F : SimpleGraph V} {κ : Type*}
    {ℋ : Set (SimpleGraph W)} {ℋ' : Set (SimpleGraph W')}
    (h : F.IsPartitionUniversal κ ℋ) (hsub : ∀ H' ∈ ℋ', ∃ H ∈ ℋ, H' ⊑ H) :
    F.IsPartitionUniversal κ ℋ' := by
  rw [isPartitionUniversal_iff] at h ⊢
  intro C
  obtain ⟨i, hi⟩ := h C
  exact ⟨i, fun H' hH' ↦ let ⟨H, hH, hle⟩ := hsub H' hH'; hle.trans (hi H hH)⟩

/-- Invariance of `SimpleGraph.IsPartitionUniversal` under relabeling target vertex types along an
equivalence `e : W' ≃ W`. -/
theorem isPartitionUniversal_equiv_target_iff {F : SimpleGraph V} {κ : Type*}
    (e : W' ≃ W) (ℋ : Set (SimpleGraph W)) :
    F.IsPartitionUniversal κ {H' : SimpleGraph W' | H'.comap e.symm ∈ ℋ} ↔
      F.IsPartitionUniversal κ ℋ := by
  constructor
  · intro h
    refine h.mono_target_isContained fun H hH ↦ ⟨H.comap e, ?_, ?_⟩
    · have hcomap : (H.comap e).comap e.symm = H := by
        ext u v
        simp
      change (H.comap e).comap e.symm ∈ ℋ
      rwa [hcomap]
    · exact ⟨⟨⟨e.symm, fun hadj ↦ by simpa using hadj⟩, e.symm.injective⟩⟩
  · intro h
    refine h.mono_target_isContained fun H' hH' ↦ ⟨H'.comap e.symm, hH', ?_⟩
    exact ⟨⟨⟨e, fun hadj ↦ by simpa using hadj⟩, e.injective⟩⟩

/-- For a nonempty color palette `κ`, `κ`-partition-universality of `F` for `ℋ` implies that `F`
itself contains a copy of every `H ∈ ℋ`. -/
theorem IsPartitionUniversal.isContained_of_nonempty {F : SimpleGraph V} {κ : Type*} [Nonempty κ]
    {ℋ : Set (SimpleGraph W)} (h : F.IsPartitionUniversal κ ℋ) {H : SimpleGraph W}
    (hH : H ∈ ℋ) : H ⊑ F := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  obtain ⟨i, hi⟩ := isPartitionUniversal_iff.mp h (fun _ ↦ i₀)
  exact (hi H hH).mono_right (EdgeLabeling.labelGraph_le _)

/-- Over a singleton color palette `[Unique κ]`, `κ`-partition-universality of `F` for `ℋ` holds if
and only if every `H ∈ ℋ` is contained in `F`. -/
theorem isPartitionUniversal_unique_iff {F : SimpleGraph V} {κ : Type*} [Unique κ]
    {ℋ : Set (SimpleGraph W)} :
    F.IsPartitionUniversal κ ℋ ↔ ∀ H ∈ ℋ, H ⊑ F := by
  refine ⟨fun h _ hH ↦ h.isContained_of_nonempty hH, fun h ↦ ?_⟩
  rw [isPartitionUniversal_iff]
  intro C
  refine ⟨default, fun H hH ↦ (h H hH).mono_right fun {u v} huv ↦ ?_⟩
  exact (EdgeLabeling.labelGraph_adj u v).mpr ⟨huv, Subsingleton.elim _ _⟩

/-- Transfer from any nonempty palette `κ'` to a singleton palette `κ` (`[Unique κ]`). -/
theorem IsPartitionUniversal.of_unique_of_nonempty {F : SimpleGraph V} {κ κ' : Type*}
    [Unique κ] [Nonempty κ'] {ℋ : Set (SimpleGraph W)}
    (h : F.IsPartitionUniversal κ' ℋ) : F.IsPartitionUniversal κ ℋ :=
  isPartitionUniversal_unique_iff.mpr fun _ hH ↦ h.isContained_of_nonempty hH

/-- A host graph that is `κ`-partition-universal for the singleton `{H}` satisfies the multicolor
diagonal edge-Ramsey property `IsEdgeRamsey (fun _ : κ ↦ H)`. -/
theorem IsPartitionUniversal.isEdgeRamsey {F : SimpleGraph V} {κ : Type*} {H : SimpleGraph W}
    (h : F.IsPartitionUniversal κ {H}) : F.IsEdgeRamsey (fun _ : κ ↦ H) := by
  rw [isEdgeRamsey_iff]
  intro C
  obtain ⟨i, hi⟩ := isPartitionUniversal_iff.mp h C
  exact ⟨i, hi H rfl⟩

/-- Two-color partition universality for the singleton `{H}` yields `IsEdgeRamsey₂ H H`. -/
theorem IsPartitionUniversal.isEdgeRamsey₂ {F : SimpleGraph V} {H : SimpleGraph W}
    (h : F.IsPartitionUniversal (Fin 2) {H}) : F.IsEdgeRamsey₂ H H := by
  rw [isEdgeRamsey₂_iff]
  intro C
  obtain ⟨i, hi⟩ := isPartitionUniversal_iff.mp h C
  have hH := hi H rfl
  fin_cases i
  exacts [Or.inl hH, Or.inr hH]

/-- Two-color partition universality for `{H}` is equivalent to `IsEdgeRamsey₂ H H`. -/
theorem isPartitionUniversal_fin_two_singleton_iff {F : SimpleGraph V} {H : SimpleGraph W} :
    F.IsPartitionUniversal (Fin 2) {H} ↔ F.IsEdgeRamsey₂ H H := by
  refine ⟨IsPartitionUniversal.isEdgeRamsey₂, fun h ↦ ?_⟩
  rw [isPartitionUniversal_iff]
  intro C
  rcases isEdgeRamsey₂_iff.mp h C with h₀ | h₁
  · exact ⟨0, fun H' hH' ↦ by rcases hH' with rfl; exact h₀⟩
  · exact ⟨1, fun H' hH' ↦ by rcases hH' with rfl; exact h₁⟩

/-- Any finite two-color partition-universal host graph `F` for `ℋ` bounds the diagonal size Ramsey
number of every `H ∈ ℋ` by `F.edgeSet.ncard`. -/
theorem sizeRamseyNumber₂_le_of_isPartitionUniversal [Finite V] {F : SimpleGraph V}
    {ℋ : Set (SimpleGraph W)} {H : SimpleGraph W}
    (hF : F.IsPartitionUniversal (Fin 2) ℋ) (hH : H ∈ ℋ) :
    H.sizeRamseyNumber₂ H ≤ F.edgeSet.ncard :=
  sizeRamseyNumber₂_le_ncard_edgeSet
    ((hF.mono_target (Set.singleton_subset_iff.mpr hH)).isEdgeRamsey₂)

end DefsAndAPI

/-! ### 2. Base Case (Δ = 1), Unbounded-Degree Sharpness, and Fin 3 Witnesses -/

section BaseCaseAndSharpness

private def matchingHost (r n : ℕ) : SimpleGraph (Fin (max n (2 * (r * (n / 2))))) where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2 ∧
    u.val < 2 * (r * (n / 2)) ∧ v.val < 2 * (r * (n / 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelMatchingHostAdj (r n : ℕ) :
    DecidableRel (matchingHost r n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val / 2 = v.val / 2 ∧
    u.val < 2 * (r * (n / 2)) ∧ v.val < 2 * (r * (n / 2))))

private lemma card_edgeFinset_matchingHost (r n : ℕ) :
    #(matchingHost r n).edgeFinset = r * (n / 2) := by
  set m := r * (n / 2)
  have hbij : #(Finset.univ : Finset (Fin m)) = #(matchingHost r n).edgeFinset := by
    refine Finset.card_bij
      (fun (j : Fin m) _ ↦ s(⟨2 * j.val, by have := j.isLt; omega⟩,
        ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) ?_ ?_ ?_
    · intro j _
      rw [mem_edgeFinset, mem_edgeSet]
      have hj := j.isLt
      exact ⟨fun h ↦ by simp only [Fin.mk.injEq] at h; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega⟩
    · intro i _ j _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp only [Fin.mk.injEq] at h1; exact Fin.ext (by omega)
      · simp only [Fin.mk.injEq] at h1; omega
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rcases he with ⟨huv_ne, hdiv, hu, hv⟩
      have huv : u.val ≠ v.val := fun h ↦ huv_ne (Fin.ext h)
      refine ⟨⟨u.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [Sym2.eq_iff]
      by_cases hmod : u.val % 2 = 0
      · exact Or.inl ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
      · exact Or.inr ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

private lemma isContained_of_forall_ncard_neighborSet_le_one {n N : ℕ}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph (Fin N)} (hle : n ≤ N)
    (hH : ∀ v, (H.neighborSet v).ncard ≤ 1)
    (hG : cliqueUnion (fun _ : Fin (n / 2) ↦ 2) ⊑ G) : H ⊑ G := by
  classical
  have hdeg : ∀ v, H.degree v ≤ 1 := fun v ↦ by simpa [ncard_neighborSet] using hH v
  set l := #H.edgeFinset
  have hl_le : l ≤ n / 2 := by
    have hsum : 2 * l = ∑ v : Fin n, H.degree v := H.sum_degrees_eq_twice_card_edges.symm
    have hsum_le : ∑ v : Fin n, H.degree v ≤ n := by
      calc ∑ v : Fin n, H.degree v ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = n := by simp
    omega
  obtain ⟨a, b, ha_inj, hb_inj, hab_disj, hab_adj⟩ := cliqueUnion_two_isContained_iff.mp hG
  let e : Fin l ≃ H.edgeFinset := (Finset.equivFin H.edgeFinset).symm
  have hedge_pair : ∀ t : Fin l, ∃ p : Fin n × Fin n, p.1 < p.2 ∧ (e t).val = s(p.1, p.2) := by
    intro t
    suffices h : ∀ z : Sym2 (Fin n), z ∈ H.edgeSet →
        ∃ p : Fin n × Fin n, p.1 < p.2 ∧ z = s(p.1, p.2) from
      h (e t).val (mem_edgeFinset.mp (e t).property)
    intro z hz
    induction z using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at hz
    have hxy : x ≠ y := H.ne_of_adj hz
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨(x, y), hlt, rfl⟩
    · exact ⟨(y, x), hgt, Sym2.eq_swap⟩
  let u : Fin l → Fin n := fun t ↦ (hedge_pair t).choose.1
  let v : Fin l → Fin n := fun t ↦ (hedge_pair t).choose.2
  have huv_lt : ∀ t, u t < v t := fun t ↦ (hedge_pair t).choose_spec.1
  have huv_eq : ∀ t, (e t).val = s(u t, v t) := fun t ↦ (hedge_pair t).choose_spec.2
  have huv_adj : ∀ t, H.Adj (u t) (v t) := fun t ↦ by
    rw [← mem_edgeSet, ← huv_eq t]
    exact mem_edgeFinset.mp (e t).property
  have huv_unique_edge : ∀ {t₁ t₂ : Fin l} {w : Fin n},
      (w = u t₁ ∨ w = v t₁) → (w = u t₂ ∨ w = v t₂) → t₁ = t₂ := by
    intro t₁ t₂ w hw₁ hw₂
    have hadj_other : ∀ {t : Fin l} {z : Fin n}, z = u t ∨ z = v t →
        ∃ z' ∈ H.neighborFinset z, (e t).val = s(z, z') := fun {t z} hz ↦ by
      rcases hz with rfl | rfl
      · exact ⟨v t, (mem_neighborFinset H _ _).mpr (huv_adj t), huv_eq t⟩
      · exact ⟨u t, (mem_neighborFinset H _ _).mpr (huv_adj t).symm,
          (huv_eq t).trans Sym2.eq_swap⟩
    obtain ⟨z₁, hz₁, he₁⟩ := hadj_other hw₁
    obtain ⟨z₂, hz₂, he₂⟩ := hadj_other hw₂
    have hle1 : #(H.neighborFinset w) ≤ 1 := by
      rw [card_neighborFinset_eq_degree]; exact hdeg w
    have hz_eq : z₁ = z₂ := Finset.card_le_one.mp hle1 z₁ hz₁ z₂ hz₂
    apply e.injective
    apply Subtype.ext
    rw [he₁, he₂, hz_eq]
  have hu_inj : Function.Injective u := fun t₁ t₂ h ↦
    huv_unique_edge (Or.inl rfl) (Or.inl h)
  have hv_inj : Function.Injective v := fun t₁ t₂ h ↦
    huv_unique_edge (Or.inr rfl) (Or.inr h)
  have huv_disj : ∀ t₁ t₂, u t₁ ≠ v t₂ := fun t₁ t₂ h ↦ by
    have h12 : t₁ = t₂ := huv_unique_edge (Or.inl rfl) (Or.inr h)
    subst h12
    exact (huv_lt t₁).ne h
  let embM : Fin l ⊕ Fin l ↪ Fin n :=
    ⟨Sum.elim u v, by
      rintro (t₁ | t₁) (t₂ | t₂) hEq
      · exact congrArg Sum.inl (hu_inj hEq)
      · exact absurd hEq (huv_disj t₁ t₂)
      · exact absurd hEq.symm (huv_disj t₂ t₁)
      · exact congrArg Sum.inr (hv_inj hEq)⟩
  let MH : Finset (Fin n) := Finset.univ.map embM
  have hMH_card : #MH = 2 * l := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  let ι : Fin l → Fin (n / 2) := Fin.castLE hl_le
  have hι_inj : Function.Injective ι := Fin.castLE_injective hl_le
  let embG : Fin l ⊕ Fin l ↪ Fin N :=
    ⟨Sum.elim (a ∘ ι) (b ∘ ι), by
      rintro (t₁ | t₁) (t₂ | t₂) hEq
      · exact congrArg Sum.inl (hι_inj (ha_inj hEq))
      · exact absurd hEq (hab_disj (ι t₁) (ι t₂))
      · exact absurd hEq.symm (hab_disj (ι t₂) (ι t₁))
      · exact congrArg Sum.inr (hι_inj (hb_inj hEq))⟩
  let MG : Finset (Fin N) := Finset.univ.map embG
  have hMG_card : #MG = 2 * l := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  have hcompl_card : Fintype.card {x : Fin n // x ∉ MH} ≤ Fintype.card {y : Fin N // y ∉ MG} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, hMH_card, hMG_card]
    omega
  obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le hcompl_card
  have hMH_mem : ∀ x : Fin n, x ∈ MH ↔ ∃ p : Fin l ⊕ Fin l, embM p = x := fun x ↦ by
    simp [MH]
  let φ : Fin n → Fin N := fun x ↦
    if hx : x ∈ MH then embG ((hMH_mem x).mp hx).choose else (ψ ⟨x, hx⟩).val
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_cases hx : x ∈ MH <;> by_cases hy : y ∈ MH
    · simp only [φ, hx, hy, ↓reduceDIte] at hxy
      have hp := embG.injective hxy
      have hpx := ((hMH_mem x).mp hx).choose_spec
      have hpy := ((hMH_mem y).mp hy).choose_spec
      rw [← hpx, ← hpy, hp]
    · simp only [φ, hx, hy, ↓reduceDIte] at hxy
      have hmem : (ψ ⟨y, hy⟩).val ∈ MG := by
        rw [← hxy]
        exact Finset.mem_map_of_mem embG (Finset.mem_univ _)
      exact absurd hmem (ψ ⟨y, hy⟩).property
    · simp only [φ, hx, hy, ↓reduceDIte] at hxy
      have hmem : (ψ ⟨x, hx⟩).val ∈ MG := by
        rw [hxy]
        exact Finset.mem_map_of_mem embG (Finset.mem_univ _)
      exact absurd hmem (ψ ⟨x, hx⟩).property
    · simp only [φ, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (ψ.injective (Subtype.ext hxy))
  have hφ_embM : ∀ p : Fin l ⊕ Fin l, φ (embM p) = embG p := fun p ↦ by
    have hmem : embM p ∈ MH := (hMH_mem (embM p)).mpr ⟨p, rfl⟩
    simp only [φ, hmem, ↓reduceDIte]
    have hch := ((hMH_mem (embM p)).mp hmem).choose_spec
    exact congrArg embG (embM.injective hch)
  refine ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩⟩
  have he_mem : s(x, y) ∈ H.edgeFinset := mem_edgeFinset.mpr hxy
  obtain ⟨t, ht⟩ := e.surjective ⟨s(x, y), he_mem⟩
  have hpair : s(x, y) = s(u t, v t) := (congrArg Subtype.val ht).symm.trans (huv_eq t)
  rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : φ (u t) = a (ι t) := hφ_embM (.inl t)
    have h2 : φ (v t) = b (ι t) := hφ_embM (.inr t)
    rw [h1, h2]
    exact hab_adj (ι t)
  · have h1 : φ (v t) = b (ι t) := hφ_embM (.inr t)
    have h2 : φ (u t) = a (ι t) := hφ_embM (.inl t)
    rw [h1, h2]
    exact (hab_adj (ι t)).symm

/-- **Base case (`Δ = 1`) under standard Lean axioms.** For every `r ≥ 1` and `n : ℕ`, there
exist `N : ℕ` and a host graph `F : SimpleGraph (Fin N)` that is `r`-partition-universal for all
simple graphs on `Fin n` with every vertex degree at most `1`, and satisfies
`F.edgeSet.ncard ≤ r * (n / 2)`. -/
theorem exists_isPartitionUniversal_maxDegree_le_one {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsPartitionUniversal (Fin r)
        {H : SimpleGraph (Fin n) | ∀ v, (H.neighborSet v).ncard ≤ 1} ∧
      F.edgeSet.ncard ≤ r * (n / 2) := by
  let F := matchingHost r n
  refine ⟨max n (2 * (r * (n / 2))), F, ?_, ?_⟩
  · rw [isPartitionUniversal_iff]
    intro C
    by_cases hk : n / 2 = 0
    · refine ⟨⟨0, hr⟩, fun H _ ↦ ?_⟩
      have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
      refine ⟨⟨⟨Fin.castLE (le_max_left n _), fun {x y} hxy ↦ ?_⟩,
        Fin.castLE_injective (le_max_left n _)⟩⟩
      exact absurd (Subsingleton.elim x y) hxy.ne
    · have hk1 : 1 ≤ n / 2 := Nat.one_le_iff_ne_zero.mpr hk
      have hsum_edges : ∑ i : Fin r, #(C.labelGraph i).edgeFinset = #F.edgeFinset := by
        let colorOf : F.edgeFinset → Fin r := fun e ↦ C ⟨e.val, mem_edgeFinset.mp e.property⟩
        have hfib : ∀ i : Fin r,
            #(F.edgeFinset.attach.filter fun e ↦ colorOf e = i) =
              #(C.labelGraph i).edgeFinset := fun i ↦ by
          refine Finset.card_bij (fun e _ ↦ e.val) ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_filter] at he
            induction e1 : e.val using Sym2.ind with | _ x y =>
            have hmemF : s(x, y) ∈ F.edgeSet := mem_edgeFinset.mp (e1 ▸ e.property)
            rw [mem_edgeFinset, mem_edgeSet, EdgeLabeling.labelGraph_adj]
            refine ⟨hmemF, ?_⟩
            have hc : C ⟨e.val, mem_edgeFinset.mp e.property⟩ = i := he.2
            have hCeq : C ⟨s(x, y), hmemF⟩ = C ⟨e.val, mem_edgeFinset.mp e.property⟩ := by
              congr 1; exact Subtype.ext e1.symm
            exact hCeq.trans hc
          · intro e₁ _ e₂ _ heq
            exact Subtype.ext heq
          · intro e he
            induction e using Sym2.ind with | _ x y =>
            rw [mem_edgeFinset, mem_edgeSet, EdgeLabeling.labelGraph_adj] at he
            obtain ⟨hF, hC⟩ := he
            refine ⟨⟨s(x, y), mem_edgeFinset.mpr hF⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_attach, true_and, colorOf]
            exact hC
        calc ∑ i : Fin r, #(C.labelGraph i).edgeFinset
            = ∑ i : Fin r, #(F.edgeFinset.attach.filter fun e ↦ colorOf e = i) :=
              Finset.sum_congr rfl fun i _ ↦ (hfib i).symm
          _ = #F.edgeFinset.attach :=
              (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
          _ = #F.edgeFinset := Finset.card_attach
      have hlt_sum : ∑ _ : Fin r, (n / 2 - 1) < ∑ i : Fin r, #(C.labelGraph i).edgeFinset := by
        rw [hsum_edges, card_edgeFinset_matchingHost]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have h1 : r * (n / 2 - 1) + r = r * (n / 2) := by
          calc r * (n / 2 - 1) + r = r * (n / 2 - 1 + 1) := by ring
            _ = r * (n / 2) := by congr 1; omega
        omega
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hlt_sum
      set m := r * (n / 2)
      let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
        (C.labelGraph i).Adj ⟨2 * j.val, by have := j.isLt; omega⟩
          ⟨2 * j.val + 1, by have := j.isLt; omega⟩
      have hJ_card : #J = #(C.labelGraph i).edgeFinset := by
        refine Finset.card_bij
          (fun j _ ↦ s(⟨2 * j.val, by have := j.isLt; omega⟩,
            ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact mem_edgeFinset.mpr hj.2
        · intro j₁ _ j₂ _ heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · simp only [Fin.mk.injEq] at h1; exact Fin.ext (by omega)
          · simp only [Fin.mk.injEq] at h1; omega
        · intro e he
          induction e using Sym2.ind with | _ u v =>
          have hCadj : (C.labelGraph i).Adj u v := mem_edgeFinset.mp he
          have hFadj : (matchingHost r n).Adj u v := C.labelGraph_le hCadj
          rcases hFadj with ⟨huv_ne, hdiv, hu, hv⟩
          have huv : u.val ≠ v.val := fun h ↦ huv_ne (Fin.ext h)
          refine ⟨⟨u.val / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · by_cases hmod : u.val % 2 = 0
            · have hu' : (⟨2 * (u.val / 2), by omega⟩ : Fin (max n (2 * m))) = u :=
                Fin.ext (by dsimp only; omega)
              have hv' : (⟨2 * (u.val / 2) + 1, by omega⟩ : Fin (max n (2 * m))) = v :=
                Fin.ext (by dsimp only; omega)
              rwa [hu', hv']
            · have hv' : (⟨2 * (u.val / 2), by omega⟩ : Fin (max n (2 * m))) = v :=
                Fin.ext (by dsimp only; omega)
              have hu' : (⟨2 * (u.val / 2) + 1, by omega⟩ : Fin (max n (2 * m))) = u :=
                Fin.ext (by dsimp only; omega)
              rw [hv', hu']
              exact hCadj.symm
          · rw [Sym2.eq_iff]
            by_cases hmod : u.val % 2 = 0
            · exact Or.inl ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
            · exact Or.inr ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
      have hcard_le : n / 2 ≤ #J := by omega
      let embJ : Fin (n / 2) ↪ Fin m :=
        ⟨fun t ↦ ((Finset.equivFin J).symm (Fin.castLE hcard_le t)).val, fun t₁ t₂ h ↦ by
          exact Fin.castLE_injective hcard_le
            ((Finset.equivFin J).symm.injective (Subtype.ext h))⟩
      have hmatch : cliqueUnion (fun _ : Fin (n / 2) ↦ 2) ⊑ C.labelGraph i := by
        refine cliqueUnion_two_isContained_iff.mpr
          ⟨fun t ↦ ⟨2 * (embJ t).val, by have := (embJ t).isLt; omega⟩,
           fun t ↦ ⟨2 * (embJ t).val + 1, by have := (embJ t).isLt; omega⟩,
           ?_, ?_, ?_, ?_⟩
        · intro t₁ t₂ hEq
          simp only [Fin.mk.injEq] at hEq
          exact embJ.injective (Fin.ext (by omega))
        · intro t₁ t₂ hEq
          simp only [Fin.mk.injEq] at hEq
          exact embJ.injective (Fin.ext (by omega))
        · intro t₁ t₂ hEq
          simp only [Fin.mk.injEq] at hEq
          omega
        · intro t
          have hj : ((Finset.equivFin J).symm (Fin.castLE hcard_le t)).val ∈ J :=
            ((Finset.equivFin J).symm (Fin.castLE hcard_le t)).property
          exact (Finset.mem_filter.mp hj).2
      refine ⟨i, fun H hH ↦ ?_⟩
      exact isContained_of_forall_ncard_neighborSet_le_one (le_max_left n _) hH hmatch
  · rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_matchingHost]

private lemma cube_lt_two_pow_of_ten_le {t : ℕ} (ht : 10 ≤ t) : t ^ 3 < 2 ^ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => decide
  | succ d ih =>
    have hpoly : (10 + (d + 1)) ^ 3 =
        (10 + d) ^ 3 + 3 * (10 + d) ^ 2 + 3 * (10 + d) + 1 := by ring
    have h1 : 3 * (10 + d) ^ 2 + 3 * (10 + d) + 1 ≤ 7 * (10 + d) ^ 2 := by nlinarith
    have h2 : 7 * (10 + d) ^ 2 ≤ (10 + d) * (10 + d) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep : (10 + (d + 1)) ^ 3 ≤ 2 * (10 + d) ^ 3 := by
      have h3 : (10 + d) * (10 + d) ^ 2 = (10 + d) ^ 3 := by ring
      omega
    calc (10 + (d + 1)) ^ 3 ≤ 2 * (10 + d) ^ 3 := hstep
      _ < 2 * 2 ^ (10 + d) := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide)
      _ = 2 ^ (10 + (d + 1)) := by ring

private lemma two_pow_two_mul_sub_two_le_choose_two {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k - 2) ≤ (2 ^ k).choose 2 := by
  have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hsub : 2 ^ (k - 1) ≤ 2 ^ k - 1 := by omega
  have hexp : 2 * 2 ^ (2 * k - 2) = 2 ^ k * 2 ^ (k - 1) := by
    rw [← pow_succ', h1, mul_assoc, ← pow_add, ← pow_succ']
    congr 1; omega
  have hmul : 2 * 2 ^ (2 * k - 2) ≤ 2 * (2 ^ k).choose 2 := by
    obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (2 ^ k)
    have hch : 2 * (2 ^ k).choose 2 = 2 ^ k * (2 ^ k - 1) := by
      rw [Nat.choose_two_right]; omega
    rw [hexp, hch]
    exact Nat.mul_le_mul_left _ hsub
  omega

/-- **Unbounded-degree sharpness witness for size Ramsey numbers.** For every `Δ ≥ 2` and `C > 0`,
there exists `n : ℕ` (with `2 ≤ n` and `H = (⊤ : SimpleGraph (Fin n))`) such that
`C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ))` is strictly less
than `(H.sizeRamseyNumber₂ H : ℝ)`. -/
theorem exists_top_sizeRamseyNumber₂_gt_polylog {Δ : ℕ} (hΔ : 2 ≤ Δ) {C : ℝ} (hC : 0 < C) :
    ∃ n : ℕ, 2 ≤ n ∧
      C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) <
        ((⊤ : SimpleGraph (Fin n)).sizeRamseyNumber₂ (⊤ : SimpleGraph (Fin n)) : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * C)
  set k := M + 10
  have hk10 : 10 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  set n := 2 * k
  refine ⟨n, by omega, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hexp_pos : (0 : ℝ) ≤ 1 / (Δ : ℝ) := by positivity
  have hpow_log : (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) ≤ (n : ℝ) ^ (1 / (Δ : ℝ)) :=
    Real.rpow_le_rpow hlog_nn hlog_le hexp_pos
  have hpoly_le :
      (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) ≤
        (n : ℝ) ^ (2 : ℝ) := by
    calc (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ))
        ≤ (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (n : ℝ) ^ (1 / (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_log (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (((2 : ℝ) - 1 / (Δ : ℝ)) + 1 / (Δ : ℝ)) :=
          (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (2 : ℝ) := by ring_nf
  have hnat_bound : M * k ^ 2 < 2 ^ (2 * k - 2) := by
    have hk_le_exp : k ≤ 2 * k - 2 := by omega
    calc M * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 3 := by ring
      _ < 2 ^ k := cube_lt_two_pow_of_ten_le hk10
      _ ≤ 2 ^ (2 * k - 2) := Nat.pow_le_pow_right (by decide) hk_le_exp
  have hchoose_ge : 2 ^ (2 * k - 2) ≤
      (⊤ : SimpleGraph (Fin n)).sizeRamseyNumber₂ (⊤ : SimpleGraph (Fin n)) := by
    rw [sizeRamseyNumber₂_top_top_eq_choose]
    have hdiv : n / 2 = k := by omega
    have hcr : 2 ^ k ≤ cliqueRamsey n n := by
      simpa [hdiv] using two_pow_div_two_le_cliqueRamsey (k := n) (by omega)
    exact (two_pow_two_mul_sub_two_le_choose_two (by omega)).trans (Nat.choose_le_choose 2 hcr)
  have hreal_bound : C * (n : ℝ) ^ (2 : ℝ) <
      ((⊤ : SimpleGraph (Fin n)).sizeRamseyNumber₂ (⊤ : SimpleGraph (Fin n)) : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have h1 : C * (n : ℝ) ^ (2 : ℝ) = (4 * C) * (k : ℝ) ^ 2 := by
      have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (rfl : n = 2 * k)
      rw [hn_eq, Real.rpow_two]
      ring
    have h2 : (4 * C) * (k : ℝ) ^ 2 < (M : ℝ) * (k : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hM hk_pos
    have h3 : (M : ℝ) * (k : ℝ) ^ 2 <
        ((⊤ : SimpleGraph (Fin n)).sizeRamseyNumber₂ (⊤ : SimpleGraph (Fin n)) : ℝ) := by
      exact_mod_cast hnat_bound.trans_le hchoose_ge
    linarith
  have hmul_le :
      C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) ≤
        C * (n : ℝ) ^ (2 : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpoly_le hC.le
  linarith

/-- **Hypothesis-sharpness counterexample under standard Lean axioms.** Without the bounded-degree
hypothesis, no constant `C > 0` satisfies the `O(n ^ (2 - 1 / Δ) * (log n) ^ (1 / Δ))` size Ramsey
upper bound across all simple graphs `H : SimpleGraph (Fin n)`. -/
theorem not_exists_sizeRamseyNumber₂_polylog_without_degree_bound {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
        (H.sizeRamseyNumber₂ H : ℝ) ≤
          C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨n, _, hlt⟩ := exists_top_sizeRamseyNumber₂_gt_polylog hΔ hC
  exact absurd (hbound n (⊤ : SimpleGraph (Fin n))) (not_le_of_gt hlt)

/-- **Hypothesis-sharpness counterexample for partition universality under standard Lean axioms.**
Without the bounded-degree restriction on the target family `ℋ`, no constant `C > 0` gives
`r`-partition-universal graphs (`2 ≤ r`) for all graphs on `Fin n` with at most
`C * n ^ (2 - 1 / Δ) * (log n) ^ (1 / Δ)` edges. -/
theorem not_exists_isPartitionUniversal_without_degree_bound {Δ r : ℕ}
    (hΔ : 2 ≤ Δ) (hr : 2 ≤ r) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
        F.IsPartitionUniversal (Fin r) (Set.univ : Set (SimpleGraph (Fin n))) ∧
        (F.edgeSet.ncard : ℝ) ≤
          C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨n, hn2, hlt⟩ := exists_top_sizeRamseyNumber₂_gt_polylog hΔ hC
  obtain ⟨N, F, hPU, hedge⟩ := hbound n
  have hER : F.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin n)) := by
    rw [isEdgeRamsey₂_iff]
    intro C₂
    let C_r : F.EdgeLabeling (Fin r) := C₂.compRight (Fin.castLE hr)
    obtain ⟨i, hi⟩ := isPartitionUniversal_iff.mp hPU C_r
    have hcopy := hi (⊤ : SimpleGraph (Fin n)) (Set.mem_univ _)
    by_cases hi2 : i.val < 2
    · rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
      · have hj_cast : Fin.castLE hr 0 = i := Fin.ext hi0.symm
        have hlg : C_r.labelGraph i = C₂.labelGraph 0 := by
          rw [← hj_cast]
          exact C₂.labelGraph_compRight_of_injective (Fin.castLE_injective hr) 0
        exact Or.inl (hlg ▸ hcopy)
      · have hj_cast : Fin.castLE hr 1 = i := Fin.ext hi1.symm
        have hlg : C_r.labelGraph i = C₂.labelGraph 1 := by
          rw [← hj_cast]
          exact C₂.labelGraph_compRight_of_injective (Fin.castLE_injective hr) 1
        exact Or.inr (hlg ▸ hcopy)
    · have hbot : C_r.labelGraph i = ⊥ := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj]
        simp only [bot_adj, iff_false, not_exists]
        intro hFxy hEq
        simp only [C_r, EdgeLabeling.compRight_apply] at hEq
        have hlt2 : (Fin.castLE hr (C₂ ⟨s(x, y), hFxy⟩)).val < 2 := (C₂ ⟨s(x, y), hFxy⟩).isLt
        rw [hEq] at hlt2
        exact hi2 hlt2
      rw [hbot] at hcopy
      have hne : (⊤ : SimpleGraph (Fin n)) ≠ ⊥ := by
        intro htop
        have hadj : (⊥ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
          htop ▸ (by simp [Fin.ext_iff] :
            (⊤ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
        exact hadj
      exact absurd hcopy (free_bot hne)
  have hsr : ((⊤ : SimpleGraph (Fin n)).sizeRamseyNumber₂ (⊤ : SimpleGraph (Fin n)) : ℝ) ≤
      (F.edgeSet.ncard : ℝ) := by
    exact_mod_cast sizeRamseyNumber₂_le_ncard_edgeSet hER
  linarith

/-- Positive witness on `Fin 3`: `K₃` is two-color partition-universal for `{K₂}`. -/
theorem isPartitionUniversal_top_fin_three_top_fin_two :
    (⊤ : SimpleGraph (Fin 3)).IsPartitionUniversal (Fin 2) {(⊤ : SimpleGraph (Fin 2))} :=
  isPartitionUniversal_fin_two_singleton_iff.mpr isEdgeRamsey₂_top_fin_three

/-- Negative witness on `Fin 3`: the edgeless graph `⊥` on `Fin 3` is not two-color
partition-universal for `{K₂}`. -/
theorem not_isPartitionUniversal_bot_fin_three_top_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 3)).IsPartitionUniversal (Fin 2) {(⊤ : SimpleGraph (Fin 2))} :=
  fun h ↦ not_isEdgeRamsey₂_bot_fin_three h.isEdgeRamsey₂

/-- Positive and negative separation witness for `SimpleGraph.IsPartitionUniversal` on `Fin 3`. -/
theorem exists_nontrivial_isPartitionUniversal_separation :
    Nontrivial (Fin 3) ∧
      (∃ F : SimpleGraph (Fin 3), F.IsPartitionUniversal (Fin 2) {(⊤ : SimpleGraph (Fin 2))}) ∧
      (∃ F : SimpleGraph (Fin 3),
        ¬ F.IsPartitionUniversal (Fin 2) {(⊤ : SimpleGraph (Fin 2))}) :=
  ⟨inferInstance, ⟨⊤, isPartitionUniversal_top_fin_three_top_fin_two⟩,
    ⟨⊥, not_isPartitionUniversal_bot_fin_three_top_fin_two⟩⟩

end BaseCaseAndSharpness

/-! ### 3. Kohayakawa–Rödl–Schacht–Szemerédi (2011) Theorem and Corollaries -/

section KRSSMegatheorem

private lemma polylogDenom_nonneg (Δ n : ℕ) :
    0 ≤ (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg hlog _)

private lemma polylogDenom_pos_of_two_le {Δ n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hlog_pos _)

private lemma isPartitionUniversal_bot_of_le_one {n r Δ : ℕ} (hn : n ≤ 1) (hr : 1 ≤ r) :
    (⊥ : SimpleGraph (Fin n)).IsPartitionUniversal (Fin r)
      {H : SimpleGraph (Fin n) | ∀ v, (H.neighborSet v).ncard ≤ Δ} := by
  intro C
  refine ⟨⟨0, hr⟩, fun H _ ↦ ⟨⟨⟨id, ?_⟩, Function.injective_id⟩⟩⟩
  intro u v hadj
  exfalso
  exact H.ne_of_adj hadj (Fin.ext (by omega))

private lemma isPartitionUniversal_top_multicolorCliqueRamsey (n r Δ : ℕ) :
    (⊤ : SimpleGraph (Fin (multicolorCliqueRamsey (fun _ : Fin r ↦ n)))).IsPartitionUniversal
      (Fin r) {H : SimpleGraph (Fin n) | ∀ v, (H.neighborSet v).ncard ≤ Δ} := by
  intro C
  obtain ⟨i, ⟨g⟩⟩ :=
    isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin r ↦ n)) C
  exact ⟨i, fun H _ ↦ (IsContained.of_le (le_top : H ≤ ⊤)).trans ⟨g⟩⟩

private noncomputable def krssPrefixConst (Δ r N₀ : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 2 N₀,
    (((⊤ : SimpleGraph (Fin (multicolorCliqueRamsey (fun _ : Fin r ↦ n)))).edgeSet.ncard : ℝ) /
      ((n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ))))

private lemma krssPrefixConst_nonneg (Δ r N₀ : ℕ) : 0 ≤ krssPrefixConst Δ r N₀ :=
  Finset.sum_nonneg fun _ hm ↦
    div_nonneg (Nat.cast_nonneg _) (polylogDenom_pos_of_two_le (Finset.mem_Ico.mp hm).1).le

private lemma exists_host_of_lt_threshold {Δ r N₀ n : ℕ} (hr : 1 ≤ r) {C : ℝ}
    (hC_pos : 0 < C) (hC_pre : krssPrefixConst Δ r N₀ ≤ C) (hn : n < N₀) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsPartitionUniversal (Fin r)
        {H : SimpleGraph (Fin n) | ∀ v, (H.neighborSet v).ncard ≤ Δ} ∧
      (F.edgeSet.ncard : ℝ) ≤
        C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  by_cases hn1 : n ≤ 1
  · refine ⟨n, ⊥, isPartitionUniversal_bot_of_le_one hn1 hr, ?_⟩
    rw [edgeSet_bot, Set.ncard_empty, Nat.cast_zero, mul_assoc]
    exact mul_nonneg hC_pos.le (polylogDenom_nonneg Δ n)
  · push Not at hn1
    have hn2 : 2 ≤ n := by omega
    let R := multicolorCliqueRamsey (fun _ : Fin r ↦ n)
    refine ⟨R, ⊤, isPartitionUniversal_top_multicolorCliqueRamsey n r Δ, ?_⟩
    have hden := polylogDenom_pos_of_two_le (Δ := Δ) hn2
    have hmem : n ∈ Finset.Ico 2 N₀ := Finset.mem_Ico.mpr ⟨hn2, hn⟩
    have hle_sum : (((⊤ : SimpleGraph (Fin R)).edgeSet.ncard : ℝ) /
        ((n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)))) ≤
        krssPrefixConst Δ r N₀ :=
      Finset.single_le_sum
        (f := fun m ↦
          (((⊤ : SimpleGraph (Fin (multicolorCliqueRamsey (fun _ : Fin r ↦ m)))).edgeSet.ncard :
              ℝ) /
            ((m : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (m : ℝ)) ^ (1 / (Δ : ℝ)))))
        (fun m hm ↦ div_nonneg (Nat.cast_nonneg _)
          (polylogDenom_pos_of_two_le (Finset.mem_Ico.mp hm).1).le)
        hmem
    rw [mul_assoc]
    exact (div_le_iff₀ hden).mp (hle_sum.trans hC_pre)

private lemma one_le_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hexp_half_inv : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_prod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  have hexp_one : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (hexp_one.trans hn4))

/-- **Kohayakawa–Rödl–Schacht–Szemerédi Partition-Universal Graph Theorem** (2011, Theorem 1):
for every integer maximum degree bound `Δ ≥ 2` and color count `r ≥ 2`, there exists `C > 0` such
that every `n : ℕ` admits an `r`-partition-universal finite host graph `F : SimpleGraph (Fin N)`
for all simple graphs on `Fin n` with every vertex degree at most `Δ` satisfying
`(F.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ))`. -/
theorem exists_isPartitionUniversal_maxDegree_le :
  ∀ (Δ r : ℕ), 2 ≤ Δ → 2 ≤ r →
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
        F.IsPartitionUniversal (Fin r)
          {H : SimpleGraph (Fin n) | ∀ v, (H.neighborSet v).ncard ≤ Δ} ∧
        (F.edgeSet.ncard : ℝ) ≤
          C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  classical
  intro Δ r hΔ hr
  have hΔ1 : 1 ≤ Δ := by omega
  have hr1 : 1 ≤ r := by omega
  have hΔ_real : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let k : ℕ := Δ ^ 3 + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 (Δ ^ 3)
  let d' : ℝ := 1 / (8 * (r : ℝ))
  have hd' : 0 < d' := by positivity
  have hd'_le : d' ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let β_z : ℝ := 1 / (8 * (Δ : ℝ) ^ 2)
  have hβ_z : 0 < β_z := by positivity
  have hβ_z_le1 : β_z ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  let ε_cap : ℝ := min (1 / (8 * (Δ : ℝ) ^ 2)) (1 / (16 * (r : ℝ) * (Δ : ℝ)))
  have hε_cap : 0 < ε_cap := lt_min (by positivity) (by positivity)
  have hε_cap_le1 : ε_cap ≤ 1 := (min_le_left _ _).trans hβ_z_le1
  have hε_cap_rΔ : ε_cap ≤ 1 / (16 * (r : ℝ) * (Δ : ℝ)) := min_le_right _ _
  have hε_cap_d' : ε_cap ≤ d' := by
    refine hε_cap_rΔ.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
    nlinarith
  let T_lvl : ℕ := 2 * Δ - 2
  let d_raw : Fin (T_lvl + 1) → ℝ := fun s ↦ 1 / (2 * (r : ℝ)) - (s.val : ℝ) * ε_cap
  have hd_raw_ge : ∀ s : Fin (T_lvl + 1), d' + ε_cap ≤ d_raw s := fun s ↦ by
    have hs_le : (s.val : ℝ) ≤ 2 * (Δ : ℝ) := by exact_mod_cast (show s.val ≤ 2 * Δ by omega)
    have hmul : (s.val : ℝ) * ε_cap ≤ 1 / (8 * (r : ℝ)) :=
      (mul_le_mul hs_le hε_cap_rΔ hε_cap.le (by positivity)).trans_eq (by
        field_simp
        ring)
    have hd_id : (1 : ℝ) / (2 * (r : ℝ)) - 1 / (8 * (r : ℝ)) = 3 * d' := by
      dsimp only [d']
      field_simp
      ring
    dsimp only [d_raw]
    linarith
  have hd_raw_pos : ∀ s : Fin (T_lvl + 1), 0 < d_raw s :=
    fun s ↦ (add_pos hd' hε_cap).trans_le (hd_raw_ge s)
  have hBadOracle : ∀ {d₀ ε₁ β : ℝ}, 0 < d₀ → 0 < ε₁ → ε₁ ≤ 1 → 0 < β →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ / 4 ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ ∃ M_px : ℝ, 1 ≤ M_px ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
          G ≤ F → ∀ {s_min : ℕ}, 1 ≤ s_min → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
            (∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
              (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p) →
            ∀ {A B : Finset V}, Disjoint A B →
              G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
              2 * (s_min : ℝ) ≤ ε * (#B : ℝ) →
              ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #A →
                2 * (s_min : ℝ) ≤ ε * (q : ℝ) → M_px ≤ p * (q : ℝ) →
                (#((A.powersetCard q).filter fun Q ↦
                    ¬ (G.IsSparseRegular ε₁ p Q B ∧ d₀ - ε₁ ≤ G.sparseDensity p Q B)) : ℝ) ≤
                  β ^ q * ((#A).choose q : ℝ) := by
    intro d₀ ε₁ β hd₀ hε₁ hε₁_le hβ
    obtain ⟨ε, hε, hε_le, η, hη, hη8, M_px, hM, horc⟩ :=
      exists_eps_card_badOneSided_le.{0} hd₀ hε₁ hε₁_le hβ
    refine ⟨ε, hε, hε_le, η, hη, hη8, M_px, hM, ?_⟩
    intro V _ _ F G _ _ hGF s_min hs1 p hp hp1 hF
    exact horc F G hGF hs1 hp hp1 (hasTwoSidedDensityAtScale_iff.mpr hF)
  obtain ⟨ε_raw, hε_raw, hhost_fn⟩ :=
    exists_sparse_partition_host hBadOracle hΔ hd' hd'_le hβ_z hβ_z_le1 hε_cap hε_cap_le1 hd_raw_pos
  let ε_seq : Fin (2 * Δ - 1) → ℝ := fun s ↦ ε_raw ⟨s.val, by omega⟩
  let d_seq : Fin (2 * Δ - 1) → ℝ := fun s ↦ d_raw ⟨s.val, by omega⟩
  have hε_pos : ∀ s, 0 < ε_seq s := fun s ↦ (hε_raw ⟨s.val, by omega⟩).1
  have hε_small : ∀ s, ε_seq s ≤ 1 / (8 * (Δ : ℝ) ^ 2) :=
    fun s ↦ (hε_raw ⟨s.val, by omega⟩).2.trans (min_le_left _ _)
  have hd_step : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
      d_seq ⟨t + 1, ht⟩ ≤ d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩ := fun t ht ↦ by
    have hle_cap : ε_seq ⟨t + 1, ht⟩ ≤ ε_cap := (hε_raw ⟨t + 1, by omega⟩).2
    change 1 / (2 * (r : ℝ)) - (((t + 1 : ℕ) : ℝ) * ε_cap) ≤
      (1 / (2 * (r : ℝ)) - ((t : ℝ) * ε_cap)) - ε_seq ⟨t + 1, ht⟩
    push_cast
    linarith
  have hd'_bound : ∀ s : Fin (2 * Δ - 1), d' + ε_seq s ≤ d_seq s := fun s ↦ by
    have hle_cap : ε_seq s ≤ ε_cap := (hε_raw ⟨s.val, by omega⟩).2
    linarith [hd_raw_ge ⟨s.val, by omega⟩]
  obtain ⟨η_amb, hη_pos, hη_le, M_reg, hk_le_M, hreg_clique⟩ :=
    exists_monochromatic_sparseRegular_clique hr hk (hε_pos ⟨0, by omega⟩)
  let L₀ : ℕ := ⌈16 * (Δ : ℝ) ^ 2 / d' ^ Δ⌉₊ + 1
  have hL₀_pos : 1 ≤ L₀ := Nat.le_add_left 1 _
  have hL₀_bound : 16 * (Δ : ℝ) ^ 2 ≤ d' ^ Δ * (L₀ : ℝ) := by
    have hceil : 16 * (Δ : ℝ) ^ 2 / d' ^ Δ ≤ (L₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    exact ((div_le_iff₀ (pow_pos hd' Δ)).mp hceil).trans_eq (mul_comm _ _)
  let K_mult : ℕ := 2 * M_reg * L₀
  have hK : 2 ≤ K_mult := by
    have hM1 : 1 ≤ M_reg := hk.trans hk_le_M
    dsimp only [K_mult]
    nlinarith
  let α_sub : ℝ := d' ^ (Δ - 1) * (L₀ : ℝ)
  let α_large : ℝ := d' ^ (Δ - 2) * (L₀ : ℝ)
  have hα_sub : 0 < α_sub := by positivity
  have hα_large : 0 < α_large := by positivity
  obtain ⟨C₁, hC₁_1, N₀, hN₀_2, hhost⟩ := hhost_fn hK hη_pos hη_le hα_sub hα_large
  let N₀' : ℕ := max N₀ 4
  let C : ℝ := max (2 * (K_mult : ℝ) ^ 2 * C₁) (krssPrefixConst Δ r N₀' + 1)
  have hC_pos : 0 < C :=
    (by linarith [krssPrefixConst_nonneg Δ r N₀'] : 0 < krssPrefixConst Δ r N₀' + 1).trans_le
      (le_max_right _ _)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  by_cases hn_lt : n < N₀'
  · exact exists_host_of_lt_threshold hr1 hC_pos
      ((by linarith : krssPrefixConst Δ r N₀' ≤ krssPrefixConst Δ r N₀' + 1).trans
        (le_max_right _ _))
      hn_lt
  · push Not at hn_lt
    have hn_N₀ : N₀ ≤ n := (le_max_left N₀ 4).trans hn_lt
    have hn4 : 4 ≤ n := (le_max_right N₀ 4).trans hn_lt
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    obtain ⟨hp₀, hp₁, hs_sub1, hs_large1, F, hF_edges, hF_unif, hF_exp, hF_inh⟩ := hhost n hn_N₀
    let N : ℕ := K_mult * n
    let p : ℝ := C₁ * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (Δ : ℝ))
    let s_sub : ℕ := ⌊α_sub * p ^ (Δ - 1) * (n : ℝ)⌋₊
    let s_large : ℕ := ⌊α_large * p ^ (Δ - 2) * (n : ℝ)⌋₊
    have hedge_C : (F.edgeSet.ncard : ℝ) ≤
        C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
      refine hF_edges.trans ?_
      rw [mul_assoc (2 * (K_mult : ℝ) ^ 2 * C₁), mul_assoc C]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (polylogDenom_nonneg Δ n)
    refine ⟨N, F, fun C_col ↦ ?_, hedge_C⟩
    have h2M_N : 2 * M_reg ≤ N := by
      have h1 : 1 ≤ L₀ * n := Nat.mul_pos hL₀_pos hn1
      calc 2 * M_reg = 2 * M_reg * 1 := (Nat.mul_one _).symm
        _ ≤ 2 * M_reg * (L₀ * n) := Nat.mul_le_mul_left _ h1
        _ = N := (Nat.mul_assoc _ _ _).symm
    have hF_amb : F.IsAmbientSparseUniform η_amb p := by
      rw [isAmbientSparseUniform_iff]
      intro X Y hdisj hX hY
      rw [Fintype.card_fin] at hX hY
      simpa only [Subsingleton.elim _ (Classical.decRel F.Adj)] using hF_unif X Y hdisj hX hY
    obtain ⟨i, m, V, hm_div, hV_disj, hV_card, hV_reg⟩ :=
      hreg_clique h2M_N hp₀ (hp₁.trans (by norm_num)) F hF_amb C_col
    have hLn_le_m : L₀ * n ≤ m := by
      have hdiv_eq : N / (2 * M_reg) = L₀ * n := by
        have hN_eq : N = 2 * M_reg * (L₀ * n) := Nat.mul_assoc _ _ _
        rw [hN_eq, Nat.mul_div_right _ (by omega : 0 < 2 * M_reg)]
      omega
    have hLn_real : (L₀ : ℝ) * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hLn_le_m
    have h_s_large : (s_large : ℝ) ≤ (d' * p) ^ (Δ - 2) * (m : ℝ) := by
      calc (s_large : ℝ) ≤ α_large * p ^ (Δ - 2) * (n : ℝ) := Nat.floor_le (by positivity)
        _ = (d' * p) ^ (Δ - 2) * ((L₀ : ℝ) * (n : ℝ)) := by
            dsimp only [α_large]
            rw [mul_pow]
            ring
        _ ≤ (d' * p) ^ (Δ - 2) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hLn_real (by positivity)
    have h_s_sub : (s_sub : ℝ) ≤ (d' * p) ^ (Δ - 1) * (m : ℝ) := by
      calc (s_sub : ℝ) ≤ α_sub * p ^ (Δ - 1) * (n : ℝ) := Nat.floor_le (by positivity)
        _ = (d' * p) ^ (Δ - 1) * ((L₀ : ℝ) * (n : ℝ)) := by
            dsimp only [α_sub]
            rw [mul_pow]
            ring
        _ ≤ (d' * p) ^ (Δ - 1) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hLn_real (by positivity)
    have h_m_large : 16 * (Δ : ℝ) ^ 2 * (n : ℝ) ≤ d' ^ Δ * (m : ℝ) := by
      calc 16 * (Δ : ℝ) ^ 2 * (n : ℝ)
          ≤ (d' ^ Δ * (L₀ : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hL₀_bound (Nat.cast_nonneg n)
        _ = d' ^ Δ * ((L₀ : ℝ) * (n : ℝ)) := by ring
        _ ≤ d' ^ Δ * (m : ℝ) := mul_le_mul_of_nonneg_left hLn_real (by positivity)
    have h_log_scale : 16 * (Δ : ℝ) ^ 2 ≤ (d' * p) ^ Δ * (m : ℝ) := by
      have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
      have hq_pos : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos (by linarith) hn_pos
      have hp_pow : p ^ Δ * (n : ℝ) = C₁ ^ Δ * Real.log (n : ℝ) := by
        dsimp only [p]
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _) Δ, ← Real.rpow_mul hq_pos.le,
          one_div_mul_cancel hΔ_pos.ne', Real.rpow_one, mul_assoc, div_mul_cancel₀ _ hn_pos.ne']
      have hp_n_ge1 : 1 ≤ p ^ Δ * (n : ℝ) := by
        rw [hp_pow]
        have hC_pow : 1 ≤ C₁ ^ Δ := one_le_pow₀ hC₁_1
        nlinarith
      calc 16 * (Δ : ℝ) ^ 2 ≤ d' ^ Δ * (L₀ : ℝ) := hL₀_bound
        _ = (d' ^ Δ * (L₀ : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (d' ^ Δ * (L₀ : ℝ)) * (p ^ Δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hp_n_ge1 (by positivity)
        _ = (d' * p) ^ Δ * ((L₀ : ℝ) * (n : ℝ)) := by
            rw [mul_pow]
            ring
        _ ≤ (d' * p) ^ Δ * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hLn_real (by positivity)
    refine ⟨i, fun H hH ↦ ?_⟩
    obtain ⟨W, hW_disj, hW_cov, hW_indep, hW_noCommon, hW_noBridge⟩ :=
      exists_distAtMostThree_partition hΔ1 H hH
    let G := C_col.labelGraph i
    have hGF : G ≤ F := C_col.labelGraph_le
    have h_init_reg : ∀ a b : Fin k, a ≠ b →
        G.IsSparseRegular (ε_seq ⟨0, by omega⟩) p (V a) (V b) ∧
        d_seq ⟨0, by omega⟩ ≤ G.sparseDensity p (V a) (V b) := fun a b hab ↦ by
      rcases hV_reg a b hab with ⟨hreg, hdens⟩
      have hd0 : d_seq ⟨0, by omega⟩ = 1 / (2 * (r : ℝ)) := by
        dsimp only [d_seq, d_raw]
        simp
      exact ⟨by simpa only [Subsingleton.elim _ (Classical.decRel G.Adj)] using hreg,
        hd0 ▸ by simpa only [Subsingleton.elim _ (Classical.decRel G.Adj)] using hdens⟩
    have h_one : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
        ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
          s_sub ≤ #Z → s_large ≤ #A → s_sub ≤ #B →
          G.IsSparseRegular (ε_seq ⟨t, by omega⟩) p A B →
          d_seq ⟨t, by omega⟩ ≤ G.sparseDensity p A B →
          (#(Z.filter fun z ↦
              d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
              ¬ (G.IsSparseRegular (ε_seq ⟨t + 1, ht⟩) p (A.filter (G.Adj z ·)) B ∧
                d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩ ≤
                  G.sparseDensity p (A.filter (G.Adj z ·)) B)) : ℝ) ≤
            β_z * (#Z : ℝ) := fun t ht Z A B hdZA hdZB hdAB hZ hA hB hreg hdens ↦ by
      let tf : Fin T_lvl := ⟨t, by omega⟩
      have h1 := hasOneSidedInheritanceAt_iff.mp (hF_inh tf).1 G hGF Z A B hdZA hdZB hdAB hZ hA hB
      exact h1 hreg hdens
    have h_two : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
        ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
          s_large ≤ #Z → s_large ≤ #A → s_large ≤ #B →
          G.IsSparseRegular (ε_seq ⟨t, by omega⟩) p A B →
          d_seq ⟨t, by omega⟩ ≤ G.sparseDensity p A B →
          (#(Z.filter fun z ↦
              d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
              d' * p * (#B : ℝ) ≤ (#(B.filter (G.Adj z ·)) : ℝ) ∧
              ¬ (G.IsSparseRegular (ε_seq ⟨t + 1, ht⟩) p
                  (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)) ∧
                d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩ ≤
                  G.sparseDensity p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)))) : ℝ) ≤
            β_z * (#Z : ℝ) := fun t ht Z A B hdZA hdZB hdAB hZ hA hB hreg hdens ↦ by
      let tf : Fin T_lvl := ⟨t, by omega⟩
      have h2 := hasTwoSidedInheritanceAt_iff.mp (hF_inh tf).2 G hGF Z A B hdZA hdZB hdAB hZ hA hB
      exact h2 hreg hdens
    exact exists_copy_of_sparseRegular_clique hΔ hn1 hk hH hW_disj hW_cov hW_indep hW_noCommon
      hW_noBridge hGF hV_disj hV_card hp₀ hp₁ hd' hd'_le hβ_z le_rfl hε_pos hε_small hd_step
      hd'_bound h_s_large h_s_sub h_m_large h_log_scale h_init_reg
      (hasDisjointTupleExpansion_iff.mp hF_exp) h_one h_two

/-- Extension of the Kohayakawa–Rödl–Schacht–Szemerédi partition-universality theorem from `2 ≤ r`
to all positive color counts `1 ≤ r`. -/
theorem exists_isPartitionUniversal_maxDegree_le_of_one_le :
    ∀ (Δ r : ℕ), 2 ≤ Δ → 1 ≤ r →
      ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
          F.IsPartitionUniversal (Fin r)
            {H : SimpleGraph (Fin n) | ∀ v, (H.neighborSet v).ncard ≤ Δ} ∧
          (F.edgeSet.ncard : ℝ) ≤
            C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  intro Δ r hΔ hr
  rcases eq_or_lt_of_le hr with rfl | hr2
  · obtain ⟨C, hC, h⟩ := exists_isPartitionUniversal_maxDegree_le Δ 2 hΔ le_rfl
    refine ⟨C, hC, fun n ↦ ?_⟩
    obtain ⟨N, F, hPU, hedge⟩ := h n
    exact ⟨N, F, hPU.of_unique_of_nonempty, hedge⟩
  · exact exists_isPartitionUniversal_maxDegree_le Δ r hΔ hr2

/-- Bounded-degree size Ramsey upper bound on `Fin n`: for every `Δ ≥ 2`, there exists `C > 0` such
that every simple graph `H` on `Fin n` with all vertex degrees at most `Δ` satisfies
`(H.sizeRamseyNumber₂ H : ℝ) ≤ C * n ^ (2 - 1 / Δ) * (Real.log n) ^ (1 / Δ)`. -/
theorem sizeRamseyNumber₂_le_of_forall_degree_le :
    ∀ (Δ : ℕ), 2 ≤ Δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
          (∀ v, (H.neighborSet v).ncard ≤ Δ) →
          (H.sizeRamseyNumber₂ H : ℝ) ≤
            C * (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  intro Δ hΔ
  obtain ⟨C, hC, h⟩ := exists_isPartitionUniversal_maxDegree_le Δ 2 hΔ le_rfl
  refine ⟨C, hC, fun n H hH ↦ ?_⟩
  obtain ⟨N, F, hPU, hedge⟩ := h n
  have hsr : (H.sizeRamseyNumber₂ H : ℝ) ≤ (F.edgeSet.ncard : ℝ) := by
    exact_mod_cast sizeRamseyNumber₂_le_of_isPartitionUniversal hPU hH
  exact hsr.trans hedge

/-- Bounded-degree size Ramsey upper bound over an arbitrary finite vertex type `V` in terms of
`H.maxDegree`: for every `Δ ≥ 2`, there exists `C > 0` such that every finite graph `H` with
`H.maxDegree ≤ Δ` satisfies
`(H.sizeRamseyNumber₂ H : ℝ) ≤ C * |V| ^ (2 - 1 / Δ) * (Real.log |V|) ^ (1 / Δ)`. -/
theorem sizeRamseyNumber₂_le_of_maxDegree_le :
    ∀ (Δ : ℕ), 2 ≤ Δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
          H.maxDegree ≤ Δ →
          (H.sizeRamseyNumber₂ H : ℝ) ≤
            C * (Fintype.card V : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) *
              (Real.log (Fintype.card V : ℝ)) ^ (1 / (Δ : ℝ)) := by
  intro Δ hΔ
  obtain ⟨C, hC, h⟩ := sizeRamseyNumber₂_le_of_forall_degree_le Δ hΔ
  refine ⟨C, hC, fun {V} _ H _ hmax ↦ ?_⟩
  let e : H ≃g H.overFin rfl := H.overFinIso rfl
  have hdeg : ∀ u : Fin (Fintype.card V), ((H.overFin rfl).neighborSet u).ncard ≤ Δ := fun u ↦ by
    have heq : (H.overFin rfl).neighborSet u = e '' H.neighborSet (e.symm u) := by
      ext w
      simp only [mem_neighborSet, Set.mem_image]
      constructor
      · intro hadj
        exact ⟨e.symm w, e.symm.map_rel_iff.mpr hadj, e.apply_symm_apply w⟩
      · rintro ⟨v, hv, rfl⟩
        simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hv
    rw [heq, Set.ncard_image_of_injective _ e.injective, ncard_neighborSet]
    exact (H.degree_le_maxDegree (e.symm u)).trans hmax
  have hcongr : H.sizeRamseyNumber₂ H = (H.overFin rfl).sizeRamseyNumber₂ (H.overFin rfl) :=
    sizeRamseyNumber₂_congr e e
  rw [hcongr]
  exact h (Fintype.card V) (H.overFin rfl) hdeg

end KRSSMegatheorem

end SimpleGraph
