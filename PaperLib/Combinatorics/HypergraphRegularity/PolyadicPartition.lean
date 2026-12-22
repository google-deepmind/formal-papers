module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Partition.Equipartition
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyadic Partition Families and Supported Clique Decomposition

Foundational definitions and structural decomposition theory for equitable `(k - 1)`-families of
polyadic partitions over `Finpartition (univ : Finset V)`:

* Relocated core definitions: `TauCeti.supportedCliques`, `TauCeti.crossEdges`,
  `TauCeti.partCrossEdges`, `TauCeti.polyadSupportedCliques`, `TauCeti.IsPolyadRegular`,
  `TauCeti.IsPolyadSelfRegular`, `TauCeti.polyads`, `TauCeti.IsPolyadicPartitionFamily`,
  `TauCeti.irregularPolyadCliques`, `TauCeti.UniformHypergraph.AdmitsRegularPolyadicPartition`.
* Structural properties: monotonicity and vacuity of `IsPolyadRegular`, `polyads_add_two` and
  `polyads_congr`, cardinality bounds `polyadCardBound` on `polyads` and polyad edge counts,
  exact partition of `crossEdges P₁ j` by `polyadSupportedCliques P₁ j Phat`, intersection
  identities for gluing across refinements, extraction of consistent `I`-partite complexes from
  nonempty polyads, and non-cross edge density bounds for equipartitions.
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### Supported cliques -/

section SupportedCliques

variable {V : Type*} [DecidableEq V]

/-- The `m`-clique family `{M ∈ S.powersetCard m | M.powersetCard j ⊆ G}` supported by `G`. -/
def supportedCliques (S : Finset V) (j m : ℕ) (G : Finset (Finset V)) : Finset (Finset V) :=
  (S.powersetCard m).filter fun M ↦ M.powersetCard j ⊆ G

/-- Membership characterization for `supportedCliques S j m G`. -/
@[simp, grind =] lemma mem_supportedCliques {S M : Finset V} {j m : ℕ} {G : Finset (Finset V)} :
    M ∈ supportedCliques S j m G ↔ M ∈ S.powersetCard m ∧ M.powersetCard j ⊆ G := by
  simp [supportedCliques]

/-- `supportedCliques S j m` is monotone in the supporting family `G`. -/
lemma supportedCliques_mono {S : Finset V} {j m : ℕ} {G₁ G₂ : Finset (Finset V)} (h : G₁ ⊆ G₂) :
    supportedCliques S j m G₁ ⊆ supportedCliques S j m G₂ := fun _ hM ↦
  mem_supportedCliques.mpr ⟨(mem_supportedCliques.mp hM).1, (mem_supportedCliques.mp hM).2.trans h⟩

/-- Supporting by all `j`-subsets of `S` recovers every `m`-subset of `S`. -/
@[simp, grind =] lemma supportedCliques_powersetCard (S : Finset V) (j m : ℕ) :
    supportedCliques S j m (S.powersetCard j) = S.powersetCard m := by
  ext M; simp only [mem_supportedCliques, mem_powersetCard, and_iff_left_iff_imp]
  exact fun hM f hf ↦ mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp hf).1.trans hM.1, (mem_powersetCard.mp hf).2⟩

/-- `supportedCliques` distributes over intersection of supporting families. -/
lemma supportedCliques_inter (S : Finset V) (j m : ℕ) (G₁ G₂ : Finset (Finset V)) :
    supportedCliques S j m (G₁ ∩ G₂) =
      supportedCliques S j m G₁ ∩ supportedCliques S j m G₂ := by
  ext M
  simp only [mem_supportedCliques, mem_inter, subset_inter_iff]
  tauto

end SupportedCliques

/-! ### Equitable polyadic partition families over `Finpartition` -/

section PolyadicPartitionFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `j`-subsets of `V` meeting each vertex class `A ∈ P₁.parts` in at most one vertex. -/
def crossEdges (P₁ : Finpartition (univ : Finset V)) (j : ℕ) : Finset (Finset V) :=
  (univ.powersetCard j).filter fun e ↦ ∀ A ∈ P₁.parts, #(e ∩ A) ≤ 1

/-- Membership characterization for `crossEdges P₁ j`. -/
@[simp, grind =] lemma mem_crossEdges {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {e : Finset V} :
    e ∈ crossEdges P₁ j ↔ e ∈ univ.powersetCard j ∧ ∀ A ∈ P₁.parts, #(e ∩ A) ≤ 1 := by
  simp [crossEdges]

/-- Transversal `j`-subsets of `⋃ A ∈ I, A` meeting each `A ∈ I` in exactly one vertex. -/
def partCrossEdges (I : Finset (Finset V)) (j : ℕ) : Finset (Finset V) :=
  ((I.biUnion id).powersetCard j).filter fun e ↦ ∀ A ∈ I, #(e ∩ A) = 1

/-- Membership characterization for `partCrossEdges I j`. -/
@[simp, grind =] lemma mem_partCrossEdges {I : Finset (Finset V)} {j : ℕ} {e : Finset V} :
    e ∈ partCrossEdges I j ↔ e ∈ (I.biUnion id).powersetCard j ∧ ∀ A ∈ I, #(e ∩ A) = 1 := by
  simp [partCrossEdges]

/-- Supported cross `j`-cliques `K_j(G) ∩ Cross_j(P₁)` relative to a level-1 partition `P₁`. -/
def polyadSupportedCliques (P₁ : Finpartition (univ : Finset V)) (j : ℕ)
    (G : Finset (Finset V)) : Finset (Finset V) :=
  supportedCliques univ (j - 1) j G ∩ crossEdges P₁ j

/-- Membership characterization for `polyadSupportedCliques P₁ j G`. -/
@[simp, grind =] lemma mem_polyadSupportedCliques {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    {G : Finset (Finset V)} {M : Finset V} :
    M ∈ polyadSupportedCliques P₁ j G ↔
      M ∈ supportedCliques univ (j - 1) j G ∧ M ∈ crossEdges P₁ j := by
  simp [polyadSupportedCliques]

/-- `polyadSupportedCliques P₁ j` is monotone in the supporting family `G`. -/
lemma polyadSupportedCliques_mono {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    {G₁ G₂ : Finset (Finset V)} (h : G₁ ⊆ G₂) :
    polyadSupportedCliques P₁ j G₁ ⊆ polyadSupportedCliques P₁ j G₂ := by
  simp only [polyadSupportedCliques]; exact inter_subset_inter_right (supportedCliques_mono h)

/-- `polyadSupportedCliques P₁ j` distributes over intersection. -/
lemma polyadSupportedCliques_inter (P₁ : Finpartition (univ : Finset V)) (j : ℕ)
    (G₁ G₂ : Finset (Finset V)) :
    polyadSupportedCliques P₁ j (G₁ ∩ G₂) =
      polyadSupportedCliques P₁ j G₁ ∩ polyadSupportedCliques P₁ j G₂ := by
  ext M
  simp only [mem_polyadSupportedCliques, mem_inter, supportedCliques_inter]
  tauto

/-- Polyadic `(δ, d, r)`-regularity of `H` on a `(j - 1)`-polyad `G` over `P₁`. -/
def IsPolyadRegular (P₁ : Finpartition (univ : Finset V)) (j : ℕ) (δ d : ℝ) (r : ℕ)
    (H G : Finset (Finset V)) : Prop :=
  ∀ Q : Fin r → Finset (Finset V), (∀ s, Q s ⊆ G) →
    0 < #(univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) →
    δ * (#(polyadSupportedCliques P₁ j G) : ℝ) ≤
      (#(univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) : ℝ) →
    |(#(H ∩ univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) : ℝ) /
      (#(univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) : ℝ) - d| ≤ δ

/-- Equivalence characterization of `IsPolyadRegular P₁ j δ d r H G`. -/
@[grind =] lemma isPolyadRegular_iff {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ d : ℝ}
    {r : ℕ} {H G : Finset (Finset V)} :
    IsPolyadRegular P₁ j δ d r H G ↔
      ∀ Q : Fin r → Finset (Finset V), (∀ s, Q s ⊆ G) →
        0 < #(univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) →
        δ * (#(polyadSupportedCliques P₁ j G) : ℝ) ≤
          (#(univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) : ℝ) →
        |(#(H ∩ univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) : ℝ) /
          (#(univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) : ℝ) - d| ≤ δ := by rfl

/-- Polyadic `(δ, r)`-self-regularity of `H` on a `(j - 1)`-polyad `G` over `P₁`. -/
def IsPolyadSelfRegular (P₁ : Finpartition (univ : Finset V)) (j : ℕ) (δ : ℝ) (r : ℕ)
    (H G : Finset (Finset V)) : Prop :=
  IsPolyadRegular P₁ j δ
    ((#(H ∩ polyadSupportedCliques P₁ j G) : ℝ) / (#(polyadSupportedCliques P₁ j G) : ℝ)) r H G

/-- Equivalence characterization of `IsPolyadSelfRegular P₁ j δ r H G`. -/
@[grind =] lemma isPolyadSelfRegular_iff {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ : ℝ}
    {r : ℕ} {H G : Finset (Finset V)} :
    IsPolyadSelfRegular P₁ j δ r H G ↔
      IsPolyadRegular P₁ j δ
        ((#(H ∩ polyadSupportedCliques P₁ j G) : ℝ) / (#(polyadSupportedCliques P₁ j G) : ℝ))
        r H G := by rfl

/-- Monotonicity of `IsPolyadRegular` in the error parameter `δ`. -/
lemma IsPolyadRegular.mono_delta {P₁ : Finpartition (univ : Finset V)} {j r : ℕ}
    {δ₁ δ₂ d : ℝ} {H G : Finset (Finset V)} (hδ : δ₁ ≤ δ₂)
    (hreg : IsPolyadRegular P₁ j δ₁ d r H G) : IsPolyadRegular P₁ j δ₂ d r H G :=
  fun Q hQ hpos hge ↦
    (hreg Q hQ hpos ((mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hge)).trans hδ

/-- Monotonicity of `IsPolyadSelfRegular` in `δ`. -/
lemma IsPolyadSelfRegular.mono_delta {P₁ : Finpartition (univ : Finset V)} {j r : ℕ}
    {δ₁ δ₂ : ℝ} {H G : Finset (Finset V)} (hδ : δ₁ ≤ δ₂)
    (hreg : IsPolyadSelfRegular P₁ j δ₁ r H G) : IsPolyadSelfRegular P₁ j δ₂ r H G :=
  IsPolyadRegular.mono_delta hδ hreg

/-- Any family `H` is vacuously polyad-regular on a polyad with no supported cliques. -/
lemma IsPolyadRegular.of_empty {P₁ : Finpartition (univ : Finset V)} {j r : ℕ} {δ d : ℝ}
    {H G : Finset (Finset V)} (hG : polyadSupportedCliques P₁ j G = ∅) :
    IsPolyadRegular P₁ j δ d r H G := fun Q hQ hpos _ ↦ by
  have hsub : (univ.biUnion fun s ↦ polyadSupportedCliques P₁ j (Q s)) ⊆ ∅ :=
    biUnion_subset.mpr fun s _ ↦ (polyadSupportedCliques_mono (hQ s)).trans_eq hG
  rw [subset_empty.mp hsub, card_empty] at hpos
  exact (lt_irrefl 0 hpos).elim

/-- Any family `H` is vacuously polyad-self-regular on a polyad with no supported cliques. -/
lemma IsPolyadSelfRegular.of_empty {P₁ : Finpartition (univ : Finset V)} {j r : ℕ} {δ : ℝ}
    {H G : Finset (Finset V)} (hG : polyadSupportedCliques P₁ j G = ∅) :
    IsPolyadSelfRegular P₁ j δ r H G :=
  IsPolyadRegular.of_empty hG

/-- Single-subpolyad (`r = 1`) characterization of `IsPolyadRegular`. -/
lemma isPolyadRegular_one_iff {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ d : ℝ}
    {H G : Finset (Finset V)} :
    IsPolyadRegular P₁ j δ d 1 H G ↔
      ∀ Q ⊆ G, 0 < #(polyadSupportedCliques P₁ j Q) →
        δ * (#(polyadSupportedCliques P₁ j G) : ℝ) ≤ (#(polyadSupportedCliques P₁ j Q) : ℝ) →
        |(#(H ∩ polyadSupportedCliques P₁ j Q) : ℝ) /
          (#(polyadSupportedCliques P₁ j Q) : ℝ) - d| ≤ δ := by
  constructor
  · intro h Q hQ hpos hge
    have hU : (univ.biUnion fun _ : Fin 1 ↦ polyadSupportedCliques P₁ j Q) =
        polyadSupportedCliques P₁ j Q := by ext M; simp
    simpa only [hU] using h (fun _ ↦ Q) (fun _ ↦ hQ) (by simpa only [hU]) (by simpa only [hU])
  · intro h Q hQ hpos hge
    have hU : (univ.biUnion fun s : Fin 1 ↦ polyadSupportedCliques P₁ j (Q s)) =
        polyadSupportedCliques P₁ j (Q 0) := by ext M; simp
    rw [hU] at hpos hge ⊢
    exact h (Q 0) (hQ 0) hpos hge

/-- Inductive family of `m`-polyads generated by `P₁` and higher-level cell assignment `cell`. -/
def polyads (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) (a : ℕ → ℕ) :
    ℕ → Finset (Finset (Finset V))
  | 0 => ∅
  | 1 => (P₁.parts.powersetCard 2).image fun I ↦ (I.biUnion id).powersetCard 1
  | m + 2 =>
    let prevCells := (polyads P₁ cell a (m + 1)).biUnion
      fun Phat ↦ (range (a (m + 2))).image fun c ↦ cell (m + 2) Phat c
    (P₁.parts.powersetCard (m + 3)).biUnion fun I ↦
      (Fintype.piFinset fun J : I.powersetCard (m + 2) ↦
        prevCells.filter fun C ↦ C ⊆ partCrossEdges J.val (m + 2)).image
          fun choice ↦ univ.biUnion fun J ↦ choice J

/-- Level-0 polyad family is empty. -/
@[simp, grind =] lemma polyads_zero (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) (a : ℕ → ℕ) :
    polyads P₁ cell a 0 = ∅ := by rfl

/-- Level-1 polyads are singleton vertex families over pairs of distinct parts of `P₁`. -/
lemma polyads_one (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) (a : ℕ → ℕ) :
    polyads P₁ cell a 1 =
      (P₁.parts.powersetCard 2).image fun I ↦ (I.biUnion id).powersetCard 1 := by rfl

/-- Unfolding identity for `polyads P₁ cell a (m + 2)`. -/
lemma polyads_add_two (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) (a : ℕ → ℕ) (m : ℕ) :
    polyads P₁ cell a (m + 2) =
      let prevCells := (polyads P₁ cell a (m + 1)).biUnion
        fun Phat ↦ (range (a (m + 2))).image fun c ↦ cell (m + 2) Phat c
      (P₁.parts.powersetCard (m + 3)).biUnion fun I ↦
        (Fintype.piFinset fun J : I.powersetCard (m + 2) ↦
          prevCells.filter fun C ↦ C ⊆ partCrossEdges J.val (m + 2)).image
            fun choice ↦ univ.biUnion fun J ↦ choice J := by rfl

/-- `(P₁, cell)` is an equitable `(k - 1)`-family of polyadic partitions on `V` with vector `a`. -/
def IsPolyadicPartitionFamily (k : ℕ) (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) : Prop :=
  2 ≤ k ∧ (∀ j ∈ Icc 1 (k - 1), 1 ≤ a j) ∧ P₁.IsEquipartition ∧ #P₁.parts = a 1 ∧
  ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1),
    (range (a j)).biUnion (cell j Phat) = polyadSupportedCliques P₁ j Phat ∧
    ∀ c < a j, ∀ c' < a j, c ≠ c' → Disjoint (cell j Phat c) (cell j Phat c')

/-- Equivalence characterization of `IsPolyadicPartitionFamily k a P₁ cell`. -/
@[grind =] lemma isPolyadicPartitionFamily_iff {k : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)} {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} :
    IsPolyadicPartitionFamily k a P₁ cell ↔
      2 ≤ k ∧ (∀ j ∈ Icc 1 (k - 1), 1 ≤ a j) ∧ P₁.IsEquipartition ∧ #P₁.parts = a 1 ∧
      ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1),
        (range (a j)).biUnion (cell j Phat) = polyadSupportedCliques P₁ j Phat ∧
        ∀ c < a j, ∀ c' < a j, c ≠ c' → Disjoint (cell j Phat c) (cell j Phat c') := by rfl

/-- Cross-supported `k`-cliques over `(k - 1)`-polyads failing `(δk, r)`-self-regularity for `H`. -/
noncomputable def irregularPolyadCliques (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) (a : ℕ → ℕ)
    (k : ℕ) (δk : ℝ) (r : ℕ) (H : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact ((polyads P₁ cell a (k - 1)).filter fun Phat ↦
    ¬ IsPolyadSelfRegular P₁ k δk r H Phat).biUnion (polyadSupportedCliques P₁ k)

/-- Membership characterization for `irregularPolyadCliques P₁ cell a k δk r H`. -/
lemma mem_irregularPolyadCliques {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a : ℕ → ℕ}
    {k : ℕ} {δk : ℝ} {r : ℕ} {H : Finset (Finset V)} {M : Finset V} :
    M ∈ irregularPolyadCliques P₁ cell a k δk r H ↔
      ∃ Phat ∈ polyads P₁ cell a (k - 1),
        ¬ IsPolyadSelfRegular P₁ k δk r H Phat ∧ M ∈ polyadSupportedCliques P₁ k Phat := by
  classical
  simp only [irregularPolyadCliques, mem_biUnion, mem_filter, and_assoc]

/-- Every clique in `irregularPolyadCliques` is a cross-edge of `P₁`. -/
lemma irregularPolyadCliques_subset_crossEdges (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) (a : ℕ → ℕ)
    (k : ℕ) (δk : ℝ) (r : ℕ) (H : Finset (Finset V)) :
    irregularPolyadCliques P₁ cell a k δk r H ⊆ crossEdges P₁ k := fun _ hM ↦
  (mem_polyadSupportedCliques.mp (mem_irregularPolyadCliques.mp hM).choose_spec.2.2).2

/-- Monotonicity of `irregularPolyadCliques` in `δk`. -/
lemma irregularPolyadCliques_mono_delta (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) (a : ℕ → ℕ)
    (k : ℕ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (r : ℕ) (H : Finset (Finset V)) :
    irregularPolyadCliques P₁ cell a k δ₂ r H ⊆ irregularPolyadCliques P₁ cell a k δ₁ r H :=
  fun _ hM ↦ by
    rcases mem_irregularPolyadCliques.mp hM with ⟨Phat, hPhat, hnr, hMK⟩
    exact mem_irregularPolyadCliques.mpr
      ⟨Phat, hPhat, fun hr ↦ hnr (hr.mono_delta hδ), hMK⟩

end PolyadicPartitionFamily

namespace UniformHypergraph

/-- Existence of an equitable `(k - 1)`-family of polyadic partitions on `V` bounded by `T₀`,
with `(δF j a, 1 / a j, 1)`-regular lower cells (`2 ≤ j ≤ k - 1`) and at most
`δk * (|V|.choose k)` irregular `k`-cliques for `H`. -/
def AdmitsRegularPolyadicPartition {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (t₀ T₀ : ℕ) (δk : ℝ)
    (δF : ℕ → (ℕ → ℕ) → ℝ) (r : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)),
    IsPolyadicPartitionFamily k a P₁ cell ∧
    t₀ ≤ a 1 ∧ (∀ j ∈ Icc 1 (k - 1), a j ≤ T₀) ∧
    (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
      IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
    (#(irregularPolyadCliques P₁ cell a k δk (r a) H.edges) : ℝ) ≤
      δk * ((Fintype.card V).choose k : ℝ)

/-- Equivalence characterization of `H.AdmitsRegularPolyadicPartition t₀ T₀ δk δF r`. -/
@[grind =] lemma admitsRegularPolyadicPartition_iff {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {t₀ T₀ : ℕ} {δk : ℝ}
    {δF : ℕ → (ℕ → ℕ) → ℝ} {r : (ℕ → ℕ) → ℕ} :
    H.AdmitsRegularPolyadicPartition t₀ T₀ δk δF r ↔
      ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
        (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)),
        IsPolyadicPartitionFamily k a P₁ cell ∧
        t₀ ≤ a 1 ∧ (∀ j ∈ Icc 1 (k - 1), a j ≤ T₀) ∧
        (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
          IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
        (#(irregularPolyadCliques P₁ cell a k δk (r a) H.edges) : ℝ) ≤
          δk * ((Fintype.card V).choose k : ℝ) := by rfl

end UniformHypergraph

/-! ### Structural theory of cross-edges, polyads, and partition families -/

section PolyadicStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The parts of `P₁` met by a vertex subset `e`. -/
def partsOfEdge (P₁ : Finpartition (univ : Finset V)) (e : Finset V) : Finset (Finset V) :=
  P₁.parts.filter fun A ↦ (e ∩ A).Nonempty

/-- Membership characterization for `partsOfEdge P₁ e`. -/
@[simp, grind =] lemma mem_partsOfEdge {P₁ : Finpartition (univ : Finset V)} {e A : Finset V} :
    A ∈ partsOfEdge P₁ e ↔ A ∈ P₁.parts ∧ (e ∩ A).Nonempty := by
  simp [partsOfEdge]

/-- Every vertex belongs to a unique part of `P₁ : Finpartition (univ : Finset V)`. -/
lemma exists_unique_part_mem (P₁ : Finpartition (univ : Finset V)) (v : V) :
    ∃! A ∈ P₁.parts, v ∈ A := by
  obtain ⟨A, hA, hvA⟩ := P₁.exists_mem (mem_univ v)
  exact ⟨A, ⟨hA, hvA⟩, fun B ⟨hB, hvB⟩ ↦ P₁.eq_of_mem_parts hB hA hvB hvA⟩

/-- For `I ⊆ P₁.parts`, every edge in `partCrossEdges I j` is a cross-edge of `P₁`. -/
lemma partCrossEdges_subset_crossEdges {P₁ : Finpartition (univ : Finset V)}
    {I : Finset (Finset V)} (hI : I ⊆ P₁.parts) (j : ℕ) :
    partCrossEdges I j ⊆ crossEdges P₁ j := fun e he ↦ by
  rcases mem_partCrossEdges.mp he with ⟨heP, htrans⟩
  rcases mem_powersetCard.mp heP with ⟨hesub, hecard⟩
  refine mem_crossEdges.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hecard⟩, fun A hA ↦ ?_⟩
  by_cases hAI : A ∈ I
  · exact (htrans A hAI).le
  · have hdisj : Disjoint e A := Finset.disjoint_left.mpr fun v hv hvA ↦ by
      rcases mem_biUnion.mp (hesub hv) with ⟨B, hBI, hvB⟩
      exact hAI (P₁.eq_of_mem_parts hA (hI hBI) hvA hvB ▸ hBI)
    rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty]; omega

/-- For `I ⊆ P₁.parts` and `e ∈ partCrossEdges I j`, `partsOfEdge P₁ e = I`. -/
lemma partsOfEdge_eq_of_mem_partCrossEdges {P₁ : Finpartition (univ : Finset V)}
    {I : Finset (Finset V)} (hI : I ⊆ P₁.parts) {j : ℕ} {e : Finset V}
    (he : e ∈ partCrossEdges I j) : partsOfEdge P₁ e = I := by
  rcases mem_partCrossEdges.mp he with ⟨heP, htrans⟩
  rcases mem_powersetCard.mp heP with ⟨hesub, _⟩
  ext A
  simp only [mem_partsOfEdge]
  refine ⟨fun ⟨hA, ⟨v, hv⟩⟩ ↦ ?_, fun hAI ↦ ⟨hI hAI, card_pos.mp (by rw [htrans A hAI]; omega)⟩⟩
  rcases mem_biUnion.mp (hesub (mem_inter.mp hv).1) with ⟨B, hBI, hvB⟩
  rwa [P₁.eq_of_mem_parts hA (hI hBI) (mem_inter.mp hv).2 hvB]

/-- Transversal edge families over distinct part sets `I₁ ≠ I₂ ⊆ P₁.parts` are disjoint. -/
lemma partCrossEdges_disjoint {P₁ : Finpartition (univ : Finset V)}
    {I₁ I₂ : Finset (Finset V)} (hI₁ : I₁ ⊆ P₁.parts) (hI₂ : I₂ ⊆ P₁.parts)
    (hne : I₁ ≠ I₂) (j : ℕ) :
    Disjoint (partCrossEdges I₁ j) (partCrossEdges I₂ j) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((partsOfEdge_eq_of_mem_partCrossEdges hI₁ h₁).symm.trans
      (partsOfEdge_eq_of_mem_partCrossEdges hI₂ h₂))

/-- For a cross-edge `e ∈ crossEdges P₁ j`, `partsOfEdge P₁ e` has size `j` and `e` is transversal
to `partsOfEdge P₁ e`. -/
lemma mem_partCrossEdges_partsOfEdge {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {e : Finset V}
    (he : e ∈ crossEdges P₁ j) :
    partsOfEdge P₁ e ∈ P₁.parts.powersetCard j ∧ e ∈ partCrossEdges (partsOfEdge P₁ e) j := by
  rcases mem_crossEdges.mp he with ⟨heP, hcross⟩
  have hecard : #e = j := (mem_powersetCard.mp heP).2
  have h1 : ∀ A ∈ partsOfEdge P₁ e, #(e ∩ A) = 1 := fun A hA ↦ by
    rcases mem_partsOfEdge.mp hA with ⟨hAP, hne⟩
    exact le_antisymm (hcross A hAP) (card_pos.mpr hne)
  have hbi : (partsOfEdge P₁ e).biUnion (fun A ↦ e ∩ A) = e := by
    ext v; simp only [mem_biUnion, mem_partsOfEdge, mem_inter]
    refine ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦ ?_⟩
    obtain ⟨A, hA, hvA⟩ := P₁.exists_mem (mem_univ v)
    exact ⟨A, ⟨hA, ⟨v, mem_inter.mpr ⟨hv, hvA⟩⟩⟩, hv, hvA⟩
  have hdisj : ((partsOfEdge P₁ e : Set (Finset V))).PairwiseDisjoint (fun A ↦ e ∩ A) :=
    fun A hA B hB hAB ↦ (P₁.disjoint (mem_partsOfEdge.mp hA).1 (mem_partsOfEdge.mp hB).1 hAB).mono
      inter_subset_right inter_subset_right
  have hcardI : #(partsOfEdge P₁ e) = j := by
    have hsum := card_biUnion hdisj
    rw [hbi, hecard] at hsum
    rw [sum_congr rfl fun A hA ↦ h1 A hA, sum_const, smul_eq_mul, mul_one] at hsum
    exact hsum.symm
  refine ⟨mem_powersetCard.mpr ⟨filter_subset _ _, hcardI⟩, mem_partCrossEdges.mpr ⟨?_, h1⟩⟩
  refine mem_powersetCard.mpr ⟨fun v hv ↦ ?_, hecard⟩
  obtain ⟨A, hA, hvA⟩ := P₁.exists_mem (mem_univ v)
  exact mem_biUnion.mpr ⟨A, mem_partsOfEdge.mpr ⟨hA, ⟨v, mem_inter.mpr ⟨hv, hvA⟩⟩⟩, hvA⟩

/-- `crossEdges P₁ j` is the disjoint union of `partCrossEdges I j` over
`I ∈ P₁.parts.powersetCard j`. -/
lemma biUnion_partCrossEdges_eq_crossEdges (P₁ : Finpartition (univ : Finset V)) (j : ℕ) :
    (P₁.parts.powersetCard j).biUnion (fun I ↦ partCrossEdges I j) = crossEdges P₁ j := by
  ext e
  simp only [mem_biUnion]
  refine ⟨fun ⟨I, hI, he⟩ ↦ partCrossEdges_subset_crossEdges (mem_powersetCard.mp hI).1 j he,
    fun he ↦ ⟨partsOfEdge P₁ e, mem_partCrossEdges_partsOfEdge he⟩⟩

/-- Refining `P₁` enlarges `crossEdges`. -/
lemma crossEdges_mono_refines {P₁ P₁' : Finpartition (univ : Finset V)} (h : P₁' ≤ P₁) (j : ℕ) :
    crossEdges P₁ j ⊆ crossEdges P₁' j := fun e he ↦ by
  rcases mem_crossEdges.mp he with ⟨heP, hcross⟩
  refine mem_crossEdges.mpr ⟨heP, fun A' hA' ↦ ?_⟩
  obtain ⟨A, hA, hA'A⟩ := h hA'
  exact (card_le_card (inter_subset_inter Subset.rfl hA'A)).trans (hcross A hA)

/-- Transversal edges over `I ⊆ P₁.parts` (`#I = j`) have cardinality `∏ A ∈ I, #A`. -/
lemma card_partCrossEdges {P₁ : Finpartition (univ : Finset V)} {I : Finset (Finset V)}
    (hI : I ⊆ P₁.parts) {j : ℕ} (hIj : #I = j) :
    #(partCrossEdges I j) = ∏ A ∈ I, #A := by
  let S := Fintype.piFinset fun A : I ↦ A.val
  have hbij : #(partCrossEdges I j) = #S := by
    refine (card_bij (fun (f : (A : I) → V) (_ : f ∈ S) ↦ univ.image f) ?_ ?_ ?_).symm
    · intro f hf
      have hfmem : ∀ A : I, f A ∈ A.val := Fintype.mem_piFinset.mp hf
      have hfinj : Function.Injective f := fun A B hEq ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp
          (P₁.disjoint (hI A.property) (hI B.property) (Subtype.coe_ne_coe.mpr hne))
          (hfmem A) (hEq ▸ hfmem B)
      refine mem_partCrossEdges.mpr ⟨mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩, fun A hA ↦ ?_⟩
      · rcases mem_image.mp hv with ⟨B, _, rfl⟩
        exact mem_biUnion.mpr ⟨B.val, B.property, hfmem B⟩
      · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe, hIj]
      · have hinter : univ.image f ∩ A = {f ⟨A, hA⟩} := by
          ext v; simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
          refine ⟨fun ⟨⟨B, hBv⟩, hvA⟩ ↦ ?_, fun hv ↦ ⟨⟨⟨A, hA⟩, hv.symm⟩, hv ▸ hfmem ⟨A, hA⟩⟩⟩
          subst hBv
          have hBA : B.val = A := P₁.eq_of_mem_parts (hI B.property) (hI hA) (hfmem B) hvA
          have hsub : B = ⟨A, hA⟩ := Subtype.ext hBA
          rw [hsub]
        rw [hinter, card_singleton]
    · intro f₁ hf₁ f₂ hf₂ hEq
      funext A
      have h1 : f₁ A ∈ univ.image f₁ ∩ A.val :=
        mem_inter.mpr ⟨mem_image_of_mem f₁ (mem_univ A), Fintype.mem_piFinset.mp hf₁ A⟩
      rw [hEq] at h1
      rcases mem_image.mp (mem_inter.mp h1).1 with ⟨B, _, hBf⟩
      have hBA : B = A := Subtype.ext <|
        P₁.eq_of_mem_parts (hI B.property) (hI A.property) (Fintype.mem_piFinset.mp hf₂ B)
          (hBf ▸ (mem_inter.mp h1).2)
      rw [← hBf, hBA]
    · intro e he
      rcases mem_partCrossEdges.mp he with ⟨heP, htrans⟩
      rcases mem_powersetCard.mp heP with ⟨hesub, _⟩
      have hex : ∀ A : I, ∃ v, e ∩ A.val = {v} := fun A ↦ card_eq_one.mp (htrans A.val A.property)
      let f : (A : I) → V := fun A ↦ (hex A).choose
      have hfspec : ∀ A : I, e ∩ A.val = {f A} := fun A ↦ (hex A).choose_spec
      refine ⟨f, Fintype.mem_piFinset.mpr fun A ↦ ?_, ?_⟩
      · have hmem : f A ∈ e ∩ A.val := by rw [hfspec A]; exact mem_singleton_self _
        exact (mem_inter.mp hmem).2
      · ext v; simp only [mem_image, mem_univ, true_and]
        refine ⟨fun ⟨A, hAv⟩ ↦ ?_, fun hv ↦ ?_⟩
        · have hmem : f A ∈ e ∩ A.val := by rw [hfspec A]; exact mem_singleton_self _
          exact hAv ▸ (mem_inter.mp hmem).1
        · rcases mem_biUnion.mp (hesub hv) with ⟨A, hAI, hvA⟩
          have hv' : v ∈ ({f ⟨A, hAI⟩} : Finset V) := by
            rw [← hfspec ⟨A, hAI⟩]; exact mem_inter.mpr ⟨hv, hvA⟩
          exact ⟨⟨A, hAI⟩, (mem_singleton.mp hv').symm⟩
  rw [hbij, Fintype.card_piFinset, prod_coe_sort I fun A ↦ #A]

/-- Restriction of a transversal edge `e ∈ partCrossEdges I j` to a subset `S ⊆ I` lies in
`partCrossEdges S #S`. -/
lemma inter_biUnion_mem_partCrossEdges {P₁ : Finpartition (univ : Finset V)}
    {I S : Finset (Finset V)} (hI : I ⊆ P₁.parts) (hSI : S ⊆ I) {j : ℕ} {e : Finset V}
    (he : e ∈ partCrossEdges I j) :
    e ∩ S.biUnion id ∈ partCrossEdges S #S := by
  rcases mem_partCrossEdges.mp he with ⟨heP, htrans⟩
  have h1 : ∀ A ∈ S, #((e ∩ S.biUnion id) ∩ A) = 1 := fun A hAS ↦ by
    have hsub : A ⊆ S.biUnion id := fun v hv ↦ mem_biUnion.mpr ⟨A, hAS, hv⟩
    rw [inter_assoc, inter_eq_right.mpr hsub]
    exact htrans A (hSI hAS)
  have hbi : S.biUnion (fun A ↦ (e ∩ S.biUnion id) ∩ A) = e ∩ S.biUnion id := by
    ext v; simp only [mem_biUnion, mem_inter, id_eq]
    exact ⟨fun ⟨A, hAS, ⟨hv, _⟩, hvA⟩ ↦ ⟨hv, ⟨A, hAS, hvA⟩⟩,
      fun ⟨hv, ⟨A, hAS, hvA⟩⟩ ↦ ⟨A, hAS, ⟨hv, ⟨A, hAS, hvA⟩⟩, hvA⟩⟩
  have hdisj : (S : Set (Finset V)).PairwiseDisjoint (fun A ↦ (e ∩ S.biUnion id) ∩ A) :=
    fun A hA B hB hAB ↦ (P₁.disjoint (hI (hSI hA)) (hI (hSI hB)) hAB).mono
      inter_subset_right inter_subset_right
  have hcard : #(e ∩ S.biUnion id) = #S := by
    rw [← hbi, card_biUnion hdisj, sum_congr rfl fun A hA ↦ h1 A hA,
      sum_const, smul_eq_mul, mul_one]
  exact mem_partCrossEdges.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hcard⟩, h1⟩

/-- Every `s`-subset of `e ∈ partCrossEdges I j` equals `e ∩ S.biUnion id` for a unique
`S ∈ I.powersetCard s`. -/
lemma exists_subset_parts_of_mem_powersetCard {P₁ : Finpartition (univ : Finset V)}
    {I : Finset (Finset V)} (hI : I ⊆ P₁.parts) {j s : ℕ} {e f : Finset V}
    (he : e ∈ partCrossEdges I j) (hf : f ∈ e.powersetCard s) :
    ∃ S ∈ I.powersetCard s, f = e ∩ S.biUnion id := by
  rcases mem_powersetCard.mp hf with ⟨hfe, hfs⟩
  have hecross : e ∈ crossEdges P₁ j := partCrossEdges_subset_crossEdges hI j he
  have hfcross : f ∈ crossEdges P₁ s := by
    refine mem_crossEdges.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hfs⟩, fun A hA ↦ ?_⟩
    exact (card_le_card (inter_subset_inter_right hfe)).trans ((mem_crossEdges.mp hecross).2 A hA)
  let S := partsOfEdge P₁ f
  have hSI : S ⊆ I := fun A hA ↦ by
    rcases mem_partsOfEdge.mp hA with ⟨hAP, ⟨v, hv⟩⟩
    have hvI : v ∈ I.biUnion id :=
      (mem_powersetCard.mp (mem_partCrossEdges.mp he).1).1 (hfe (mem_inter.mp hv).1)
    rcases mem_biUnion.mp hvI with ⟨B, hBI, hvB⟩
    rwa [P₁.eq_of_mem_parts hAP (hI hBI) (mem_inter.mp hv).2 hvB]
  have hScard : #S = s := (mem_powersetCard.mp (mem_partCrossEdges_partsOfEdge hfcross).1).2
  refine ⟨S, mem_powersetCard.mpr ⟨hSI, hScard⟩, ?_⟩
  have hfsub : f ⊆ e ∩ S.biUnion id := fun v hv ↦ by
    refine mem_inter.mpr ⟨hfe hv, ?_⟩
    obtain ⟨A, hA, hvA⟩ := P₁.exists_mem (mem_univ v)
    exact mem_biUnion.mpr ⟨A, mem_partsOfEdge.mpr ⟨hA, ⟨v, mem_inter.mpr ⟨hv, hvA⟩⟩⟩, hvA⟩
  have heS := inter_biUnion_mem_partCrossEdges hI hSI he
  have heScard : #(e ∩ S.biUnion id) = s := by
    rw [(mem_powersetCard.mp (mem_partCrossEdges.mp heS).1).2, hScard]
  exact eq_of_subset_of_card_le hfsub (by rw [hfs, heScard])

/-- Congruence of `polyads P₁ cell a m`: depends only on `a i` and `cell i` for `i ∈ Icc 2 m`. -/
lemma polyads_congr {P₁ : Finpartition (univ : Finset V)}
    {cell cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a a' : ℕ → ℕ} :
    ∀ m : ℕ, (∀ i ∈ Icc 2 m, a i = a' i) →
      (∀ i ∈ Icc 2 m, ∀ P c, c < a i → cell i P c = cell' i P c) →
      polyads P₁ cell a m = polyads P₁ cell' a' m
  | 0, _, _ => by rfl
  | 1, _, _ => by rfl
  | m + 2, ha, hcell => by
    have hprev : polyads P₁ cell a (m + 1) = polyads P₁ cell' a' (m + 1) :=
      polyads_congr (m + 1)
        (fun i hi ↦ ha i (mem_Icc.mpr
          ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.le_succ _)⟩))
        (fun i hi ↦ hcell i (mem_Icc.mpr
          ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.le_succ _)⟩))
    have ha2 : a (m + 2) = a' (m + 2) := ha (m + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hpc :
        ((polyads P₁ cell a (m + 1)).biUnion fun Phat ↦
          (range (a (m + 2))).image fun c ↦ cell (m + 2) Phat c) =
        ((polyads P₁ cell' a' (m + 1)).biUnion fun Phat ↦
          (range (a' (m + 2))).image fun c ↦ cell' (m + 2) Phat c) := by
      rw [hprev, ← ha2]
      refine biUnion_congr rfl fun Phat _ ↦ image_congr fun c hc ↦ ?_
      exact hcell (m + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩) Phat c (mem_range.mp hc)
    rw [polyads_add_two, polyads_add_two]
    dsimp only
    rw [hpc]

/-- Elementary binomial upper bound `n.choose j ≤ n ^ j`. -/
lemma nat_choose_le_pow (n j : ℕ) : n.choose j ≤ n ^ j := by
  calc n.choose j ≤ j.factorial * n.choose j := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
    _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
    _ ≤ n ^ j := Nat.descFactorial_le_pow n j

/-- Recursive upper bound on `#(polyads P₁ cell a m)` when `#P₁.parts ≤ T` and `a j ≤ T`. -/
def polyadCardBound (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => T ^ 2
  | m + 2 => T ^ (m + 3) * (polyadCardBound T (m + 1) * T + 1) ^ (m + 3)

/-- Unfolding at `0` for `polyadCardBound`. -/
@[simp] lemma polyadCardBound_zero (T : ℕ) : polyadCardBound T 0 = 0 := by rfl

/-- Unfolding at `1` for `polyadCardBound`. -/
@[simp] lemma polyadCardBound_one (T : ℕ) : polyadCardBound T 1 = T ^ 2 := by rfl

/-- Cardinality upper bound `#(polyads P₁ cell a m) ≤ polyadCardBound T m`. -/
lemma card_polyads_le {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a : ℕ → ℕ} {T : ℕ}
    (hP : #P₁.parts ≤ T) :
    ∀ m : ℕ, (∀ j ∈ Icc 2 m, a j ≤ T) → #(polyads P₁ cell a m) ≤ polyadCardBound T m
  | 0, _ => by simp
  | 1, _ => by
    rw [polyads_one, polyadCardBound_one]
    refine card_image_le.trans ?_
    rw [card_powersetCard]
    calc (#P₁.parts).choose 2 ≤ (#P₁.parts) ^ 2 := nat_choose_le_pow _ _
      _ ≤ T ^ 2 := Nat.pow_le_pow_left hP 2
  | m + 2, ha => by
    rw [polyads_add_two, polyadCardBound]
    dsimp only
    set prevCells := (polyads P₁ cell a (m + 1)).biUnion fun Phat ↦
      (range (a (m + 2))).image fun c ↦ cell (m + 2) Phat c
    have hprev_poly : #(polyads P₁ cell a (m + 1)) ≤ polyadCardBound T (m + 1) :=
      card_polyads_le hP (m + 1) fun j hj ↦
        ha j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩)
    have hprev : #prevCells ≤ polyadCardBound T (m + 1) * T := by
      refine card_biUnion_le.trans ?_
      calc ∑ Phat ∈ polyads P₁ cell a (m + 1),
              #((range (a (m + 2))).image fun c ↦ cell (m + 2) Phat c)
          ≤ ∑ _Phat ∈ polyads P₁ cell a (m + 1), a (m + 2) :=
            sum_le_sum fun _ _ ↦ card_image_le.trans (by rw [card_range])
        _ = #(polyads P₁ cell a (m + 1)) * a (m + 2) := by rw [sum_const, smul_eq_mul]
        _ ≤ polyadCardBound T (m + 1) * T :=
            Nat.mul_le_mul hprev_poly (ha (m + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
    refine card_biUnion_le.trans ?_
    have hterm : ∀ I ∈ P₁.parts.powersetCard (m + 3),
        #((Fintype.piFinset fun J : I.powersetCard (m + 2) ↦
          prevCells.filter fun C ↦ C ⊆ partCrossEdges J.val (m + 2)).image
            fun choice ↦ univ.biUnion fun J ↦ choice J) ≤
          (polyadCardBound T (m + 1) * T + 1) ^ (m + 3) := fun I hI ↦ by
      refine card_image_le.trans ?_
      rw [Fintype.card_piFinset]
      have hcardJ : Fintype.card (I.powersetCard (m + 2)) = m + 3 := by
        rw [Fintype.card_coe, card_powersetCard, (mem_powersetCard.mp hI).2,
          Nat.choose_succ_self_right]
      calc ∏ J : I.powersetCard (m + 2),
              #(prevCells.filter fun C ↦ C ⊆ partCrossEdges J.val (m + 2))
          ≤ ∏ _J : I.powersetCard (m + 2), (polyadCardBound T (m + 1) * T + 1) :=
            prod_le_prod fun _ _ ↦
              (card_le_card (filter_subset _ _)).trans (hprev.trans (Nat.le_succ _))
        _ = (polyadCardBound T (m + 1) * T + 1) ^ (m + 3) := by
            rw [prod_const, card_univ, hcardJ]
    calc ∑ I ∈ P₁.parts.powersetCard (m + 3), _
        ≤ ∑ _I ∈ P₁.parts.powersetCard (m + 3), (polyadCardBound T (m + 1) * T + 1) ^ (m + 3) :=
          sum_le_sum hterm
      _ = #(P₁.parts.powersetCard (m + 3)) * (polyadCardBound T (m + 1) * T + 1) ^ (m + 3) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ T ^ (m + 3) * (polyadCardBound T (m + 1) * T + 1) ^ (m + 3) := by
          gcongr
          rw [card_powersetCard]
          exact (nat_choose_le_pow _ _).trans (Nat.pow_le_pow_left hP _)

/-- Every `m`-polyad (`m ≥ 1`) has a part set `I ∈ P₁.parts.powersetCard (m + 1)` such that every
edge of the polyad lies in `partCrossEdges J m` for some `J ∈ I.powersetCard m` (when `m ≥ 2`) or
in `(I.biUnion id).powersetCard 1` (when `m = 1`). -/
lemma polyad_card_le_of_equipartition {P₁ : Finpartition (univ : Finset V)}
    (hEq : P₁.IsEquipartition) {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {a : ℕ → ℕ} {j : ℕ} (hj : 2 ≤ j) {Phat : Finset (Finset V)}
    (hPhat : Phat ∈ polyads P₁ cell a (j - 1)) :
    #Phat ≤ j * (Fintype.card V / #P₁.parts + 1) ^ (j - 1) := by
  have hpart : ∀ A ∈ P₁.parts, #A ≤ Fintype.card V / #P₁.parts + 1 := fun A hA ↦ by
    simpa [card_univ] using hEq.card_part_le_average_add_one hA
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  cases m with
  | zero =>
    rw [show 0 + 2 - 1 = 1 from rfl, polyads_one] at hPhat
    rcases mem_image.mp hPhat with ⟨I, hI, rfl⟩
    obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hI).2
    have hA : A ∈ P₁.parts := (mem_powersetCard.mp hI).1 (mem_insert_self A {B})
    have hB : B ∈ P₁.parts := (mem_powersetCard.mp hI).1 (mem_insert_of_mem (mem_singleton_self B))
    rw [show ({A, B} : Finset (Finset V)).biUnion id = A ∪ B by simp,
      card_powersetCard, Nat.choose_one_right, pow_one]
    have hle := (card_union_le A B).trans (Nat.add_le_add (hpart A hA) (hpart B hB))
    omega
  | succ m =>
    rw [show m + 1 + 2 - 1 = m + 2 from rfl, polyads_add_two] at hPhat
    dsimp only at hPhat
    rcases mem_biUnion.mp hPhat with ⟨I, hI, hmem⟩
    rcases mem_image.mp hmem with ⟨choice, hchoice, rfl⟩
    have hIsub : I ⊆ P₁.parts := (mem_powersetCard.mp hI).1
    have hIcard : #I = m + 3 := (mem_powersetCard.mp hI).2
    refine card_biUnion_le.trans ?_
    have hle : ∀ J : I.powersetCard (m + 2),
        #(choice J) ≤ (Fintype.card V / #P₁.parts + 1) ^ (m + 2) := fun J ↦ by
      have hsub : choice J ⊆ partCrossEdges J.val (m + 2) :=
        (mem_filter.mp (Fintype.mem_piFinset.mp hchoice J)).2
      have hJsub : J.val ⊆ P₁.parts := (mem_powersetCard.mp J.property).1.trans hIsub
      have hJcard : #J.val = m + 2 := (mem_powersetCard.mp J.property).2
      refine (card_le_card hsub).trans ?_
      rw [card_partCrossEdges hJsub hJcard]
      calc ∏ A ∈ J.val, #A ≤ ∏ _A ∈ J.val, (Fintype.card V / #P₁.parts + 1) :=
            prod_le_prod fun A hA ↦ hpart A (hJsub hA)
        _ = (Fintype.card V / #P₁.parts + 1) ^ (m + 2) := by rw [prod_const, hJcard]
    calc ∑ J : I.powersetCard (m + 2), #(choice J)
        ≤ ∑ _J : I.powersetCard (m + 2), (Fintype.card V / #P₁.parts + 1) ^ (m + 2) :=
          sum_le_sum fun J _ ↦ hle J
      _ = (m + 3) * (Fintype.card V / #P₁.parts + 1) ^ (m + 2) := by
          rw [sum_const, card_univ, Fintype.card_coe, card_powersetCard, hIcard,
            Nat.choose_succ_self_right, smul_eq_mul]

/-- The set of all `j`-cells generated by a polyadic partition family `(P₁, cell, a)`. -/
def levelCells (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)) (a : ℕ → ℕ) (j : ℕ) :
    Finset (Finset (Finset V)) :=
  (polyads P₁ cell a (j - 1)).biUnion fun Phat ↦ (range (a j)).image fun c ↦ cell j Phat c

/-- Membership characterization for `levelCells P₁ cell a j`. -/
@[simp, grind =] lemma mem_levelCells {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a : ℕ → ℕ} {j : ℕ}
    {C : Finset (Finset V)} :
    C ∈ levelCells P₁ cell a j ↔
      ∃ Phat ∈ polyads P₁ cell a (j - 1), ∃ c < a j, cell j Phat c = C := by
  simp [levelCells]

/-- Every element of a polyad at level `j - 1` (`j ≥ 3`) is a cross-edge of `P₁` of size `j - 1`. -/
lemma mem_crossEdges_of_mem_polyad {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a : ℕ → ℕ}
    {j : ℕ} (hj : 3 ≤ j) {Phat : Finset (Finset V)}
    (hPhat : Phat ∈ polyads P₁ cell a (j - 1)) {f : Finset V} (hf : f ∈ Phat) :
    f ∈ crossEdges P₁ (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 from rfl, polyads_add_two] at hPhat
  dsimp only at hPhat
  rcases mem_biUnion.mp hPhat with ⟨I, hI, hmem⟩
  rcases mem_image.mp hmem with ⟨choice, hchoice, rfl⟩
  rcases mem_biUnion.mp hf with ⟨J, _, hfJ⟩
  have hsub := (mem_filter.mp (Fintype.mem_piFinset.mp hchoice J)).2
  exact partCrossEdges_subset_crossEdges
    ((mem_powersetCard.mp J.property).1.trans (mem_powersetCard.mp hI).1) (m + 2) (hsub hfJ)

/-- Exact gluing intersection identity for `j ≥ 3` across arbitrary refinements `(P₁, P₁')`. -/
lemma polyadSupportedCliques_inter_ge_three {P₁ P₁' : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a : ℕ → ℕ}
    {j : ℕ} (hj : 3 ≤ j) {Phat Q Qhat : Finset (Finset V)}
    (hPhat : Phat ∈ polyads P₁ cell a (j - 1)) (hQ : Q ⊆ Phat) :
    polyadSupportedCliques P₁ j Q ∩ polyadSupportedCliques P₁' j Qhat =
      polyadSupportedCliques P₁' j (Q ∩ Qhat) := by
  ext e
  simp only [mem_inter, mem_polyadSupportedCliques, mem_supportedCliques, subset_inter_iff]
  refine ⟨fun ⟨⟨⟨heP, heQ⟩, _⟩, ⟨⟨_, heQh⟩, heC'⟩⟩ ↦ ⟨⟨heP, heQ, heQh⟩, heC'⟩,
    fun ⟨⟨heP, heQ, heQh⟩, heC'⟩ ↦ ⟨⟨⟨heP, heQ⟩, ?_⟩, ⟨⟨heP, heQh⟩, heC'⟩⟩⟩
  refine mem_crossEdges.mpr ⟨heP, fun A hA ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
  have hcarde : #e = j := (mem_powersetCard.mp heP).2
  have hne_sdiff : (e \ {u, v}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (insert_subset (mem_inter.mp hu).1
      (singleton_subset_iff.mpr (mem_inter.mp hv).1)), hcarde, card_pair huv]
    omega
  obtain ⟨w, hw⟩ := hne_sdiff
  have hwe : w ∈ e := (mem_sdiff.mp hw).1
  have hwu : w ≠ u := fun h ↦ (mem_sdiff.mp hw).2 (by subst h; simp)
  have hwv : w ≠ v := fun h ↦ (mem_sdiff.mp hw).2 (by subst h; simp)
  let f := e.erase w
  have hf : f ∈ e.powersetCard (j - 1) :=
    mem_powersetCard.mpr ⟨erase_subset w e, by rw [card_erase_of_mem hwe, hcarde]⟩
  have hfcross : f ∈ crossEdges P₁ (j - 1) :=
    mem_crossEdges_of_mem_polyad hj hPhat (hQ (heQ hf))
  have h2le : 2 ≤ #(f ∩ A) := by
    rw [← card_pair huv]
    refine card_le_card (insert_subset ?_ (singleton_subset_iff.mpr ?_))
    · exact mem_inter.mpr ⟨mem_erase.mpr ⟨hwu.symm, (mem_inter.mp hu).1⟩, (mem_inter.mp hu).2⟩
    · exact mem_inter.mpr ⟨mem_erase.mpr ⟨hwv.symm, (mem_inter.mp hv).1⟩, (mem_inter.mp hv).2⟩
  have hle1 := (mem_crossEdges.mp hfcross).2 A hA
  omega

/-- Exact gluing intersection identity for `j = 2` when `A' ⊆ A` and `B' ⊆ B`. -/
lemma polyadSupportedCliques_inter_two {P₁ P₁' : Finpartition (univ : Finset V)}
    {A B A' B' : Finset V}
    (hA : A ∈ P₁.parts) (hB : B ∈ P₁.parts) (hAB : A ≠ B)
    (hA' : A' ∈ P₁'.parts) (hB' : B' ∈ P₁'.parts) (hA'A : A' ⊆ A) (hB'B : B' ⊆ B)
    {Q : Finset (Finset V)} :
    polyadSupportedCliques P₁ 2 Q ∩ polyadSupportedCliques P₁' 2 ((A' ∪ B').powersetCard 1) =
      polyadSupportedCliques P₁' 2 (Q ∩ (A' ∪ B').powersetCard 1) := by
  ext e
  simp only [mem_inter, mem_polyadSupportedCliques, mem_supportedCliques, subset_inter_iff]
  refine ⟨fun ⟨⟨⟨heP, heQ⟩, _⟩, ⟨⟨_, heQh⟩, heC'⟩⟩ ↦ ⟨⟨heP, heQ, heQh⟩, heC'⟩,
    fun ⟨⟨heP, heQ, heQh⟩, heC'⟩ ↦ ⟨⟨⟨heP, heQ⟩, ?_⟩, ⟨⟨heP, heQh⟩, heC'⟩⟩⟩
  refine mem_crossEdges.mpr ⟨heP, fun C hC ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp heP).2
  have hx : x ∈ A' ∪ B' := (mem_powersetCard.mp (heQh (mem_powersetCard.mpr
    ⟨singleton_subset_iff.mpr (mem_insert_self x {y}), card_singleton x⟩))).1 (mem_singleton_self x)
  have hy : y ∈ A' ∪ B' := (mem_powersetCard.mp (heQh (mem_powersetCard.mpr
    ⟨singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self y)), card_singleton y⟩))).1
    (mem_singleton_self y)
  have hns' : ∀ D ∈ P₁'.parts, x ∈ D → y ∈ D → False := fun D hD hxD hyD ↦ by
    have := (mem_crossEdges.mp heC').2 D hD
    rw [inter_eq_left.mpr (insert_subset hxD (singleton_subset_iff.mpr hyD)), card_pair hxy] at this
    omega
  have hdiff : ∀ {u v : V}, u ∈ A → v ∈ B → #({u, v} ∩ C) ≤ 1 := fun {u v} hu hv ↦ by
    by_cases huC : u ∈ C
    · have hvC : v ∉ C := fun h ↦
        hAB ((P₁.eq_of_mem_parts hA hC hu huC).trans (P₁.eq_of_mem_parts hC hB h hv))
      rw [insert_inter_of_mem huC, singleton_inter_of_notMem hvC]
      simp
    · rw [insert_inter_of_notMem huC]
      exact (card_le_card inter_subset_left).trans (card_singleton v).le
  rcases mem_union.mp hx with hxA' | hxB' <;> rcases mem_union.mp hy with hyA' | hyB'
  · exact (hns' A' hA' hxA' hyA').elim
  · exact hdiff (hA'A hxA') (hB'B hyB')
  · rw [pair_comm]; exact hdiff (hA'A hyA') (hB'B hxB')
  · exact (hns' B' hB' hxB' hyB').elim

/-- For any `Phat ∈ polyads P₁ cell a 1`, `polyadSupportedCliques P₁ 2 Phat` equals
`partCrossEdges I 2` for its underlying part pair `I`. -/
lemma polyadSupportedCliques_two_eq_partCrossEdges {P₁ : Finpartition (univ : Finset V)}
    {I : Finset (Finset V)} (hI : I ∈ P₁.parts.powersetCard 2) :
    polyadSupportedCliques P₁ 2 ((I.biUnion id).powersetCard 1) = partCrossEdges I 2 := by
  obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hI).2
  have hA : A ∈ P₁.parts := (mem_powersetCard.mp hI).1 (mem_insert_self A {B})
  have hB : B ∈ P₁.parts := (mem_powersetCard.mp hI).1 (mem_insert_of_mem (mem_singleton_self B))
  have hdisj : Disjoint A B := P₁.disjoint hA hB hAB
  ext e
  simp only [mem_polyadSupportedCliques, mem_supportedCliques, mem_crossEdges, mem_partCrossEdges,
    mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨⟨he2, he1⟩, _, hcross⟩
    have hesub : e ⊆ ({A, B} : Finset (Finset V)).biUnion id := fun v hv ↦
      (mem_powersetCard.mp (he1 (mem_powersetCard.mpr
        ⟨singleton_subset_iff.mpr hv, card_singleton v⟩))).1 (mem_singleton_self v)
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
    have hbi : ({A, B} : Finset (Finset V)).biUnion id = A ∪ B := by simp
    rw [hbi] at hesub
    have hx := hesub (mem_insert_self x {y})
    have hy := hesub (mem_insert_of_mem (mem_singleton_self y))
    have hns : ∀ C ∈ P₁.parts, x ∈ C → y ∈ C → False := fun C hC hxC hyC ↦ by
      have := hcross C hC
      rw [inter_eq_left.mpr (insert_subset hxC (singleton_subset_iff.mpr hyC)),
        card_pair hxy] at this
      omega
    refine ⟨⟨by rwa [hbi], card_pair hxy⟩, fun C hC ↦ ?_⟩
    rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
    · exact (hns A hA hxA hyA).elim
    · rcases mem_insert.mp hC with rfl | hCB
      · simp [insert_inter_of_mem hxA,
          singleton_inter_of_notMem (Finset.disjoint_left.mp hdisj.symm hyB)]
      · rw [mem_singleton.mp hCB]
        simp [insert_inter_of_notMem (Finset.disjoint_left.mp hdisj hxA),
          singleton_inter_of_mem hyB]
    · rcases mem_insert.mp hC with rfl | hCB
      · simp [insert_inter_of_notMem (Finset.disjoint_left.mp hdisj.symm hxB),
          singleton_inter_of_mem hyA]
      · rw [mem_singleton.mp hCB]
        simp [insert_inter_of_mem hxB,
          singleton_inter_of_notMem (Finset.disjoint_left.mp hdisj hyA)]
    · exact (hns B hB hxB hyB).elim
  · rintro ⟨⟨hesub, he2⟩, htrans⟩
    have hcr := partCrossEdges_subset_crossEdges (mem_powersetCard.mp hI).1 2
      (mem_partCrossEdges.mpr ⟨mem_powersetCard.mpr ⟨hesub, he2⟩, htrans⟩)
    exact ⟨⟨he2, fun f hf ↦ mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hf).1.trans hesub, (mem_powersetCard.mp hf).2⟩⟩,
      he2, (mem_crossEdges.mp hcr).2⟩

/-- Every polyad `Phat ∈ polyads P₁ cell a (j - 1)` (`j ≥ 2`) has its supported cliques contained
in `partCrossEdges I j` for some `I ∈ P₁.parts.powersetCard j`. -/
lemma polyadSupportedCliques_subset_partCrossEdges {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a : ℕ → ℕ}
    {j : ℕ} (hj : 2 ≤ j) {Phat : Finset (Finset V)}
    (hPhat : Phat ∈ polyads P₁ cell a (j - 1)) :
    ∃ I ∈ P₁.parts.powersetCard j, polyadSupportedCliques P₁ j Phat ⊆ partCrossEdges I j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  cases m with
  | zero =>
    rw [show 0 + 2 - 1 = 1 from rfl, polyads_one] at hPhat
    rcases mem_image.mp hPhat with ⟨I, hI, rfl⟩
    exact ⟨I, hI, (polyadSupportedCliques_two_eq_partCrossEdges hI).subset⟩
  | succ m =>
    rw [show m + 1 + 2 - 1 = m + 2 from rfl, polyads_add_two] at hPhat
    dsimp only at hPhat
    rcases mem_biUnion.mp hPhat with ⟨I, hI, hmem⟩
    rcases mem_image.mp hmem with ⟨choice, hchoice, rfl⟩
    refine ⟨I, hI, fun e he ↦ ?_⟩
    rcases mem_polyadSupportedCliques.mp he with ⟨heS, heC⟩
    rcases mem_supportedCliques.mp heS with ⟨heP, hesub⟩
    have hecard : #e = m + 3 := (mem_powersetCard.mp heP).2
    have hve : e ⊆ I.biUnion id := fun v hv ↦ by
      have hne : (e.erase v).Nonempty := by
        rw [← card_pos, card_erase_of_mem hv, hecard]; omega
      obtain ⟨w, hw⟩ := hne
      have hwe : w ∈ e := (mem_erase.mp hw).2
      have hvw : v ∈ e.erase w := mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, hv⟩
      have hf : e.erase w ∈ e.powersetCard (m + 2) :=
        mem_powersetCard.mpr ⟨erase_subset w e, by rw [card_erase_of_mem hwe, hecard]; rfl⟩
      rcases mem_biUnion.mp (hesub hf) with ⟨J, _, hJ⟩
      have hsubJ := (mem_filter.mp (Fintype.mem_piFinset.mp hchoice J)).2 hJ
      have hfv := (mem_powersetCard.mp (mem_partCrossEdges.mp hsubJ).1).1 hvw
      rcases mem_biUnion.mp hfv with ⟨A, hAJ, hvA⟩
      exact mem_biUnion.mpr ⟨A, (mem_powersetCard.mp J.property).1 hAJ, hvA⟩
    have hparts_sub : partsOfEdge P₁ e ⊆ I := fun A hA ↦ by
      rcases mem_partsOfEdge.mp hA with ⟨hAP, ⟨v, hv⟩⟩
      rcases mem_biUnion.mp (hve (mem_inter.mp hv).1) with ⟨B, hBI, hvB⟩
      rwa [P₁.eq_of_mem_parts hAP ((mem_powersetCard.mp hI).1 hBI) (mem_inter.mp hv).2 hvB]
    have hpe := mem_partCrossEdges_partsOfEdge heC
    have hpeq : partsOfEdge P₁ e = I := eq_of_subset_of_card_le hparts_sub <| by
      rw [(mem_powersetCard.mp hpe.1).2, (mem_powersetCard.mp hI).2]
    exact hpeq ▸ hpe.2

/-- Exact partition of `crossEdges P₁ j` by `polyadSupportedCliques P₁ j Phat` and pairwise
disjointness of `levelCells` for every `IsPolyadicPartitionFamily`. -/
theorem isPolyadicPartitionFamily_structure {k : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell) :
    ∀ j, 2 ≤ j → j ≤ k →
      ((∀ Phat₁ ∈ polyads P₁ cell a (j - 1), ∀ Phat₂ ∈ polyads P₁ cell a (j - 1),
          Phat₁ ≠ Phat₂ →
          Disjoint (polyadSupportedCliques P₁ j Phat₁) (polyadSupportedCliques P₁ j Phat₂)) ∧
        (polyads P₁ cell a (j - 1)).biUnion (polyadSupportedCliques P₁ j) = crossEdges P₁ j) ∧
      (j ≤ k - 1 →
        (∀ C₁ ∈ levelCells P₁ cell a j, ∀ C₂ ∈ levelCells P₁ cell a j,
          C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
        (levelCells P₁ cell a j).biUnion id = crossEdges P₁ j) := by
  intro j hj hjk
  induction j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hcell_part : ∀ (hm : m + 2 ≤ k - 1),
          (∀ Phat₁ ∈ polyads P₁ cell a (m + 1), ∀ Phat₂ ∈ polyads P₁ cell a (m + 1),
            Phat₁ ≠ Phat₂ →
            Disjoint (polyadSupportedCliques P₁ (m + 2) Phat₁)
              (polyadSupportedCliques P₁ (m + 2) Phat₂)) →
          (polyads P₁ cell a (m + 1)).biUnion (polyadSupportedCliques P₁ (m + 2)) =
            crossEdges P₁ (m + 2) →
          (∀ C₁ ∈ levelCells P₁ cell a (m + 2), ∀ C₂ ∈ levelCells P₁ cell a (m + 2),
            C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
          (levelCells P₁ cell a (m + 2)).biUnion id = crossEdges P₁ (m + 2) := by
        intro hm hdisjP hbiP
        have hfam_m := hFam.2.2.2.2 (m + 2) (mem_Icc.mpr ⟨by omega, hm⟩)
        constructor
        · intro C₁ hC₁ C₂ hC₂ hne
          rcases mem_levelCells.mp hC₁ with ⟨P₁h, hP₁h, c₁, hc₁, rfl⟩
          rcases mem_levelCells.mp hC₂ with ⟨P₂h, hP₂h, c₂, hc₂, rfl⟩
          by_cases hPP : P₁h = P₂h
          · subst hPP
            have hcc : c₁ ≠ c₂ := fun h ↦ hne (congrArg _ h)
            exact (hfam_m P₁h hP₁h).2 c₁ hc₁ c₂ hc₂ hcc
          · have hsub₁ : cell (m + 2) P₁h c₁ ⊆ polyadSupportedCliques P₁ (m + 2) P₁h := by
              rw [← (hfam_m P₁h hP₁h).1]
              exact subset_biUnion_of_mem _ (mem_range.mpr hc₁)
            have hsub₂ : cell (m + 2) P₂h c₂ ⊆ polyadSupportedCliques P₁ (m + 2) P₂h := by
              rw [← (hfam_m P₂h hP₂h).1]
              exact subset_biUnion_of_mem _ (mem_range.mpr hc₂)
            exact (hdisjP P₁h hP₁h P₂h hP₂h hPP).mono hsub₁ hsub₂
        · rw [← hbiP]
          ext e
          simp only [mem_biUnion, mem_levelCells, id_eq]
          constructor
          · rintro ⟨C, ⟨Phat, hPhat, c, hc, rfl⟩, heC⟩
            refine ⟨Phat, hPhat, ?_⟩
            rw [← (hfam_m Phat hPhat).1]
            exact mem_biUnion.mpr ⟨c, mem_range.mpr hc, heC⟩
          · rintro ⟨Phat, hPhat, heK⟩
            rw [← (hfam_m Phat hPhat).1] at heK
            rcases mem_biUnion.mp heK with ⟨c, hc, heC⟩
            exact ⟨cell (m + 2) Phat c, ⟨Phat, hPhat, c, mem_range.mp hc, rfl⟩, heC⟩
      cases m with
      | zero =>
        have hdisjP : ∀ Phat₁ ∈ polyads P₁ cell a 1, ∀ Phat₂ ∈ polyads P₁ cell a 1,
            Phat₁ ≠ Phat₂ →
            Disjoint (polyadSupportedCliques P₁ 2 Phat₁) (polyadSupportedCliques P₁ 2 Phat₂) := by
          intro Phat₁ h₁ Phat₂ h₂ hne
          rw [polyads_one] at h₁ h₂
          rcases mem_image.mp h₁ with ⟨I₁, hI₁, rfl⟩
          rcases mem_image.mp h₂ with ⟨I₂, hI₂, rfl⟩
          have hI12 : I₁ ≠ I₂ := fun h ↦ hne (by rw [h])
          rw [polyadSupportedCliques_two_eq_partCrossEdges hI₁,
            polyadSupportedCliques_two_eq_partCrossEdges hI₂]
          exact partCrossEdges_disjoint (mem_powersetCard.mp hI₁).1
            (mem_powersetCard.mp hI₂).1 hI12 2
        have hbiP : (polyads P₁ cell a 1).biUnion (polyadSupportedCliques P₁ 2) =
            crossEdges P₁ 2 := by
          rw [← biUnion_partCrossEdges_eq_crossEdges P₁ 2]
          ext e
          simp only [polyads_one, mem_biUnion, mem_image]
          constructor
          · rintro ⟨_, ⟨I, hI, rfl⟩, he⟩
            exact ⟨I, hI, (polyadSupportedCliques_two_eq_partCrossEdges hI) ▸ he⟩
          · rintro ⟨I, hI, he⟩
            exact ⟨(I.biUnion id).powersetCard 1, ⟨I, hI, rfl⟩,
              (polyadSupportedCliques_two_eq_partCrossEdges hI).symm ▸ he⟩
        exact ⟨⟨hdisjP, hbiP⟩, fun hm ↦ hcell_part hm hdisjP hbiP⟩
      | succ m =>
        obtain ⟨⟨_, _⟩, hprev_fn⟩ := ih (by omega) (by omega)
        obtain ⟨hdisjC, hbiC⟩ := hprev_fn (by omega)
        have hdisjP : ∀ Phat₁ ∈ polyads P₁ cell a (m + 2),
            ∀ Phat₂ ∈ polyads P₁ cell a (m + 2), Phat₁ ≠ Phat₂ →
            Disjoint (polyadSupportedCliques P₁ (m + 3) Phat₁)
              (polyadSupportedCliques P₁ (m + 3) Phat₂) := by
          intro Phat₁ h₁ Phat₂ h₂ hne
          refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
          rw [polyads_add_two] at h₁ h₂
          dsimp only at h₁ h₂
          rcases mem_biUnion.mp h₁ with ⟨I₁, hI₁, hmem₁⟩
          rcases mem_image.mp hmem₁ with ⟨choice₁, hch₁, rfl⟩
          rcases mem_biUnion.mp h₂ with ⟨I₂, hI₂, hmem₂⟩
          rcases mem_image.mp hmem₂ with ⟨choice₂, hch₂, rfl⟩
          have hmem_part : ∀ (I : Finset (Finset V)) (hI : I ∈ P₁.parts.powersetCard (m + 3))
              (choice : I.powersetCard (m + 2) → Finset (Finset V)),
              (∀ J : I.powersetCard (m + 2), choice J ⊆ partCrossEdges J.val (m + 2)) →
              e ∈ polyadSupportedCliques P₁ (m + 3) (univ.biUnion choice) →
              e ∈ partCrossEdges I (m + 3) := by
            intro I hI choice hsubC he
            have hve : e ⊆ I.biUnion id := fun v hv ↦ by
              have hne_er : (e.erase v).Nonempty := by
                rw [← card_pos, card_erase_of_mem hv,
                  (mem_powersetCard.mp (mem_supportedCliques.mp
                    (mem_polyadSupportedCliques.mp he).1).1).2]; omega
              obtain ⟨w, hw⟩ := hne_er
              have hwe : w ∈ e := (mem_erase.mp hw).2
              have hf : e.erase w ∈ e.powersetCard (m + 2) :=
                mem_powersetCard.mpr ⟨erase_subset w e, by
                  rw [card_erase_of_mem hwe,
                    (mem_powersetCard.mp (mem_supportedCliques.mp
                      (mem_polyadSupportedCliques.mp he).1).1).2]; rfl⟩
              rcases mem_biUnion.mp ((mem_supportedCliques.mp
                (mem_polyadSupportedCliques.mp he).1).2 hf) with ⟨J, _, hJ⟩
              have hfv := (mem_powersetCard.mp (mem_partCrossEdges.mp (hsubC J hJ)).1).1
                (mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, hv⟩)
              rcases mem_biUnion.mp hfv with ⟨A, hAJ, hvA⟩
              exact mem_biUnion.mpr ⟨A, (mem_powersetCard.mp J.property).1 hAJ, hvA⟩
            have hsubI : partsOfEdge P₁ e ⊆ I := fun A hA ↦ by
              rcases mem_partsOfEdge.mp hA with ⟨hAP, ⟨v, hv⟩⟩
              rcases mem_biUnion.mp (hve (mem_inter.mp hv).1) with ⟨B, hBI, hvB⟩
              rwa [P₁.eq_of_mem_parts hAP ((mem_powersetCard.mp hI).1 hBI)
                (mem_inter.mp hv).2 hvB]
            have hpe := mem_partCrossEdges_partsOfEdge (mem_polyadSupportedCliques.mp he).2
            have hpeq : partsOfEdge P₁ e = I := eq_of_subset_of_card_le hsubI <| by
              rw [(mem_powersetCard.mp hpe.1).2, (mem_powersetCard.mp hI).2]
            exact hpeq ▸ hpe.2
          have heI₁ : e ∈ partCrossEdges I₁ (m + 3) :=
            hmem_part I₁ hI₁ choice₁
              (fun J ↦ (mem_filter.mp (Fintype.mem_piFinset.mp hch₁ J)).2) he₁
          have heI₂ : e ∈ partCrossEdges I₂ (m + 3) :=
            hmem_part I₂ hI₂ choice₂
              (fun J ↦ (mem_filter.mp (Fintype.mem_piFinset.mp hch₂ J)).2) he₂
          have hIeq : I₁ = I₂ :=
            (partsOfEdge_eq_of_mem_partCrossEdges (mem_powersetCard.mp hI₁).1 heI₁).symm.trans
              (partsOfEdge_eq_of_mem_partCrossEdges (mem_powersetCard.mp hI₂).1 heI₂)
          subst hIeq
          have hcheq : ∀ J : I₁.powersetCard (m + 2), choice₁ J = choice₂ J := fun J ↦ by
            let f := e ∩ J.val.biUnion id
            have hfJ : f ∈ partCrossEdges J.val (m + 2) := by
              simpa only [(mem_powersetCard.mp J.property).2] using
                inter_biUnion_mem_partCrossEdges (mem_powersetCard.mp hI₁).1
                  (mem_powersetCard.mp J.property).1 heI₁
            have hfe : f ∈ e.powersetCard (m + 2) :=
              mem_powersetCard.mpr ⟨inter_subset_left,
                (mem_powersetCard.mp (mem_partCrossEdges.mp hfJ).1).2⟩
            have hmem_ch : ∀ (ch : I₁.powersetCard (m + 2) → Finset (Finset V)),
                (∀ J' : I₁.powersetCard (m + 2), ch J' ⊆ partCrossEdges J'.val (m + 2)) →
                e ∈ polyadSupportedCliques P₁ (m + 3) (univ.biUnion ch) → f ∈ ch J := by
              intro ch hsubC he
              rcases mem_biUnion.mp ((mem_supportedCliques.mp
                (mem_polyadSupportedCliques.mp he).1).2 hfe) with ⟨J', _, hfJ'⟩
              have hJJ' : J' = J := Subtype.ext <|
                (partsOfEdge_eq_of_mem_partCrossEdges
                  ((mem_powersetCard.mp J'.property).1.trans (mem_powersetCard.mp hI₁).1)
                  (hsubC J' hfJ')).symm.trans
                  (partsOfEdge_eq_of_mem_partCrossEdges
                    ((mem_powersetCard.mp J.property).1.trans (mem_powersetCard.mp hI₁).1) hfJ)
              rwa [← hJJ']
            have hf1 : f ∈ choice₁ J := hmem_ch choice₁
              (fun J' ↦ (mem_filter.mp (Fintype.mem_piFinset.mp hch₁ J')).2) he₁
            have hf2 : f ∈ choice₂ J := hmem_ch choice₂
              (fun J' ↦ (mem_filter.mp (Fintype.mem_piFinset.mp hch₂ J')).2) he₂
            by_contra hneC
            have hC1 : choice₁ J ∈ levelCells P₁ cell a (m + 2) := by
              simpa [levelCells] using (mem_filter.mp (Fintype.mem_piFinset.mp hch₁ J)).1
            have hC2 : choice₂ J ∈ levelCells P₁ cell a (m + 2) := by
              simpa [levelCells] using (mem_filter.mp (Fintype.mem_piFinset.mp hch₂ J)).1
            exact Finset.disjoint_left.mp (hdisjC _ hC1 _ hC2 hneC) hf1 hf2
          exact biUnion_congr rfl fun J _ ↦ hcheq J
        have hbiP : (polyads P₁ cell a (m + 2)).biUnion (polyadSupportedCliques P₁ (m + 3)) =
            crossEdges P₁ (m + 3) := by
          ext e
          simp only [mem_biUnion]
          refine ⟨fun ⟨_, _, heK⟩ ↦ (mem_polyadSupportedCliques.mp heK).2, fun heC ↦ ?_⟩
          obtain ⟨hI, heI⟩ := mem_partCrossEdges_partsOfEdge heC
          set I := partsOfEdge P₁ e
          have hex : ∀ J : I.powersetCard (m + 2),
              ∃ C ∈ levelCells P₁ cell a (m + 2),
                e ∩ J.val.biUnion id ∈ C ∧ C ⊆ partCrossEdges J.val (m + 2) := fun J ↦ by
            let f := e ∩ J.val.biUnion id
            have hfJ : f ∈ partCrossEdges J.val (m + 2) := by
              simpa only [(mem_powersetCard.mp J.property).2] using
                inter_biUnion_mem_partCrossEdges (mem_powersetCard.mp hI).1
                  (mem_powersetCard.mp J.property).1 heI
            have hfcross : f ∈ crossEdges P₁ (m + 2) :=
              partCrossEdges_subset_crossEdges
                ((mem_powersetCard.mp J.property).1.trans (mem_powersetCard.mp hI).1) (m + 2) hfJ
            rw [← hbiC] at hfcross
            rcases mem_biUnion.mp hfcross with ⟨C, hC, hfC⟩
            rcases mem_levelCells.mp hC with ⟨PhatJ, hPhatJ, cJ, hcJ, rfl⟩
            obtain ⟨J', hJ', hsubJ'⟩ := polyadSupportedCliques_subset_partCrossEdges
              (by omega : 2 ≤ m + 2) hPhatJ
            have hcellsub : cell (m + 2) PhatJ cJ ⊆ polyadSupportedCliques P₁ (m + 2) PhatJ := by
              rw [← (hFam.2.2.2.2 (m + 2) (mem_Icc.mpr ⟨by omega, by omega⟩) PhatJ hPhatJ).1]
              exact subset_biUnion_of_mem _ (mem_range.mpr hcJ)
            have hJ'eq : J' = J.val :=
              (partsOfEdge_eq_of_mem_partCrossEdges (mem_powersetCard.mp hJ').1
                (hsubJ' (hcellsub hfC))).symm.trans
                (partsOfEdge_eq_of_mem_partCrossEdges
                  ((mem_powersetCard.mp J.property).1.trans (mem_powersetCard.mp hI).1) hfJ)
            exact ⟨cell (m + 2) PhatJ cJ, hC, hfC, hJ'eq ▸ hcellsub.trans hsubJ'⟩
          let choice : I.powersetCard (m + 2) → Finset (Finset V) := fun J ↦ (hex J).choose
          refine ⟨univ.biUnion choice, ?_, ?_⟩
          · rw [polyads_add_two]
            dsimp only
            refine mem_biUnion.mpr ⟨I, hI, mem_image.mpr ⟨choice, Fintype.mem_piFinset.mpr fun J ↦
              mem_filter.mpr ⟨by simpa [choice, levelCells] using (hex J).choose_spec.1,
                (hex J).choose_spec.2.2⟩, rfl⟩⟩
          · refine mem_polyadSupportedCliques.mpr ⟨mem_supportedCliques.mpr
              ⟨(mem_crossEdges.mp heC).1, fun f hf ↦ ?_⟩, heC⟩
            obtain ⟨S, hS, rfl⟩ :=
              exists_subset_parts_of_mem_powersetCard (mem_powersetCard.mp hI).1 heI hf
            exact mem_biUnion.mpr ⟨⟨S, hS⟩, mem_univ _, (hex ⟨S, hS⟩).choose_spec.2.1⟩
        exact ⟨⟨hdisjP, hbiP⟩, fun hm ↦ hcell_part hm hdisjP hbiP⟩

/-- Compatibility extraction: every `(j - 1)`-polyad with nonempty supported cliques is the top
level of a consistent `I`-partite complex of cells of `(P₁, cell)`. -/
theorem exists_complex_of_nonempty_polyadSupportedCliques {k : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell) {j : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    {Phat : Finset (Finset V)} (hPhat : Phat ∈ polyads P₁ cell a (j - 1))
    (hne : (polyadSupportedCliques P₁ j Phat).Nonempty) :
    ∃ I ∈ P₁.parts.powersetCard j, ∃ C : Finset (Finset V) → Finset (Finset V),
      (∀ S ⊆ I, 2 ≤ #S → #S ≤ j - 1 →
        let PhatS : Finset (Finset V) :=
          if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C
        PhatS ∈ polyads P₁ cell a (#S - 1) ∧
        (∃ c < a #S, C S = cell #S PhatS c) ∧
        C S ⊆ partCrossEdges S #S) ∧
      Phat = (if j = 2 then (I.biUnion id).powersetCard 1 else (I.powersetCard (j - 1)).biUnion C) ∧
      (∀ S ⊆ I, 2 ≤ #S → #S ≤ j →
        let PhatS : Finset (Finset V) :=
          if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C
        ∀ e ∈ partCrossEdges S #S,
          e ∈ polyadSupportedCliques P₁ #S PhatS ↔
            ∀ T ⊆ S, 2 ≤ #T → #T ≤ #S - 1 → e ∩ T.biUnion id ∈ C T) := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  have he₀C : e₀ ∈ crossEdges P₁ j := (mem_polyadSupportedCliques.mp he₀).2
  obtain ⟨hI, he₀I⟩ := mem_partCrossEdges_partsOfEdge he₀C
  set I := partsOfEdge P₁ e₀
  have hIsub : I ⊆ P₁.parts := (mem_powersetCard.mp hI).1
  have hIcard : #I = j := (mem_powersetCard.mp hI).2
  have hstruct := isPolyadicPartitionFamily_structure hFam
  have hexC : ∀ S : Finset (Finset V),
      S ⊆ I → 2 ≤ #S → #S ≤ j - 1 →
      ∃ C ∈ levelCells P₁ cell a #S,
        e₀ ∩ S.biUnion id ∈ C ∧ C ⊆ partCrossEdges S #S := fun S hSI hS2 hSj ↦ by
    have hfS := inter_biUnion_mem_partCrossEdges hIsub hSI he₀I
    have hfC : e₀ ∩ S.biUnion id ∈ crossEdges P₁ #S :=
      partCrossEdges_subset_crossEdges (hSI.trans hIsub) #S hfS
    have hbi := (hstruct #S hS2 (by omega)).2 (by omega)
    rw [← hbi.2] at hfC
    rcases mem_biUnion.mp hfC with ⟨C, hC, hfC'⟩
    rcases mem_levelCells.mp hC with ⟨PhatS, hPhatS, cS, hcS, rfl⟩
    obtain ⟨S', hS', hsubS'⟩ := polyadSupportedCliques_subset_partCrossEdges hS2 hPhatS
    have hcellsub : cell #S PhatS cS ⊆ polyadSupportedCliques P₁ #S PhatS := by
      rw [← (hFam.2.2.2.2 #S (mem_Icc.mpr ⟨hS2, by omega⟩) PhatS hPhatS).1]
      exact subset_biUnion_of_mem _ (mem_range.mpr hcS)
    have hS'eq : S' = S :=
      (partsOfEdge_eq_of_mem_partCrossEdges (mem_powersetCard.mp hS').1
        (hsubS' (hcellsub hfC'))).symm.trans
        (partsOfEdge_eq_of_mem_partCrossEdges (hSI.trans hIsub) hfS)
    exact ⟨cell #S PhatS cS, hC, hfC', hS'eq ▸ hcellsub.trans hsubS'⟩
  let C : Finset (Finset V) → Finset (Finset V) := fun S ↦
    if h : S ⊆ I ∧ 2 ≤ #S ∧ #S ≤ j - 1 then (hexC S h.1 h.2.1 h.2.2).choose else ∅
  have hCmem : ∀ S ⊆ I, 2 ≤ #S → #S ≤ j - 1 →
      C S ∈ levelCells P₁ cell a #S ∧ e₀ ∩ S.biUnion id ∈ C S ∧ C S ⊆ partCrossEdges S #S :=
    fun S hSI hS2 hSj ↦ by
      have hCeq : C S = (hexC S hSI hS2 hSj).choose := by simp [C, hSI, hS2, hSj]
      rw [hCeq]
      exact (hexC S hSI hS2 hSj).choose_spec
  have hPhat_S_mem : ∀ S ⊆ I, 2 ≤ #S → #S ≤ j →
      (if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C) ∈
        polyads P₁ cell a (#S - 1) := fun S hSI hS2 hSj ↦ by
    split_ifs with h2
    · rw [h2, show 2 - 1 = 1 from rfl, polyads_one]
      exact mem_image.mpr ⟨S, mem_powersetCard.mpr ⟨hSI.trans hIsub, h2⟩, rfl⟩
    · obtain ⟨m, hm⟩ : ∃ m, #S = m + 3 := ⟨#S - 3, by omega⟩
      rw [hm, show m + 3 - 1 = m + 2 from rfl, polyads_add_two]
      dsimp only
      refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hSI.trans hIsub, hm⟩,
        mem_image.mpr ⟨fun J : S.powersetCard (m + 2) ↦ C J.val, ?_, ?_⟩⟩
      · refine Fintype.mem_piFinset.mpr fun J ↦ mem_filter.mpr ?_
        have hJ := hCmem J.val ((mem_powersetCard.mp J.property).1.trans hSI)
          (by rw [(mem_powersetCard.mp J.property).2]; omega)
          (by rw [(mem_powersetCard.mp J.property).2]; omega)
        refine ⟨?_, by simpa only [(mem_powersetCard.mp J.property).2] using hJ.2.2⟩
        simpa only [levelCells, (mem_powersetCard.mp J.property).2,
          show m + 2 - 1 = m + 1 from rfl] using hJ.1
      · ext x; simp only [mem_biUnion, mem_univ, true_and, Subtype.exists, exists_prop]
  have he₀_in_PhatS : ∀ S ⊆ I, 2 ≤ #S → #S ≤ j →
      e₀ ∩ S.biUnion id ∈ polyadSupportedCliques P₁ #S
        (if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C) :=
    fun S hSI hS2 hSj ↦ by
      have hfS := inter_biUnion_mem_partCrossEdges hIsub hSI he₀I
      have hfC : e₀ ∩ S.biUnion id ∈ crossEdges P₁ #S :=
        partCrossEdges_subset_crossEdges (hSI.trans hIsub) #S hfS
      refine mem_polyadSupportedCliques.mpr ⟨mem_supportedCliques.mpr
        ⟨(mem_crossEdges.mp hfC).1, fun f hf ↦ ?_⟩, hfC⟩
      split_ifs with h2
      · rw [h2, show 2 - 1 = 1 from rfl] at hf
        exact mem_powersetCard.mpr
          ⟨(mem_powersetCard.mp hf).1.trans inter_subset_right, (mem_powersetCard.mp hf).2⟩
      · obtain ⟨T, hT, rfl⟩ := exists_subset_parts_of_mem_powersetCard (hSI.trans hIsub) hfS hf
        have hTI : T ⊆ I := (mem_powersetCard.mp hT).1.trans hSI
        have hTcard : #T = #S - 1 := (mem_powersetCard.mp hT).2
        have hinter : (e₀ ∩ S.biUnion id) ∩ T.biUnion id = e₀ ∩ T.biUnion id := by
          rw [inter_assoc, inter_eq_right.mpr (biUnion_subset_biUnion_of_subset_left id
            (mem_powersetCard.mp hT).1)]
        rw [hinter]
        exact mem_biUnion.mpr ⟨T, hT, (hCmem T hTI (by omega) (by omega)).2.1⟩
  have hC_cell : ∀ S ⊆ I, 2 ≤ #S → #S ≤ j - 1 →
      let PhatS :=
        if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C
      PhatS ∈ polyads P₁ cell a (#S - 1) ∧ (∃ c < a #S, C S = cell #S PhatS c) ∧
        C S ⊆ partCrossEdges S #S := fun S hSI hS2 hSj ↦ by
    dsimp only
    set PhatS :=
      if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C
    have hPm := hPhat_S_mem S hSI hS2 (by omega)
    have hCm := hCmem S hSI hS2 hSj
    rcases mem_levelCells.mp hCm.1 with ⟨Phat', hPhat', c', hc', hCeq⟩
    have hcellsub : cell #S Phat' c' ⊆ polyadSupportedCliques P₁ #S Phat' := by
      rw [← (hFam.2.2.2.2 #S (mem_Icc.mpr ⟨hS2, by omega⟩) Phat' hPhat').1]
      exact subset_biUnion_of_mem _ (mem_range.mpr hc')
    have hPeq : Phat' = PhatS := by
      by_contra hne'
      exact Finset.disjoint_left.mp
        ((hstruct #S hS2 (by omega)).1.1 Phat' hPhat' PhatS hPm hne')
        (hcellsub (hCeq ▸ hCm.2.1)) (he₀_in_PhatS S hSI hS2 (by omega))
    exact ⟨hPm, ⟨c', hc', hPeq ▸ hCeq.symm⟩, hCm.2.2⟩
  have hPhat_eq : Phat =
      if j = 2 then (I.biUnion id).powersetCard 1 else (I.powersetCard (j - 1)).biUnion C := by
    have hPm := hPhat_S_mem I Subset.rfl (by omega) (by omega)
    rw [hIcard] at hPm
    have he₀I_eq : e₀ ∩ I.biUnion id = e₀ :=
      inter_eq_left.mpr (mem_powersetCard.mp (mem_partCrossEdges.mp he₀I).1).1
    have he₀Pm := he₀_in_PhatS I Subset.rfl (by omega) (by omega)
    rw [hIcard, he₀I_eq] at he₀Pm
    by_contra hne'
    exact Finset.disjoint_left.mp ((hstruct j hj hjk).1.1 Phat hPhat _ hPm hne') he₀ he₀Pm
  have hmem_iff : ∀ S ⊆ I, 2 ≤ #S → #S ≤ j →
      let PhatS :=
        if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C
      ∀ e ∈ partCrossEdges S #S,
        e ∈ polyadSupportedCliques P₁ #S PhatS ↔
          ∀ T ⊆ S, 2 ≤ #T → #T ≤ #S - 1 → e ∩ T.biUnion id ∈ C T := by
    intro S hSI hS2 hSj
    dsimp only
    suffices haux : ∀ m, 2 ≤ m → m ≤ j → ∀ S ⊆ I, #S = m →
        ∀ e ∈ partCrossEdges S m,
          e ∈ polyadSupportedCliques P₁ m
            (if m = 2 then (S.biUnion id).powersetCard 1
              else (S.powersetCard (m - 1)).biUnion C) ↔
            ∀ T ⊆ S, 2 ≤ #T → #T ≤ m - 1 → e ∩ T.biUnion id ∈ C T by
      exact haux #S hS2 hSj S hSI rfl
    intro m hm2 hmj
    induction m with
    | zero => omega
    | succ n ihm =>
      cases n with
      | zero => omega
      | succ r =>
        cases r with
        | zero =>
          intro S hSI hS2' e heS
          simp only [ite_true]
          rw [polyadSupportedCliques_two_eq_partCrossEdges
            (mem_powersetCard.mpr ⟨hSI.trans hIsub, hS2'⟩)]
          exact ⟨fun _ T _ hT2 hT1 ↦ by omega, fun _ ↦ heS⟩
        | succ r =>
          intro S hSI hSr e heS
          have hne2 : r + 3 ≠ 2 := by omega
          simp only [hne2, ite_false]
          rw [show r + 3 - 1 = r + 2 from rfl]
          have heC : e ∈ crossEdges P₁ (r + 3) :=
            partCrossEdges_subset_crossEdges (hSI.trans hIsub) (r + 3) heS
          constructor
          · intro heK T hTS hT2 hTle
            have hT_top : ∀ U ∈ S.powersetCard (r + 2), e ∩ U.biUnion id ∈ C U := fun U hU ↦ by
              have hfU : e ∩ U.biUnion id ∈ partCrossEdges U (r + 2) := by
                simpa only [(mem_powersetCard.mp hU).2] using
                  inter_biUnion_mem_partCrossEdges (hSI.trans hIsub) (mem_powersetCard.mp hU).1 heS
              have hfe : e ∩ U.biUnion id ∈ e.powersetCard (r + 2) :=
                mem_powersetCard.mpr ⟨inter_subset_left,
                  (mem_powersetCard.mp (mem_partCrossEdges.mp hfU).1).2⟩
              rcases mem_biUnion.mp ((mem_supportedCliques.mp
                (mem_polyadSupportedCliques.mp heK).1).2 hfe) with ⟨U', hU', hfU'⟩
              have hsubU' := (hCmem U' ((mem_powersetCard.mp hU').1.trans hSI)
                (by rw [(mem_powersetCard.mp hU').2]; omega)
                (by rw [(mem_powersetCard.mp hU').2]; omega)).2.2 hfU'
              have hUU' : U' = U :=
                (partsOfEdge_eq_of_mem_partCrossEdges
                  ((mem_powersetCard.mp hU').1.trans (hSI.trans hIsub)) hsubU').symm.trans
                  (partsOfEdge_eq_of_mem_partCrossEdges
                    ((mem_powersetCard.mp hU).1.trans (hSI.trans hIsub)) hfU)
              rwa [hUU'] at hfU'
            by_cases hTeq : #T = r + 2
            · exact hT_top T (mem_powersetCard.mpr ⟨hTS, hTeq⟩)
            · obtain ⟨U, hTU, hUS, hUcard⟩ : ∃ U, T ⊆ U ∧ U ⊆ S ∧ #U = r + 2 := by
                have hle : r + 2 - #T ≤ #(S \ T) := by
                  rw [card_sdiff_of_subset hTS, hSr]; omega
                obtain ⟨W, hWsub, hWcard⟩ := exists_subset_card_eq hle
                refine ⟨T ∪ W, subset_union_left, union_subset hTS (hWsub.trans sdiff_subset), ?_⟩
                rw [card_union_of_disjoint (Finset.disjoint_right.mpr fun x hx ↦
                  (mem_sdiff.mp (hWsub hx)).2), hWcard]; omega
              have hUmem := hT_top U (mem_powersetCard.mpr ⟨hUS, hUcard⟩)
              have hUcell := hC_cell U (hUS.trans hSI) (by omega) (by omega)
              rcases hUcell.2.1 with ⟨cU, hcU, hCUeq⟩
              have hCUeq' : C U = cell (r + 2)
                  (if r + 2 = 2 then (U.biUnion id).powersetCard 1
                    else (U.powersetCard (r + 2 - 1)).biUnion C) cU := by
                simpa only [hUcard] using hCUeq
              have hUsub : C U ⊆ polyadSupportedCliques P₁ (r + 2)
                  (if r + 2 = 2 then (U.biUnion id).powersetCard 1
                    else (U.powersetCard (r + 2 - 1)).biUnion C) := by
                have hfamU := hFam.2.2.2.2 (r + 2) (mem_Icc.mpr ⟨by omega, by omega⟩) _
                  (by simpa only [hUcard] using hUcell.1)
                rw [hCUeq', ← hfamU.1]
                exact subset_biUnion_of_mem _ (mem_range.mpr (by simpa only [hUcard] using hcU))
              have heU : e ∩ U.biUnion id ∈ partCrossEdges U (r + 2) := by
                simpa only [hUcard] using inter_biUnion_mem_partCrossEdges (hSI.trans hIsub) hUS heS
              have hih := (ihm (by omega) (by omega) U (hUS.trans hSI) hUcard
                (e ∩ U.biUnion id) heU).mp (hUsub hUmem) T hTU hT2 (by omega)
              rwa [inter_assoc, inter_eq_right.mpr (biUnion_subset_biUnion_of_subset_left id hTU)]
                at hih
          · intro hall
            refine mem_polyadSupportedCliques.mpr ⟨mem_supportedCliques.mpr
              ⟨(mem_crossEdges.mp heC).1, fun f hf ↦ ?_⟩, heC⟩
            obtain ⟨T, hT, rfl⟩ := exists_subset_parts_of_mem_powersetCard (hSI.trans hIsub) heS hf
            exact mem_biUnion.mpr ⟨T, hT,
              hall T (mem_powersetCard.mp hT).1 (by rw [(mem_powersetCard.mp hT).2]; omega)
                (by rw [(mem_powersetCard.mp hT).2]; omega)⟩
  exact ⟨I, hI, C, hC_cell, hPhat_eq, hmem_iff⟩

/-! ### Non-cross edge upper bound for equipartitions -/

/-- Sum of `#A * (#A - 1)` across parts of an equipartition `P₁` into `t ≥ 1` parts is at most
`(|V| : ℝ) ^ 2 / t`. -/
lemma sum_card_mul_sub_one_le_div_card {P₁ : Finpartition (univ : Finset V)}
    (hEq : P₁.IsEquipartition) (hpos : 0 < #P₁.parts) :
    (∑ A ∈ P₁.parts, (#A * (#A - 1) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / (#P₁.parts : ℝ) := by
  set n := Fintype.card V
  set t := #P₁.parts
  have hterm : ∀ A ∈ P₁.parts, #A * (#A - 1) ≤ #A * (n / t) := fun A hA ↦ by
    have hcard : #A ≤ n / t + 1 := by simpa [n, t] using hEq.card_part_le_average_add_one hA
    exact Nat.mul_le_mul_left #A (Nat.sub_le_iff_le_add.mpr hcard)
  have hsum : (∑ A ∈ P₁.parts, #A * (#A - 1)) * t ≤ n ^ 2 := by
    calc (∑ A ∈ P₁.parts, #A * (#A - 1)) * t
        ≤ (∑ A ∈ P₁.parts, #A * (n / t)) * t := Nat.mul_le_mul_right t (sum_le_sum hterm)
      _ = (∑ A ∈ P₁.parts, #A) * ((n / t) * t) := by rw [← Finset.sum_mul, mul_assoc]
      _ ≤ n * n := by
          rw [P₁.sum_card_parts, card_univ]
          exact Nat.mul_le_mul_left n (Nat.div_mul_le_self n t)
      _ = n ^ 2 := (sq n).symm
  rw [le_div_iff₀ (Nat.cast_pos.mpr hpos), ← Nat.cast_sum]
  exact_mod_cast hsum

/-- Upper bound on the number of non-cross `j`-subsets of `V` for an equipartition `P₁`. -/
lemma card_powersetCard_sdiff_crossEdges_le {P₁ : Finpartition (univ : Finset V)}
    (hEq : P₁.IsEquipartition) (hpos : 0 < #P₁.parts) {j : ℕ} (hj : 2 ≤ j) :
    (#(univ.powersetCard j \ crossEdges P₁ j) : ℝ) ≤
      (Fintype.card V : ℝ) ^ j / (#P₁.parts : ℝ) := by
  let pairs := P₁.parts.biUnion fun A ↦ A.offDiag
  have hsub : univ.powersetCard j \ crossEdges P₁ j ⊆
      (pairs ×ˢ univ.powersetCard (j - 2)).image fun pf ↦ {pf.1.1, pf.1.2} ∪ pf.2 := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heP, hnotC⟩
    have hcard : #e = j := (mem_powersetCard.mp heP).2
    have hbad : ∃ A ∈ P₁.parts, 1 < #(e ∩ A) := by
      by_contra hall; push Not at hall
      exact hnotC (mem_crossEdges.mpr ⟨heP, hall⟩)
    obtain ⟨A, hA, hgt⟩ := hbad
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
    have huv_sub : ({u, v} : Finset V) ⊆ e :=
      insert_subset (mem_inter.mp hu).1 (singleton_subset_iff.mpr (mem_inter.mp hv).1)
    refine mem_image.mpr ⟨((u, v), e \ {u, v}), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_biUnion.mpr
        ⟨A, hA, mem_offDiag.mpr ⟨(mem_inter.mp hu).2, (mem_inter.mp hv).2, huv⟩⟩
    · exact mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_sdiff_of_subset huv_sub, hcard, card_pair huv]⟩
    · exact union_sdiff_of_subset huv_sub
  have hcard_nat : #(univ.powersetCard j \ crossEdges P₁ j) ≤
      (∑ A ∈ P₁.parts, #A * (#A - 1)) * (Fintype.card V) ^ (j - 2) := by
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_powersetCard, card_univ]
    refine Nat.mul_le_mul ?_ (nat_choose_le_pow _ _)
    refine card_biUnion_le.trans (sum_le_sum fun A _ ↦ ?_)
    rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hreal : (#(univ.powersetCard j \ crossEdges P₁ j) : ℝ) ≤
      ((∑ A ∈ P₁.parts, #A * (#A - 1) : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (j - 2) := by
    exact_mod_cast hcard_nat
  calc (#(univ.powersetCard j \ crossEdges P₁ j) : ℝ)
      ≤ ((∑ A ∈ P₁.parts, #A * (#A - 1) : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (j - 2) := hreal
    _ ≤ ((Fintype.card V : ℝ) ^ 2 / (#P₁.parts : ℝ)) * (Fintype.card V : ℝ) ^ (j - 2) := by
        have hsum := sum_card_mul_sub_one_le_div_card hEq hpos
        rw [Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (Fintype.card V : ℝ) ^ j / (#P₁.parts : ℝ) := by
        rw [div_mul_eq_mul_div, ← pow_add, show 2 + (j - 2) = j by omega]

/-- Lower bound on `(n.choose j : ℝ)` when `2 * j ≤ n`:
`(n / 2 : ℝ) ^ j / (j.factorial : ℝ) ≤ (n.choose j : ℝ)`. -/
lemma choose_ge_pow_div_factorial {n j : ℕ} (hn : 2 * j ≤ n) :
    ((n : ℝ) / 2) ^ j / (j.factorial : ℝ) ≤ (n.choose j : ℝ) := by
  have hfact_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  rw [div_le_iff₀ hfact_pos]
  have hdesc : n.descFactorial j = n.choose j * j.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hpow : ((n : ℝ) / 2) ^ j ≤ (n.descFactorial j : ℝ) := by
    have hmul : (n : ℝ) ^ j ≤ 2 ^ j * (n.descFactorial j : ℝ) := by
      suffices h : n ^ j ≤ 2 ^ j * n.descFactorial j by exact_mod_cast h
      clear hdesc hfact_pos
      induction j with
      | zero => simp
      | succ m ih =>
        have h1 : n ^ (m + 1) = n ^ m * n := pow_succ n m
        have h2 : n.descFactorial (m + 1) = (n - m) * n.descFactorial m :=
          Nat.descFactorial_succ n m
        have h3 : n ≤ 2 * (n - m) := by omega
        rw [h1, h2, pow_succ]
        calc n ^ m * n ≤ (2 ^ m * n.descFactorial m) * (2 * (n - m)) :=
              Nat.mul_le_mul (ih (by omega)) h3
          _ = 2 ^ m * 2 * ((n - m) * n.descFactorial m) := by ring
    rw [div_pow]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mpr (by linarith)
  calc ((n : ℝ) / 2) ^ j ≤ (n.descFactorial j : ℝ) := hpow
    _ = (n.choose j : ℝ) * (j.factorial : ℝ) := by exact_mod_cast hdesc

end PolyadicStructure

end TauCeti
