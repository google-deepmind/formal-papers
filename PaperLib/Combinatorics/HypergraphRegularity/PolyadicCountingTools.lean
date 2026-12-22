module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.Hypergraph.Complex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Fintype.BigOperators

/-!
# Partite Hypergraph Complexes and Counting Lemma Foundations

Core partite complex definitions (`IsPartiteComplex`, `partiteCliques`, `partiteSupportedCliques`,
`IsPartitePolyadicRegular`, `canonicalPartiteCopies`, `expectedPartiteCopies`) together with the
(under standard Lean axioms) discrepancy, inclusion-exclusion, Bonferroni sampling, fiber-slicing,
telescoping, and
base-case `k = 2` machinery used to prove `HypergraphComplex.dense_hypergraph_counting`.
-/

public section

open Finset

namespace TauCeti

namespace HypergraphComplex

/-! ### Partite hypergraph complexes and polyadic regularity -/

section PartiteComplexDefs

variable {k m : ℕ} {V : Type*} [DecidableEq V]

/-- `J : HypergraphComplex k V` is an **`m`-partite complex** on `P : Fin m → Finset V` if the
parts `P i` are pairwise disjoint, every face lies in `⋃ i, P i` meeting each `P i` in at most one
vertex, and (when `1 ≤ k`) level `1` consists of all singletons of `⋃ i, P i`. -/
def IsPartiteComplex (J : HypergraphComplex k V) (P : Fin m → Finset V) : Prop :=
  Pairwise (fun i i' ↦ Disjoint (P i) (P i')) ∧
  (∀ j (hj : j ≤ k), ∀ f ∈ J.faces j hj, f ⊆ univ.biUnion P ∧ ∀ i : Fin m, #(f ∩ P i) ≤ 1) ∧
  ∀ h1 : 1 ≤ k, J.faces 1 h1 = (univ.biUnion P).powersetCard 1

/-- Equivalence characterization of `J.IsPartiteComplex P`. -/
@[grind =] lemma isPartiteComplex_iff {J : HypergraphComplex k V} {P : Fin m → Finset V} :
    J.IsPartiteComplex P ↔
      Pairwise (fun i i' ↦ Disjoint (P i) (P i')) ∧
      (∀ j (hj : j ≤ k), ∀ f ∈ J.faces j hj, f ⊆ univ.biUnion P ∧ ∀ i : Fin m, #(f ∩ P i) ≤ 1) ∧
      ∀ h1 : 1 ≤ k, J.faces 1 h1 = (univ.biUnion P).powersetCard 1 := by rfl

/-- Transversal `S`-cliques supported by a `(#S - 1)`-edge family `G`. At `#S = 2`, this has exact
cardinality `#(P i₁) * #(P i₂)`. -/
def partiteCliques (P : Fin m → Finset V) (S : Finset (Fin m))
    (G : Finset (Finset V)) : Finset (Finset V) :=
  ((S.biUnion P).powersetCard #S).filter fun e ↦
    (∀ i ∈ S, #(e ∩ P i) = 1) ∧ e.powersetCard (#S - 1) ⊆ G

/-- Membership characterization for `partiteCliques P S G`. -/
@[simp, grind =] lemma mem_partiteCliques {P : Fin m → Finset V} {S : Finset (Fin m)}
    {G : Finset (Finset V)} {e : Finset V} :
    e ∈ partiteCliques P S G ↔
      e ∈ (S.biUnion P).powersetCard #S ∧
        (∀ i ∈ S, #(e ∩ P i) = 1) ∧ e.powersetCard (#S - 1) ⊆ G := by
  simp [partiteCliques]

/-- Transversal `S`-cliques supported by level `#S - 1` of a `HypergraphComplex k V`. -/
def partiteSupportedCliques (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (S : Finset (Fin m)) (hS : #S ≤ k) : Finset (Finset V) :=
  partiteCliques P S (J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS))

/-- Membership characterization for `J.partiteSupportedCliques P S hS`. -/
@[simp, grind =] lemma mem_partiteSupportedCliques {J : HypergraphComplex k V}
    {P : Fin m → Finset V} {S : Finset (Fin m)} {hS : #S ≤ k} {e : Finset V} :
    e ∈ J.partiteSupportedCliques P S hS ↔
      e ∈ (S.biUnion P).powersetCard #S ∧ (∀ i ∈ S, #(e ∩ P i) = 1) ∧
        e.powersetCard (#S - 1) ⊆ J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS) := by
  simp [partiteSupportedCliques]

/-- `J : HypergraphComplex k V` is **`(δ, d, r)`-partite-polyadic-regular** on `S : Finset (Fin m)`
(`#S ≤ k`). -/
def IsPartitePolyadicRegular (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (S : Finset (Fin m)) (hS : #S ≤ k) (δ d : ℝ) (r : ℕ) : Prop :=
  ∀ Q : Fin r → Finset (Finset V),
    (∀ s, Q s ⊆ J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS)) →
    0 < #(univ.biUnion fun s ↦ partiteCliques P S (Q s)) →
    δ * (#(J.partiteSupportedCliques P S hS) : ℝ) ≤
      (#(univ.biUnion fun s ↦ partiteCliques P S (Q s)) : ℝ) →
    |(#(J.faces #S hS ∩ univ.biUnion fun s ↦ partiteCliques P S (Q s)) : ℝ) /
      (#(univ.biUnion fun s ↦ partiteCliques P S (Q s)) : ℝ) - d| ≤ δ

/-- Equivalence characterization of `J.IsPartitePolyadicRegular P S hS δ d r`. -/
@[grind =] lemma isPartitePolyadicRegular_iff {J : HypergraphComplex k V} {P : Fin m → Finset V}
    {S : Finset (Fin m)} {hS : #S ≤ k} {δ d : ℝ} {r : ℕ} :
    J.IsPartitePolyadicRegular P S hS δ d r ↔
      ∀ Q : Fin r → Finset (Finset V),
        (∀ s, Q s ⊆ J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS)) →
        0 < #(univ.biUnion fun s ↦ partiteCliques P S (Q s)) →
        δ * (#(J.partiteSupportedCliques P S hS) : ℝ) ≤
          (#(univ.biUnion fun s ↦ partiteCliques P S (Q s)) : ℝ) →
        |(#(J.faces #S hS ∩ univ.biUnion fun s ↦ partiteCliques P S (Q s)) : ℝ) /
          (#(univ.biUnion fun s ↦ partiteCliques P S (Q s)) : ℝ) - d| ≤ δ := by rfl

/-- Canonical partite copies `v ∈ ∏ i, P i` of `F : UniformHypergraph k (Fin m)` in `J`. -/
def canonicalPartiteCopies (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) : Finset (Fin m → V) :=
  (Fintype.piFinset P).filter fun v ↦ ∀ e ∈ F.edges, e.image v ∈ J.faces k le_rfl

/-- Membership characterization for `J.canonicalPartiteCopies P F`. -/
@[simp, grind =] lemma mem_canonicalPartiteCopies {J : HypergraphComplex k V}
    {P : Fin m → Finset V} {F : UniformHypergraph k (Fin m)} {v : Fin m → V} :
    v ∈ J.canonicalPartiteCopies P F ↔
      (∀ i : Fin m, v i ∈ P i) ∧ ∀ e ∈ F.edges, e.image v ∈ J.faces k le_rfl := by
  simp [canonicalPartiteCopies]

/-- Expected number of canonical partite copies of `F : UniformHypergraph k (Fin m)` with part size
`n`, lower-level densities `d j`, and top-level edge densities `dke e`. -/
noncomputable def expectedPartiteCopies (F : UniformHypergraph k (Fin m)) (n : ℕ)
    (d : ℕ → ℝ) (dke : Finset (Fin m) → ℝ) : ℝ :=
  (n : ℝ) ^ m *
    (∏ j ∈ Icc 2 (k - 1),
      (d j) ^ #(((univ : Finset (Fin m)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) *
    (∏ e ∈ F.edges, dke e)

/-- Definitional equality unfolding `expectedPartiteCopies F n d dke`. -/
lemma expectedPartiteCopies_def (F : UniformHypergraph k (Fin m)) (n : ℕ)
    (d : ℕ → ℝ) (dke : Finset (Fin m) → ℝ) :
    expectedPartiteCopies F n d dke =
      (n : ℝ) ^ m * (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(((univ : Finset (Fin m)).powersetCard j).filter
        fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) * (∏ e ∈ F.edges, dke e) := by rfl

end PartiteComplexDefs

namespace PolyadicCounting

/-! ### Discrepancy, monotonicity, and inclusion-exclusion upgrade -/

section RegularityHelpers

variable {k m : ℕ} {V : Type*}

/-- Equal face dimensions yield equal face finsets in a `HypergraphComplex`. -/
lemma faces_eq_of_eq (J : HypergraphComplex k V) {a b : ℕ} {ha : a ≤ k} {hb : b ≤ k}
    (h : a = b) : J.faces a ha = J.faces b hb := by
  subst h; rfl

variable [DecidableEq V]

/-- `partiteCliques` is monotone in its supporting family `G`. -/
lemma partiteCliques_mono {P : Fin m → Finset V} {S : Finset (Fin m)}
    {G₁ G₂ : Finset (Finset V)} (h : G₁ ⊆ G₂) :
    partiteCliques P S G₁ ⊆ partiteCliques P S G₂ := fun _ hM ↦ by
  rcases mem_partiteCliques.mp hM with ⟨h1, h2, h3⟩
  exact mem_partiteCliques.mpr ⟨h1, h2, h3.trans h⟩

/-- The empty supporting family supports no partite cliques. -/
lemma partiteCliques_empty {P : Fin m → Finset V} {S : Finset (Fin m)} :
    partiteCliques P S ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun M hM ↦ ?_
  rcases mem_partiteCliques.mp hM with ⟨h1, -, h3⟩
  have hcard : #(M.powersetCard (#S - 1)) = (#S).choose (#S - 1) := by
    rw [card_powersetCard, (mem_powersetCard.mp h1).2]
  have hpos : 0 < #(M.powersetCard (#S - 1)) := by
    rw [hcard]
    exact Nat.choose_pos (Nat.sub_le #S 1)
  rcases card_pos.mp hpos with ⟨g, hg⟩
  exact notMem_empty g (h3 hg)

/-- Discrepancy form of `(δ, d, r)`-partite-polyadic regularity (unconditional in the size of the
union of cliques). -/
lemma isPartitePolyadicRegular_discrepancy {J : HypergraphComplex k V}
    {P : Fin m → Finset V} {S : Finset (Fin m)} {hS : #S ≤ k} {δ d : ℝ} {r : ℕ}
    (hδ : 0 ≤ δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hreg : J.IsPartitePolyadicRegular P S hS δ d r)
    (Q : Fin r → Finset (Finset V))
    (hQ : ∀ s, Q s ⊆ J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS)) :
    |(#(J.faces #S hS ∩ univ.biUnion fun s ↦ partiteCliques P S (Q s)) : ℝ) -
      d * (#(univ.biUnion fun s ↦ partiteCliques P S (Q s)) : ℝ)| ≤
      δ * (#(J.partiteSupportedCliques P S hS) : ℝ) := by
  set U := univ.biUnion fun s ↦ partiteCliques P S (Q s)
  set K := J.partiteSupportedCliques P S hS
  have hU_sub : U ⊆ K :=
    biUnion_subset.mpr fun s _ ↦ partiteCliques_mono (hQ s)
  have hU_le_K : (#U : ℝ) ≤ (#K : ℝ) := Nat.cast_le.mpr (card_le_card hU_sub)
  have hI_le_U : (#(J.faces #S hS ∩ U) : ℝ) ≤ (#U : ℝ) :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  by_cases hU0 : #U = 0
  · have hUe : U = ∅ := card_eq_zero.mp hU0
    simp only [hUe, inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_self, abs_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg _)
  · have hUpos : 0 < #U := Nat.pos_of_ne_zero hU0
    have hUposR : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hUpos
    by_cases hbig : δ * (#K : ℝ) ≤ (#U : ℝ)
    · have hb := hreg Q hQ hUpos hbig
      have hmul := mul_le_mul_of_nonneg_right hb hUposR.le
      have hrew : |(#(J.faces #S hS ∩ U) : ℝ) / (#U : ℝ) - d| * (#U : ℝ) =
          |(#(J.faces #S hS ∩ U) : ℝ) - d * (#U : ℝ)| := by
        calc |(#(J.faces #S hS ∩ U) : ℝ) / (#U : ℝ) - d| * (#U : ℝ)
            = |(#(J.faces #S hS ∩ U) : ℝ) / (#U : ℝ) - d| * |(#U : ℝ)| := by
              rw [abs_of_pos hUposR]
          _ = |((#(J.faces #S hS ∩ U) : ℝ) / (#U : ℝ) - d) * (#U : ℝ)| := (abs_mul _ _).symm
          _ = |(#(J.faces #S hS ∩ U) : ℝ) - d * (#U : ℝ)| := by
              rw [sub_mul, div_mul_cancel₀ _ hUposR.ne']
      rw [hrew] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left hU_le_K hδ)
    · push Not at hbig
      have h0I : (0 : ℝ) ≤ (#(J.faces #S hS ∩ U) : ℝ) := Nat.cast_nonneg _
      exact (abs_le.mpr ⟨by nlinarith, by nlinarith⟩).trans hbig.le

/-- Monotonicity of `IsPartitePolyadicRegular` in the regularity error parameter `δ`. -/
lemma isPartitePolyadicRegular_mono_delta {J : HypergraphComplex k V}
    {P : Fin m → Finset V} {S : Finset (Fin m)} {hS : #S ≤ k} {δ₁ δ₂ d : ℝ} {r : ℕ}
    (hδ : δ₁ ≤ δ₂) (hreg : J.IsPartitePolyadicRegular P S hS δ₁ d r) :
    J.IsPartitePolyadicRegular P S hS δ₂ d r := fun Q hQ hpos hge ↦
  (hreg Q hQ hpos ((mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hge)).trans hδ

/-- Antitonicity of `IsPartitePolyadicRegular` in the tuple-size parameter `r ≥ 1`. -/
lemma isPartitePolyadicRegular_mono_r {J : HypergraphComplex k V}
    {P : Fin m → Finset V} {S : Finset (Fin m)} {hS : #S ≤ k} {δ d : ℝ} {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hrr : r₁ ≤ r₂) (hreg : J.IsPartitePolyadicRegular P S hS δ d r₂) :
    J.IsPartitePolyadicRegular P S hS δ d r₁ := fun Q hQ hpos hge ↦ by
  let Q' : Fin r₂ → Finset (Finset V) :=
    fun s ↦ if h : s.val < r₁ then Q ⟨s.val, h⟩ else Q ⟨0, by omega⟩
  have hQ' : ∀ s, Q' s ⊆ J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS) := fun s ↦ by
    dsimp only [Q']; split_ifs <;> exact hQ _
  have hU : (univ.biUnion fun s : Fin r₂ ↦ partiteCliques P S (Q' s)) =
      (univ.biUnion fun s : Fin r₁ ↦ partiteCliques P S (Q s)) := by
    ext M
    simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨⟨s.val, lt_of_lt_of_le s.isLt hrr⟩, ?_⟩⟩
    · dsimp only [Q'] at hs
      split_ifs at hs with h
      · exact ⟨⟨s.val, h⟩, hs⟩
      · exact ⟨⟨0, by omega⟩, hs⟩
    · simpa only [Q', s.isLt, ↓reduceDIte] using hs
  rw [← hU] at hpos hge ⊢
  exact hreg Q' hQ' hpos hge

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ #t = if s = ∅ then 1 else 0 := by
  have hprod : ∏ _x ∈ s, ((-1 : ℝ) + (1 : ℝ)) = ∑ t ∈ s.powerset, (-1 : ℝ) ^ #t := by
    rw [Finset.prod_add]
    refine sum_congr rfl fun t _ ↦ ?_
    simp [prod_const]
  rw [← hprod]
  by_cases hs : s = ∅
  · simp [hs]
  · simp only [hs, ↓reduceIte, neg_add_cancel]
    exact prod_eq_zero (ne_empty_iff_nonempty.mp hs).choose_spec rfl

/-- Inclusion-exclusion upgrade: `(δ, d, 1)`-partite-polyadic regularity implies
`(δ', d, r)`-regularity whenever `2 ^ r * δ ≤ δ' ^ 2`. -/
lemma isPartitePolyadicRegular_of_one {J : HypergraphComplex k V}
    {P : Fin m → Finset V} {S : Finset (Fin m)} {hS : #S ≤ k} {δ δ' d : ℝ} {r : ℕ}
    (hδ0 : 0 ≤ δ) (hδ' : 0 < δ') (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hbound : ((2 ^ r : ℕ) : ℝ) * δ ≤ δ' * δ')
    (hreg : J.IsPartitePolyadicRegular P S hS δ d 1) :
    J.IsPartitePolyadicRegular P S hS δ' d r := by
  intro Q hQ hUpos hUge
  set G := J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS)
  set K := J.partiteSupportedCliques P S hS
  set U := univ.biUnion fun s : Fin r ↦ partiteCliques P S (Q s)
  set neSub := (univ : Finset (Fin r)).powerset.erase ∅
  let QI : Finset (Fin r) → Finset (Finset V) := fun I ↦ G.filter fun f ↦ ∀ s ∈ I, f ∈ Q s
  have hQI_sub : ∀ I, QI I ⊆ G := fun _ ↦ filter_subset _ _
  have hmem_KI : ∀ I ∈ neSub, ∀ M : Finset V,
      M ∈ partiteCliques P S (QI I) ↔ ∀ s ∈ I, M ∈ partiteCliques P S (Q s) := by
    intro I hI M
    have hIne : I.Nonempty := ne_empty_iff_nonempty.mp (mem_erase.mp hI).1
    refine ⟨fun hM s hs ↦ partiteCliques_mono (fun f hf ↦ ?_) hM, fun hall ↦ ?_⟩
    · exact (mem_filter.mp (show f ∈ G.filter (fun f ↦ ∀ s ∈ I, f ∈ Q s) from hf)).2 s hs
    · obtain ⟨s₀, hs₀⟩ := hIne
      rcases mem_partiteCliques.mp (hall s₀ hs₀) with ⟨h1, h2, h3⟩
      refine mem_partiteCliques.mpr ⟨h1, h2, fun f hf ↦
        mem_filter.mpr ⟨hQ s₀ (h3 hf), fun s hs ↦ ?_⟩⟩
      exact (mem_partiteCliques.mp (hall s hs)).2.2 hf
  have hU_sub : U ⊆ K := biUnion_subset.mpr fun s _ ↦ partiteCliques_mono (hQ s)
  have hKI_sub : ∀ I ∈ neSub, partiteCliques P S (QI I) ⊆ K :=
    fun I _ ↦ partiteCliques_mono (hQI_sub I)
  have hpt : ∀ M ∈ K, (if M ∈ U then (1 : ℝ) else 0) =
      ∑ I ∈ neSub, (-1 : ℝ) ^ (#I + 1) * (if M ∈ partiteCliques P S (QI I) then 1 else 0) := by
    intro M _
    set A := univ.filter fun s : Fin r ↦ M ∈ partiteCliques P S (Q s)
    have hsum_eq :
        ∑ I ∈ neSub, (-1 : ℝ) ^ (#I + 1) * (if M ∈ partiteCliques P S (QI I) then 1 else 0) =
          ∑ I ∈ A.powerset.erase ∅, (-1 : ℝ) ^ (#I + 1) := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext I
      simp only [mem_filter, mem_erase, neSub, mem_powerset, subset_univ, and_true]
      refine ⟨fun ⟨hI, hM⟩ ↦ ⟨hI, fun s hs ↦ mem_filter.mpr ⟨mem_univ s, ?_⟩⟩,
        fun ⟨hI, hIA⟩ ↦ ⟨hI, ?_⟩⟩
      · exact (hmem_KI I (mem_erase.mpr ⟨hI, mem_powerset.mpr (subset_univ I)⟩) M).mp hM s hs
      · exact (hmem_KI I (mem_erase.mpr ⟨hI, mem_powerset.mpr (subset_univ I)⟩) M).mpr
          fun s hs ↦ (mem_filter.mp (hIA hs)).2
    rw [hsum_eq]
    have herase : ∑ I ∈ A.powerset.erase ∅, (-1 : ℝ) ^ (#I + 1) =
        1 - ∑ I ∈ A.powerset, (-1 : ℝ) ^ #I := by
      have h0 : (∅ : Finset (Fin r)) ∈ A.powerset := empty_mem_powerset A
      have hadd := add_sum_erase A.powerset (fun I ↦ (-1 : ℝ) ^ #I) h0
      have hneg : ∑ I ∈ A.powerset.erase ∅, (-1 : ℝ) ^ (#I + 1) =
          -(∑ I ∈ A.powerset.erase ∅, (-1 : ℝ) ^ #I) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun I _ ↦ by rw [pow_succ]; ring
      rw [hneg]
      simp only [card_empty, pow_zero] at hadd
      linarith
    rw [herase, sum_powerset_neg_one_pow]
    by_cases hA : A = ∅
    · have hMU : M ∉ U := fun h ↦ by
        rcases mem_biUnion.mp h with ⟨s, _, hs⟩
        have : s ∈ A := mem_filter.mpr ⟨mem_univ s, hs⟩
        rw [hA] at this
        exact notMem_empty s this
      simp [hA, hMU]
    · have hMU : M ∈ U := by
        obtain ⟨s, hs⟩ := ne_empty_iff_nonempty.mp hA
        exact mem_biUnion.mpr ⟨s, mem_univ s, (mem_filter.mp hs).2⟩
      simp [hA, hMU]
  let w : Finset V → ℝ := fun M ↦ (if M ∈ J.faces #S hS then 1 else 0) - d
  have hw_sum : ∀ T : Finset (Finset V), T ⊆ K →
      ∑ M ∈ K, w M * (if M ∈ T then 1 else 0) =
        (#(J.faces #S hS ∩ T) : ℝ) - d * (#T : ℝ) := by
    intro T hTK
    have h1 : ∑ M ∈ K, w M * (if M ∈ T then 1 else 0) = ∑ M ∈ T, w M := by
      rw [← sum_subset hTK fun M _ hMT ↦ by simp [hMT]]
      exact sum_congr rfl fun M hMT ↦ by simp [hMT]
    rw [h1]
    simp only [w, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole]
    have hfil : T.filter (fun M ↦ M ∈ J.faces #S hS) = J.faces #S hS ∩ T := by
      ext M; simp [and_comm]
    rw [hfil, mul_comm (#T : ℝ) d]
  have hIE : (#(J.faces #S hS ∩ U) : ℝ) - d * (#U : ℝ) =
      ∑ I ∈ neSub, (-1 : ℝ) ^ (#I + 1) *
        ((#(J.faces #S hS ∩ partiteCliques P S (QI I)) : ℝ) -
          d * (#(partiteCliques P S (QI I)) : ℝ)) := by
    rw [← hw_sum U hU_sub]
    calc ∑ M ∈ K, w M * (if M ∈ U then 1 else 0)
        = ∑ M ∈ K, w M * ∑ I ∈ neSub, (-1 : ℝ) ^ (#I + 1) *
            (if M ∈ partiteCliques P S (QI I) then 1 else 0) :=
          sum_congr rfl fun M hM ↦ by rw [hpt M hM]
      _ = ∑ M ∈ K, ∑ I ∈ neSub, (-1 : ℝ) ^ (#I + 1) *
            (w M * (if M ∈ partiteCliques P S (QI I) then 1 else 0)) :=
          sum_congr rfl fun M _ ↦ by
            rw [mul_sum]
            refine sum_congr rfl fun I _ ↦ by ring
      _ = ∑ I ∈ neSub, ∑ M ∈ K, (-1 : ℝ) ^ (#I + 1) *
            (w M * (if M ∈ partiteCliques P S (QI I) then 1 else 0)) := sum_comm
      _ = ∑ I ∈ neSub, (-1 : ℝ) ^ (#I + 1) *
            ∑ M ∈ K, w M * (if M ∈ partiteCliques P S (QI I) then 1 else 0) :=
          sum_congr rfl fun I _ ↦ by rw [← mul_sum]
      _ = _ := sum_congr rfl fun I hI ↦ by rw [hw_sum _ (hKI_sub I hI)]
  have hterm : ∀ I ∈ neSub,
      |(-1 : ℝ) ^ (#I + 1) *
        ((#(J.faces #S hS ∩ partiteCliques P S (QI I)) : ℝ) -
          d * (#(partiteCliques P S (QI I)) : ℝ))| ≤ δ * (#K : ℝ) := by
    intro I _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hconst := isPartitePolyadicRegular_discrepancy hδ0 hd0 hd1 hreg
      (fun _ : Fin 1 ↦ QI I) (fun _ ↦ hQI_sub I)
    have hbiU : (univ.biUnion fun _ : Fin 1 ↦ partiteCliques P S (QI I)) =
        partiteCliques P S (QI I) := by ext M; simp
    rwa [hbiU] at hconst
  have hcard_neSub : (#neSub : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
    have hle : #neSub ≤ #((univ : Finset (Fin r)).powerset) := card_le_card (erase_subset _ _)
    rw [card_powerset, card_univ, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hdisc : |(#(J.faces #S hS ∩ U) : ℝ) - d * (#U : ℝ)| ≤ δ' * (#U : ℝ) := by
    rw [hIE]
    calc |∑ I ∈ neSub, (-1 : ℝ) ^ (#I + 1) *
            ((#(J.faces #S hS ∩ partiteCliques P S (QI I)) : ℝ) -
              d * (#(partiteCliques P S (QI I)) : ℝ))|
        ≤ ∑ I ∈ neSub, |(-1 : ℝ) ^ (#I + 1) *
            ((#(J.faces #S hS ∩ partiteCliques P S (QI I)) : ℝ) -
              d * (#(partiteCliques P S (QI I)) : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I ∈ neSub, (δ * (#K : ℝ)) := sum_le_sum hterm
      _ = (#neSub : ℝ) * (δ * (#K : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ r : ℕ) : ℝ) * (δ * (#K : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_neSub (mul_nonneg hδ0 (Nat.cast_nonneg _))
      _ = (((2 ^ r : ℕ) : ℝ) * δ) * (#K : ℝ) := by ring
      _ ≤ (δ' * δ') * (#K : ℝ) := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)
      _ = δ' * (δ' * (#K : ℝ)) := by ring
      _ ≤ δ' * (#U : ℝ) := mul_le_mul_of_nonneg_left hUge hδ'.le
  have hUposR : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hUpos
  rw [show (#(J.faces #S hS ∩ U) : ℝ) / (#U : ℝ) - d =
      ((#(J.faces #S hS ∩ U) : ℝ) - d * (#U : ℝ)) / (#U : ℝ) by
        field_simp [hUposR.ne'],
    abs_div, abs_of_pos hUposR]
  exact (div_le_iff₀ hUposR).mpr hdisc

end RegularityHelpers

/-! ### Bonferroni discrepancy and uniform tuple sampling -/

section BonferroniSampling

private def ltPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  (univ : Finset (Fin r × Fin r)).filter fun p ↦ p.1 < p.2

private lemma card_ltPairs_mul_two_le (r : ℕ) : 2 * #(ltPairs r) ≤ r * r := by
  let gtPairs : Finset (Fin r × Fin r) :=
    (univ : Finset (Fin r × Fin r)).filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint (ltPairs r) gtPairs := disjoint_left.mpr fun p h1 h2 ↦ by
    have hlt1 : p.1 < p.2 := (mem_filter.mp h1).2
    have hlt2 : p.2 < p.1 := (mem_filter.mp h2).2
    exact lt_asymm hlt1 hlt2
  have hcard_eq : #gtPairs = #(ltPairs r) := by
    refine card_nbij (fun p ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun p hp ↦ ?_)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    · simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hp)).2⟩, rfl⟩
  have hsub : ltPairs r ∪ gtPairs ⊆ univ := subset_univ _
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hcard_eq, card_univ, Fintype.card_prod, Fintype.card_fin] at hle
  omega

private lemma bonferroni_card_bound {α : Type*} [DecidableEq α] {r : ℕ}
    (A : Fin r → Finset α) :
    #(univ.biUnion A) ≤ ∑ s : Fin r, #(A s) ∧
      (∑ s : Fin r, #(A s)) - #(univ.biUnion A) ≤
        ∑ p ∈ ltPairs r, #(A p.1 ∩ A p.2) := by
  set U := univ.biUnion A
  have h1 : #U ≤ ∑ s : Fin r, #(A s) := card_biUnion_le
  refine ⟨h1, ?_⟩
  have hsumA : ∑ s : Fin r, #(A s) =
      ∑ x ∈ U, #(univ.filter fun s : Fin r ↦ x ∈ A s) := by
    have hA_sub : ∀ s : Fin r, A s ⊆ U := fun s ↦ subset_biUnion_of_mem A (mem_univ s)
    calc ∑ s : Fin r, #(A s)
        = ∑ s : Fin r, ∑ x ∈ U, if x ∈ A s then 1 else 0 := by
          refine sum_congr rfl fun s _ ↦ ?_
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hA_sub s)]
      _ = ∑ x ∈ U, ∑ s : Fin r, if x ∈ A s then 1 else 0 := sum_comm
      _ = ∑ x ∈ U, #(univ.filter fun s : Fin r ↦ x ∈ A s) :=
          sum_congr rfl fun x _ ↦ by rw [← card_filter]
  have hsumP : ∑ p ∈ ltPairs r, #(A p.1 ∩ A p.2) =
      ∑ x ∈ U, #((ltPairs r).filter fun p ↦ x ∈ A p.1 ∩ A p.2) := by
    have hP_sub : ∀ p ∈ ltPairs r, A p.1 ∩ A p.2 ⊆ U :=
      fun p _ ↦ inter_subset_left.trans (subset_biUnion_of_mem A (mem_univ p.1))
    calc ∑ p ∈ ltPairs r, #(A p.1 ∩ A p.2)
        = ∑ p ∈ ltPairs r, ∑ x ∈ U, if x ∈ A p.1 ∩ A p.2 then 1 else 0 := by
          refine sum_congr rfl fun p hp ↦ ?_
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hP_sub p hp)]
      _ = ∑ x ∈ U, ∑ p ∈ ltPairs r, if x ∈ A p.1 ∩ A p.2 then 1 else 0 := sum_comm
      _ = ∑ x ∈ U, #((ltPairs r).filter fun p ↦ x ∈ A p.1 ∩ A p.2) :=
          sum_congr rfl fun x _ ↦ by rw [← card_filter]
  have hpt : ∀ x ∈ U, #(univ.filter fun s : Fin r ↦ x ∈ A s) - 1 ≤
      #((ltPairs r).filter fun p ↦ x ∈ A p.1 ∩ A p.2) := by
    intro x hx
    set Sx := univ.filter fun s : Fin r ↦ x ∈ A s
    have hne : Sx.Nonempty := by
      rcases mem_biUnion.mp hx with ⟨s, _, hs⟩
      exact ⟨s, mem_filter.mpr ⟨mem_univ s, hs⟩⟩
    let s₀ := Sx.min' hne
    have hs₀ : s₀ ∈ Sx := min'_mem Sx hne
    have hcard_er : #(Sx.erase s₀) = #Sx - 1 := card_erase_of_mem hs₀
    rw [← hcard_er]
    refine card_le_card_of_injOn (fun s ↦ (s₀, s)) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
    · have hs' := mem_erase.mp hs
      have hlt : s₀ < s := lt_of_le_of_ne (min'_le Sx s hs'.2) hs'.1.symm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩,
        mem_inter.mpr ⟨(mem_filter.mp hs₀).2, (mem_filter.mp hs'.2).2⟩⟩
    · exact congrArg Prod.snd h
  have hU_sum : #U = ∑ _x ∈ U, (1 : ℕ) := by simp
  have hdiff : (∑ s : Fin r, #(A s)) - #U =
      ∑ x ∈ U, (#(univ.filter fun s : Fin r ↦ x ∈ A s) - 1) := by
    rw [hsumA]
    have hge : ∀ x ∈ U, 1 ≤ #(univ.filter fun s : Fin r ↦ x ∈ A s) := fun x hx ↦ by
      rcases mem_biUnion.mp hx with ⟨s, _, hs⟩
      exact card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hs⟩⟩
    have hadd : ∑ x ∈ U, (#(univ.filter fun s : Fin r ↦ x ∈ A s) - 1) + #U =
        ∑ x ∈ U, #(univ.filter fun s : Fin r ↦ x ∈ A s) := by
      rw [hU_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hge x hx)
    omega
  rw [hdiff, hsumP]
  exact sum_le_sum hpt

private lemma abs_bonferroni_discrepancy {α : Type*} [DecidableEq α] {r : ℕ}
    (H : Finset α) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (A : Fin r → Finset α) :
    |((#(H ∩ univ.biUnion A) : ℝ) - d * (#(univ.biUnion A) : ℝ)) -
        ∑ s : Fin r, ((#(H ∩ A s) : ℝ) - d * (#(A s) : ℝ))| ≤
      ∑ p ∈ ltPairs r, (#(A p.1 ∩ A p.2) : ℝ) := by
  set U := univ.biUnion A
  have hHA : H ∩ U = univ.biUnion (fun s ↦ H ∩ A s) := by
    ext x; simp [U]
  obtain ⟨hUle, hUdiff⟩ := bonferroni_card_bound A
  obtain ⟨hHle, _⟩ := bonferroni_card_bound (fun s ↦ H ∩ A s)
  rw [← hHA] at hHle
  have hE1_le_E2 : (∑ s : Fin r, #(H ∩ A s)) - #(H ∩ U) ≤ (∑ s : Fin r, #(A s)) - #U := by
    have hsub : ∀ s : Fin r, #(A s) = #(H ∩ A s) + #(A s \ H) := fun s ↦ by
      have hdisj : Disjoint (H ∩ A s) (A s \ H) :=
        disjoint_left.mpr fun x h1 h2 ↦ (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
      have hunion : (H ∩ A s) ∪ (A s \ H) = A s := by
        ext x; by_cases hx : x ∈ H <;> simp [hx]
      rw [← card_union_of_disjoint hdisj, hunion]
    have hsubU : #U = #(H ∩ U) + #(U \ H) := by
      have hdisj : Disjoint (H ∩ U) (U \ H) :=
        disjoint_left.mpr fun x h1 h2 ↦ (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
      have hunion : (H ∩ U) ∪ (U \ H) = U := by
        ext x; by_cases hx : x ∈ H <;> simp [hx]
      rw [← card_union_of_disjoint hdisj, hunion]
    have hUdiff_le : #(U \ H) ≤ ∑ s : Fin r, #(A s \ H) := by
      have heq : U \ H = univ.biUnion (fun s ↦ A s \ H) := by
        ext x; simp [U]
      rw [heq]
      exact card_biUnion_le
    have hsum_split : ∑ s : Fin r, #(A s) =
        (∑ s : Fin r, #(H ∩ A s)) + ∑ s : Fin r, #(A s \ H) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ ↦ hsub s
    omega
  set E1 : ℝ := (((∑ s : Fin r, #(H ∩ A s)) - #(H ∩ U) : ℕ) : ℝ)
  set E2 : ℝ := (((∑ s : Fin r, #(A s)) - #U : ℕ) : ℝ)
  set D : ℝ := ∑ p ∈ ltPairs r, (#(A p.1 ∩ A p.2) : ℝ)
  have hE1_eq : E1 = (∑ s : Fin r, (#(H ∩ A s) : ℝ)) - (#(H ∩ U) : ℝ) := by
    dsimp only [E1]; rw [Nat.cast_sub hHle, Nat.cast_sum]
  have hE2_eq : E2 = (∑ s : Fin r, (#(A s) : ℝ)) - (#U : ℝ) := by
    dsimp only [E2]; rw [Nat.cast_sub hUle, Nat.cast_sum]
  have hrew : ((#(H ∩ U) : ℝ) - d * (#U : ℝ)) -
      ∑ s : Fin r, ((#(H ∩ A s) : ℝ) - d * (#(A s) : ℝ)) = d * E2 - E1 := by
    rw [sum_sub_distrib, ← mul_sum, hE1_eq, hE2_eq]; ring
  have h0E1 : 0 ≤ E1 := Nat.cast_nonneg _
  have hE12 : E1 ≤ E2 := Nat.cast_le.mpr hE1_le_E2
  have hE2D : E2 ≤ D := by
    dsimp only [E2, D]
    exact_mod_cast hUdiff
  rw [hrew]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma sum_piFinset_const_apply {ι : Type*} {r : ℕ}
    (I : Finset ι) (s : Fin r) (f : ι → ℝ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin r ↦ I), f (t s) =
      (#I : ℝ) ^ (r - 1) * ∑ i ∈ I, f i := by
  classical
  have hfib : ∀ i ∈ I, #{t ∈ Fintype.piFinset (fun _ : Fin r ↦ I) | t s = i} =
      (#I) ^ (r - 1) := by
    intro i hi
    rw [← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq (fun _ : Fin r ↦ I) s hi,
      Fintype.card_piFinset]
    simp_rw [Function.apply_update (fun _ ↦ Finset.card (α := ι))]
    rw [prod_update_of_mem (mem_univ s), card_singleton, one_mul, prod_const,
      card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_singleton]
  rw [← sum_fiberwise_of_maps_to (g := fun t : Fin r → ι ↦ t s) (t := I)
    fun t ht ↦ Fintype.mem_piFinset.mp ht s]
  calc ∑ i ∈ I, ∑ t ∈ Fintype.piFinset (fun _ : Fin r ↦ I) with t s = i, f (t s)
      = ∑ i ∈ I, ((#I) ^ (r - 1) : ℕ) • f i := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [← hfib i hi, ← sum_const]
        exact sum_congr rfl fun t ht ↦ by rw [(mem_filter.mp ht).2]
    _ = (#I : ℝ) ^ (r - 1) * ∑ i ∈ I, f i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [nsmul_eq_mul, Nat.cast_pow]

/-- Uniform tuple sampling lemma: a family `A : ι → Finset α` with large total discrepancy against
`H` and bounded pairwise overlap admits an `r`-tuple (`r = max 1 ⌊η / (8 * q)⌋₊`) whose filtered
union exceeds `(η ^ 2 / 64) * K` in discrepancy. -/
lemma exists_tuple_sampling_discrepancy {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (hI : 0 < #I) (H : Finset α) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (A : ι → Finset α) {η q K : ℝ} (hη : 0 < η) (hq : 0 < q) (hK : 0 < K)
    (hdisc : (η / 2) * q * (#I : ℝ) * K <
      |∑ i ∈ I, ((#(H ∩ A i) : ℝ) - d * (#(A i) : ℝ))|)
    (hover : ∑ i ∈ I, ∑ j ∈ I, (#(A i ∩ A j) : ℝ) ≤ 4 * q ^ 2 * (#I : ℝ) ^ 2 * K) :
    let r : ℕ := max 1 (Nat.floor (η / (8 * q)))
    ∃ (t : Fin r → ι) (keep : Fin r → Bool),
      (∀ s, t s ∈ I) ∧
      (η ^ 2 / 64) * K <
        |(#(H ∩ univ.biUnion fun s ↦ if keep s then A (t s) else ∅) : ℝ) -
          d * (#(univ.biUnion fun s ↦ if keep s then A (t s) else ∅) : ℝ)| := by
  classical
  intro r
  let x : ι → ℝ := fun i ↦ (#(H ∩ A i) : ℝ) - d * (#(A i) : ℝ)
  have hsign : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      (η / 2) * q * (#I : ℝ) * K < ∑ i ∈ I, sgn * x i := by
    rcases lt_or_ge (∑ i ∈ I, x i) 0 with hneg | hnonneg
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [← mul_sum, neg_one_mul]
      rwa [abs_of_neg hneg] at hdisc
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [← mul_sum, one_mul]
      rwa [abs_of_nonneg hnonneg] at hdisc
  obtain ⟨sgn, hsgn, hsum_sgn⟩ := hsign
  let good : ι → Bool := fun i ↦ decide (0 < sgn * x i)
  let A' : ι → Finset α := fun i ↦ if good i then A i else ∅
  let X : ι → ℝ := fun i ↦ if good i then sgn * x i else 0
  have hX_eq : ∀ i, sgn * ((#(H ∩ A' i) : ℝ) - d * (#(A' i) : ℝ)) = X i := fun i ↦ by
    dsimp only [A', X]
    split_ifs <;> simp [x]
  have hX_sum : (η / 2) * q * (#I : ℝ) * K < ∑ i ∈ I, X i := by
    refine hsum_sgn.trans_le (sum_le_sum fun i _ ↦ ?_)
    dsimp only [X, good]
    by_cases h : 0 < sgn * x i <;> simp [h]
    linarith
  have hover' : ∑ i ∈ I, ∑ j ∈ I, (#(A' i ∩ A' j) : ℝ) ≤ 4 * q ^ 2 * (#I : ℝ) ^ 2 * K := by
    refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_).trans hover
    refine Nat.cast_le.mpr (card_le_card (inter_subset_inter ?_ ?_))
    · dsimp only [A']; split_ifs <;> simp
    · dsimp only [A']; split_ifs <;> simp
  set T := Fintype.piFinset (fun _ : Fin r ↦ I)
  have hTcard : (#T : ℝ) = (#I : ℝ) ^ r := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  have hIposR : (0 : ℝ) < (#I : ℝ) := Nat.cast_pos.mpr hI
  let Δ : (Fin r → ι) → ℝ := fun t ↦ ∑ s : Fin r, X (t s)
  let D : (Fin r → ι) → ℝ := fun t ↦ ∑ p ∈ ltPairs r, (#(A' (t p.1) ∩ A' (t p.2)) : ℝ)
  have hsum_Δ : ∑ t ∈ T, Δ t = (r : ℝ) * (#I : ℝ) ^ (r - 1) * ∑ i ∈ I, X i := by
    calc ∑ t ∈ T, ∑ s : Fin r, X (t s)
        = ∑ s : Fin r, ∑ t ∈ T, X (t s) := sum_comm
      _ = ∑ _s : Fin r, (#I : ℝ) ^ (r - 1) * ∑ i ∈ I, X i :=
          sum_congr rfl fun s _ ↦ sum_piFinset_const_apply I s X
      _ = (r : ℝ) * (#I : ℝ) ^ (r - 1) * ∑ i ∈ I, X i := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have havg_strict : ∑ t ∈ T, ((η ^ 2 / 64) * K) < ∑ t ∈ T, (Δ t - D t) := by
    rw [sum_const, nsmul_eq_mul, hTcard, sum_sub_distrib, hsum_Δ]
    by_cases hr1 : r = 1
    · have hD0 : ∑ t ∈ T, D t = 0 := by
        refine sum_eq_zero fun t _ ↦ sum_eq_zero fun p hp ↦ ?_
        have hlt : p.1 < p.2 := (mem_filter.mp hp).2
        have h1 : p.1.val < 1 := hr1 ▸ p.1.isLt
        have h2 : p.2.val < 1 := hr1 ▸ p.2.isLt
        exact absurd (Fin.lt_def.mp hlt) (by omega)
      have hfloor_le : Nat.floor (η / (8 * q)) ≤ 1 := by omega
      have hq_big : η / (8 * q) < 2 := by
        have hlt := Nat.lt_floor_add_one (η / (8 * q))
        have hleR : (Nat.floor (η / (8 * q)) : ℝ) ≤ 1 := by exact_mod_cast hfloor_le
        linarith
      have hq_lb : η / 16 < q := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * q)] at hq_big
        linarith
      rw [hD0, sub_zero, hr1]
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, pow_one, one_mul]
      calc (#I : ℝ) * ((η ^ 2 / 64) * K)
          < (#I : ℝ) * ((η / 2) * q * K) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by nlinarith) hK) hIposR
        _ = (η / 2) * q * (#I : ℝ) * K := by ring
        _ < ∑ i ∈ I, X i := hX_sum
    · have hr2 : 2 ≤ r := by
        have hr_ge1 : 1 ≤ r := le_max_left _ _
        omega
      have hr_eq : r = Nat.floor (η / (8 * q)) := by
        dsimp only [r]
        have : 1 < Nat.floor (η / (8 * q)) := by
          by_contra h
          push Not at h
          exact hr1 (show r = 1 from max_eq_left h)
        exact max_eq_right (by omega)
      have hrq_hi : (r : ℝ) * q ≤ η / 8 := by
        have hle : (r : ℝ) ≤ η / (8 * q) := by
          rw [hr_eq]
          exact Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 8 * q)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        linarith
      have hrq_lo : η / 16 ≤ (r : ℝ) * q := by
        have hlt : η / (8 * q) < (r : ℝ) + 1 := by
          rw [hr_eq]; exact Nat.lt_floor_add_one _
        have h2r : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          linarith
        have hle : η / (8 * q) ≤ 2 * (r : ℝ) := hlt.le.trans h2r
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 8 * q)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        linarith
      have hsum_D : ∑ t ∈ T, D t =
          (#(ltPairs r) : ℝ) * (#I : ℝ) ^ (r - 2) *
            ∑ i ∈ I, ∑ j ∈ I, (#(A' i ∩ A' j) : ℝ) := by
        calc ∑ t ∈ T, ∑ p ∈ ltPairs r, (#(A' (t p.1) ∩ A' (t p.2)) : ℝ)
            = ∑ p ∈ ltPairs r, ∑ t ∈ T, (#(A' (t p.1) ∩ A' (t p.2)) : ℝ) := sum_comm
          _ = ∑ _p ∈ ltPairs r, (#I : ℝ) ^ (r - 2) *
                ∑ i ∈ I, ∑ j ∈ I, (#(A' i ∩ A' j) : ℝ) := by
              refine sum_congr rfl fun p hp ↦ ?_
              have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
              rw [Fintype.sum_piFinset_apply_apply hne (fun _ : Fin r ↦ I)
                (fun i j ↦ (#(A' i ∩ A' j) : ℝ)), nsmul_eq_mul, prod_const,
                card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_pair hne,
                Nat.cast_pow]
          _ = (#(ltPairs r) : ℝ) * (#I : ℝ) ^ (r - 2) *
                ∑ i ∈ I, ∑ j ∈ I, (#(A' i ∩ A' j) : ℝ) := by
              rw [sum_const, nsmul_eq_mul, mul_assoc]
      have hpairs_le : (#(ltPairs r) : ℝ) ≤ (r : ℝ) ^ 2 / 2 := by
        have hle : (2 : ℝ) * (#(ltPairs r) : ℝ) ≤ (r : ℝ) * (r : ℝ) := by
          exact_mod_cast card_ltPairs_mul_two_le r
        nlinarith
      have hpow1 : (#I : ℝ) ^ (r - 1) * (#I : ℝ) = (#I : ℝ) ^ r := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have hpow2 : (#I : ℝ) ^ (r - 2) * (#I : ℝ) ^ 2 = (#I : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr2]
      have hΔ_gt : (r : ℝ) * ((η / 2) * q) * (#I : ℝ) ^ r * K <
          (r : ℝ) * (#I : ℝ) ^ (r - 1) * ∑ i ∈ I, X i := by
        have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
        have hmul := mul_lt_mul_of_pos_left hX_sum (mul_pos hrpos (pow_pos hIposR (r - 1)))
        calc (r : ℝ) * ((η / 2) * q) * (#I : ℝ) ^ r * K
            = ((r : ℝ) * (#I : ℝ) ^ (r - 1)) * ((η / 2) * q * (#I : ℝ) * K) := by
              rw [← hpow1]; ring
          _ < ((r : ℝ) * (#I : ℝ) ^ (r - 1)) * ∑ i ∈ I, X i := hmul
          _ = (r : ℝ) * (#I : ℝ) ^ (r - 1) * ∑ i ∈ I, X i := by ring
      have hD_le : ∑ t ∈ T, D t ≤ 2 * ((r : ℝ) * q) ^ 2 * (#I : ℝ) ^ r * K := by
        rw [hsum_D]
        calc (#(ltPairs r) : ℝ) * (#I : ℝ) ^ (r - 2) *
              ∑ i ∈ I, ∑ j ∈ I, (#(A' i ∩ A' j) : ℝ)
            ≤ ((r : ℝ) ^ 2 / 2) * (#I : ℝ) ^ (r - 2) * (4 * q ^ 2 * (#I : ℝ) ^ 2 * K) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hpairs_le (by positivity))
                hover' (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
                (by positivity)
          _ = 2 * ((r : ℝ) * q) ^ 2 * ((#I : ℝ) ^ (r - 2) * (#I : ℝ) ^ 2) * K := by ring
          _ = 2 * ((r : ℝ) * q) ^ 2 * (#I : ℝ) ^ r * K := by rw [hpow2]
      have hquad : (η ^ 2 / 64) ≤ (r : ℝ) * ((η / 2) * q) - 2 * ((r : ℝ) * q) ^ 2 := by
        nlinarith
      have hpowK : (0 : ℝ) < (#I : ℝ) ^ r * K := mul_pos (pow_pos hIposR r) hK
      have hfinal := mul_le_mul_of_nonneg_right hquad hpowK.le
      nlinarith
  have hex : ∃ t ∈ T, (η ^ 2 / 64) * K < Δ t - D t := by
    by_contra h
    push Not at h
    exact not_lt_of_ge (sum_le_sum h) havg_strict
  obtain ⟨t, htT, ht_gt⟩ := hex
  refine ⟨t, fun s ↦ good (t s), fun s ↦ Fintype.mem_piFinset.mp htT s, ?_⟩
  have hbonf := abs_bonferroni_discrepancy H hd0 hd1 (fun s ↦ A' (t s))
  have hsum_sgn_eq : sgn * ∑ s : Fin r,
      ((#(H ∩ A' (t s)) : ℝ) - d * (#(A' (t s)) : ℝ)) = Δ t := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ ↦ hX_eq (t s)
  have hU_disc : Δ t - D t ≤
      |(#(H ∩ univ.biUnion fun s ↦ A' (t s)) : ℝ) -
        d * (#(univ.biUnion fun s ↦ A' (t s)) : ℝ)| := by
    rcases hsgn with rfl | rfl
    · rw [one_mul] at hsum_sgn_eq
      have h1 := (abs_le.mp hbonf).1
      have h2 := le_abs_self ((#(H ∩ univ.biUnion fun s ↦ A' (t s)) : ℝ) -
        d * (#(univ.biUnion fun s ↦ A' (t s)) : ℝ))
      dsimp only [D]
      linarith
    · rw [neg_one_mul] at hsum_sgn_eq
      have h1 := (abs_le.mp hbonf).2
      have h2 := neg_le_abs ((#(H ∩ univ.biUnion fun s ↦ A' (t s)) : ℝ) -
        d * (#(univ.biUnion fun s ↦ A' (t s)) : ℝ))
      dsimp only [D]
      linarith
  exact ht_gt.trans_le hU_disc

end BonferroniSampling

/-! ### Fiber decomposition and single-edge slices -/

section FiberSlice

variable {k m : ℕ} {V : Type*}

/-- The `j`-element subsets of `Fin m` contained in some edge of `F`. -/
def coveredSets (F : UniformHypergraph k (Fin m)) (j : ℕ) : Finset (Finset (Fin m)) :=
  ((univ : Finset (Fin m)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e

/-- Membership characterization for `coveredSets F j`. -/
@[simp] lemma mem_coveredSets {F : UniformHypergraph k (Fin m)} {j : ℕ} {S : Finset (Fin m)} :
    S ∈ coveredSets F j ↔ #S = j ∧ ∃ e ∈ F.edges, S ⊆ e := by
  simp [coveredSets]

/-- Product box of parts outside `e`. -/
def outsideBox (P : Fin m → Finset V) (e : Finset (Fin m)) :
    Finset ({i : Fin m // i ∉ e} → V) :=
  Fintype.piFinset fun i : {i : Fin m // i ∉ e} ↦ P i.val

/-- Membership characterization for `outsideBox P e`. -/
@[simp] lemma mem_outsideBox {P : Fin m → Finset V} {e : Finset (Fin m)}
    {h : {i : Fin m // i ∉ e} → V} :
    h ∈ outsideBox P e ↔ ∀ x : {i : Fin m // i ∉ e}, h x ∈ P x.val := by
  simp [outsideBox]

/-- Product box of parts inside `e`. -/
def insideBox (P : Fin m → Finset V) (e : Finset (Fin m)) :
    Finset ({i : Fin m // i ∈ e} → V) :=
  Fintype.piFinset fun i : {i : Fin m // i ∈ e} ↦ P i.val

/-- Membership characterization for `insideBox P e`. -/
@[simp] lemma mem_insideBox {P : Fin m → Finset V} {e : Finset (Fin m)}
    {u : {i : Fin m // i ∈ e} → V} :
    u ∈ insideBox P e ↔ ∀ x : {i : Fin m // i ∈ e}, u x ∈ P x.val := by
  simp [insideBox]

/-- Cardinality of `outsideBox P e` when every part has size `n`. -/
lemma card_outsideBox {n : ℕ} (P : Fin m → Finset V) (hP : ∀ i, #(P i) = n)
    (e : Finset (Fin m)) :
    #(outsideBox P e) = n ^ (m - #e) := by
  rw [outsideBox, Fintype.card_piFinset, prod_congr rfl fun i _ ↦ hP i.val, prod_const, card_univ]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- Cardinality of `insideBox P e` when every part has size `n`. -/
lemma card_insideBox {n : ℕ} (P : Fin m → Finset V) (hP : ∀ i, #(P i) = n)
    (e : Finset (Fin m)) :
    #(insideBox P e) = n ^ #e := by
  rw [insideBox, Fintype.card_piFinset, prod_congr rfl fun i _ ↦ hP i.val, prod_const, card_univ,
    Fintype.card_coe]

/-- Combine assignments outside `e` and inside `e` into a full tuple `Fin m → V`. -/
def combine (e : Finset (Fin m)) (h : {i : Fin m // i ∉ e} → V)
    (u : {i : Fin m // i ∈ e} → V) : Fin m → V :=
  fun i ↦ if hi : i ∈ e then u ⟨i, hi⟩ else h ⟨i, hi⟩

/-- Evaluation of `combine` on indices inside `e`. -/
@[simp] lemma combine_of_mem {e : Finset (Fin m)} {h : {i : Fin m // i ∉ e} → V}
    {u : {i : Fin m // i ∈ e} → V} {i : Fin m} (hi : i ∈ e) :
    combine e h u i = u ⟨i, hi⟩ := by
  simp [combine, hi]

/-- Evaluation of `combine` on indices outside `e`. -/
@[simp] lemma combine_of_notMem {e : Finset (Fin m)} {h : {i : Fin m // i ∉ e} → V}
    {u : {i : Fin m // i ∈ e} → V} {i : Fin m} (hi : i ∉ e) :
    combine e h u i = h ⟨i, hi⟩ := by
  simp [combine, hi]

/-- Every element of `insideBox P e` is injective when the parts `P` are pairwise disjoint. -/
lemma insideBox_injective {P : Fin m → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) {e : Finset (Fin m)}
    {u : {i : Fin m // i ∈ e} → V} (hu : u ∈ insideBox P e) :
    Function.Injective u := fun x y hxy ↦ Subtype.ext <| by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne)
    (mem_insideBox.mp hu x) (hxy ▸ mem_insideBox.mp hu y)

variable [DecidableEq V]

/-- Tuples in `∏ i, P i` carrying all `(k - 1)`-shadow faces of `F` and all top-level edges in
`E ⊆ F.edges`. -/
def partialCopies (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m))) : Finset (Fin m → V) :=
  (Fintype.piFinset P).filter fun v ↦
    (∀ S ∈ coveredSets F (k - 1), S.image v ∈ J.faces (k - 1) (Nat.sub_le k 1)) ∧
    (∀ e' ∈ E, e'.image v ∈ J.faces k le_rfl)

/-- Membership characterization for `partialCopies J P F E`. -/
@[simp] lemma mem_partialCopies {J : HypergraphComplex k V} {P : Fin m → Finset V}
    {F : UniformHypergraph k (Fin m)} {E : Finset (Finset (Fin m))} {v : Fin m → V} :
    v ∈ partialCopies J P F E ↔
      (∀ i : Fin m, v i ∈ P i) ∧
      (∀ S ∈ coveredSets F (k - 1), S.image v ∈ J.faces (k - 1) (Nat.sub_le k 1)) ∧
      (∀ e' ∈ E, e'.image v ∈ J.faces k le_rfl) := by
  simp [partialCopies]

/-- At `E = F.edges`, `partialCopies` coincides with `canonicalPartiteCopies`. -/
lemma partialCopies_full (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (hpart : J.IsPartiteComplex P) :
    partialCopies J P F F.edges = J.canonicalPartiteCopies P F := by
  ext v
  simp only [mem_partialCopies, mem_canonicalPartiteCopies]
  refine ⟨fun ⟨hv, _, hE⟩ ↦ ⟨hv, hE⟩, fun ⟨hv, hE⟩ ↦ ⟨hv, fun S hS ↦ ?_, hE⟩⟩
  rcases mem_coveredSets.mp hS with ⟨hSk, e, heF, hSe⟩
  have hvinj : Function.Injective v := fun i j hEq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hpart.1 hne) (hv i) (hEq ▸ hv j)
  have hcard : #(S.image v) = k - 1 := by
    rw [card_image_of_injective S hvinj, hSk]
  have hdown := J.down_closed k le_rfl (e.image v) (hE e heF) (S.image v)
    (image_subset_image hSe) (hcard.le.trans (Nat.sub_le k 1))
  rwa [faces_eq_of_eq J hcard.symm]

/-- Inserting an edge `e` into `E` filters `partialCopies` by membership of `e.image v` in top
faces of `J`. -/
lemma partialCopies_insert (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m))) (e : Finset (Fin m)) :
    partialCopies J P F (insert e E) =
      (partialCopies J P F E).filter fun v ↦ e.image v ∈ J.faces k le_rfl := by
  ext v
  simp only [mem_partialCopies, mem_filter, forall_mem_insert]
  tauto

private lemma combine_image_e (e : Finset (Fin m)) (h : {i : Fin m // i ∉ e} → V)
    (u : {i : Fin m // i ∈ e} → V) :
    e.image (combine e h u) = univ.image u := by
  ext x
  simp only [mem_image, mem_univ, true_and, Subtype.exists]
  exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨i, hi, by simpa [hi] using hEq⟩,
    fun ⟨i, hi, hEq⟩ ↦ ⟨i, hi, by simpa [hi] using hEq⟩⟩

/-- The image map `u ↦ univ.image u` is injective on `insideBox P e`. -/
lemma injOn_image_insideBox {P : Fin m → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) (e : Finset (Fin m)) :
    Set.InjOn (fun u : {i : Fin m // i ∈ e} → V ↦ (univ : Finset {i : Fin m // i ∈ e}).image u)
      (insideBox P e : Set ({i : Fin m // i ∈ e} → V)) := by
  intro u₁ hu₁ u₂ hu₂ hEq
  dsimp only at hEq
  have hu₁' := mem_insideBox.mp (mem_coe.mp hu₁)
  have hu₂' := mem_insideBox.mp (mem_coe.mp hu₂)
  ext x
  have hmem : u₁ x ∈ univ.image u₂ := hEq ▸ mem_image_of_mem u₁ (mem_univ x)
  rcases mem_image.mp hmem with ⟨y, _, hy⟩
  have hxy : x = y := Subtype.ext <| by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (hu₁' x) (hy ▸ hu₂' y)
  exact hxy ▸ hy.symm

/-- Transversal `#e`-subsets of `e.biUnion P` are precisely images of elements of
`insideBox P e`. -/
lemma mem_transversal_iff_exists_insideBox {P : Fin m → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) {e : Finset (Fin m)} {M : Finset V} :
    (M ∈ (e.biUnion P).powersetCard #e ∧ ∀ i ∈ e, #(M ∩ P i) = 1) ↔
      ∃ u ∈ insideBox P e, M = univ.image u := by
  classical
  constructor
  · rintro ⟨hMp, hcross⟩
    have hex : ∀ x : {i : Fin m // i ∈ e}, ∃ v, v ∈ M ∩ P x.val := fun x ↦
      card_pos.mp (by rw [hcross x.val x.property]; omega)
    let u : {i : Fin m // i ∈ e} → V := fun x ↦ (hex x).choose
    have hu_mem : ∀ x, u x ∈ M ∧ u x ∈ P x.val := fun x ↦ mem_inter.mp (hex x).choose_spec
    have hu_box : u ∈ insideBox P e := mem_insideBox.mpr fun x ↦ (hu_mem x).2
    refine ⟨u, hu_box, ?_⟩
    have hsub : univ.image u ⊆ M := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨x, _, rfl⟩
      exact (hu_mem x).1
    have hcard : #(univ.image u) = #M := by
      rw [card_image_of_injective _ (insideBox_injective hdisj hu_box), card_univ,
        Fintype.card_coe, (mem_powersetCard.mp hMp).2]
    exact (eq_of_subset_of_card_le hsub hcard.ge).symm
  · rintro ⟨u, hu, rfl⟩
    have hu' := mem_insideBox.mp hu
    refine ⟨mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩, fun i hi ↦ ?_⟩
    · rcases mem_image.mp hv with ⟨x, _, rfl⟩
      exact mem_biUnion.mpr ⟨x.val, x.property, hu' x⟩
    · rw [card_image_of_injective _ (insideBox_injective hdisj hu), card_univ, Fintype.card_coe]
    · have hinter : univ.image u ∩ P i = {u ⟨i, hi⟩} := by
        ext v
        simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
        refine ⟨fun ⟨⟨x, hx⟩, hvP⟩ ↦ ?_, fun hv ↦ ⟨⟨⟨i, hi⟩, hv.symm⟩, hv ▸ hu' ⟨i, hi⟩⟩⟩
        have hxi : x.val = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) (hu' x) (hx ▸ hvP)
        have : x = ⟨i, hi⟩ := Subtype.ext hxi
        exact this ▸ hx.symm
      rw [hinter, card_singleton]

/-- The fiber of `partialCopies J P F E` over a fixed exterior assignment `h ∈ outsideBox P e`,
represented as a finset of `e`-transversal subsets of `V`. -/
def fiberSet (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m)))
    (e : Finset (Fin m)) (h : {i : Fin m // i ∉ e} → V) : Finset (Finset V) :=
  ((insideBox P e).filter fun u ↦ combine e h u ∈ partialCopies J P F E).image
    (fun u ↦ univ.image u)

/-- Membership characterization for `fiberSet J P F E e h`. -/
@[simp] lemma mem_fiberSet {J : HypergraphComplex k V} {P : Fin m → Finset V}
    {F : UniformHypergraph k (Fin m)} {E : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {h : {i : Fin m // i ∉ e} → V} {M : Finset V} :
    M ∈ fiberSet J P F E e h ↔
      ∃ u ∈ insideBox P e, combine e h u ∈ partialCopies J P F E ∧ univ.image u = M := by
  simp [fiberSet, and_assoc]

/-- Fiber decomposition of `#(partialCopies J P F E)` over `outsideBox P e`. -/
lemma card_partialCopies_eq_sum_fiberSet (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m))) (e : Finset (Fin m))
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) :
    #(partialCopies J P F E) = ∑ h ∈ outsideBox P e, #(fiberSet J P F E e h) := by
  have hfib : ∀ h ∈ outsideBox P e, #(fiberSet J P F E e h) =
      #((insideBox P e).filter fun u ↦ combine e h u ∈ partialCopies J P F E) := fun h _ ↦
    card_image_of_injOn ((injOn_image_insideBox hdisj e).mono (mod_cast filter_subset _ _))
  rw [sum_congr rfl hfib]
  have hprod : ∑ h ∈ outsideBox P e,
        #((insideBox P e).filter fun u ↦ combine e h u ∈ partialCopies J P F E) =
      #((outsideBox P e ×ˢ insideBox P e).filter fun p ↦
        combine e p.1 p.2 ∈ partialCopies J P F E) := by
    simp only [card_filter, sum_product]
  rw [hprod]
  refine card_nbij' (fun v ↦ (fun x ↦ v x.val, fun x ↦ v x.val))
    (fun p ↦ combine e p.1 p.2) ?_ ?_ ?_ ?_
  · intro v hv
    have hvP := (mem_partialCopies.mp hv).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_outsideBox.mpr fun x ↦ hvP x.val,
      mem_insideBox.mpr fun x ↦ hvP x.val⟩, ?_⟩
    have hcomb : combine e (fun x ↦ v x.val) (fun x ↦ v x.val) = v := by
      ext i; by_cases hi : i ∈ e <;> simp [hi]
    rwa [hcomb]
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro v _
    ext i; by_cases hi : i ∈ e <;> simp [hi]
  · intro p _
    refine Prod.ext ?_ ?_
    · ext x; simp [x.property]
    · ext x; simp [x.property]

/-- Fiber decomposition after inserting one top-level edge `e`. -/
lemma card_partialCopies_insert_eq_sum_inter_fiberSet (J : HypergraphComplex k V)
    (P : Fin m → Finset V) (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m)))
    (e : Finset (Fin m)) (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) :
    #(partialCopies J P F (insert e E)) =
      ∑ h ∈ outsideBox P e, #(J.faces k le_rfl ∩ fiberSet J P F E e h) := by
  rw [card_partialCopies_eq_sum_fiberSet J P F (insert e E) e hdisj]
  refine sum_congr rfl fun h _ ↦ ?_
  congr 1
  ext M
  simp only [mem_fiberSet, mem_inter, partialCopies_insert, mem_filter]
  constructor
  · rintro ⟨u, hu, ⟨hvE, hve⟩, rfl⟩
    rw [combine_image_e] at hve
    exact ⟨hve, u, hu, hvE, rfl⟩
  · rintro ⟨hMJ, u, hu, hvE, rfl⟩
    exact ⟨u, hu, ⟨hvE, by rw [combine_image_e]; exact hMJ⟩, rfl⟩

/-- Every fiber of `partialCopies J P F E` is contained in the `E = ∅` fiber. -/
lemma fiberSet_subset_empty (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m))) (e : Finset (Fin m))
    (h : {i : Fin m // i ∉ e} → V) :
    fiberSet J P F E e h ⊆ fiberSet J P F ∅ e h := fun _ hM ↦ by
  rcases mem_fiberSet.mp hM with ⟨u, hu, hpc, rfl⟩
  rcases mem_partialCopies.mp hpc with ⟨huP, hcov, _⟩
  exact mem_fiberSet.mpr ⟨u, hu,
    mem_partialCopies.mpr ⟨huP, hcov, fun _ h' ↦ (notMem_empty _ h').elim⟩, rfl⟩

/-- The `(k - 1)`-level slice polyad whose `e`-cliques realize `fiberSet J P F E e h`. -/
noncomputable def slicePolyad (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m)))
    (e : Finset (Fin m)) (h : {i : Fin m // i ∉ e} → V) : Finset (Finset V) := by
  classical
  exact (J.faces (k - 1) (Nat.sub_le k 1)).filter fun g ↦
    ∃ i₀ ∈ e, ∃ u ∈ insideBox P e,
      g = ((univ : Finset {i : Fin m // i ∈ e}).filter fun x ↦ x.val ≠ i₀).image u ∧
      (∀ S ∈ coveredSets F (k - 1), i₀ ∉ S →
        S.image (combine e h u) ∈ J.faces (k - 1) (Nat.sub_le k 1)) ∧
      (∀ e' ∈ E, i₀ ∉ e' → e'.image (combine e h u) ∈ J.faces k le_rfl)

/-- Every face of `slicePolyad` lies in level `k - 1` of `J`. -/
lemma slicePolyad_subset (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m)))
    (e : Finset (Fin m)) (h : {i : Fin m // i ∉ e} → V) :
    slicePolyad J P F E e h ⊆ J.faces (k - 1) (Nat.sub_le k 1) := by
  classical
  exact filter_subset _ _

/-- Exact realization of a fiber `fiberSet J P F E e h` as the partite cliques of
`slicePolyad J P F E e h`. -/
lemma fiberSet_eq_partiteCliques (hk : 1 ≤ k) (J : HypergraphComplex k V)
    (P : Fin m → Finset V) (F : UniformHypergraph k (Fin m)) (E : Finset (Finset (Fin m)))
    (e : Finset (Fin m)) (hE : E ⊆ F.edges) (he : e ∈ F.edges) (heE : e ∉ E)
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {h : {i : Fin m // i ∉ e} → V} (hh : h ∈ outsideBox P e) :
    fiberSet J P F E e h = partiteCliques P e (slicePolyad J P F E e h) := by
  classical
  have hcarde : #e = k := F.edge_card e he
  ext M
  constructor
  · intro hM
    rcases mem_fiberSet.mp hM with ⟨u, hu_box, hu_pc, rfl⟩
    have htr := (mem_transversal_iff_exists_insideBox hdisj).mpr ⟨u, hu_box, rfl⟩
    refine mem_partiteCliques.mpr ⟨htr.1, htr.2, fun g hg ↦ ?_⟩
    rcases mem_powersetCard.mp hg with ⟨hg_sub, hg_card⟩
    have hu_inj := insideBox_injective hdisj hu_box
    have hpre_sub : (univ.filter fun x : {i : Fin m // i ∈ e} ↦ u x ∈ g).image u = g := by
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hx, fun hv ↦ ?_⟩
      rcases mem_image.mp (hg_sub hv) with ⟨x, _, rfl⟩
      exact ⟨x, hv, rfl⟩
    set sub := univ.filter fun x : {i : Fin m // i ∈ e} ↦ u x ∈ g
    have hsub_card : #sub = k - 1 := by
      rw [← card_image_of_injective sub hu_inj, hpre_sub, hg_card, hcarde]
    have hcompl_card : #(univ \ sub) = 1 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_coe, hcarde, hsub_card]
      omega
    obtain ⟨x₀, hx₀⟩ := card_eq_one.mp hcompl_card
    have hsub_eq : sub = univ.filter fun x : {i : Fin m // i ∈ e} ↦ x.val ≠ x₀.val := by
      ext x
      have hx_iff : x ∉ sub ↔ x = x₀ := by
        rw [← mem_singleton, ← hx₀, mem_sdiff]; simp
      simp only [mem_filter, mem_univ, true_and]
      rw [ne_eq, ← Subtype.ext_iff, ← hx_iff, not_not]
    have hg_eq : g = (univ.filter fun x : {i : Fin m // i ∈ e} ↦ x.val ≠ x₀.val).image u := by
      rw [← hsub_eq, hpre_sub]
    have hg_eq_er : g = (e.erase x₀.val).image (combine e h u) := by
      rw [hg_eq]
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase, Subtype.exists]
      exact ⟨fun ⟨i, hi, hne, hEq⟩ ↦ ⟨i, ⟨hne, hi⟩, by simpa [hi] using hEq⟩,
        fun ⟨i, ⟨hne, hi⟩, hEq⟩ ↦ ⟨i, hi, hne, by simpa [hi] using hEq⟩⟩
    have her_cov : e.erase x₀.val ∈ coveredSets F (k - 1) := by
      refine mem_coveredSets.mpr ⟨?_, e, he, erase_subset _ _⟩
      rw [card_erase_of_mem x₀.property, hcarde]
    have hpc := mem_partialCopies.mp hu_pc
    have hgJ : g ∈ J.faces (k - 1) (Nat.sub_le k 1) := by
      rw [hg_eq_er]; exact hpc.2.1 _ her_cov
    refine mem_filter.mpr ⟨hgJ, x₀.val, x₀.property, u, hu_box, hg_eq,
      fun S hS _ ↦ hpc.2.1 S hS, fun e' he' _ ↦ hpc.2.2 e' he'⟩
  · intro hM
    rcases mem_partiteCliques.mp hM with ⟨hMp, hcross, hsubQ⟩
    obtain ⟨u, hu_box, rfl⟩ := (mem_transversal_iff_exists_insideBox hdisj).mp ⟨hMp, hcross⟩
    have hu_inj := insideBox_injective hdisj hu_box
    have hagree : ∀ (i₀ : Fin m) (hi₀ : i₀ ∈ e),
        ∃ u₁ ∈ insideBox P e,
          (∀ j : Fin m, j ≠ i₀ → combine e h u₁ j = combine e h u j) ∧
          (∀ S ∈ coveredSets F (k - 1), i₀ ∉ S →
            S.image (combine e h u₁) ∈ J.faces (k - 1) (Nat.sub_le k 1)) ∧
          (∀ e' ∈ E, i₀ ∉ e' → e'.image (combine e h u₁) ∈ J.faces k le_rfl) := by
      intro i₀ hi₀
      set g := (univ.filter fun x : {i : Fin m // i ∈ e} ↦ x.val ≠ i₀).image u
      have hg_mem : g ∈ (univ.image u).powersetCard (#e - 1) := by
        refine mem_powersetCard.mpr ⟨image_subset_image (subset_univ _), ?_⟩
        rw [card_image_of_injective _ hu_inj]
        have hfilt : (univ.filter fun x : {i : Fin m // i ∈ e} ↦ x.val ≠ i₀) =
            univ.erase ⟨i₀, hi₀⟩ := by
          ext x; simp [Subtype.ext_iff]
        rw [hfilt, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe]
      have hgQ := hsubQ hg_mem
      rcases (mem_filter.mp hgQ).2 with ⟨i₁, hi₁, u₁, hu₁_box, hg_eq, hcov, hE'⟩
      have hi10 : i₁ = i₀ := by
        by_contra hne
        have hmem_g : u ⟨i₁, hi₁⟩ ∈ g :=
          mem_image_of_mem u (mem_filter.mpr ⟨mem_univ _, hne⟩)
        rw [hg_eq] at hmem_g
        rcases mem_image.mp hmem_g with ⟨y, hy, hEq⟩
        have hyne : y.val ≠ i₁ := (mem_filter.mp hy).2
        exact Finset.disjoint_left.mp (hdisj hyne)
          (mem_insideBox.mp hu₁_box y) (hEq ▸ mem_insideBox.mp hu_box ⟨i₁, hi₁⟩)
      subst hi10
      refine ⟨u₁, hu₁_box, fun j hj ↦ ?_, hcov, hE'⟩
      by_cases hje : j ∈ e
      · simp only [combine_of_mem hje]
        have hmem_g : u ⟨j, hje⟩ ∈ g :=
          mem_image_of_mem u (mem_filter.mpr ⟨mem_univ _, hj⟩)
        rw [hg_eq] at hmem_g
        rcases mem_image.mp hmem_g with ⟨y, _, hEq⟩
        have hyj : y = ⟨j, hje⟩ := Subtype.ext <| by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne)
            (mem_insideBox.mp hu₁_box y) (hEq ▸ mem_insideBox.mp hu_box ⟨j, hje⟩)
        exact hyj ▸ hEq
      · simp only [combine_of_notMem hje]
    refine mem_fiberSet.mpr ⟨u, hu_box, mem_partialCopies.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · intro j
      by_cases hje : j ∈ e
      · simpa only [combine_of_mem hje] using mem_insideBox.mp hu_box ⟨j, hje⟩
      · simpa only [combine_of_notMem hje] using mem_outsideBox.mp hh ⟨j, hje⟩
    · intro S hS
      have hScard : #S = k - 1 := (mem_coveredSets.mp hS).1
      have hnot_sub : ¬ e ⊆ S := fun hsub ↦ by
        have hle := card_le_card hsub
        omega
      obtain ⟨i₀, hi₀e, hi₀S⟩ := not_subset.mp hnot_sub
      obtain ⟨u₁, -, hag, hcov, -⟩ := hagree i₀ hi₀e
      have himg : S.image (combine e h u) = S.image (combine e h u₁) :=
        image_congr fun j hj ↦ (hag j fun hEq ↦ hi₀S (hEq ▸ hj)).symm
      rw [himg]
      exact hcov S hS hi₀S
    · intro e' he'
      have hne : e' ≠ e := fun hEq ↦ heE (hEq ▸ he')
      have hnot_sub : ¬ e ⊆ e' := fun hsub ↦ hne <|
        (eq_of_subset_of_card_le hsub (by rw [F.edge_card e' (hE he'), hcarde])).symm
      obtain ⟨i₀, hi₀e, hi₀e'⟩ := not_subset.mp hnot_sub
      obtain ⟨u₁, -, hag, -, hE'⟩ := hagree i₀ hi₀e
      have himg : e'.image (combine e h u) = e'.image (combine e h u₁) :=
        image_congr fun j hj ↦ (hag j fun hEq ↦ hi₀e' (hEq ▸ hj)).symm
      rw [himg]
      exact hE' e' he' hi₀e'

end FiberSlice

/-! ### Telescoping lemma and base case `k = 2` -/

section BaseCaseTwo

variable {m : ℕ} {V : Type*} [DecidableEq V]

/-- Edge-by-edge telescoping of `partialCopies J P F E` from `E = ∅` to any `E ⊆ F.edges`. -/
lemma telescoping_partialCopies {k : ℕ} (J : HypergraphComplex k V) (P : Fin m → Finset V)
    (F : UniformHypergraph k (Fin m)) (dke : Finset (Fin m) → ℝ)
    (Exp₀ ε₀ η : ℝ)
    (hdke : ∀ e ∈ F.edges, 0 ≤ dke e ∧ dke e ≤ 1)
    (hbase : |(#(partialCopies J P F ∅) : ℝ) - Exp₀| ≤ (ε₀ / 2) * Exp₀)
    (hstep : ∀ E ⊆ F.edges, ∀ e ∈ F.edges, e ∉ E →
      |(#(partialCopies J P F (insert e E)) : ℝ) - dke e * (#(partialCopies J P F E) : ℝ)| ≤
        η * Exp₀)
    (E : Finset (Finset (Fin m))) (hE : E ⊆ F.edges) :
    |(#(partialCopies J P F E) : ℝ) - Exp₀ * ∏ e' ∈ E, dke e'| ≤
      ((ε₀ / 2) * (∏ e' ∈ E, dke e') + (#E : ℝ) * η) * Exp₀ := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simpa only [prod_empty, mul_one, card_empty, Nat.cast_zero, zero_mul, add_zero] using hbase
  | insert e E heE ih =>
    have heF : e ∈ F.edges := hE (mem_insert_self e E)
    have hE' : E ⊆ F.edges := (subset_insert e E).trans hE
    have hih := ih hE'
    have hst := hstep E hE' e heF heE
    obtain ⟨hd0, hd1⟩ := hdke e heF
    rw [prod_insert heE, card_insert_of_notMem heE, Nat.cast_add, Nat.cast_one]
    have htri : |(#(partialCopies J P F (insert e E)) : ℝ) - Exp₀ * (dke e * ∏ e' ∈ E, dke e')| ≤
        |(#(partialCopies J P F (insert e E)) : ℝ) - dke e * (#(partialCopies J P F E) : ℝ)| +
          dke e * |(#(partialCopies J P F E) : ℝ) - Exp₀ * ∏ e' ∈ E, dke e'| := by
      have hrew : (#(partialCopies J P F (insert e E)) : ℝ) - Exp₀ * (dke e * ∏ e' ∈ E, dke e') =
          ((#(partialCopies J P F (insert e E)) : ℝ) - dke e * (#(partialCopies J P F E) : ℝ)) +
            dke e * ((#(partialCopies J P F E) : ℝ) - Exp₀ * ∏ e' ∈ E, dke e') := by ring
      rw [hrew]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg hd0]
    have hη_nonneg : 0 ≤ η * Exp₀ := (abs_nonneg _).trans hst
    calc |(#(partialCopies J P F (insert e E)) : ℝ) - Exp₀ * (dke e * ∏ e' ∈ E, dke e')|
        ≤ η * Exp₀ + dke e * (((ε₀ / 2) * (∏ e' ∈ E, dke e') + (#E : ℝ) * η) * Exp₀) :=
          htri.trans (add_le_add hst (mul_le_mul_of_nonneg_left hih hd0))
      _ = ((ε₀ / 2) * (dke e * ∏ e' ∈ E, dke e')) * Exp₀ +
            (1 + dke e * (#E : ℝ)) * (η * Exp₀) := by ring
      _ ≤ ((ε₀ / 2) * (dke e * ∏ e' ∈ E, dke e')) * Exp₀ +
            (1 + (#E : ℝ)) * (η * Exp₀) := by
          gcongr
          nlinarith [Nat.cast_nonneg (α := ℝ) #E]
      _ = ((ε₀ / 2) * (dke e * ∏ e' ∈ E, dke e') + ((#E : ℝ) + 1) * η) * Exp₀ := by ring

private lemma card_partiteSupportedCliques_two {n : ℕ} (J : HypergraphComplex 2 V)
    (P : Fin m → Finset V) (hP : ∀ i, #(P i) = n) (hpart : J.IsPartiteComplex P)
    (e : Finset (Fin m)) (he : #e = 2) :
    #(J.partiteSupportedCliques P e he.le) = n ^ 2 := by
  have hEq : J.partiteSupportedCliques P e he.le =
      (insideBox P e).image (fun u ↦ univ.image u) := by
    ext M
    simp only [mem_partiteSupportedCliques, mem_image]
    constructor
    · rintro ⟨h1, h2, -⟩
      obtain ⟨u, hu, rfl⟩ := (mem_transversal_iff_exists_insideBox hpart.1).mp ⟨h1, h2⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have htr := (mem_transversal_iff_exists_insideBox hpart.1).mpr ⟨u, hu, rfl⟩
      refine ⟨htr.1, htr.2, fun g hg ↦ ?_⟩
      rw [he] at hg
      rcases mem_powersetCard.mp hg with ⟨hg_sub, hg1⟩
      have hg_all : g ⊆ univ.biUnion P :=
        hg_sub.trans ((mem_powersetCard.mp htr.1).1.trans (biUnion_subset_biUnion_of_subset_left P
          (subset_univ e)))
      have h1 : J.faces 1 (by omega) = (univ.biUnion P).powersetCard 1 := hpart.2.2 (by omega)
      rw [faces_eq_of_eq J (by omega : #e - 1 = 1)]
      exact h1.symm ▸ mem_powersetCard.mpr ⟨hg_all, hg1⟩
  rw [hEq, card_image_of_injOn (injOn_image_insideBox hpart.1 e), card_insideBox P hP e, he]

/-- Base case `k = 2` of the dense hypergraph counting lemma. -/
lemma dense_hypergraph_counting_two.{u} {m : ℕ}
    (F : UniformHypergraph 2 (Fin m))
    {ε dk : ℝ} (hε : 0 < ε) (hdk : 0 < dk) (_hdk1 : dk ≤ 1) :
    ∃ δk : ℝ, 0 < δk ∧
      ∀ d : ℕ → ℝ, (∀ j ∈ Icc 2 (2 - 1), 0 < d j ∧ d j ≤ 1) →
        ∃ (δ : ℝ) (r n₀ : ℕ), 0 < δ ∧ 1 ≤ r ∧ 1 ≤ n₀ ∧
          ∀ (V : Type u) [DecidableEq V] (n : ℕ) (P : Fin m → Finset V)
            (J : HypergraphComplex 2 V) (dke : Finset (Fin m) → ℝ),
            n₀ ≤ n → (∀ i, #(P i) = n) → J.IsPartiteComplex P →
            (∀ j (hj : j ∈ Icc 2 (2 - 1)) (S : Finset (Fin m)) (hSj : #S = j),
              (∃ e ∈ F.edges, S ⊆ e) →
              J.IsPartitePolyadicRegular P S
                (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le 2 1))) δ (d j) 1) →
            (∀ e (he : e ∈ F.edges), dk ≤ dke e ∧ dke e ≤ 1 ∧
              J.IsPartitePolyadicRegular P e (F.edge_card e he).le δk (dke e) r) →
            |(#(J.canonicalPartiteCopies P F) : ℝ) - expectedPartiteCopies F n d dke| ≤
              ε * expectedPartiteCopies F n d dke := by
  by_cases hFe : F.edges = ∅
  · refine ⟨1, zero_lt_one, fun d _ ↦ ⟨1, 1, 1, zero_lt_one, le_rfl, le_rfl,
      fun V _ n P J dke _ hP _ _ _ ↦ ?_⟩⟩
    have hcopies : J.canonicalPartiteCopies P F = Fintype.piFinset P := by
      ext v; simp [hFe]
    rw [hcopies, Fintype.card_piFinset, prod_congr rfl fun i _ ↦ hP i, prod_const, card_univ,
      Fintype.card_fin, expectedPartiteCopies_def, hFe]
    simp only [show 2 - 1 = 1 from rfl, show Icc 2 1 = ∅ from by decide, prod_empty, mul_one,
      Nat.cast_pow, sub_self, abs_zero]
    positivity
  · have hqpos : 0 < #F.edges := card_pos.mpr (ne_empty_iff_nonempty.mp hFe)
    let ε₀ : ℝ := min ε 1
    have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
    let δk : ℝ := ε₀ * dk ^ #F.edges / (2 * (#F.edges : ℝ))
    have hδk : 0 < δk := by positivity
    refine ⟨δk, hδk, fun d _ ↦ ⟨1, 1, 1, zero_lt_one, le_rfl, le_rfl,
      fun V _ n P J dke _ hP hpart _ htop ↦ ?_⟩⟩
    have hIcc : Icc 2 (2 - 1) = ∅ := by decide
    have hexp_eq : expectedPartiteCopies F n d dke =
        ((n : ℝ) ^ m) * ∏ e ∈ F.edges, dke e := by
      rw [expectedPartiteCopies_def, hIcc, prod_empty, mul_one]
    have hbase : |(#(partialCopies J P F ∅) : ℝ) - (n : ℝ) ^ m| ≤ (ε₀ / 2) * (n : ℝ) ^ m := by
      have hpc0 : partialCopies J P F ∅ = Fintype.piFinset P := by
        ext v
        simp only [mem_partialCopies, Fintype.mem_piFinset, notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true, and_iff_left_iff_imp]
        intro hv S hS
        have hS1 : #S = 1 := (mem_coveredSets.mp hS).1
        obtain ⟨i, rfl⟩ := card_eq_one.mp hS1
        rw [image_singleton, hpart.2.2 (by omega)]
        exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr
          (mem_biUnion.mpr ⟨i, mem_univ i, hv i⟩), card_singleton _⟩
      rw [hpc0, Fintype.card_piFinset, prod_congr rfl fun i _ ↦ hP i, prod_const, card_univ,
        Fintype.card_fin, Nat.cast_pow, sub_self, abs_zero]
      positivity
    have hstep : ∀ E ⊆ F.edges, ∀ e ∈ F.edges, e ∉ E →
        |(#(partialCopies J P F (insert e E)) : ℝ) - dke e * (#(partialCopies J P F E) : ℝ)| ≤
          δk * (n : ℝ) ^ m := by
      intro E hE e heF heE
      have h2m : 2 ≤ m := by
        have := card_le_univ e
        rw [F.edge_card e heF, Fintype.card_fin] at this
        exact this
      rw [card_partialCopies_insert_eq_sum_inter_fiberSet J P F E e hpart.1,
        card_partialCopies_eq_sum_fiberSet J P F E e hpart.1,
        Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ h ∈ outsideBox P e,
          |(#(J.faces 2 le_rfl ∩ fiberSet J P F E e h) : ℝ) -
              dke e * (#(fiberSet J P F E e h) : ℝ)| ≤ δk * (n : ℝ) ^ 2 := by
        intro h hh
        rw [fiberSet_eq_partiteCliques (by omega) J P F E e hE heF heE hpart.1 hh]
        obtain ⟨hdk_le, hdke1, hreg⟩ := htop e heF
        have hdisc := isPartitePolyadicRegular_discrepancy hδk.le (hdk.le.trans hdk_le) hdke1
          hreg (fun _ : Fin 1 ↦ slicePolyad J P F E e h)
          (fun _ ↦ by
            rw [faces_eq_of_eq J (by rw [F.edge_card e heF] : #e - 1 = 2 - 1)]
            exact slicePolyad_subset J P F E e h)
        have hbiU : (univ.biUnion fun _ : Fin 1 ↦ partiteCliques P e (slicePolyad J P F E e h)) =
            partiteCliques P e (slicePolyad J P F E e h) := by ext M; simp
        rw [hbiU] at hdisc
        have hK := card_partiteSupportedCliques_two J P hP hpart e (F.edge_card e heF)
        have hface : J.faces #e (F.edge_card e heF).le = J.faces 2 le_rfl :=
          faces_eq_of_eq J (F.edge_card e heF)
        rw [hface, hK, Nat.cast_pow] at hdisc
        exact hdisc
      calc ∑ h ∈ outsideBox P e,
              |(#(J.faces 2 le_rfl ∩ fiberSet J P F E e h) : ℝ) -
                dke e * (#(fiberSet J P F E e h) : ℝ)|
          ≤ ∑ _h ∈ outsideBox P e, (δk * (n : ℝ) ^ 2) := sum_le_sum hterm
        _ = (#(outsideBox P e) : ℝ) * (δk * (n : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
        _ = δk * ((n : ℝ) ^ (m - 2) * (n : ℝ) ^ 2) := by
            rw [card_outsideBox P hP e, F.edge_card e heF, Nat.cast_pow]; ring
        _ = δk * (n : ℝ) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel h2m]
    have htel := telescoping_partialCopies J P F dke ((n : ℝ) ^ m) ε₀ δk
      (fun e he ↦ ⟨hdk.le.trans (htop e he).1, (htop e he).2.1⟩) hbase hstep F.edges Subset.rfl
    rw [partialCopies_full J P F hpart, ← hexp_eq] at htel
    have hprod_ge : dk ^ #F.edges ≤ ∏ e ∈ F.edges, dke e := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ ↦ hdk.le) (fun e he ↦ (htop e he).1)
    have hqR : (0 : ℝ) < (#F.edges : ℝ) := Nat.cast_pos.mpr hqpos
    have hcoeff : (ε₀ / 2) * (∏ e ∈ F.edges, dke e) + (#F.edges : ℝ) * δk ≤
        ε * ∏ e ∈ F.edges, dke e := by
      have hmul : (#F.edges : ℝ) * δk = (ε₀ / 2) * dk ^ #F.edges := by
        dsimp only [δk]; field_simp [hqR.ne']
      rw [hmul]
      have h1 : (ε₀ / 2) * (∏ e ∈ F.edges, dke e) + (ε₀ / 2) * dk ^ #F.edges ≤
          ε₀ * ∏ e ∈ F.edges, dke e := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right (min_le_left ε 1)
        (prod_nonneg fun e he ↦ hdk.le.trans (htop e he).1))
    exact htel.trans <| by
      rw [hexp_eq, show ε * ((n : ℝ) ^ m * ∏ e ∈ F.edges, dke e) =
        (ε * ∏ e ∈ F.edges, dke e) * (n : ℝ) ^ m by ring]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

end BaseCaseTwo

end PolyadicCounting

end HypergraphComplex

end TauCeti
