module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GreedyMorse
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType

import TauCeti.AlgebraicTopology.Cellular.Comparison
import TauCeti.AlgebraicTopology.Cellular.Coproduct
import TauCeti.AlgebraicTopology.Cellular.Homology
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic

/-!
# Discrete Morse Cell-Attachment Theorem, Connectivity, and Sphere-Bouquet Recognition

This module proves the Forman–Chari CW-complex cell-attachment theorem (Kozlov, Theorem 11.13) for
finite abstract simplicial complexes equipped with an acyclic partial matching on their augmented
face poset, together with its connectivity, concentrated-homology, and sphere-bouquet recognition
consequences under standard Lean axioms.

## Main declarations

- `AbstractSimplicialComplex.existsUnique_singleton_mem_of_not_isCritical_empty`:
  unique base vertex paired with `∅` in a matching where `∅` is non-critical.
- `AbstractSimplicialComplex.exists_cwComplex_homotopyEquiv_of_isAcyclicMatching`:
  **Forman–Chari CW cell-attachment theorem** constructing a finite CW complex
  `W ≃ₕ K.Realization` whose `0`-cells correspond to `{pt} ⊔ {γ critical : |γ| = 1}` and whose
  `d`-cells (`d ≥ 1`) correspond to `{γ critical : |γ| = d + 1}`.
- `AbstractSimplicialComplex.finiteCWType_realization_of_isAcyclicMatching`,
  `AbstractSimplicialComplex.contractibleSpace_realization_of_isEmpty_criticalFace`:
  finite CW type and contractibility with zero critical faces.
- `AbstractSimplicialComplex.isNConnected_realization_of_isAcyclicMatching`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_of_isAcyclicMatching`:
  `(d - 1)`-connectedness and simple connectivity from lower bounds on critical-face
  cardinalities.
- `AbstractSimplicialComplex.isZero_singularHomology_realization_of_isAcyclicMatching` and
`AbstractSimplicialComplex.nonempty_singularHomology_realization_linearEquiv_of_isAcyclicMatching`
  (with
`AbstractSimplicialComplex.nonempty_homotopyEquiv_sphereBouquet_natCard_of_isAcyclicMatching`
  and `AbstractSimplicialComplex.nonempty_homotopyEquiv_sphereBouquet_of_isAcyclicMatching`):
  concentrated degree-`d` homology and sphere-bouquet homotopy recognition (Kozlov Remark).
- `AbstractSimplicialComplex.contractibleSpace_realization_top_fin`,
  `AbstractSimplicialComplex.isNConnected_realization_standardSuccSimplexBoundary`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_standardSuccSimplexBoundary`,
  `AbstractSimplicialComplex.nonempty_homotopyEquiv_sphereBouquet_standardSuccSimplexBoundary`,
  `AbstractSimplicialComplex.not_contractibleSpace_realization_standardSuccSimplexBoundary`:
  non-vacuity and sharpness witnesses on full simplices and simplex boundaries.

## References

* Raju Kumar Gupta, Sourav Sarkar, Samir Shukla, *On the Vietoris-Rips Complexes of Integer
  Lattices*, arXiv:2511.04238 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open scoped ContinuousMap

universe u

namespace AbstractSimplicialComplex

/-! ### 1. Base Vertex Extraction and Acyclic Block-DAG Partition -/

section BlockDAG

variable {ι : Type u}

/-- When `∅` is not critical in a partial matching `M` on `K.AugmentedFace`, there exists a unique
vertex `v₀ : ι` such that `(∅, {v₀}) ∈ M`. -/
theorem existsUnique_singleton_mem_of_not_isCritical_empty
    {K : AbstractSimplicialComplex ι} {M : Set (K.AugmentedFace × K.AugmentedFace)}
    (hM : Order.IsPartialMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩) :
    ∃! v₀ : ι, (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M := by
  classical
  rcases Order.not_isCritical_iff.mp h0 with ⟨b, hb⟩ | ⟨a, ha⟩
  · have hcov : (⟨∅, Or.inl rfl⟩ : K.AugmentedFace) ⋖ b := hM.covBy hb
    obtain ⟨_, hcard⟩ := K.augmentedFace_covBy_iff_card.mp hcov
    rw [Finset.card_empty, zero_add] at hcard
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
    have hb_eq : b = ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩ := Subtype.ext hv₀
    have hmem : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M := hb_eq ▸ hb
    refine ⟨v₀, hmem, fun v₁ hv₁ ↦ ?_⟩
    have heq := congrArg Subtype.val (hM.snd_eq hmem hv₁)
    exact (Finset.singleton_inj.mp heq).symm
  · have hlt : a.val ⊂ (∅ : Finset ι) := hM.lt ha
    exact (Finset.not_ssubset_empty a.val hlt).elim

/-- The blocks partitioning `K.faces` under an acyclic matching `M` with `(∅, {v₀}) ∈ M`:
the base singleton `{v₀}`, singleton critical faces `{γ}`, and matched pairs `{a, b}` with
`a ≠ ∅`. -/
private inductive MorseBlock (K : AbstractSimplicialComplex ι)
    (M : Set (K.AugmentedFace × K.AugmentedFace)) (v₀ : ι) : Type u
  | base : MorseBlock K M v₀
  | crit (γ : K.CriticalFace M) : MorseBlock K M v₀
  | pair (a b : K.AugmentedFace) (hab : (a, b) ∈ M) (ha : a.val.Nonempty) : MorseBlock K M v₀

private def MorseBlock.faces {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} :
    MorseBlock K M v₀ → Set (Finset ι)
  | .base => {{v₀}}
  | .crit γ => {γ.val}
  | .pair a b _ _ => {a.val, b.val}

private def MorseBlock.lo {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} :
    MorseBlock K M v₀ → ℕ
  | .base => 1
  | .crit γ => γ.val.card
  | .pair a _ _ _ => a.val.card

private lemma nonempty_of_mem_faces {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ K) : σ.Nonempty :=
  (K.isRelLowerSet_faces hσ).1

private lemma augmentedFace_mem_of_nonempty {K : AbstractSimplicialComplex ι}
    {a : K.AugmentedFace} (ha : a.val.Nonempty) : a.val ∈ K :=
  PreAbstractSimplicialComplex.AugmentedFace.mem_of_nonempty ha

private lemma morseBlock_faces_subset {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    (B : MorseBlock K M v₀) : B.faces ⊆ K.faces := by
  intro σ hσ
  cases B with
  | base =>
    rw [MorseBlock.faces, mem_singleton_iff] at hσ
    exact hσ ▸ K.singleton_mem v₀
  | crit γ =>
    rw [MorseBlock.faces, mem_singleton_iff] at hσ
    exact hσ ▸ γ.property.1
  | pair a b hab ha =>
    rw [MorseBlock.faces, mem_insert_iff, mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    · exact augmentedFace_mem_of_nonempty ha
    · obtain ⟨v, hv⟩ := ha
      exact augmentedFace_mem_of_nonempty ⟨v, (hM.le hab) hv⟩

private lemma finite_morseBlock {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M) :
    Finite (MorseBlock K M v₀) := by
  have : Finite K.faces := hK.to_subtype
  let f : MorseBlock K M v₀ → Option (K.faces ⊕ K.faces)
    | .base => none
    | .crit γ => some (.inl ⟨γ.val, γ.property.1⟩)
    | .pair a _ _ ha => some (.inr ⟨a.val, augmentedFace_mem_of_nonempty ha⟩)
  refine Finite.of_injective f fun B₁ B₂ hEq ↦ ?_
  cases B₁ with
  | base => cases B₂ <;> simp [f] at hEq; rfl
  | crit γ₁ =>
    cases B₂ with
    | base | pair => simp [f] at hEq
    | crit γ₂ =>
      simp only [f, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hEq
      exact congrArg MorseBlock.crit (Subtype.ext hEq)
  | pair a₁ b₁ hab₁ ha₁ =>
    cases B₂ with
    | base | crit => simp [f] at hEq
    | pair a₂ b₂ hab₂ ha₂ =>
      simp only [f, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hEq
      have ha_eq : a₁ = a₂ := Subtype.ext hEq
      subst ha_eq
      have hb_eq : b₁ = b₂ := hM.snd_eq hab₁ hab₂
      subst hb_eq
      rfl

private lemma eq_base_of_mem {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    {B : MorseBlock K M v₀} (h : ({v₀} : Finset ι) ∈ B.faces) : B = .base := by
  cases B with
  | base => rfl
  | crit γ =>
    rw [MorseBlock.faces, mem_singleton_iff] at h
    have hc : Order.IsCritical M ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩ := by
      simpa only [Subtype.mk.injEq, h] using γ.property.2
    exact (hc.notMem_right ⟨∅, Or.inl rfl⟩ hv₀).elim
  | pair a b hab ha =>
    rw [MorseBlock.faces, mem_insert_iff, mem_singleton_iff] at h
    rcases h with hEq | hEq
    · have ha_eq : a = ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩ := Subtype.ext hEq.symm
      exact (hM.notMem_of_mem_left hv₀ b (ha_eq ▸ hab)).elim
    · have hb_eq : b = ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩ := Subtype.ext hEq.symm
      exact (ha.ne_empty (congrArg Subtype.val (hM.fst_eq (hb_eq ▸ hab) hv₀))).elim

private lemma eq_crit_of_mem {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    {γ : K.CriticalFace M} {B : MorseBlock K M v₀} (h : γ.val ∈ B.faces) : B = .crit γ := by
  cases B with
  | base =>
    rw [MorseBlock.faces, mem_singleton_iff] at h
    have hc : Order.IsCritical M ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩ := by
      simpa only [Subtype.mk.injEq, h] using γ.property.2
    exact (hc.notMem_right ⟨∅, Or.inl rfl⟩ hv₀).elim
  | crit γ' =>
    rw [MorseBlock.faces, mem_singleton_iff] at h
    exact congrArg MorseBlock.crit (Subtype.ext h.symm)
  | pair a b hab _ =>
    rw [MorseBlock.faces, mem_insert_iff, mem_singleton_iff] at h
    rcases h with hEq | hEq
    · have ha_eq : a = ⟨γ.val, Or.inr γ.property.1⟩ := Subtype.ext hEq.symm
      exact (Order.not_isCritical_fst_of_mem (ha_eq ▸ hab) γ.property.2).elim
    · have hb_eq : b = ⟨γ.val, Or.inr γ.property.1⟩ := Subtype.ext hEq.symm
      exact (Order.not_isCritical_snd_of_mem (hb_eq ▸ hab) γ.property.2).elim

private lemma morseBlock_disjoint_of_ne {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    {B₁ B₂ : MorseBlock K M v₀} (hne : B₁ ≠ B₂) : Disjoint B₁.faces B₂.faces := by
  rw [Set.disjoint_left]
  intro σ hσ₁ hσ₂
  apply hne
  cases B₁ with
  | base =>
    rw [MorseBlock.faces, mem_singleton_iff] at hσ₁
    exact (eq_base_of_mem hM hv₀ (hσ₁ ▸ hσ₂)).symm
  | crit γ =>
    rw [MorseBlock.faces, mem_singleton_iff] at hσ₁
    exact (eq_crit_of_mem hv₀ (hσ₁ ▸ hσ₂)).symm
  | pair a₁ b₁ hab₁ ha₁ =>
    cases B₂ with
    | base =>
      rw [MorseBlock.faces, mem_singleton_iff] at hσ₂
      exact eq_base_of_mem hM hv₀ (hσ₂ ▸ hσ₁)
    | crit γ₂ =>
      rw [MorseBlock.faces, mem_singleton_iff] at hσ₂
      exact eq_crit_of_mem hv₀ (hσ₂ ▸ hσ₁)
    | pair a₂ b₂ hab₂ ha₂ =>
      rw [MorseBlock.faces, mem_insert_iff, mem_singleton_iff] at hσ₁ hσ₂
      rcases hσ₁ with h₁ | h₁ <;> rcases hσ₂ with h₂ | h₂
      · have ha_eq : a₁ = a₂ := Subtype.ext (h₁.symm.trans h₂)
        subst ha_eq; have hb_eq : b₁ = b₂ := hM.snd_eq hab₁ hab₂; subst hb_eq; rfl
      · exact (hM.notMem_of_mem_left (Subtype.ext (h₂.symm.trans h₁) ▸ hab₂) b₁ hab₁).elim
      · exact (hM.notMem_of_mem_left (Subtype.ext (h₁.symm.trans h₂) ▸ hab₁) b₂ hab₂).elim
      · have hb_eq : b₁ = b₂ := Subtype.ext (h₁.symm.trans h₂)
        subst hb_eq; have ha_eq : a₁ = a₂ := hM.fst_eq hab₁ hab₂; subst ha_eq; rfl

private lemma existsUnique_morseBlock_of_mem {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    {σ : Finset ι} (hσ : σ ∈ K) : ∃! B : MorseBlock K M v₀, σ ∈ B.faces := by
  have hex : ∃ B : MorseBlock K M v₀, σ ∈ B.faces := by
    let x : K.AugmentedFace := ⟨σ, Or.inr hσ⟩
    by_cases hcrit : Order.IsCritical M x
    · exact ⟨.crit ⟨σ, hσ, hcrit⟩, mem_singleton σ⟩
    · rcases Order.not_isCritical_iff.mp hcrit with ⟨b, hb⟩ | ⟨a, ha⟩
      · exact ⟨.pair x b hb (nonempty_of_mem_faces hσ), mem_insert _ _⟩
      · rcases a.val.eq_empty_or_nonempty with ha0 | hane
        · have ha_eq : a = ⟨∅, Or.inl rfl⟩ := Subtype.ext ha0
          have hx_eq := congrArg Subtype.val (hM.snd_eq (ha_eq ▸ ha) hv₀)
          exact ⟨.base, by simpa [MorseBlock.faces] using hx_eq⟩
        · exact ⟨.pair a x ha hane, mem_insert_of_mem _ (mem_singleton _)⟩
  obtain ⟨B, hB⟩ := hex
  refine ⟨B, hB, fun B' hB' ↦ ?_⟩
  by_contra hne
  exact (morseBlock_disjoint_of_ne hM hv₀ hne).notMem_of_mem_left hB' hB

/-- Directed block-dependency relation `B₁ → B₂` (`B₁ ≠ B₂` and `∃ u ∈ B₁, ∃ w ∈ B₂, u ⊂ w`). -/
private def BlockStep {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (B₁ B₂ : MorseBlock K M v₀) : Prop :=
  B₁ ≠ B₂ ∧ ∃ u ∈ B₁.faces, ∃ w ∈ B₂.faces, u ⊂ w

private lemma morseBlock_lo_le_card_of_mem {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    {B : MorseBlock K M v₀} {u : Finset ι} (hu : u ∈ B.faces) : B.lo ≤ u.card := by
  cases B with
  | base => rw [MorseBlock.faces, mem_singleton_iff] at hu; simp [MorseBlock.lo, hu]
  | crit γ => rw [MorseBlock.faces, mem_singleton_iff] at hu; simp [MorseBlock.lo, hu]
  | pair a b hab _ =>
    rw [MorseBlock.faces, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact le_rfl
    · simp [MorseBlock.lo, (K.augmentedFace_covBy_iff_card.mp (hM.covBy hab)).2]

private lemma card_le_morseBlock_lo_add_one {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    {B : MorseBlock K M v₀} {w : Finset ι} (hw : w ∈ B.faces) : w.card ≤ B.lo + 1 := by
  cases B with
  | base => rw [MorseBlock.faces, mem_singleton_iff] at hw; simp [MorseBlock.lo, hw]
  | crit γ => rw [MorseBlock.faces, mem_singleton_iff] at hw; simp [MorseBlock.lo, hw]
  | pair a b hab _ =>
    rw [MorseBlock.faces, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Nat.le_succ _
    · simp [MorseBlock.lo, (K.augmentedFace_covBy_iff_card.mp (hM.covBy hab)).2]

private lemma morseBlock_lo_le_of_blockStep {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    {B₁ B₂ : MorseBlock K M v₀} (h : BlockStep B₁ B₂) : B₁.lo ≤ B₂.lo := by
  obtain ⟨_, u, hu, w, hw, huw⟩ := h
  have h1 := morseBlock_lo_le_card_of_mem hM hu
  have h2 := Finset.card_lt_card huw
  have h3 := card_le_morseBlock_lo_add_one hM hw
  omega

private lemma morseBlock_lo_le_of_transGen {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    {B₁ B₂ : MorseBlock K M v₀} (h : Relation.TransGen BlockStep B₁ B₂) : B₁.lo ≤ B₂.lo := by
  induction h with
  | single hstep => exact morseBlock_lo_le_of_blockStep hM hstep
  | tail _ hstep ih => exact ih.trans (morseBlock_lo_le_of_blockStep hM hstep)

private lemma blockStep_eq_lo_pair_step {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    {B₁ B₂ : MorseBlock K M v₀} (h : BlockStep B₁ B₂) (hlo : B₂.lo ≤ B₁.lo) :
    ∃ (a₂ b₂ : K.AugmentedFace) (hab₂ : (a₂, b₂) ∈ M) (ha₂ : a₂.val.Nonempty),
      B₂ = .pair a₂ b₂ hab₂ ha₂ ∧
      ∀ (a₁ b₁ : K.AugmentedFace) (hab₁ : (a₁, b₁) ∈ M) (ha₁ : a₁.val.Nonempty),
        B₁ = .pair a₁ b₁ hab₁ ha₁ → Order.GradientStep M a₂ a₁ := by
  obtain ⟨hne, u, hu, w, hw, huw⟩ := h
  have h1 := morseBlock_lo_le_card_of_mem hM hu
  have h2 : u.card + 1 ≤ w.card := Finset.card_lt_card huw
  cases B₂ with
  | base =>
    rw [MorseBlock.faces, mem_singleton_iff] at hw
    have hu_pos : 1 ≤ u.card :=
      Finset.card_pos.mpr (nonempty_of_mem_faces (morseBlock_faces_subset hM B₁ hu))
    have hwc : w.card = 1 := by simp [hw]
    omega
  | crit γ₂ =>
    rw [MorseBlock.faces, mem_singleton_iff] at hw
    have hwc : w.card = γ₂.val.card := by simp [hw]
    have hlo2 : (MorseBlock.crit γ₂ : MorseBlock K M v₀).lo = γ₂.val.card := rfl
    omega
  | pair a₂ b₂ hab₂ ha₂ =>
    refine ⟨a₂, b₂, hab₂, ha₂, rfl, fun a₁ b₁ hab₁ ha₁ hB₁ ↦ ?_⟩
    subst hB₁
    have hcov₂ := (K.augmentedFace_covBy_iff_card.mp (hM.covBy hab₂)).2
    have hcov₁ := (K.augmentedFace_covBy_iff_card.mp (hM.covBy hab₁)).2
    change a₂.val.card ≤ a₁.val.card at hlo
    change a₁.val.card ≤ u.card at h1
    rw [MorseBlock.faces, mem_insert_iff, mem_singleton_iff] at hu hw
    have hu_eq : u = a₁.val := by
      rcases hu with rfl | rfl
      · rfl
      · have hw_le : w.card ≤ a₂.val.card + 1 := by rcases hw with rfl | rfl <;> omega
        omega
    have hw_eq : w = b₂.val := by
      rcases hw with rfl | rfl
      · rw [hu_eq] at h2; omega
      · rfl
    have hcard_eq : b₂.val.card = a₁.val.card + 1 := by
      have hw_card : w.card = b₂.val.card := congrArg Finset.card hw_eq
      rw [hu_eq] at h2
      omega
    have hcov_step : a₁ ⋖ b₂ :=
      K.augmentedFace_covBy_iff_card.mpr ⟨hu_eq ▸ hw_eq ▸ huw.subset, hcard_eq⟩
    have hne_a : a₁ ≠ a₂ := fun ha_eq ↦ hne (by
      subst ha_eq; have hb_eq : b₁ = b₂ := hM.snd_eq hab₁ hab₂; subst hb_eq; rfl)
    exact Order.gradientStep_iff.mpr ⟨b₁, b₂, hab₁, hab₂, hne_a, hcov_step⟩

private lemma transGen_blockStep_eq_lo_pair {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsPartialMatching M)
    {B₁ B₂ : MorseBlock K M v₀} (h : Relation.TransGen BlockStep B₁ B₂) (hlo : B₂.lo ≤ B₁.lo) :
    ∃ (a₂ b₂ : K.AugmentedFace) (hab₂ : (a₂, b₂) ∈ M) (ha₂ : a₂.val.Nonempty),
      B₂ = .pair a₂ b₂ hab₂ ha₂ ∧
      ∀ (a₁ b₁ : K.AugmentedFace) (hab₁ : (a₁, b₁) ∈ M) (ha₁ : a₁.val.Nonempty),
        B₁ = .pair a₁ b₁ hab₁ ha₁ → Relation.TransGen (Order.GradientStep M) a₂ a₁ := by
  induction h with
  | single hstep =>
    obtain ⟨a₂, b₂, hab₂, ha₂, hB₂, hgrad⟩ := blockStep_eq_lo_pair_step hM hstep hlo
    exact ⟨a₂, b₂, hab₂, ha₂, hB₂, fun a₁ b₁ hab₁ ha₁ hB₁ ↦
      .single (hgrad a₁ b₁ hab₁ ha₁ hB₁)⟩
  | @tail Bmid B₂ h1mid hmid2 ih =>
    have hlo1mid : B₁.lo ≤ Bmid.lo := morseBlock_lo_le_of_transGen hM h1mid
    have hlomid2 : Bmid.lo ≤ B₂.lo := morseBlock_lo_le_of_blockStep hM hmid2
    obtain ⟨amid, bmid, hamidbmid, hamid, hBmid, hgrad1⟩ := ih (by omega)
    obtain ⟨a₂, b₂, hab₂, ha₂, hB₂, hgrad2⟩ := blockStep_eq_lo_pair_step hM hmid2 (by omega)
    refine ⟨a₂, b₂, hab₂, ha₂, hB₂, fun a₁ b₁ hab₁ ha₁ hB₁ ↦ ?_⟩
    exact Relation.TransGen.head (hgrad2 amid bmid hamidbmid hamid hBmid)
      (hgrad1 a₁ b₁ hab₁ ha₁ hB₁)

private lemma blockStep_acyclic {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι} (hM : Order.IsAcyclicMatching M)
    (B : MorseBlock K M v₀) : ¬ Relation.TransGen (BlockStep (v₀ := v₀)) B B := by
  intro hcyc
  obtain ⟨a, b, hab, ha, rfl, hgrad⟩ :=
    transGen_blockStep_eq_lo_pair hM.isPartialMatching hcyc le_rfl
  exact hM.not_transGen_gradientStep_self a (hgrad a b hab ha rfl)

/-- Subcomplex spanned by a `BlockStep`-downward-closed subset `S` of `MorseBlock K M v₀`. -/
private def blockSubcomplex {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    (S : Set (MorseBlock K M v₀))
    (hS : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ S → BlockStep B₁ B₂ → B₁ ∈ S) :
    PreAbstractSimplicialComplex ι where
  faces := ⋃ B ∈ S, B.faces
  isRelLowerSet_faces := by
    rintro τ hτ
    rw [mem_iUnion₂] at hτ
    obtain ⟨B₂, hB₂, hτB₂⟩ := hτ
    have hτK : τ ∈ K := morseBlock_faces_subset hM B₂ hτB₂
    refine ⟨nonempty_of_mem_faces hτK, fun σ hστ hσne ↦ ?_⟩
    have hσK : σ ∈ K := (K.isRelLowerSet_faces hτK).2 hστ hσne
    obtain ⟨B₁, hσB₁, -⟩ := existsUnique_morseBlock_of_mem hM hv₀ hσK
    rw [mem_iUnion₂]
    refine ⟨B₁, ?_, hσB₁⟩
    by_cases hEq : B₁ = B₂
    · exact hEq ▸ hB₂
    · have hssub : σ ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨hστ, fun hστ_eq ↦
        (morseBlock_disjoint_of_ne hM hv₀ hEq).notMem_of_mem_left hσB₁ (hστ_eq ▸ hτB₂)⟩
      exact hS hB₂ ⟨hEq, σ, hσB₁, τ, hτB₂, hssub⟩

private lemma blockSubcomplex_le {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    (S : Set (MorseBlock K M v₀))
    (hS : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ S → BlockStep B₁ B₂ → B₁ ∈ S) :
    blockSubcomplex hM hv₀ S hS ≤ K.toPreAbstractSimplicialComplex := by
  intro σ hσ
  change σ ∈ ⋃ B ∈ S, B.faces at hσ
  rw [mem_iUnion₂] at hσ
  obtain ⟨B, -, hσB⟩ := hσ
  exact morseBlock_faces_subset hM B hσB

private lemma blockSubcomplex_base_lower {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M) :
    ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ ({MorseBlock.base} : Set _) →
      BlockStep B₁ B₂ → B₁ ∈ ({MorseBlock.base} : Set _) := by
  rintro B₁ _ rfl ⟨_, u, hu, w, hw, huw⟩
  rw [MorseBlock.faces, mem_singleton_iff] at hw
  obtain ⟨x, hx⟩ := nonempty_of_mem_faces (morseBlock_faces_subset hM B₁ hu)
  rw [hw] at huw
  have hx_eq : x = v₀ := Finset.mem_singleton.mp (huw.subset hx)
  exact (huw.ne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hx_eq ▸ hx, fun y hy ↦
    Finset.mem_singleton.mp (huw.subset hy)⟩)).elim

private lemma blockSubcomplex_singleton_base_eq {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    (hbase : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ ({MorseBlock.base} : Set _) →
      BlockStep B₁ B₂ → B₁ ∈ ({MorseBlock.base} : Set _)) :
    blockSubcomplex hM hv₀ {MorseBlock.base} hbase = PreAbstractSimplicialComplex.point v₀ := by
  apply SetLike.ext
  intro σ
  change σ ∈ ⋃ B ∈ ({MorseBlock.base} : Set (MorseBlock K M v₀)), B.faces ↔ _
  simp [MorseBlock.faces, PreAbstractSimplicialComplex.mem_point]

private lemma blockSubcomplex_univ_eq {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M) :
    blockSubcomplex hM hv₀ Set.univ (fun _ _ _ _ ↦ mem_univ _) =
      K.toPreAbstractSimplicialComplex := by
  apply SetLike.ext
  intro σ
  change σ ∈ ⋃ B ∈ (Set.univ : Set (MorseBlock K M v₀)), B.faces ↔ σ ∈ K
  simp only [mem_iUnion, mem_univ, exists_true_left]
  exact ⟨fun ⟨B, hσB⟩ ↦ morseBlock_faces_subset hM B hσB, fun hσ ↦
    (existsUnique_morseBlock_of_mem hM hv₀ hσ).exists⟩

private lemma exists_minimal_notMem_morseBlock {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsAcyclicMatching M) {S : Set (MorseBlock K M v₀)} (hne : S ≠ Set.univ) :
    ∃ B : MorseBlock K M v₀, B ∉ S ∧ ∀ B' : MorseBlock K M v₀, BlockStep B' B → B' ∈ S := by
  classical
  have hfin : Finite (MorseBlock K M v₀) := finite_morseBlock hK hM.isPartialMatching
  have hnon : ∃ B : MorseBlock K M v₀, B ∉ S := by
    by_contra! hall; exact hne (eq_univ_iff_forall.mpr hall)
  by_contra! hno
  let next : {B : MorseBlock K M v₀ // B ∉ S} → {B : MorseBlock K M v₀ // B ∉ S} :=
    fun x ↦ ⟨Classical.choose (hno x.val x.property), (Classical.choose_spec
        (hno x.val x.property)).2⟩
  have hstep : ∀ x, BlockStep (next x).val x.val :=
      fun x ↦ (Classical.choose_spec (hno x.val x.property)).1
  obtain ⟨B₀, hB₀⟩ := hnon
  let seq : ℕ → {B : MorseBlock K M v₀ // B ∉ S} := fun n ↦ next^[n] ⟨B₀, hB₀⟩
  have hseq : ∀ n, BlockStep (seq (n + 1)).val (seq n).val := fun n ↦ by
    simpa only [seq, Function.iterate_succ_apply'] using hstep (seq n)
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hwalk : ∀ k : ℕ, Relation.TransGen (BlockStep (v₀ := v₀))
      (seq (i + k + 1)).val (seq i).val := by
    intro k
    induction k with
    | zero => exact .single (by simpa [Nat.add_assoc] using hseq i)
    | succ k ih =>
      exact Relation.TransGen.head (by simpa [Nat.add_assoc] using hseq (i + k + 1)) ih
  have hcyc : Relation.TransGen (BlockStep (v₀ := v₀)) (seq i).val (seq i).val := by
    have hwd := hwalk d
    have hseq_eq : (seq (i + d + 1)).val = (seq i).val := by
      simpa only [Nat.add_assoc] using congrArg Subtype.val hij_eq.symm
    rwa [hseq_eq] at hwd
  exact blockStep_acyclic hM (seq i).val hcyc

private lemma blockSubcomplex_insert_pair_elementaryCollapsesTo
    {K : AbstractSimplicialComplex ι} {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    {S : Set (MorseBlock K M v₀)}
    (hS : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ S → BlockStep B₁ B₂ → B₁ ∈ S)
    {a b : K.AugmentedFace} {hab : (a, b) ∈ M} {ha : a.val.Nonempty}
    (hnot : (.pair a b hab ha : MorseBlock K M v₀) ∉ S)
    (hS' : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄,
      B₂ ∈ insert (.pair a b hab ha) S → BlockStep B₁ B₂ → B₁ ∈ insert (.pair a b hab ha) S) :
    PreAbstractSimplicialComplex.ElementaryCollapsesTo
      (blockSubcomplex hM hv₀ (insert (.pair a b hab ha) S) hS')
      (blockSubcomplex hM hv₀ S hS) := by
  let B : MorseBlock K M v₀ := .pair a b hab ha
  let L' := blockSubcomplex hM hv₀ (insert B S) hS'
  let L := blockSubcomplex hM hv₀ S hS
  have hfree : PreAbstractSimplicialComplex.IsFreePair L' a.val b.val := by
    refine ⟨?_, ?_, hM.lt hab, ?_⟩
    · change a.val ∈ ⋃ B₁ ∈ insert B S, B₁.faces
      exact mem_iUnion₂.mpr ⟨B, mem_insert B S, mem_insert _ _⟩
    · change b.val ∈ ⋃ B₁ ∈ insert B S, B₁.faces
      exact mem_iUnion₂.mpr ⟨B, mem_insert B S, mem_insert_of_mem _ (mem_singleton _)⟩
    · intro ω hω haω
      change ω ∈ ⋃ B₁ ∈ insert B S, B₁.faces at hω
      rw [mem_iUnion₂] at hω
      obtain ⟨B₁, hB₁S', hωB₁⟩ := hω
      rcases mem_insert_iff.mp hB₁S' with rfl | hB₁S
      · exact hωB₁
      · exfalso
        have hne : B ≠ B₁ := fun hEq ↦ hnot (by change B ∈ S; rw [hEq]; exact hB₁S)
        have hssub : a.val ⊂ ω := Finset.ssubset_iff_subset_ne.mpr ⟨haω, fun hEq ↦
          (morseBlock_disjoint_of_ne hM hv₀ hne).notMem_of_mem_left
            (mem_insert _ _ : a.val ∈ B.faces) (hEq ▸ hωB₁)⟩
        exact hnot (hS hB₁S ⟨hne, a.val, mem_insert _ _, ω, hωB₁, hssub⟩)
  refine PreAbstractSimplicialComplex.ElementaryCollapsesTo.of_isFreePair hfree
    (SetLike.ext fun ω ↦ ?_)
  rw [PreAbstractSimplicialComplex.mem_deletion,
    PreAbstractSimplicialComplex.mem_deletion_of_isFreePair L' hfree]
  change ω ∈ L ↔ ω ∈ L' ∧ ω ≠ a.val ∧ ω ≠ b.val
  constructor
  · intro hωL
    change ω ∈ ⋃ B₁ ∈ S, B₁.faces at hωL
    rw [mem_iUnion₂] at hωL
    obtain ⟨B₁, hB₁S, hωB₁⟩ := hωL
    have hne : B ≠ B₁ := fun hEq ↦ hnot (by change B ∈ S; rw [hEq]; exact hB₁S)
    have hdisj := morseBlock_disjoint_of_ne hM hv₀ hne
    refine ⟨mem_iUnion₂.mpr ⟨B₁, mem_insert_of_mem B hB₁S, hωB₁⟩, ?_, ?_⟩
    · exact fun hEq ↦ hdisj.notMem_of_mem_left (mem_insert _ _) (hEq ▸ hωB₁)
    · exact fun hEq ↦ hdisj.notMem_of_mem_left
        (mem_insert_of_mem _ (mem_singleton _)) (hEq ▸ hωB₁)
  · rintro ⟨hωL', hωa, hωb⟩
    change ω ∈ ⋃ B₁ ∈ insert B S, B₁.faces at hωL'
    rw [mem_iUnion₂] at hωL'
    obtain ⟨B₁, hB₁, hωB₁⟩ := hωL'
    rcases mem_insert_iff.mp hB₁ with rfl | hB₁S
    · rcases hωB₁ with rfl | rfl
      · exact (hωa rfl).elim
      · exact (hωb rfl).elim
    · exact mem_iUnion₂.mpr ⟨B₁, hB₁S, hωB₁⟩

private lemma blockSubcomplex_insert_crit_spec
    {K : AbstractSimplicialComplex ι} {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    {S : Set (MorseBlock K M v₀)}
    {γ : K.CriticalFace M}
    (hnot : (.crit γ : MorseBlock K M v₀) ∉ S)
    (hmin : ∀ B' : MorseBlock K M v₀, BlockStep B' (.crit γ) → B' ∈ S)
    (hS' : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄,
      B₂ ∈ insert (.crit γ) S → BlockStep B₁ B₂ → B₁ ∈ insert (.crit γ) S)
    (hS : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ S → BlockStep B₁ B₂ → B₁ ∈ S) :
    let L := blockSubcomplex hM hv₀ S hS
    let L' := blockSubcomplex hM hv₀ (insert (.crit γ) S) hS'
    L ≤ L' ∧ γ.val ∉ L ∧ (∀ ω, ω ∈ L' ↔ ω = γ.val ∨ ω ∈ L) ∧
      (∀ ω : Finset ι, ω.Nonempty → ω ⊂ γ.val → ω ∈ L) := by
  let B : MorseBlock K M v₀ := .crit γ
  let L := blockSubcomplex hM hv₀ S hS
  let L' := blockSubcomplex hM hv₀ (insert B S) hS'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω hω
    change ω ∈ ⋃ B₁ ∈ S, B₁.faces at hω
    rw [mem_iUnion₂] at hω
    obtain ⟨B₁, hB₁S, hωB₁⟩ := hω
    exact mem_iUnion₂.mpr ⟨B₁, mem_insert_of_mem B hB₁S, hωB₁⟩
  · intro hγL
    change γ.val ∈ ⋃ B₁ ∈ S, B₁.faces at hγL
    rw [mem_iUnion₂] at hγL
    obtain ⟨B₁, hB₁S, hγB₁⟩ := hγL
    have hne : B ≠ B₁ := fun hEq ↦ hnot (by change B ∈ S; rw [hEq]; exact hB₁S)
    exact (morseBlock_disjoint_of_ne hM hv₀ hne).notMem_of_mem_left (mem_singleton _) hγB₁
  · intro ω
    change (ω ∈ ⋃ B₁ ∈ insert B S, B₁.faces) ↔ ω = γ.val ∨ (ω ∈ ⋃ B₁ ∈ S, B₁.faces)
    simp only [mem_iUnion, mem_insert_iff, exists_prop]
    constructor
    · rintro ⟨B₁, rfl | hB₁S, hωB₁⟩
      · exact .inl hωB₁
      · exact .inr ⟨B₁, hB₁S, hωB₁⟩
    · rintro (rfl | ⟨B₁, hB₁S, hωB₁⟩)
      · exact ⟨B, .inl rfl, mem_singleton _⟩
      · exact ⟨B₁, .inr hB₁S, hωB₁⟩
  · intro ω hωne hωγ
    have hωK : ω ∈ K := (K.isRelLowerSet_faces γ.property.1).2 hωγ.subset hωne
    obtain ⟨B', hωB', -⟩ := existsUnique_morseBlock_of_mem hM hv₀ hωK
    have hne : B' ≠ B := by
      intro hEq
      rw [hEq] at hωB'
      exact hωγ.ne hωB'
    have hB'S : B' ∈ S := hmin B' ⟨hne, ω, hωB', γ.val, mem_singleton _, hωγ⟩
    exact mem_iUnion₂.mpr ⟨B', hB'S, hωB'⟩

end BlockDAG

/-! ### 2. Forman–Chari Cell-Attachment CW Construction -/

section CellAttachment

variable {ι : Type u}

private lemma homotopyEquiv_of_elementaryCollapse {K : AbstractSimplicialComplex ι}
    {L' L : PreAbstractSimplicialComplex ι}
    (hcol : PreAbstractSimplicialComplex.ElementaryCollapsesTo L' L)
    (hL' : L' ≤ K.toPreAbstractSimplicialComplex) :
    Nonempty ({x : K.Realization // x.val.support ∈ L} ≃ₕ
      {x : K.Realization // x.val.support ∈ L'}) := by
  let X' : Set K.Realization := {x | x.val.support ∈ L'}
  let X : Set K.Realization := {x | x.val.support ∈ L}
  let i : C(X, X') := ContinuousMap.inclusion (fun _ hx ↦ hcol.le hx)
  obtain ⟨r, hr, ⟨H⟩⟩ := (PreAbstractSimplicialComplex.CollapsesTo.single hcol)
    |>.exists_strong_deformation_retraction hL'
  exact ⟨{
    toFun := i
    invFun := r
    left_inv := (ContinuousMap.ext hr : r.comp i = ContinuousMap.id X) ▸
      ContinuousMap.Homotopic.refl _
    right_inv := ⟨H.toHomotopy.symm⟩
  }⟩

private lemma crit_adjunction_homeomorph {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {L L' : PreAbstractSimplicialComplex ι}
    (hLL' : L ≤ L') (hL' : L' ≤ K.toPreAbstractSimplicialComplex)
    {γ : Finset ι} (hγK : γ ∈ K) (hγL : γ ∉ L)
    (hL'eq : ∀ ω, ω ∈ L' ↔ ω = γ ∨ ω ∈ L)
    (hproper : ∀ ω : Finset ι, ω.Nonempty → ω ⊂ γ → ω ∈ L) :
    let d := γ.card - 1
    let Z := {x : K.Realization // x.val.support ∈ L}
    let Z' := {x : K.Realization // x.val.support ∈ L'}
    ∃ a : PUnit.{u + 1} → C(TopCat.diskBoundary.{u} d, Z),
      let _inst := TauCeti.sigmaDiskRelCWComplex (fun _ : PUnit.{u + 1} ↦ d)
      Nonempty (TauCeti.relCWAdjunctionSpace
        (univ.sigma fun _ : PUnit.{u + 1} ↦ (univ : Set (TopCat.disk.{u} d)))
        (TauCeti.sigmaDiskAttachingMap a) ≃ₜ Z') := by
  classical
  intro d Z Z'
  have hγ_pos : 1 ≤ γ.card := Finset.card_pos.mpr (nonempty_of_mem_faces hγK)
  have hcard : γ.card = d + 1 := by dsimp [d]; omega
  obtain ⟨f, hf_img⟩ := Function.Embedding.exists_of_card_eq_finset
    (α := Fin (d + 1)) (s := γ) (by simpa using hcard.symm)
  rw [Finset.map_eq_image] at hf_img
  have hfK : Finset.univ.image f ∈ K := hf_img.symm ▸ hγK
  let eBall := K.simplexClosedBallHomeomorph f hfK
  let eCongr : {x : K.Realization // x.val.support ⊆ Finset.univ.image f} ≃ₜ
      {x : K.Realization // x.val.support ⊆ γ} :=
    Homeomorph.setCongr
      (congrArg (fun s : Finset ι ↦ {x : K.Realization | x.val.support ⊆ s}) hf_img)
  let eDisk : TopCat.disk.{u} d ≃ₜ {x : K.Realization // x.val.support ⊆ γ} :=
    (TauCeti.diskHomeomorphClosedBall.{u} d).trans (eBall.trans eCongr)
  have hdisk_coe (z : TopCat.disk.{u} d) :
      (eDisk z).val = (eBall (TauCeti.diskHomeomorphClosedBall.{u} d z)).val := rfl
  have hsupp_bd (s : TopCat.diskBoundary.{u} d) :
      (eDisk (TopCat.diskBoundaryInclusion.{u} d s)).val.val.support ∈ L := by
    have hnorm : ‖(TauCeti.diskHomeomorphClosedBall.{u} d
        (TopCat.diskBoundaryInclusion.{u} d s) : Fin d → ℝ)‖ = 1 :=
      (TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff _).2 ⟨s, rfl⟩
    have hne : (eBall (TauCeti.diskHomeomorphClosedBall.{u} d
        (TopCat.diskBoundaryInclusion.{u} d s))).val.val.support ≠ Finset.univ.image f :=
      (K.simplexClosedBallHomeomorph_support_ne_iff f hfK _).2 hnorm
    have hsub : (eDisk (TopCat.diskBoundaryInclusion.{u} d s)).val.val.support ⊆ γ :=
      (eDisk (TopCat.diskBoundaryInclusion.{u} d s)).property
    have hne' : (eDisk (TopCat.diskBoundaryInclusion.{u} d s)).val.val.support ≠ γ := by
      rw [hdisk_coe, ← hf_img]
      exact hne
    exact hproper _ (nonempty_of_mem_faces (support_mem K _))
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)
  let a : PUnit.{u + 1} → C(TopCat.diskBoundary.{u} d, Z) := fun _ ↦
    ⟨fun s ↦ ⟨(eDisk (TopCat.diskBoundaryInclusion.{u} d s)).val, hsupp_bd s⟩,
      Continuous.subtype_mk (continuous_subtypeVal.comp (eDisk.continuous.comp
        (TopCat.diskBoundaryInclusion.{u} d).hom.continuous)) _⟩
  let instRel := TauCeti.sigmaDiskRelCWComplex (fun _ : PUnit.{u + 1} ↦ d)
  let C_disks := univ.sigma fun _ : PUnit.{u + 1} ↦ (univ : Set (TopCat.disk.{u} d))
  let Adj := TauCeti.relCWAdjunctionSpace C_disks (TauCeti.sigmaDiskAttachingMap a)
  have hsupp_disk (z : TopCat.disk.{u} d) : (eDisk z).val.val.support ∈ L' :=
    (L'.isRelLowerSet_faces ((hL'eq γ).mpr (.inl rfl))).2 (eDisk z).property
      (nonempty_of_mem_faces (support_mem K _))
  let f_inl : TopCat.of C_disks ⟶ TopCat.of Z' :=
    TopCat.ofHom ⟨fun p ↦ ⟨(eDisk p.val.2).val, hsupp_disk p.val.2⟩,
      Continuous.subtype_mk (continuous_subtypeVal.comp (eDisk.continuous.comp
        ((continuous_sigma_iff.mpr fun _ ↦ continuous_id).comp continuous_subtypeVal)))
        _⟩
  let f_inr : TopCat.of Z ⟶ TopCat.of Z' :=
    TopCat.ofHom ⟨fun z ↦ ⟨z.val, hLL' z.property⟩,
      Continuous.subtype_mk (continuous_subtypeVal : Continuous (Subtype.val : Z → _)) _⟩
  have hpush : TauCeti.relCWBaseInclusion C_disks ≫ f_inl =
      TopCat.ofHom (TauCeti.sigmaDiskAttachingMap a) ≫ f_inr := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p ↦ Subtype.ext ?_)
    obtain ⟨⟨⟨⟩, s⟩, rfl⟩ := (TauCeti.sigmaDiskBoundaryHomeomorph
      (fun _ : PUnit.{u + 1} ↦ d)).symm.surjective p
    simp only [f_inl, f_inr, a, ConcreteCategory.comp_apply, TopCat.hom_ofHom,
      ContinuousMap.coe_mk, TauCeti.sigmaDiskAttachingMap_apply]
    change (eDisk ((TauCeti.sigmaDiskBoundaryHomeomorph
      (fun _ : PUnit.{u + 1} ↦ d)).symm ⟨PUnit.unit, s⟩ :
        Σ _ : PUnit.{u + 1}, TopCat.disk.{u} d).2).val = _
    rw [TauCeti.coe_sigmaDiskBoundaryHomeomorph_symm_apply]
  let inl := pushout.inl (TauCeti.relCWBaseInclusion C_disks)
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap a))
  let inr := pushout.inr (TauCeti.relCWBaseInclusion C_disks)
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap a))
  let Φ : Adj ⟶ TopCat.of Z' := pushout.desc f_inl f_inr hpush
  have hΦ_inl (z : TopCat.disk.{u} d) :
      Φ (inl ⟨⟨PUnit.unit, z⟩, mem_univ _, mem_univ _⟩) = ⟨(eDisk z).val, hsupp_disk z⟩ :=
    ConcreteCategory.congr_hom (pushout.inl_desc f_inl f_inr hpush) _
  have hΦ_inr (z : Z) :
      Φ (inr z) = ⟨z.val, hLL' z.property⟩ :=
    ConcreteCategory.congr_hom (pushout.inr_desc f_inl f_inr hpush) z
  let instPush : RelCWComplex (univ : Set Adj) (range inr) :=
    TauCeti.relativeCWPushout C_disks (TauCeti.sigmaDiskAttachingMap a)
  let j₀ : cell (univ : Set Adj) d :=
    (TauCeti.sigmaDiskAdjunctionSpaceCellEquiv a d).symm ⟨PUnit.unit, rfl⟩
  have hj₀_map (y : closedBall (0 : Fin d → ℝ) 1) :
      map (C := (univ : Set Adj)) d j₀ y =
        inl ⟨⟨PUnit.unit, (TauCeti.diskHomeomorphClosedBall.{u} d).symm y⟩,
          mem_univ _, mem_univ _⟩ := by
    have h1 := TauCeti.relativeCWPushout_map_apply (TauCeti.sigmaDiskAttachingMap a) d j₀ y
    have hcell :
        TauCeti.relativeCWPushoutCellEquiv C_disks (TauCeti.sigmaDiskAttachingMap a) d j₀ =
        TauCeti.sigmaDiskRelCWComplexCell (fun _ : PUnit.{u + 1} ↦ d) PUnit.unit := by
      dsimp [j₀]
      rw [TauCeti.sigmaDiskAdjunctionSpaceCellEquiv_symm_mk]
      exact Equiv.apply_symm_apply _ _
    refine h1.trans (congrArg (fun p : C_disks ↦ inl p) (Subtype.ext ?_))
    rw [hcell]
    exact TauCeti.sigmaDiskRelCWComplex_map_apply (fun _ : PUnit.{u + 1} ↦ d) PUnit.unit y
  have hL_fin : L.faces.Finite := hK.subset (hLL'.trans hL')
  have : CompactSpace Z := isCompact_iff_compactSpace.mp
    (K.isCompact_setOf_support_mem (hLL'.trans hL') hL_fin)
  have : T2Space K.Realization := (K.isClosedEmbedding_realization_coe hK).isEmbedding.t2Space
  have : T2Space Z := inferInstance
  have : T2Space Z' := inferInstance
  have : T2Space Adj := TauCeti.t2Space_relCWAdjunctionSpace (TauCeti.sigmaDiskAttachingMap a)
  have hAdj_univ : (univ : Set Adj) =
      range inr ∪ closedCell (C := (univ : Set Adj)) d j₀ := by
    refine subset_antisymm (fun w _ ↦ ?_) (subset_univ _)
    rcases (union_iUnion_openCell_eq_complex (C := (univ : Set Adj))).symm.subset
        (mem_univ w) with
      hw | hw
    · exact .inl hw
    · rw [mem_iUnion] at hw; obtain ⟨m, hw⟩ := hw
      rw [mem_iUnion] at hw; obtain ⟨j, hj⟩ := hw
      rcases TauCeti.sigmaDiskAdjunctionSpaceCellEquiv a m j with ⟨⟨⟩, rfl⟩
      have hj_eq : j = j₀ := (TauCeti.sigmaDiskAdjunctionSpaceCellEquiv a d).injective
        (Subtype.ext rfl)
      exact .inr (openCell_subset_closedCell d j₀ (hj_eq ▸ hj))
  have : CompactSpace Adj := by
    rw [← isCompact_univ_iff, hAdj_univ]
    exact (isCompact_range inr.hom.continuous).union
      ((isCompact_closedBall (0 : Fin d → ℝ) 1).image_of_continuousOn
        (continuousOn (C := (univ : Set Adj)) d j₀))
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro w₁ w₂ hEq
      have hdecomp (w : Adj) :
          (∃ z : Z, w = inr z) ∨
          (∃ y : closedBall (0 : Fin d → ℝ) 1, ‖y.val‖ < 1 ∧
            w = map (C := (univ : Set Adj)) d j₀ y) := by
        rcases (union_iUnion_openCell_eq_complex (C := (univ : Set Adj))).symm.subset (mem_univ w)
          with ⟨z, hz⟩ | hw
        · exact .inl ⟨z, hz.symm⟩
        · rw [mem_iUnion] at hw; obtain ⟨m, hw⟩ := hw
          rw [mem_iUnion] at hw; obtain ⟨j, hj⟩ := hw
          rcases TauCeti.sigmaDiskAdjunctionSpaceCellEquiv a m j with ⟨⟨⟩, rfl⟩
          have hj_eq : j = j₀ := (TauCeti.sigmaDiskAdjunctionSpaceCellEquiv a d).injective
            (Subtype.ext rfl)
          rw [hj_eq] at hj
          obtain ⟨y, hy, rfl⟩ := hj
          exact .inr ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.mp hy, rfl⟩
      have hsupp_disj (z : Z) (y : closedBall (0 : Fin d → ℝ) 1) (hy : ‖y.val‖ < 1)
          (h : Φ (inr z) = Φ (map (C := (univ : Set Adj)) d j₀ y)) : False := by
        rw [hΦ_inr, hj₀_map, hΦ_inl] at h
        have hb : (eBall y).val.val.support = Finset.univ.image f :=
          (K.simplexClosedBallHomeomorph_support_eq_iff f hfK y).2 hy
        have hsupp2 :
            (eDisk ((TauCeti.diskHomeomorphClosedBall.{u} d).symm y)).val.val.support = γ := by
          rw [hdisk_coe, Homeomorph.apply_symm_apply, ← hf_img]
          exact hb
        have hsupp_eq := congrArg (fun p : Z' ↦ p.val.val.support) h
        rw [hsupp2] at hsupp_eq
        exact hγL (hsupp_eq ▸ z.property)
      rcases hdecomp w₁ with ⟨z₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ <;>
        rcases hdecomp w₂ with ⟨z₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩
      · rw [hΦ_inr, hΦ_inr] at hEq
        exact congrArg (fun z : Z ↦ inr z) (Subtype.ext (congrArg (fun p : Z' ↦ p.val) hEq))
      · exact (hsupp_disj z₁ y₂ hy₂ hEq).elim
      · exact (hsupp_disj z₂ y₁ hy₁ hEq.symm).elim
      · rw [hj₀_map, hj₀_map, hΦ_inl, hΦ_inl] at hEq
        have hcoe : (eBall y₁).val = (eBall y₂).val := by
          have hv := congrArg (fun p : Z' ↦ p.val) hEq
          simpa only [hdisk_coe, Homeomorph.apply_symm_apply] using hv
        rw [eBall.injective (Subtype.ext hcoe)]
    · intro x'
      by_cases hxL : x'.val.val.support ∈ L
      · exact ⟨inr ⟨x'.val, hxL⟩, Subtype.ext (congrArg (fun p : Z' ↦ p.val) (hΦ_inr _))⟩
      · have hsupp_eq : x'.val.val.support = γ :=
          (hL'eq x'.val.val.support).mp x'.property |>.resolve_right hxL
        let xsub : {x : K.Realization // x.val.support ⊆ γ} := ⟨x'.val, hsupp_eq.subset⟩
        refine ⟨inl ⟨⟨PUnit.unit, eDisk.symm xsub⟩, mem_univ _, mem_univ _⟩, ?_⟩
        rw [hΦ_inl]
        have hx_eq : (eDisk (eDisk.symm xsub)).val = x'.val :=
          congrArg Subtype.val (eDisk.apply_symm_apply xsub)
        exact Subtype.ext hx_eq
  exact ⟨a, ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Φ hΦ_bij) Φ.hom.continuous⟩⟩

private def cwInvariant {ι : Type u} {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    (S : Set (MorseBlock K M v₀))
    (hS : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ S → BlockStep B₁ B₂ → B₁ ∈ S) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W)
    (_ : Topology.CWComplex (Set.univ : Set W)),
    Topology.RelCWComplex.Finite (Set.univ : Set W) ∧
      Nonempty (W ≃ₕ {x : K.Realization // x.val.support ∈ blockSubcomplex hM hv₀ S hS}) ∧
      Nonempty (Topology.RelCWComplex.cell (Set.univ : Set W) 0 ≃
        PUnit.{u + 1} ⊕ {γ : K.CriticalFace M // MorseBlock.crit γ ∈ S ∧ γ.val.card = 1}) ∧
      ∀ d : ℕ, 1 ≤ d →
        Nonempty (Topology.RelCWComplex.cell (Set.univ : Set W) d ≃
          {γ : K.CriticalFace M // MorseBlock.crit γ ∈ S ∧ γ.val.card = d + 1})

private lemma cwInvariant_base {ι : Type u} {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    (hbase : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ ({MorseBlock.base} : Set _) →
      BlockStep B₁ B₂ → B₁ ∈ ({MorseBlock.base} : Set _)) :
    cwInvariant hM hv₀ {MorseBlock.base} hbase := by
  let instCW : CWComplex (univ : Set PUnit.{u + 1}) := CWComplex.ofDiscreteTopology
  have hfin : Topology.RelCWComplex.Finite (univ : Set PUnit.{u + 1}) :=
    TauCeti.finite_univ_of_discreteTopology
  let Z0 := {x : K.Realization // x.val.support ∈ blockSubcomplex hM hv₀ {MorseBlock.base} hbase}
  have hpt : blockSubcomplex hM hv₀ {MorseBlock.base} hbase =
      PreAbstractSimplicialComplex.point v₀ :=
    blockSubcomplex_singleton_base_eq hM hv₀ hbase
  let zpt : Z0 := ⟨K.vertex v₀, by
    rw [hpt, PreAbstractSimplicialComplex.mem_point, support_vertex]⟩
  have : Unique Z0 := ⟨⟨zpt⟩, fun y ↦ Subtype.ext (Realization.eq_vertex_of_support_eq K y.val
    (PreAbstractSimplicialComplex.mem_point.mp (hpt ▸ y.property)))⟩
  let e0 : PUnit.{u + 1} ≃ₜ Z0 :=
    { toEquiv := Equiv.ofUnique PUnit.{u + 1} Z0
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have h0empty : IsEmpty {γ : K.CriticalFace M //
      MorseBlock.crit γ ∈ ({MorseBlock.base} : Set (MorseBlock K M v₀)) ∧ γ.val.card = 1} :=
    ⟨fun ⟨γ, hmem, _⟩ ↦ by simp at hmem⟩
  have h0cell : cell (univ : Set PUnit.{u + 1}) 0 ≃
      PUnit.{u + 1} ⊕ {γ : K.CriticalFace M //
        MorseBlock.crit γ ∈ ({MorseBlock.base} : Set (MorseBlock K M v₀)) ∧ γ.val.card = 1} :=
    (Equiv.Set.univ PUnit.{u + 1}).trans (Equiv.sumEmpty PUnit.{u + 1} _).symm
  refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, instCW, hfin,
    ⟨e0.toHomotopyEquiv⟩, ⟨h0cell⟩, fun d hd ↦ ?_⟩
  rcases d with _ | m
  · exact (Nat.not_succ_le_zero 0 hd).elim
  have hm_empty : IsEmpty (cell (univ : Set PUnit.{u + 1}) (m + 1)) :=
    TauCeti.isEmpty_cell_univ_succ m
  have hc_empty : IsEmpty {γ : K.CriticalFace M //
      MorseBlock.crit γ ∈ ({MorseBlock.base} : Set (MorseBlock K M v₀)) ∧
        γ.val.card = m + 1 + 1} :=
    ⟨fun ⟨γ, hmem, _⟩ ↦ by simp at hmem⟩
  exact ⟨Equiv.equivOfIsEmpty _ _⟩

private lemma cwInvariant_insert_pair {ι : Type u} {K : AbstractSimplicialComplex ι}
    {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    {S : Set (MorseBlock K M v₀)}
    {hS : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ S → BlockStep B₁ B₂ → B₁ ∈ S}
    {a b : K.AugmentedFace} {hab : (a, b) ∈ M} {ha : a.val.Nonempty}
    (hnot : (.pair a b hab ha : MorseBlock K M v₀) ∉ S)
    (hS' : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄,
      B₂ ∈ insert (.pair a b hab ha) S → BlockStep B₁ B₂ → B₁ ∈ insert (.pair a b hab ha) S)
    (hinv : cwInvariant hM hv₀ S hS) :
    cwInvariant hM hv₀ (insert (.pair a b hab ha) S) hS' := by
  obtain ⟨W, hTop, hT2, hCW, hFin, ⟨eW⟩, ⟨e0⟩, ed⟩ := hinv
  have hcol := blockSubcomplex_insert_pair_elementaryCollapsesTo hM hv₀ hS hnot hS'
  obtain ⟨eCol⟩ := homotopyEquiv_of_elementaryCollapse hcol (blockSubcomplex_le hM hv₀ _ hS')
  have hmem_iff (γ : K.CriticalFace M) :
      MorseBlock.crit γ ∈ insert (.pair a b hab ha : MorseBlock K M v₀) S ↔
        MorseBlock.crit γ ∈ S :=
    ⟨fun h ↦ h.elim (fun hEq ↦ by cases hEq) id, .inr⟩
  refine ⟨W, hTop, hT2, hCW, hFin, ⟨eW.trans eCol⟩,
    ⟨e0.trans (Equiv.sumCongr (.refl _) (Equiv.subtypeEquivRight fun γ ↦ by
      rw [hmem_iff γ]))⟩,
    fun d hd ↦ ?_⟩
  obtain ⟨ed_equiv⟩ := ed d hd
  exact ⟨ed_equiv.trans (Equiv.subtypeEquivRight fun γ ↦ by rw [hmem_iff γ])⟩

private lemma cwInvariant_insert_crit {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {M : Set (K.AugmentedFace × K.AugmentedFace)} {v₀ : ι}
    (hM : Order.IsPartialMatching M)
    (hv₀ : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ M)
    {S : Set (MorseBlock K M v₀)}
    {hS : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ S → BlockStep B₁ B₂ → B₁ ∈ S}
    {γ : K.CriticalFace M} (hnot : (.crit γ : MorseBlock K M v₀) ∉ S)
    (hmin : ∀ B' : MorseBlock K M v₀, BlockStep B' (.crit γ) → B' ∈ S)
    (hS' : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄,
      B₂ ∈ insert (.crit γ) S → BlockStep B₁ B₂ → B₁ ∈ insert (.crit γ) S)
    (hinv : cwInvariant hM hv₀ S hS) :
    cwInvariant hM hv₀ (insert (.crit γ) S) hS' := by
  classical
  obtain ⟨W, hTop, hT2, hCW, hFin, ⟨eW⟩, ⟨e0⟩, ed⟩ := hinv
  obtain ⟨hLL', hγL, hL'eq, hproper⟩ :=
    blockSubcomplex_insert_crit_spec hM hv₀ hnot hmin hS' hS
  obtain ⟨a, ⟨hAdjHomeo⟩⟩ := crit_adjunction_homeomorph hK hLL' (blockSubcomplex_le hM hv₀ _ hS')
    γ.property.1 hγL hL'eq hproper
  let d := γ.val.card - 1
  have hγ_pos : 1 ≤ γ.val.card := Finset.card_pos.mpr (nonempty_of_mem_faces γ.property.1)
  have hcard : γ.val.card = d + 1 := by dsimp [d]; omega
  let instRel := TauCeti.sigmaDiskRelCWComplex (fun _ : PUnit.{u + 1} ↦ d)
  obtain ⟨b, hb, _, Φ, -⟩ := eW.exists_homotopyEquiv_sigmaDiskAdjunction a
  let W' := TauCeti.relCWAdjunctionSpace
    (univ.sigma fun _ : PUnit.{u + 1} ↦ (univ : Set (TopCat.disk.{u} d)))
    (TauCeti.sigmaDiskAttachingMap b)
  let instT2 : T2Space W' :=
    TauCeti.t2Space_relCWAdjunctionSpace (TauCeti.sigmaDiskAttachingMap b)
  let instCW : CWComplex (univ : Set W') := TauCeti.sigmaDiskAdjunctionCWComplex _ b hb
  have hW'_fin : Topology.RelCWComplex.Finite (univ : Set W') :=
    TauCeti.finite_sigmaDiskAdjunctionCWComplex _ b hb
  have hW'_heq : W' ≃ₕ {x : K.Realization //
      x.val.support ∈ blockSubcomplex hM hv₀ (insert (.crit γ) S) hS'} :=
    Φ.trans hAdjHomeo.toHomotopyEquiv
  have heq_insert (m : ℕ) (hm : d = m) :
      {γ' : K.CriticalFace M // MorseBlock.crit γ' ∈ insert (.crit γ) S ∧ γ'.val.card = m + 1} ≃
        {γ' : K.CriticalFace M // MorseBlock.crit γ' ∈ S ∧ γ'.val.card = m + 1} ⊕ PUnit.{u + 1} :=
    { toFun := fun ⟨γ', hmem, hcard'⟩ ↦
        if h : γ' = γ then .inr PUnit.unit else
          .inl ⟨γ', (mem_insert_iff.mp hmem).resolve_left (fun hEq ↦ h (MorseBlock.crit.inj hEq)),
            hcard'⟩
      invFun := fun
        | .inl ⟨γ', hmem, hcard'⟩ => ⟨γ', .inr hmem, hcard'⟩
        | .inr _ => ⟨γ, .inl rfl, hm ▸ hcard⟩
      left_inv := fun ⟨γ', hmem, hcard'⟩ ↦ by
        by_cases h : γ' = γ <;> simp [h]
      right_inv := fun
        | .inl ⟨γ', hmem, hcard'⟩ => by
          have hne : γ' ≠ γ := fun hEq ↦ hnot (hEq ▸ hmem)
          simp [hne]
        | .inr PUnit.unit => by simp }
  have heq_ne (m : ℕ) (hdm : d ≠ m) :
      {γ' : K.CriticalFace M // MorseBlock.crit γ' ∈ S ∧ γ'.val.card = m + 1} ≃
        {γ' : K.CriticalFace M //
          MorseBlock.crit γ' ∈ insert (.crit γ) S ∧ γ'.val.card = m + 1} :=
    Equiv.subtypeEquivRight fun γ' ↦
      ⟨fun ⟨hmem, hm1⟩ ↦ ⟨.inr hmem, hm1⟩, fun ⟨hmem, hm1⟩ ↦
        ⟨(mem_insert_iff.mp hmem).resolve_left (fun hEq ↦ by
          have hγ' : γ' = γ := MorseBlock.crit.inj hEq
          subst hγ'
          omega), hm1⟩⟩
  have h0cell : Nonempty (cell (univ : Set W') 0 ≃
      PUnit.{u + 1} ⊕ {γ' : K.CriticalFace M //
        MorseBlock.crit γ' ∈ insert (.crit γ) S ∧ γ'.val.card = 1}) := by
    let eCell0 := TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv (fun _ : PUnit.{u + 1} ↦ d) b hb 0
    by_cases hd0 : d = 0
    · have : Unique {i : PUnit.{u + 1} // d = 0} := ⟨⟨⟨PUnit.unit, hd0⟩⟩, fun ⟨_, _⟩ ↦ rfl⟩
      have eSum : (PUnit.{u + 1} ⊕
          {γ' : K.CriticalFace M // MorseBlock.crit γ' ∈ S ∧ γ'.val.card = 1}) ⊕
          {i : PUnit.{u + 1} // d = 0} ≃
          PUnit.{u + 1} ⊕ {γ' : K.CriticalFace M //
            MorseBlock.crit γ' ∈ insert (.crit γ) S ∧ γ'.val.card = 1} :=
        (Equiv.sumAssoc PUnit.{u + 1} _ _).trans <| Equiv.sumCongr (.refl _) <|
          (Equiv.sumCongr (.refl _)
            (Equiv.ofUnique {i : PUnit.{u + 1} // d = 0} PUnit.{u + 1})).trans
            (heq_insert 0 hd0).symm
      exact ⟨eCell0.trans ((Equiv.sumCongr e0 (.refl _)).trans eSum)⟩
    · have : IsEmpty {i : PUnit.{u + 1} // d = 0} := ⟨fun ⟨_, h⟩ ↦ hd0 h⟩
      exact ⟨eCell0.trans ((Equiv.sumEmpty _ _).trans
        (e0.trans (Equiv.sumCongr (.refl _) (heq_ne 0 hd0))))⟩
  refine ⟨W', inferInstance, instT2, instCW, hW'_fin, ⟨hW'_heq⟩, h0cell,
    fun m hm ↦ ?_⟩
  obtain ⟨edm⟩ := ed m hm
  let eCellm := TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv (fun _ : PUnit.{u + 1} ↦ d) b hb m
  by_cases hdm : d = m
  · have : Unique {i : PUnit.{u + 1} // d = m} := ⟨⟨⟨PUnit.unit, hdm⟩⟩, fun ⟨_, _⟩ ↦ rfl⟩
    exact ⟨eCellm.trans ((Equiv.sumCongr edm
      (Equiv.ofUnique {i : PUnit.{u + 1} // d = m} PUnit.{u + 1})).trans (heq_insert m hdm).symm)⟩
  · have : IsEmpty {i : PUnit.{u + 1} // d = m} := ⟨fun ⟨_, h⟩ ↦ hdm h⟩
    exact ⟨eCellm.trans ((Equiv.sumEmpty _ _).trans (edm.trans (heq_ne m hdm)))⟩

/-- **Forman–Chari CW cell-attachment theorem (Kozlov, Theorem 11.13)**: if `K` is a finite
abstract simplicial complex equipped with an acyclic matching `M` on `K.AugmentedFace` for which
`∅` is non-critical, then `K.Realization` is homotopy equivalent to a finite CW complex `W` with
one base `0`-cell together with one `0`-cell per critical vertex and one `d`-cell (`d ≥ 1`) per
critical `d`-simplex (`γ.1.card = d + 1`). -/
theorem exists_cwComplex_homotopyEquiv_of_isAcyclicMatching {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : Topology.CWComplex (Set.univ : Set W)),
      Topology.RelCWComplex.Finite (Set.univ : Set W) ∧
        Nonempty (W ≃ₕ K.Realization) ∧
        Nonempty (Topology.RelCWComplex.cell (Set.univ : Set W) 0 ≃
          PUnit.{u + 1} ⊕ {γ : K.CriticalFace M // γ.val.card = 1}) ∧
        ∀ d : ℕ, 1 ≤ d →
          Nonempty (Topology.RelCWComplex.cell (Set.univ : Set W) d ≃
            {γ : K.CriticalFace M // γ.val.card = d + 1}) := by
  classical
  obtain ⟨v₀, hv₀, -⟩ :=
    existsUnique_singleton_mem_of_not_isCritical_empty hM.isPartialMatching h0
  have hfinB : Finite (MorseBlock K M v₀) := finite_morseBlock hK hM.isPartialMatching
  have : Fintype (MorseBlock K M v₀) := Fintype.ofFinite _
  have hgrow : ∀ (n : ℕ) (S : Set (MorseBlock K M v₀))
      (hS : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄, B₂ ∈ S → BlockStep B₁ B₂ → B₁ ∈ S),
      MorseBlock.base ∈ S → Nat.card {B : MorseBlock K M v₀ // B ∉ S} = n →
      cwInvariant hM.isPartialMatching hv₀ S hS →
      cwInvariant hM.isPartialMatching hv₀ Set.univ (fun _ _ _ _ ↦ mem_univ _) := by
    intro n
    induction n with
    | zero =>
      intro S hS _ hcard hinv
      have hS_univ : S = Set.univ := eq_univ_iff_forall.mpr fun B ↦ by
        by_contra hnot
        have : Finite {B : MorseBlock K M v₀ // B ∉ S} := Subtype.finite
        have hpos : 0 < Nat.card {B : MorseBlock K M v₀ // B ∉ S} :=
          Finite.card_pos_iff.mpr ⟨⟨B, hnot⟩⟩
        omega
      subst hS_univ; exact hinv
    | succ n ih =>
      intro S hS hbase hcard hinv
      have hne : S ≠ Set.univ := by
        intro hS_eq
        subst hS_eq
        have : IsEmpty {B : MorseBlock K M v₀ // B ∉ (Set.univ : Set (MorseBlock K M v₀))} :=
          ⟨fun ⟨_, h⟩ ↦ h (mem_univ _)⟩
        rw [Nat.card_of_isEmpty] at hcard
        exact Nat.succ_ne_zero n hcard.symm
      obtain ⟨B, hBnot, hBmin⟩ := exists_minimal_notMem_morseBlock hK hM hne
      have hS' : ∀ ⦃B₁ B₂ : MorseBlock K M v₀⦄,
          B₂ ∈ insert B S → BlockStep B₁ B₂ → B₁ ∈ insert B S := by
        intro B₁ B₂ hB₂ hstep
        rcases mem_insert_iff.mp hB₂ with rfl | hB₂S
        · exact .inr (hBmin B₁ hstep)
        · exact .inr (hS hB₂S hstep)
      have hcard' : Nat.card {B' : MorseBlock K M v₀ // B' ∉ insert B S} = n := by
        let e : {B' : MorseBlock K M v₀ // B' ∉ S} ≃
            Option {B' : MorseBlock K M v₀ // B' ∉ insert B S} :=
          { toFun := fun ⟨B', hB'⟩ ↦
              if h : B' = B then none
              else some ⟨B', fun hm ↦ hB' ((mem_insert_iff.mp hm).resolve_left h)⟩
            invFun := fun | none => ⟨B, hBnot⟩ | some ⟨B', hB'⟩ => ⟨B', fun hm ↦ hB' (.inr hm)⟩
            left_inv := fun ⟨B', hB'⟩ ↦ by
              by_cases h : B' = B
              · subst h; simp
              · simp [h]
            right_inv := fun x ↦ by
              rcases x with _ | ⟨B', hB'⟩
              · simp
              · have hneB : B' ≠ B := fun hEq ↦ hB' (hEq ▸ mem_insert B S)
                simp [hneB] }
        have : Finite {B' : MorseBlock K M v₀ // B' ∉ insert B S} := Subtype.finite
        have := Nat.card_congr e; rw [Finite.card_option] at this; omega
      have hinv' : cwInvariant hM.isPartialMatching hv₀ (insert B S) hS' := by
        cases B with
        | base => exact (hBnot hbase).elim
        | crit γ => exact cwInvariant_insert_crit hK hM.isPartialMatching hv₀ hBnot hBmin hS' hinv
        | pair a b hab ha =>
          exact cwInvariant_insert_pair hM.isPartialMatching hv₀ hBnot hS' hinv
      exact ih (insert B S) hS' (.inr hbase) hcard' hinv'
  have huniv_inv := hgrow
    (Nat.card {B : MorseBlock K M v₀ // B ∉ ({MorseBlock.base} : Set (MorseBlock K M v₀))})
    {MorseBlock.base} (blockSubcomplex_base_lower hM.isPartialMatching) (mem_singleton _) rfl
    (cwInvariant_base hM.isPartialMatching hv₀ _)
  obtain ⟨W, hTop, hT2, hCW, hFin, ⟨eW⟩, ⟨e0⟩, ed⟩ := huniv_inv
  have huniv_eq : blockSubcomplex hM.isPartialMatching hv₀ Set.univ (fun _ _ _ _ ↦ mem_univ _) =
      K.toPreAbstractSimplicialComplex := blockSubcomplex_univ_eq hM.isPartialMatching hv₀
  let eReal : {x : K.Realization //
      x.val.support ∈
        blockSubcomplex hM.isPartialMatching hv₀ Set.univ (fun _ _ _ _ ↦ mem_univ _)} ≃ₜ
      K.Realization :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, huniv_eq.symm ▸ support_mem K x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  refine ⟨W, hTop, hT2, hCW, hFin, ⟨eW.trans eReal.toHomotopyEquiv⟩,
    ⟨e0.trans (Equiv.sumCongr (.refl _)
      (Equiv.subtypeEquivRight fun γ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_univ _, h⟩⟩))⟩,
    fun d hd ↦ ?_⟩
  obtain ⟨ed_d⟩ := ed d hd
  exact ⟨ed_d.trans (Equiv.subtypeEquivRight fun γ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_univ _, h⟩⟩)⟩

/-- Finite CW type of `K.Realization` derived from an acyclic matching with non-critical `∅`. -/
theorem finiteCWType_realization_of_isAcyclicMatching {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩) :
    TauCeti.FiniteCWType K.Realization := by
  obtain ⟨W, _, _, _, hFin, ⟨e⟩, -, -⟩ :=
    exists_cwComplex_homotopyEquiv_of_isAcyclicMatching K hK M hM h0
  have : TauCeti.FiniteCWType (univ : Set W) := TauCeti.FiniteCWType.of_cwComplex (univ : Set W)
  have : TauCeti.FiniteCWType W := (Homeomorph.Set.univ W).symm.finiteCWType
  exact e.symm.finiteCWType

/-- **Contractibility with zero critical faces**: if `K` has finitely many faces and an acyclic
matching `M` with non-critical `∅` and no critical faces, then `K.Realization` is contractible. -/
theorem contractibleSpace_realization_of_isEmpty_criticalFace {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩)
    [IsEmpty (K.CriticalFace M)] :
    ContractibleSpace K.Realization := by
  obtain ⟨W, _, _, _, _, ⟨e⟩, ⟨e0⟩, ed⟩ :=
    exists_cwComplex_homotopyEquiv_of_isAcyclicMatching K hK M hM h0
  let inst0 : Unique (cell (univ : Set W) 0) :=
    (e0.trans (Equiv.sumEmpty PUnit.{u + 1} _)).unique
  have hm_empty : ∀ m, 1 ≤ m → IsEmpty (cell (univ : Set W) m) := fun m hm ↦
    let ⟨edm⟩ := ed m hm; edm.isEmpty
  let pt : W := map (C := (univ : Set W)) 0 default 0
  have hskel1 : (skeletonLT (univ : Set W) 1 : Set W) = {pt} := by
    simpa [pt] using TauCeti.skeletonLT_one_eq_insert (C := (univ : Set W))
  have hskel_univ : (skeletonLT (univ : Set W) (1 : ℕ) : Set W) = univ :=
    TauCeti.skeletonLT_eq_complex_of_isEmpty_cell (univ : Set W) 1 hm_empty
  have huniv_pt : (univ : Set W) = {pt} := by
    simpa only [Nat.cast_one] using hskel_univ.symm.trans hskel1
  have : Unique W := ⟨⟨pt⟩, fun w ↦ mem_singleton_iff.mp (huniv_pt ▸ mem_univ w)⟩
  exact e.symm.contractibleSpace

end CellAttachment

/-! ### 3. Connectivity and Simple Connectivity -/

section Connectivity

variable {ι : Type u}

/-- **Discrete Morse connectivity theorem**: if `K.faces.Finite` and every critical face of an
acyclic matching `M` (with non-critical `∅`) has cardinality at least `d + 1` (`d ≥ 1`), then
`K.Realization` is `(d - 1)`-connected. -/
theorem isNConnected_realization_of_isAcyclicMatching
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩)
    {d : ℕ} (hd : 1 ≤ d) (hcrit : ∀ γ : K.CriticalFace M, d + 1 ≤ γ.val.card) :
    TopologicalSpace.IsNConnected (d - 1) K.Realization := by
  obtain ⟨W, _, _, _, _, ⟨e⟩, ⟨e0⟩, ed⟩ :=
    exists_cwComplex_homotopyEquiv_of_isAcyclicMatching K hK M hM h0
  have hcrit0 : IsEmpty {γ : K.CriticalFace M // γ.val.card = 1} :=
    ⟨fun ⟨γ, h1⟩ ↦ by have := hcrit γ; omega⟩
  let inst0 : Unique (cell (univ : Set W) 0) :=
    (e0.trans (Equiv.sumEmpty PUnit.{u + 1} _)).unique
  have hm_empty : ∀ m, 1 ≤ m → m < d → IsEmpty (cell (univ : Set W) m) := fun m hm hmd ↦ by
    obtain ⟨edm⟩ := ed m hm
    have : IsEmpty {γ : K.CriticalFace M // γ.val.card = m + 1} :=
      ⟨fun ⟨γ, hm1⟩ ↦ by have := hcrit γ; omega⟩
    exact edm.isEmpty
  let pt : W := map (C := (univ : Set W)) 0 default 0
  let A : Set W := {pt}
  have hskel_d : (skeletonLT (univ : Set W) (d : ℕ∞) : Set W) = A := by
    refine subset_antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ?_)
    · obtain ⟨m, hm, j, hy⟩ := CWComplex.mem_skeletonLT_iff.1 hy
      have hmd : m < d := mod_cast hm
      rcases m with _ | m
      · rw [Subsingleton.elim j default, CWComplex.openCell_zero_eq_singleton,
          mem_singleton_iff] at hy
        rw [hy]
        exact mem_singleton_iff.mpr (congrArg (fun v ↦ (map (C := (univ : Set W)) 0 default) v)
          (Subsingleton.elim _ _))
      · exact (hm_empty (m + 1) (by omega) hmd).elim j
    · have hpt1 : pt ∈ (skeletonLT (univ : Set W) 1 : Set W) := by
        rw [TauCeti.skeletonLT_one_eq_insert (C := (univ : Set W))]; exact mem_insert pt ∅
      exact skeletonLT_mono (mod_cast hd) hpt1
  have hskel : (skeletonLT (univ : Set W) (((d - 1 : ℕ) : ℕ∞) + 1) : Set W) = A := by
    have hd_eq : ((d - 1 : ℕ) : ℕ∞) + 1 = (d : ℕ∞) := mod_cast Nat.sub_add_cancel hd
    rwa [hd_eq]
  have hsub_base : ∀ k ≤ d - 1, Subsingleton (π_ k W pt) := by
    intro k hk
    have hsurj := TauCeti.surjective_homotopyGroupMap_skeletonLT (N := Fin k)
      (n := d - 1) (by simpa using hk) hskel (subset_univ A) ⟨pt, rfl⟩
    have : Unique A := ⟨⟨⟨pt, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    have : Subsingleton (π_ k (univ : Set W) ⟨pt, mem_univ pt⟩) := hsurj.subsingleton
    exact (HomotopyGroup.equivOfHomotopyEquiv (Homeomorph.Set.univ W).toHomotopyEquiv
      ⟨pt, mem_univ pt⟩).symm.subsingleton
  have : PathConnectedSpace W :=
    (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero pt).2
      (hsub_base 0 (Nat.zero_le _))
  have hW_conn : TopologicalSpace.IsNConnected (d - 1) W := by
    refine TopologicalSpace.isNConnected_iff.2 ⟨⟨pt⟩, fun k hk w₀ ↦ ?_⟩
    have := hsub_base k hk
    exact (TauCeti.homotopyGroupEquivOfPath (PathConnectedSpace.joined pt w₀).somePath).symm
      |>.subsingleton
  exact e.isNConnected_space_iff.mp hW_conn

/-- **Discrete Morse simple connectivity theorem**: if `K.faces.Finite` and every critical face
of an acyclic matching `M` (with non-critical `∅`) has cardinality at least `d + 1` (`d ≥ 2`),
then `K.Realization` is simply connected. -/
theorem simplyConnectedSpace_realization_of_isAcyclicMatching
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩)
    {d : ℕ} (hd : 2 ≤ d) (hcrit : ∀ γ : K.CriticalFace M, d + 1 ≤ γ.val.card) :
    SimplyConnectedSpace K.Realization :=
  (isNConnected_realization_of_isAcyclicMatching K hK M hM h0 (by omega) hcrit)
    |>.simplyConnectedSpace (by omega)

end Connectivity

/-! ### 4. Concentrated Degree-`d` Homology and Sphere-Bouquet Recognition -/

section HomologyAndBouquet

private lemma cellularHomology_isZero_of_isEmpty_cell
    {W : Type} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
    (R : ModuleCat.{0} ℤ) {k : ℕ} (hk : IsEmpty (cell (univ : Set W) k)) :
    IsZero ((TauCeti.cellularChainComplex (univ : Set W) R).homology k) := by
  let C := TauCeti.cellularChainComplex (univ : Set W) R
  have hXk : IsZero (C.X k) := by
    rw [TauCeti.cellularChainComplex_X]
    exact TauCeti.isZero_cellularChainGroup (univ : Set W) k R
  exact hXk.of_iso ((C.isoHomologyπ ((ComplexShape.down ℕ).prev k) k rfl
    (hXk.eq_of_tgt _ _)).symm ≪≫ C.iCyclesIso k ((ComplexShape.down ℕ).next k) rfl
    (hXk.eq_of_src _ _))

/-- **Concentrated higher singular homology vanishing**: if `K : AbstractSimplicialComplex ι`
(`ι : Type`) has finitely many faces and an acyclic matching `M` with non-critical `∅` whose
critical faces all have cardinality `d + 1`, then `H_k(K.Realization; ℤ) = 0` for all `k ≥ 2`
with `k ≠ d`. -/
theorem isZero_singularHomology_realization_of_isAcyclicMatching
    {ι : Type} (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩)
    {d : ℕ} (hdeg : ∀ γ : K.CriticalFace M, γ.val.card = d + 1) :
    ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of K.Realization)) := by
  obtain ⟨W, _, _, _, hFin, ⟨e⟩, -, ed⟩ :=
    exists_cwComplex_homotopyEquiv_of_isAcyclicMatching K hK M hM h0
  have : FiniteDimensional (univ : Set W) := hFin.toFiniteDimensional
  let ZZ := ModuleCat.of ℤ ℤ
  intro k hk hkd
  have hk_empty : IsEmpty (cell (univ : Set W) k) := by
    obtain ⟨edk⟩ := ed k (by omega)
    have : IsEmpty {γ : K.CriticalFace M // γ.val.card = k + 1} :=
      ⟨fun ⟨γ, hcard⟩ ↦ by have := hdeg γ; omega⟩
    exact edk.isEmpty
  have hcell : IsZero ((TauCeti.cellularChainComplex (univ : Set W) ZZ).homology k) :=
    cellularHomology_isZero_of_isEmpty_cell ZZ hk_empty
  have hW : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ZZ).obj (TopCat.of W)) :=
    hcell.of_iso (TauCeti.cellularSingularHomologyIsoUniv ZZ k).symm
  exact hW.of_iso (e.singularHomologyIso ZZ k).symm

/-- **Concentrated degree-`d` homology identification**: if `K` has finitely many faces and an
acyclic matching `M` with non-critical `∅` whose critical faces all have cardinality `d + 1`
(`d ≥ 2`), then `H_d(K.Realization; ℤ)` is linearly isomorphic over `ℤ` to the free abelian group
`K.CriticalFace M →₀ ℤ`. -/
theorem nonempty_singularHomology_realization_linearEquiv_of_isAcyclicMatching
    {ι : Type} (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ γ : K.CriticalFace M, γ.val.card = d + 1) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of K.Realization)) ≃ₗ[ℤ] (K.CriticalFace M →₀ ℤ)) := by
  classical
  obtain ⟨W, _, _, _, hFin, ⟨e⟩, -, ed⟩ :=
    exists_cwComplex_homotopyEquiv_of_isAcyclicMatching K hK M hM h0
  have : FiniteDimensional (univ : Set W) := hFin.toFiniteDimensional
  let ZZ := ModuleCat.of ℤ ℤ
  let C := TauCeti.cellularChainComplex (univ : Set W) ZZ
  have h_empty (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≠ d) : IsEmpty (cell (univ : Set W) m) := by
    obtain ⟨edm⟩ := ed m hm1
    have : IsEmpty {γ : K.CriticalFace M // γ.val.card = m + 1} :=
      ⟨fun ⟨γ, hcard⟩ ↦ by have := hdeg γ; omega⟩
    exact edm.isEmpty
  have hd_in : C.d ((ComplexShape.down ℕ).prev d) d = 0 := by
    by_cases hrel : (ComplexShape.down ℕ).Rel ((ComplexShape.down ℕ).prev d) d
    · have hp : (ComplexShape.down ℕ).prev d = d + 1 := by
        rw [ComplexShape.down_Rel] at hrel; exact hrel.symm
      rw [hp]
      have hX : IsZero (C.X (d + 1)) := by
        rw [TauCeti.cellularChainComplex_X]
        have := h_empty (d + 1) (by omega) (by omega)
        exact TauCeti.isZero_cellularChainGroup (univ : Set W) (d + 1) ZZ
      exact hX.eq_of_src _ _
    · exact C.shape _ _ hrel
  have hd_out : C.d d ((ComplexShape.down ℕ).next d) = 0 := by
    by_cases hrel : (ComplexShape.down ℕ).Rel d ((ComplexShape.down ℕ).next d)
    · have hn : d = (ComplexShape.down ℕ).next d + 1 := by
        rw [ComplexShape.down_Rel] at hrel; exact hrel.symm
      have hX : IsZero (C.X ((ComplexShape.down ℕ).next d)) := by
        rw [TauCeti.cellularChainComplex_X]
        have := h_empty ((ComplexShape.down ℕ).next d) (by omega) (by omega)
        exact TauCeti.isZero_cellularChainGroup (univ : Set W) ((ComplexShape.down ℕ).next d) ZZ
      exact hX.eq_of_tgt _ _
    · exact C.shape _ _ hrel
  let isoHomX : C.homology d ≅ C.X d :=
    (C.isoHomologyπ ((ComplexShape.down ℕ).prev d) d rfl hd_in).symm ≪≫
      C.iCyclesIso d ((ComplexShape.down ℕ).next d) rfl hd_out
  let isoReal : (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj ZZ).obj
      (TopCat.of K.Realization)) ≅ ∐ (fun _ : cell (univ : Set W) d ↦ ZZ) :=
    (e.singularHomologyIso ZZ d).symm ≪≫ (TauCeti.cellularSingularHomologyIsoUniv ZZ d).symm ≪≫
      isoHomX ≪≫ eqToIso (TauCeti.cellularChainComplex_X (univ : Set W) ZZ d) ≪≫
      TauCeti.cellularChainGroupIso (univ : Set W) ZZ d
  let isoDS := ModuleCat.coprodIsoDirectSum (fun _ : cell (univ : Set W) d ↦ ZZ)
  obtain ⟨edd⟩ := ed d (by omega)
  let eCrit : cell (univ : Set W) d ≃ K.CriticalFace M := edd.trans (Equiv.subtypeUnivEquiv hdeg)
  exact ⟨(isoReal ≪≫ isoDS).toLinearEquiv.trans
    ((finsuppLEquivDirectSum ℤ ℤ (cell (univ : Set W) d)).symm.trans (Finsupp.domLCongr eCrit))⟩

/-- **`Nat.card` form of the Kozlov sphere-bouquet recognition theorem**: if `K` has finitely many
faces and an acyclic matching `M` with non-critical `∅` whose critical faces all have cardinality
`d + 1` (`d ≥ 2`), then `K.Realization` is homotopy equivalent to
`TopCat.sphereBouquet (Nat.card (K.CriticalFace M)) d`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_natCard_of_isAcyclicMatching
    {ι : Type} (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ γ : K.CriticalFace M, γ.val.card = d + 1) :
    Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet (Nat.card (K.CriticalFace M)) d) := by
  classical
  have : SimplyConnectedSpace K.Realization :=
    simplyConnectedSpace_realization_of_isAcyclicMatching K hK M hM h0 hd fun γ ↦ (hdeg γ).ge
  have : TauCeti.CWType K.Realization :=
    (finiteCWType_realization_of_isAcyclicMatching K hK M hM h0).toCWType
  have : Finite K.faces := hK.to_subtype
  have hfinC : Finite (K.CriticalFace M) :=
    Finite.of_injective (fun γ : K.CriticalFace M ↦ (⟨γ.val, γ.property.1⟩ : K.faces))
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : K.faces ↦ p.val) h)
  have : Fintype (K.CriticalFace M) := Fintype.ofFinite _
  have hzero := isZero_singularHomology_realization_of_isAcyclicMatching K hK M hM h0 hdeg
  obtain ⟨eHom⟩ :=
    nonempty_singularHomology_realization_linearEquiv_of_isAcyclicMatching K hK M hM h0 hd hdeg
  rw [Nat.card_eq_fintype_card]
  exact TopCat.nonempty_homotopyEquiv_sphereBouquet_of_fintype hd hzero eHom

/-- **Kozlov sphere-bouquet recognition theorem**: if `K : AbstractSimplicialComplex ι`
(`ι : Type`) has finitely many faces and an acyclic matching `M` with non-critical `∅` whose
critical faces all have cardinality `d + 1` (`d ≥ 2`), then `K.Realization` is homotopy equivalent
to the sphere bouquet `TopCat.sphereBouquet (Fintype.card (K.CriticalFace M)) d`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_of_isAcyclicMatching
    {ι : Type} (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (M : Set (K.AugmentedFace × K.AugmentedFace))
    (hM : Order.IsAcyclicMatching M) (h0 : ¬ Order.IsCritical M ⟨∅, Or.inl rfl⟩)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ γ : K.CriticalFace M, γ.val.card = d + 1)
    [Fintype (K.CriticalFace M)] :
    Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet (Fintype.card (K.CriticalFace M)) d) := by
  rw [← Nat.card_eq_fintype_card]
  exact nonempty_homotopyEquiv_sphereBouquet_natCard_of_isAcyclicMatching K hK M hM h0 hd hdeg

end HomologyAndBouquet

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma not_isCritical_empty_standardSuccSimplexBoundary (d : ℕ) :
    ¬ Order.IsCritical (standardSuccSimplexBoundary d).greedyFaceMatching ⟨∅, Or.inl rfl⟩ := by
  rw [isCritical_greedyFaceMatching_standardSuccSimplexBoundary_iff ⟨∅, Or.inl rfl⟩]
  intro hEq
  have h1ne : (1 : Fin (d + 2)) ≠ 0 := by simp
  have h1 : (1 : Fin (d + 2)) ∈ Finset.univ.erase (0 : Fin (d + 2)) :=
    Finset.mem_erase.mpr ⟨h1ne, Finset.mem_univ _⟩
  exact Finset.notMem_empty _ (hEq ▸ h1)

private lemma criticalFace_standardSuccSimplexBoundary_eq {d : ℕ}
    (γ : (standardSuccSimplexBoundary d).CriticalFace
      (standardSuccSimplexBoundary d).greedyFaceMatching) :
    γ.val = Finset.univ.erase (0 : Fin (d + 2)) :=
  (isCritical_greedyFaceMatching_standardSuccSimplexBoundary_iff ⟨γ.val, Or.inr γ.property.1⟩).mp
      γ.property.2

/-- Full-simplex contractibility via discrete Morse theory: `(⊤ : AbstractSimplicialComplex
(Fin (n + 1))).Realization` is contractible because `greedyFaceMatching` has no critical faces
and pairs `∅` with `{0}`. -/
theorem contractibleSpace_realization_top_fin (n : ℕ) :
    ContractibleSpace (⊤ : AbstractSimplicialComplex (Fin (n + 1))).Realization := by
  let K : AbstractSimplicialComplex (Fin (n + 1)) := ⊤
  have hK : K.faces.Finite := K.faces_finite_iff_finite.mpr inferInstance
  have hM : Order.IsAcyclicMatching K.greedyFaceMatching := K.isAcyclicMatching_greedyFaceMatching
  have h0 : ¬ Order.IsCritical K.greedyFaceMatching ⟨∅, Or.inl rfl⟩ :=
    not_isCritical_greedyFaceMatching_top ⟨∅, Or.inl rfl⟩
  have : IsEmpty (K.CriticalFace K.greedyFaceMatching) :=
    isEmpty_criticalFace_greedyFaceMatching_top n
  exact contractibleSpace_realization_of_isEmpty_criticalFace K hK K.greedyFaceMatching hM h0

/-- For every `d ≥ 1`, `(standardSuccSimplexBoundary d).Realization` is `(d - 1)`-connected. -/
theorem isNConnected_realization_standardSuccSimplexBoundary {d : ℕ} (hd : 1 ≤ d) :
    TopologicalSpace.IsNConnected (d - 1) (standardSuccSimplexBoundary d).Realization := by
  let B := standardSuccSimplexBoundary d
  have hB : B.faces.Finite := B.faces_finite_iff_finite.mpr inferInstance
  refine isNConnected_realization_of_isAcyclicMatching B hB B.greedyFaceMatching
    B.isAcyclicMatching_greedyFaceMatching (not_isCritical_empty_standardSuccSimplexBoundary d)
    hd fun γ ↦ ?_
  rw [criticalFace_standardSuccSimplexBoundary_eq γ]; simp

/-- For every `d ≥ 2`, `(standardSuccSimplexBoundary d).Realization` is simply connected. -/
theorem simplyConnectedSpace_realization_standardSuccSimplexBoundary {d : ℕ} (hd : 2 ≤ d) :
    SimplyConnectedSpace (standardSuccSimplexBoundary d).Realization :=
  (isNConnected_realization_standardSuccSimplexBoundary (by omega)).simplyConnectedSpace
    (by omega)

/-- For every `d ≥ 2`, `(standardSuccSimplexBoundary d).Realization` is homotopy equivalent to the
one-sphere bouquet `TopCat.sphereBouquet 1 d`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_standardSuccSimplexBoundary {d : ℕ} (hd : 2 ≤ d) :
    Nonempty ((standardSuccSimplexBoundary d).Realization ≃ₕ TopCat.sphereBouquet 1 d) := by
  let B := standardSuccSimplexBoundary d
  have hB : B.faces.Finite := B.faces_finite_iff_finite.mpr inferInstance
  have hdeg : ∀ γ : B.CriticalFace B.greedyFaceMatching, γ.val.card = d + 1 := fun γ ↦ by
    rw [criticalFace_standardSuccSimplexBoundary_eq γ]; simp
  let c₀ : B.CriticalFace B.greedyFaceMatching :=
    ⟨Finset.univ.erase 0, erase_zero_mem_standardSuccSimplexBoundary d,
      (isCritical_greedyFaceMatching_standardSuccSimplexBoundary_iff _).mpr rfl⟩
  have huniq : Unique (B.CriticalFace B.greedyFaceMatching) :=
    ⟨⟨c₀⟩, fun γ ↦ Subtype.ext (criticalFace_standardSuccSimplexBoundary_eq γ)⟩
  have hcard1 : Nat.card (B.CriticalFace B.greedyFaceMatching) = 1 := Nat.card_unique
  change Nonempty (B.Realization ≃ₕ TopCat.sphereBouquet 1 d)
  rw [← hcard1]
  exact nonempty_homotopyEquiv_sphereBouquet_natCard_of_isAcyclicMatching B hB
    B.greedyFaceMatching B.isAcyclicMatching_greedyFaceMatching
    (not_isCritical_empty_standardSuccSimplexBoundary d) hd hdeg

/-- Sharpness witness: for every `d ≥ 2`, `(standardSuccSimplexBoundary d).Realization` is not
contractible (showing that having a critical face prevents contractibility). -/
theorem not_contractibleSpace_realization_standardSuccSimplexBoundary {d : ℕ} (hd : 2 ≤ d) :
    ¬ ContractibleSpace (standardSuccSimplexBoundary d).Realization := by
  intro hc
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sphereBouquet_standardSuccSimplexBoundary hd
  have : ContractibleSpace (TopCat.sphereBouquet 1 d) := e.symm.contractibleSpace
  exact TopCat.not_contractibleSpace_sphereBouquet_of_pos le_rfl (by omega) this

end Witnesses

end AbstractSimplicialComplex
