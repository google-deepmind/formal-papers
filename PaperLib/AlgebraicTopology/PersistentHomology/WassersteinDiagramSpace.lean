/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace

import Mathlib.Topology.MetricSpace.Polish

/-!
# $1$-Wasserstein Distance and Quotient Metric Space of Finite Persistence Diagrams

This module develops the Edelsbrunner–Harer $1$-Wasserstein matching cost and distance $W_1$ on
finite planar persistence diagrams in $\mathbb{R} \times \mathbb{R}$ with diagonal absorption onto
`Set.diagonal ℝ`, constructs the quotient metric space `AlgebraicTopology.Wasserstein1DiagramSpace`,
proves that it is a second-countable metric space equipped with its Borel measurable space,
establishes the sharp $2$-comparison $d_B(D_1, D_2) \le 2\,W_1(D_1, D_2)$ with the planar $\ell_1$
bottleneck distance, and exhibits a concrete separation witness showing that $W_1$ sums
multiplicities whereas bottleneck distance takes the supremum.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `AlgebraicTopology.wasserstein1MatchingCost`, `AlgebraicTopology.wasserstein1DiagramDist`:
  diagonal-padded $1$-Wasserstein matching cost and infimal matching distance over partial
  equivalences `ι₁ ≃. ι₂`.
- `AlgebraicTopology.rawWasserstein1Setoid`, `AlgebraicTopology.Wasserstein1DiagramSpace`,
  `AlgebraicTopology.Wasserstein1DiagramSpace.ofFamily`,
  `AlgebraicTopology.Wasserstein1DiagramSpace.offDiagMultiset`: the zero-$W_1$ setoid on
  `RawPlanarDiagram`, the quotient metric space of finite persistence diagrams under $W_1$, its
  diagram embedding `ofFamily`, and its descended off-diagonal multiset invariant.

## Main results

- `AlgebraicTopology.wasserstein1DiagramDist_self`,
  `AlgebraicTopology.wasserstein1DiagramDist_comm`,
  `AlgebraicTopology.wasserstein1DiagramDist_triangle`,
  `AlgebraicTopology.wasserstein1DiagramDist_comp_equiv`,
  `AlgebraicTopology.wasserstein1DiagramDist_sumElim_diagonal_right`,
  `AlgebraicTopology.wasserstein1DiagramDist_eq_zero_iff_offDiagMultiset_eq`: pseudometric laws,
  reindexing and diagonal-padding invariance, and off-diagonal multiset characterization of
  $W_1(D_1, D_2) = 0$.
- `AlgebraicTopology.planarBottleneckDist_le_two_mul_wasserstein1DiagramDist`: comparison bound
  $d_B(D_1, D_2) \le 2\,W_1(D_1, D_2)$.
- `AlgebraicTopology.Wasserstein1DiagramSpace.lipschitzWith_ofFamily`,
  `AlgebraicTopology.Wasserstein1DiagramSpace.offDiagMultiset_injective`,
  `AlgebraicTopology.Wasserstein1DiagramSpace.instSecondCountableTopology`,
  `AlgebraicTopology.Wasserstein1DiagramSpace.instMeasurableSpace`,
  `AlgebraicTopology.Wasserstein1DiagramSpace.instBorelSpace`,
  `AlgebraicTopology.Wasserstein1DiagramSpace.exists_bottleneck_lt_wasserstein1`: Lipschitz
  continuity of `ofFamily`, injectivity of `offDiagMultiset`, second countability, Borel
  measurability, and separation between $d_B$ and $W_1$.

## References

- Herbert Edelsbrunner and John Harer, *Computational Topology: An Introduction*, American
  Mathematical Society, 2010, p. 202.
- Yuriy Mileyko, Sayan Mukherjee, and John Harer, *Probability measures on the space of
  persistence diagrams*, Inverse Problems 27 (2011), no. 12, 124007,
  `doi:10.1088/0266-5611/27/12/124007`.
- Vincent Divol and Théo Lacour, *Understanding the topology and the geometry of the space of
  persistence diagrams via optimal partial transport*, Journal of Applied and Computational Topology
  4 (2020), 1–53, `doi:10.1007/s41468-020-00061-z`, `arXiv:1901.03048`.
* Alejandro Cholaquidis, Emilien Joly, Leonardo Moreno, *GROS: A General Robust Aggregation
  Strategy*, arXiv:2402.15442 (2024) (source licensed under CC BY 4.0).

## Tags

persistence diagram, Wasserstein distance, bottleneck distance, metric space, Borel space
-/

public section

open TopologicalSpace MeasureTheory

namespace AlgebraicTopology

section Helpers

private lemma pequiv_trans_eq_none_of_fst {α β γ : Type*} (m₁₂ : α ≃. β) (m₂₃ : β ≃. γ)
    {i : α} (h : m₁₂ i = none) : (m₁₂.trans m₂₃) i = none := by
  rcases ht : (m₁₂.trans m₂₃) i with _ | k
  · rfl
  · obtain ⟨j, hj, _⟩ := (PEquiv.trans_eq_some m₁₂ m₂₃ i k).mp ht
    rw [h] at hj
    cases hj

private lemma pequiv_trans_eq_none_of_snd {α β γ : Type*} (m₁₂ : α ≃. β) (m₂₃ : β ≃. γ)
    {i : α} {j : β} (h₁ : m₁₂ i = some j) (h₂ : m₂₃ j = none) :
    (m₁₂.trans m₂₃) i = none := by
  rcases ht : (m₁₂.trans m₂₃) i with _ | k
  · rfl
  · obtain ⟨j', hj', hjk⟩ := (PEquiv.trans_eq_some m₁₂ m₂₃ i k).mp ht
    rw [h₁] at hj'
    cases hj'
    rw [h₂] at hjk
    cases hjk

private lemma sum_eq_sum_filter_isSome {α β : Type*} [Fintype α] (p : α → Option β) (f : α → ℝ)
    (hf : ∀ a : α, p a = none → f a = 0) :
    ∑ a : α, f a = ∑ a ∈ Finset.univ.filter (fun a : α ↦ (p a).isSome), f a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α ↦ (p a).isSome)]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a : α ↦ ¬(p a).isSome), f a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ hf a ?_
    rcases hpa : p a with _ | b
    · rfl
    · exact absurd (by simp [hpa]) (Finset.mem_filter.mp ha).2
  linarith

private lemma sum_pequiv_matched {α β : Type*} [Fintype α] [Fintype β] (m : α ≃. β)
    (f : α → ℝ) (g : β → ℝ)
    (hf_none : ∀ a : α, m a = none → f a = 0)
    (hg_none : ∀ b : β, m.symm b = none → g b = 0)
    (hfg : ∀ a : α, ∀ b : β, m a = some b → f a = g b) :
    ∑ a : α, f a = ∑ b : β, g b := by
  classical
  rw [sum_eq_sum_filter_isSome m f hf_none, sum_eq_sum_filter_isSome m.symm g hg_none]
  refine Finset.sum_bij
    (fun (a : α) (ha : a ∈ Finset.univ.filter fun a : α ↦ (m a).isSome) ↦
      Option.get (m a) (Finset.mem_filter.mp ha).2)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      m.isSome_symm_get (Finset.mem_filter.mp ha).2⟩)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun b hb ↦ ?_) (fun a ha ↦ ?_)
  · have hs₁ : m a₁ = some (Option.get (m a₁) (Finset.mem_filter.mp ha₁).2) :=
      (Option.some_get _).symm
    have hs₂ : m a₂ = some (Option.get (m a₂) (Finset.mem_filter.mp ha₂).2) :=
      (Option.some_get _).symm
    rw [heq] at hs₁
    exact Option.some.inj (((m.eq_some_iff).mpr hs₁).symm.trans ((m.eq_some_iff).mpr hs₂))
  · have hb_some := (Finset.mem_filter.mp hb).2
    let a : α := Option.get (m.symm b) hb_some
    have hma : m a = some b := (m.eq_some_iff).mp (Option.some_get hb_some).symm
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hma]⟩, ?_⟩
    simp [hma]
  · have ha_some := (Finset.mem_filter.mp ha).2
    let b : β := Option.get (m a) ha_some
    have hma : m a = some b := (Option.some_get ha_some).symm
    exact hfg a b hma

private lemma sum_pequiv_symm_matched_le {α β : Type*} [Fintype α] [Fintype β] (m : α ≃. β)
    (f : β → ℝ) (g : α → ℝ)
    (hf_none : ∀ b : β, m.symm b = none → f b = 0)
    (hg_nonneg : ∀ a : α, 0 ≤ g a)
    (hfg : ∀ a : α, ∀ b : β, m a = some b → f b = g a) :
    ∑ b : β, f b ≤ ∑ a : α, g a := by
  classical
  let S : Finset β := Finset.univ.filter fun b : β ↦ (m.symm b).isSome
  rw [sum_eq_sum_filter_isSome m.symm f hf_none, ← Finset.sum_attach S f]
  let φ : {b // b ∈ S} → α := fun b ↦ Option.get (m.symm b.val) (Finset.mem_filter.mp b.property).2
  have hφ_inj : Function.Injective φ := fun b₁ b₂ heq ↦ by
    have hs₁ : m.symm b₁.val = some (φ b₁) := (Option.some_get _).symm
    have hs₂ : m.symm b₂.val = some (φ b₂) := (Option.some_get _).symm
    rw [heq] at hs₁
    exact Subtype.ext
      (Option.some.inj (((m.eq_some_iff).mp hs₁).symm.trans ((m.eq_some_iff).mp hs₂)))
  calc
    ∑ b ∈ S.attach, f b.val = ∑ b ∈ S.attach, g (φ b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hs : m.symm b.val = some (φ b) := (Option.some_get _).symm
      exact hfg (φ b) b.val ((m.eq_some_iff).mp hs)
    _ = ∑ a ∈ S.attach.image φ, g a := (Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h).symm
    _ ≤ ∑ a : α, g a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun a _ _ ↦ hg_nonneg a

private lemma pequiv_symm_eq_none_of_forall_ne {α β : Type*} (m : α ≃. β) (b : β)
    (h : ∀ a : α, m a ≠ some b) : m.symm b = none := by
  rcases hs : m.symm b with _ | a
  · rfl
  · exact absurd ((m.eq_some_iff).mp hs) (h a)

end Helpers

/-! ### Diagonal-padded $1$-Wasserstein matching cost and distance -/

section Wasserstein1Matching

variable {ι ι₁ ι₂ ι₃ κ κ₁ κ₂ : Type*}

/-- Diagonal-padded $1$-Wasserstein matching cost of a partial equivalence `m : ι₁ ≃. ι₂`
between finite planar diagrams `D₁ : ι₁ → ℝ × ℝ` and `D₂ : ι₂ → ℝ × ℝ`:
$$\sum_{i \in \iota_1} \begin{cases} d_\infty(D_1(i), D_2(j)) & m(i) = \mathrm{some}\,j \\
d_\infty(D_1(i), \pi_\Delta(D_1(i))) & m(i) = \mathrm{none} \end{cases}
+ \sum_{j \in \iota_2} \begin{cases} 0 & m^{-1}(j) = \mathrm{some}\,i \\
d_\infty(D_2(j), \pi_\Delta(D_2(j))) & m^{-1}(j) = \mathrm{none} \end{cases}.$$ -/
@[expose]
noncomputable def wasserstein1MatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) : ℝ :=
  (∑ i : ι₁, match m i with
    | some j => dist (D₁ i) (D₂ j)
    | none => dist (D₁ i) (diagonalProj (D₁ i))) +
  ∑ j : ι₂, match m.symm j with
    | some _ => 0
    | none => dist (D₂ j) (diagonalProj (D₂ j))

/-- Definitional unfolding of `wasserstein1MatchingCost`. -/
lemma wasserstein1MatchingCost_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    wasserstein1MatchingCost D₁ D₂ m =
      (∑ i : ι₁, match m i with
        | some j => dist (D₁ i) (D₂ j)
        | none => dist (D₁ i) (diagonalProj (D₁ i))) +
      ∑ j : ι₂, match m.symm j with
        | some _ => 0
        | none => dist (D₂ j) (diagonalProj (D₂ j)) := rfl

/-- Nonnegativity of `wasserstein1MatchingCost`. -/
lemma wasserstein1MatchingCost_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    0 ≤ wasserstein1MatchingCost D₁ D₂ m := by
  rw [wasserstein1MatchingCost_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
  · cases m i <;> exact dist_nonneg
  · cases m.symm j
    · exact dist_nonneg
    · exact le_rfl

/-- On empty index types, `wasserstein1MatchingCost` vanishes. -/
@[simp, grind =]
lemma wasserstein1MatchingCost_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    wasserstein1MatchingCost D₁ D₂ m = 0 := by
  simp [wasserstein1MatchingCost_def]

/-- Cost of the empty partial equivalence `⊥`: sum of diagonal distances of all points in `D₁` and
`D₂`. -/
lemma wasserstein1MatchingCost_bot [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    wasserstein1MatchingCost D₁ D₂ ⊥ =
      (∑ i : ι₁, dist (D₁ i) (diagonalProj (D₁ i))) +
        ∑ j : ι₂, dist (D₂ j) (diagonalProj (D₂ j)) := by
  simp [wasserstein1MatchingCost_def]

private lemma left_some_dist_le_wasserstein1MatchingCost [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {m : ι₁ ≃. ι₂} {i : ι₁} {j : ι₂} (hm : m i = some j) :
    dist (D₁ i) (D₂ j) ≤ wasserstein1MatchingCost D₁ D₂ m := by
  rw [wasserstein1MatchingCost_def]
  have h1 : dist (D₁ i) (D₂ j) ≤
      ∑ i' : ι₁, match m i' with
        | some j' => dist (D₁ i') (D₂ j')
        | none => dist (D₁ i') (diagonalProj (D₁ i')) := by
    have hsingle := Finset.single_le_sum
      (f := fun i' : ι₁ ↦ match m i' with
        | some j' => dist (D₁ i') (D₂ j')
        | none => dist (D₁ i') (diagonalProj (D₁ i')))
      (fun i' _ ↦ by cases m i' <;> exact dist_nonneg) (Finset.mem_univ i)
    simpa [hm] using hsingle
  have h2 : 0 ≤ ∑ j' : ι₂, match m.symm j' with
      | some _ => 0
      | none => dist (D₂ j') (diagonalProj (D₂ j')) :=
    Finset.sum_nonneg fun j' _ ↦ by cases m.symm j' <;> simp [dist_nonneg]
  linarith

private lemma left_none_dist_le_wasserstein1MatchingCost [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {m : ι₁ ≃. ι₂} {i : ι₁} (hm : m i = none) :
    dist (D₁ i) (diagonalProj (D₁ i)) ≤ wasserstein1MatchingCost D₁ D₂ m := by
  rw [wasserstein1MatchingCost_def]
  have h1 : dist (D₁ i) (diagonalProj (D₁ i)) ≤
      ∑ i' : ι₁, match m i' with
        | some j' => dist (D₁ i') (D₂ j')
        | none => dist (D₁ i') (diagonalProj (D₁ i')) := by
    have hsingle := Finset.single_le_sum
      (f := fun i' : ι₁ ↦ match m i' with
        | some j' => dist (D₁ i') (D₂ j')
        | none => dist (D₁ i') (diagonalProj (D₁ i')))
      (fun i' _ ↦ by cases m i' <;> exact dist_nonneg) (Finset.mem_univ i)
    simpa [hm] using hsingle
  have h2 : 0 ≤ ∑ j' : ι₂, match m.symm j' with
      | some _ => 0
      | none => dist (D₂ j') (diagonalProj (D₂ j')) :=
    Finset.sum_nonneg fun j' _ ↦ by cases m.symm j' <;> simp [dist_nonneg]
  linarith

private lemma right_none_dist_le_wasserstein1MatchingCost [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {m : ι₁ ≃. ι₂} {j : ι₂} (hm : m.symm j = none) :
    dist (D₂ j) (diagonalProj (D₂ j)) ≤ wasserstein1MatchingCost D₁ D₂ m := by
  rw [wasserstein1MatchingCost_def]
  have h1 : 0 ≤ ∑ i' : ι₁, match m i' with
      | some j' => dist (D₁ i') (D₂ j')
      | none => dist (D₁ i') (diagonalProj (D₁ i')) :=
    Finset.sum_nonneg fun i' _ ↦ by cases m i' <;> exact dist_nonneg
  have h2 : dist (D₂ j) (diagonalProj (D₂ j)) ≤
      ∑ j' : ι₂, match m.symm j' with
        | some _ => 0
        | none => dist (D₂ j') (diagonalProj (D₂ j')) := by
    have hsingle := Finset.single_le_sum
      (f := fun j' : ι₂ ↦ match m.symm j' with
        | some _ => 0
        | none => dist (D₂ j') (diagonalProj (D₂ j')))
      (fun j' _ ↦ by cases m.symm j' <;> simp [dist_nonneg]) (Finset.mem_univ j)
    simpa [hm] using hsingle
  linarith

/-- Symmetry of `wasserstein1MatchingCost` under `PEquiv.symm`. -/
lemma wasserstein1MatchingCost_symm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    wasserstein1MatchingCost D₂ D₁ m.symm = wasserstein1MatchingCost D₁ D₂ m := by
  let L₁ : ℝ := ∑ i : ι₁, match m i with
    | some j => dist (D₁ i) (D₂ j)
    | none => 0
  let U₁ : ℝ := ∑ i : ι₁, match m i with
    | some _ => 0
    | none => dist (D₁ i) (diagonalProj (D₁ i))
  let R₂ : ℝ := ∑ j : ι₂, match m.symm j with
    | some i => dist (D₂ j) (D₁ i)
    | none => 0
  let U₂ : ℝ := ∑ j : ι₂, match m.symm j with
    | some _ => 0
    | none => dist (D₂ j) (diagonalProj (D₂ j))
  have hsplit₁ :
      (∑ i : ι₁, match m i with
        | some j => dist (D₁ i) (D₂ j)
        | none => dist (D₁ i) (diagonalProj (D₁ i))) = L₁ + U₁ := by
    dsimp only [L₁, U₁]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases m i <;> simp
  have hsplit₂ :
      (∑ j : ι₂, match m.symm j with
        | some i => dist (D₂ j) (D₁ i)
        | none => dist (D₂ j) (diagonalProj (D₂ j))) = R₂ + U₂ := by
    dsimp only [R₂, U₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases m.symm j <;> simp
  have hLR : L₁ = R₂ := by
    refine sum_pequiv_matched m _ _ (fun i hi ↦ by simp [hi]) (fun j hj ↦ by simp [hj])
      fun i j hij ↦ ?_
    have hji : m.symm j = some i := (m.eq_some_iff).mpr hij
    simp [hij, hji, dist_comm]
  rw [wasserstein1MatchingCost_def, wasserstein1MatchingCost_def, PEquiv.symm_symm,
    hsplit₁, hsplit₂]
  change (R₂ + U₂) + U₁ = (L₁ + U₁) + U₂
  rw [hLR]
  ring

private lemma wasserstein1MatchingCost_trans_le [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (D₃ : ι₃ → ℝ × ℝ)
    (m₁₂ : ι₁ ≃. ι₂) (m₂₃ : ι₂ ≃. ι₃) :
    wasserstein1MatchingCost D₁ D₃ (m₁₂.trans m₂₃) ≤
      wasserstein1MatchingCost D₁ D₂ m₁₂ + wasserstein1MatchingCost D₂ D₃ m₂₃ := by
  -- Step 1: Bound the `ι₁`-indexed sum by splitting `m₁₂`-matched `j` costs into `c₁`.
  let a₁ : ι₁ → ℝ := fun i ↦ match (m₁₂.trans m₂₃) i with
    | some k => dist (D₁ i) (D₃ k)
    | none => dist (D₁ i) (diagonalProj (D₁ i))
  let b₁ : ι₁ → ℝ := fun i ↦ match m₁₂ i with
    | some j => dist (D₁ i) (D₂ j)
    | none => dist (D₁ i) (diagonalProj (D₁ i))
  let c₁ : ι₁ → ℝ := fun i ↦ match m₁₂ i with
    | some j => match m₂₃ j with
      | some k => dist (D₂ j) (D₃ k)
      | none => dist (D₂ j) (diagonalProj (D₂ j))
    | none => 0
  have ha₁_le : ∀ i : ι₁, a₁ i ≤ b₁ i + c₁ i := fun i ↦ by
    dsimp only [a₁, b₁, c₁]
    rcases h₁₂ : m₁₂ i with _ | j
    · rw [pequiv_trans_eq_none_of_fst m₁₂ m₂₃ h₁₂]
      simp
    · rcases h₂₃ : m₂₃ j with _ | k
      · rw [pequiv_trans_eq_none_of_snd m₁₂ m₂₃ h₁₂ h₂₃]
        simp only [h₂₃]
        have hdiag :=
          dist_diagonalProj_le_of_mem_diagonal (D₁ i) (diagonalProj_mem_diagonal (D₂ j))
        have htri := dist_triangle (D₁ i) (D₂ j) (diagonalProj (D₂ j))
        linarith
      · have hsome : (m₁₂.trans m₂₃) i = some k :=
          (PEquiv.trans_eq_some m₁₂ m₂₃ i k).mpr ⟨j, h₁₂, h₂₃⟩
        simp only [hsome, h₂₃]
        exact dist_triangle (D₁ i) (D₂ j) (D₃ k)
  -- Step 2: Bound the `ι₃`-indexed unmatched sum by `r₃ + s₃` and push `s₃` into `w₂` on `ι₂`.
  let e₂ : ι₂ → ℝ := fun j ↦ match m₂₃ j with
    | some k => dist (D₂ j) (D₃ k)
    | none => dist (D₂ j) (diagonalProj (D₂ j))
  let u₂ : ι₂ → ℝ := fun j ↦ match m₁₂.symm j with
    | some _ => 0
    | none => dist (D₂ j) (diagonalProj (D₂ j))
  let a₃ : ι₃ → ℝ := fun k ↦ match (m₁₂.trans m₂₃).symm k with
    | some _ => 0
    | none => dist (D₃ k) (diagonalProj (D₃ k))
  let r₃ : ι₃ → ℝ := fun k ↦ match m₂₃.symm k with
    | some _ => 0
    | none => dist (D₃ k) (diagonalProj (D₃ k))
  let s₃ : ι₃ → ℝ := fun k ↦ match m₂₃.symm k with
    | some j => match m₁₂.symm j with
      | some _ => 0
      | none => dist (D₃ k) (diagonalProj (D₃ k))
    | none => 0
  have ha₃_le : ∀ k : ι₃, a₃ k ≤ r₃ k + s₃ k := fun k ↦ by
    dsimp only [a₃, r₃, s₃]
    rw [PEquiv.symm_trans_rev]
    rcases h₂₃ : m₂₃.symm k with _ | j
    · rw [pequiv_trans_eq_none_of_fst m₂₃.symm m₁₂.symm h₂₃]
      simp
    · rcases h₁₂ : m₁₂.symm j with _ | i
      · rw [pequiv_trans_eq_none_of_snd m₂₃.symm m₁₂.symm h₂₃ h₁₂]
        simp [h₁₂]
      · have hsome : (m₂₃.symm.trans m₁₂.symm) k = some i :=
          (PEquiv.trans_eq_some m₂₃.symm m₁₂.symm k i).mpr ⟨j, h₂₃, h₁₂⟩
        simp [hsome, h₁₂]
  let w₂ : ι₂ → ℝ := fun j ↦ match m₁₂.symm j with
    | some _ => 0
    | none => match m₂₃ j with
      | some k => dist (D₃ k) (diagonalProj (D₃ k))
      | none => 0
  have hs₃_le_w₂ : ∑ k : ι₃, s₃ k ≤ ∑ j : ι₂, w₂ j := by
    refine sum_pequiv_symm_matched_le m₂₃ s₃ w₂ (fun k hk ↦ by simp [s₃, hk]) (fun j ↦ ?_)
      fun j k hjk ↦ ?_
    · dsimp only [w₂]
      cases m₁₂.symm j with
      | some _ => exact le_rfl
      | none => cases m₂₃ j <;> simp [dist_nonneg]
    · have hkj : m₂₃.symm k = some j := (m₂₃.eq_some_iff).mpr hjk
      dsimp only [s₃, w₂]
      rw [hkj, hjk]
  -- Step 3: Reindex `c₁` onto `ι₂` and combine `e₂`, `w₂`, `u₂` pointwise on `ι₂`.
  have hc₁_eq_m : ∑ i : ι₁, c₁ i =
      ∑ j : ι₂, (match m₁₂.symm j with | some _ => e₂ j | none => 0) := by
    refine sum_pequiv_matched m₁₂ c₁ _ (fun i hi ↦ by simp [c₁, hi])
      (fun j hj ↦ by simp [hj]) fun i j hij ↦ ?_
    have hji : m₁₂.symm j = some i := (m₁₂.eq_some_iff).mpr hij
    dsimp only [c₁, e₂]
    rw [hij, hji]
  have hcomb_j : ∀ j : ι₂,
      (match m₁₂.symm j with | some _ => e₂ j | none => 0) + w₂ j ≤ u₂ j + e₂ j := fun j ↦ by
    dsimp only [w₂, u₂, e₂]
    cases m₁₂.symm j with
    | none =>
      rcases m₂₃ j with _ | k
      · simp [dist_nonneg]
      · simp only [zero_add]
        have hdiag :=
          dist_diagonalProj_le_of_mem_diagonal (D₃ k) (diagonalProj_mem_diagonal (D₂ j))
        have htri := dist_triangle (D₃ k) (D₂ j) (diagonalProj (D₂ j))
        have hkj : dist (D₃ k) (D₂ j) = dist (D₂ j) (D₃ k) := dist_comm _ _
        linarith
    | some _ => simp
  have hmid_le : (∑ i : ι₁, c₁ i) + ∑ k : ι₃, s₃ k ≤ (∑ j : ι₂, u₂ j) + ∑ j : ι₂, e₂ j := by
    calc
      (∑ i : ι₁, c₁ i) + ∑ k : ι₃, s₃ k
          ≤ (∑ j : ι₂, match m₁₂.symm j with | some _ => e₂ j | none => 0) + ∑ j : ι₂, w₂ j := by
            rw [hc₁_eq_m]; exact add_le_add le_rfl hs₃_le_w₂
      _ = ∑ j : ι₂, ((match m₁₂.symm j with | some _ => e₂ j | none => 0) + w₂ j) :=
            (Finset.sum_add_distrib).symm
      _ ≤ ∑ j : ι₂, (u₂ j + e₂ j) := Finset.sum_le_sum fun j _ ↦ hcomb_j j
      _ = (∑ j : ι₂, u₂ j) + ∑ j : ι₂, e₂ j := Finset.sum_add_distrib
  rw [wasserstein1MatchingCost_def, wasserstein1MatchingCost_def, wasserstein1MatchingCost_def]
  change (∑ i : ι₁, a₁ i) + ∑ k : ι₃, a₃ k ≤
    ((∑ i : ι₁, b₁ i) + ∑ j : ι₂, u₂ j) + ((∑ j : ι₂, e₂ j) + ∑ k : ι₃, r₃ k)
  have hsum1 : ∑ i : ι₁, a₁ i ≤ (∑ i : ι₁, b₁ i) + ∑ i : ι₁, c₁ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ ha₁_le i
  have hsum3 : ∑ k : ι₃, a₃ k ≤ (∑ k : ι₃, r₃ k) + ∑ k : ι₃, s₃ k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ ha₃_le k
  linarith

/-- Diagonal-padded $1$-Wasserstein distance
$W_1(D_1, D_2) = \min_{m : \iota_1 \simeq. \iota_2} \mathrm{cost}_{W_1}(m; D_1, D_2)$
between finite planar persistence diagrams `D₁ : ι₁ → ℝ × ℝ` and `D₂ : ι₂ → ℝ × ℝ`
(Edelsbrunner and Harer, *Computational Topology*, p. 202). -/
@[expose]
noncomputable def wasserstein1DiagramDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (wasserstein1MatchingCost D₁ D₂)

/-- Definitional unfolding of `wasserstein1DiagramDist`. -/
lemma wasserstein1DiagramDist_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    wasserstein1DiagramDist D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (wasserstein1MatchingCost D₁ D₂) := rfl

/-- Attainment of `wasserstein1DiagramDist` by an optimal partial equivalence `m : ι₁ ≃. ι₂`. -/
theorem exists_pequiv_wasserstein1MatchingCost_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∃ m : ι₁ ≃. ι₂, wasserstein1MatchingCost D₁ D₂ m = wasserstein1DiagramDist D₁ D₂ := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (wasserstein1MatchingCost D₁ D₂)
  exact ⟨m, hm.symm⟩

/-- Every partial equivalence has $W_1$ matching cost at least `wasserstein1DiagramDist`. -/
lemma wasserstein1DiagramDist_le_wasserstein1MatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    wasserstein1DiagramDist D₁ D₂ ≤ wasserstein1MatchingCost D₁ D₂ m :=
  Finset.inf'_le (wasserstein1MatchingCost D₁ D₂) (Finset.mem_univ m)

/-- Existential upper-bound characterization of `wasserstein1DiagramDist D₁ D₂ ≤ δ`. -/
@[grind =]
lemma wasserstein1DiagramDist_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    wasserstein1DiagramDist D₁ D₂ ≤ δ ↔
      ∃ m : ι₁ ≃. ι₂, wasserstein1MatchingCost D₁ D₂ m ≤ δ := by
  rw [wasserstein1DiagramDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm⟩⟩

/-- Universal lower-bound characterization of `δ ≤ wasserstein1DiagramDist D₁ D₂`. -/
@[grind =]
lemma le_wasserstein1DiagramDist_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    δ ≤ wasserstein1DiagramDist D₁ D₂ ↔
      ∀ m : ι₁ ≃. ι₂, δ ≤ wasserstein1MatchingCost D₁ D₂ m := by
  rw [wasserstein1DiagramDist_def, Finset.le_inf'_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩

/-- Nonnegativity of `wasserstein1DiagramDist`. -/
theorem wasserstein1DiagramDist_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : 0 ≤ wasserstein1DiagramDist D₁ D₂ :=
  (le_wasserstein1DiagramDist_iff D₁ D₂ 0).mpr (wasserstein1MatchingCost_nonneg D₁ D₂)

/-- Reflexivity of `wasserstein1DiagramDist`: $W_1(D, D) = 0$. -/
@[simp, grind =]
theorem wasserstein1DiagramDist_self [Fintype ι] (D : ι → ℝ × ℝ) :
    wasserstein1DiagramDist D D = 0 := by
  refine le_antisymm ?_ (wasserstein1DiagramDist_nonneg D D)
  refine (wasserstein1DiagramDist_le_wasserstein1MatchingCost D D (PEquiv.refl ι)).trans_eq ?_
  simp [wasserstein1MatchingCost_def]

/-- Symmetry of `wasserstein1DiagramDist` across arbitrary finite index types. -/
theorem wasserstein1DiagramDist_comm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    wasserstein1DiagramDist D₁ D₂ = wasserstein1DiagramDist D₂ D₁ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_wasserstein1MatchingCost_eq D₂ D₁
    rw [← hm, ← wasserstein1MatchingCost_symm]
    exact wasserstein1DiagramDist_le_wasserstein1MatchingCost D₁ D₂ m.symm
  · obtain ⟨m, hm⟩ := exists_pequiv_wasserstein1MatchingCost_eq D₁ D₂
    rw [← hm, ← wasserstein1MatchingCost_symm]
    exact wasserstein1DiagramDist_le_wasserstein1MatchingCost D₂ D₁ m.symm

/-- Triangle inequality for `wasserstein1DiagramDist` across finite index types
$\iota_1, \iota_2, \iota_3$. -/
theorem wasserstein1DiagramDist_triangle [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (D₃ : ι₃ → ℝ × ℝ) :
    wasserstein1DiagramDist D₁ D₃ ≤
      wasserstein1DiagramDist D₁ D₂ + wasserstein1DiagramDist D₂ D₃ := by
  obtain ⟨m₁₂, hm₁₂⟩ := exists_pequiv_wasserstein1MatchingCost_eq D₁ D₂
  obtain ⟨m₂₃, hm₂₃⟩ := exists_pequiv_wasserstein1MatchingCost_eq D₂ D₃
  rw [← hm₁₂, ← hm₂₃]
  exact (wasserstein1DiagramDist_le_wasserstein1MatchingCost D₁ D₃ (m₁₂.trans m₂₃)).trans
    (wasserstein1MatchingCost_trans_le D₁ D₂ D₃ m₁₂ m₂₃)

private lemma wasserstein1DiagramDist_comp_equiv_le [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    wasserstein1DiagramDist (D₁ ∘ e₁) (D₂ ∘ e₂) ≤ wasserstein1DiagramDist D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_wasserstein1MatchingCost_eq D₁ D₂
  rw [← hm]
  let m' : κ₁ ≃. κ₂ :=
    { toFun := fun k₁ ↦ (m (e₁ k₁)).map e₂.symm
      invFun := fun k₂ ↦ (m.symm (e₂ k₂)).map e₁.symm
      inv := fun k₁ k₂ ↦ by
        rcases h : m (e₁ k₁) with _ | i₂
        · simp only [Option.map_none, reduceCtorEq, iff_false]
          intro hs
          rcases hs' : m.symm (e₂ k₂) with _ | i₁
          · simp [hs'] at hs
          · simp only [hs', Option.map_some, Option.some.injEq] at hs
            have hi₁ : i₁ = e₁ k₁ := (Equiv.symm_apply_eq e₁).mp hs
            subst hi₁
            have hmi : m (e₁ k₁) = some (e₂ k₂) := (m.eq_some_iff).mp hs'
            rw [h] at hmi
            cases hmi
        · simp only [Option.map_some, Option.some.injEq]
          constructor
          · intro hs
            rcases hs' : m.symm (e₂ k₂) with _ | i₁
            · simp [hs'] at hs
            · simp only [hs', Option.map_some, Option.some.injEq] at hs
              have hi₁ : i₁ = e₁ k₁ := (Equiv.symm_apply_eq e₁).mp hs
              subst hi₁
              have hmi : m (e₁ k₁) = some (e₂ k₂) := (m.eq_some_iff).mp hs'
              rw [h] at hmi
              injection hmi with hi₂
              rw [hi₂, Equiv.symm_apply_apply]
          · intro hk
            have hi₂ : i₂ = e₂ k₂ := (Equiv.symm_apply_eq e₂).mp hk
            subst hi₂
            have hsymm : m.symm (e₂ k₂) = some (e₁ k₁) := (m.eq_some_iff).mpr h
            simp [hsymm] }
  refine (wasserstein1DiagramDist_le_wasserstein1MatchingCost (D₁ ∘ e₁) (D₂ ∘ e₂) m').trans_eq ?_
  rw [wasserstein1MatchingCost_def, wasserstein1MatchingCost_def]
  congr 1
  · rw [← e₁.sum_comp]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    change (match (m (e₁ k₁)).map e₂.symm with
      | some j => dist (D₁ (e₁ k₁)) (D₂ (e₂ j))
      | none => dist (D₁ (e₁ k₁)) (diagonalProj (D₁ (e₁ k₁)))) = _
    cases m (e₁ k₁) <;> simp [Equiv.apply_symm_apply]
  · rw [← e₂.sum_comp]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    change (match (m.symm (e₂ k₂)).map e₁.symm with
      | some _ => 0
      | none => dist (D₂ (e₂ k₂)) (diagonalProj (D₂ (e₂ k₂)))) = _
    cases m.symm (e₂ k₂) <;> simp

/-- Bijective reindexing invariance of `wasserstein1DiagramDist` along
$e_1 : \kappa_1 \simeq \iota_1$ and $e_2 : \kappa_2 \simeq \iota_2$. -/
theorem wasserstein1DiagramDist_comp_equiv [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    wasserstein1DiagramDist (D₁ ∘ e₁) (D₂ ∘ e₂) = wasserstein1DiagramDist D₁ D₂ := by
  refine le_antisymm (wasserstein1DiagramDist_comp_equiv_le D₁ D₂ e₁ e₂) ?_
  have heq₁ : (D₁ ∘ e₁) ∘ e₁.symm = D₁ := funext fun _ ↦ by simp
  have heq₂ : (D₂ ∘ e₂) ∘ e₂.symm = D₂ := funext fun _ ↦ by simp
  simpa [heq₁, heq₂] using
    wasserstein1DiagramDist_comp_equiv_le (D₁ ∘ e₁) (D₂ ∘ e₂) e₁.symm e₂.symm

/-- Left reindexing invariance of `wasserstein1DiagramDist`. -/
theorem wasserstein1DiagramDist_comp_equiv_left [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) :
    wasserstein1DiagramDist (D₁ ∘ e₁) D₂ = wasserstein1DiagramDist D₁ D₂ :=
  wasserstein1DiagramDist_comp_equiv D₁ D₂ e₁ (Equiv.refl ι₂)

/-- Right reindexing invariance of `wasserstein1DiagramDist`. -/
theorem wasserstein1DiagramDist_comp_equiv_right [Fintype ι₁] [Fintype ι₂] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₂ : κ₂ ≃ ι₂) :
    wasserstein1DiagramDist D₁ (D₂ ∘ e₂) = wasserstein1DiagramDist D₁ D₂ :=
  wasserstein1DiagramDist_comp_equiv D₁ D₂ (Equiv.refl ι₁) e₂

/-- Right diagonal disjoint-union invariance: $W_1(D_1, D_2 \sqcup \Delta_K) = W_1(D_1, D_2)$
whenever every $\Delta_K(k)$ lies on `Set.diagonal ℝ`. -/
theorem wasserstein1DiagramDist_sumElim_diagonal_right [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) {ΔK : κ → ℝ × ℝ}
    (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    wasserstein1DiagramDist D₁ (Sum.elim D₂ ΔK) = wasserstein1DiagramDist D₁ D₂ := by
  apply le_antisymm
  -- Step 1: Extend an optimal `(D₁, D₂)` matching to `ι₂ ⊕ κ` by leaving `κ` unmatched.
  · obtain ⟨m, hm⟩ := exists_pequiv_wasserstein1MatchingCost_eq D₁ D₂
    rw [← hm]
    let m' : ι₁ ≃. (ι₂ ⊕ κ) :=
      { toFun := fun i ↦ (m i).map Sum.inl
        invFun := Sum.elim m.symm fun _ ↦ none
        inv := fun i x ↦ by
          rcases x with j | k
          · rcases h : m i with _ | j' <;> simp [h, m.eq_some_iff]
          · cases m i <;> simp }
    refine (wasserstein1DiagramDist_le_wasserstein1MatchingCost D₁ (Sum.elim D₂ ΔK) m').trans_eq ?_
    rw [wasserstein1MatchingCost_def, wasserstein1MatchingCost_def, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm'_eq : m' i = (m i).map Sum.inl := rfl
      rw [hm'_eq]
      cases m i <;> simp
    · have hzero : ∑ k : κ, dist (ΔK k) (diagonalProj (ΔK k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [diagonalProj_eq_self_of_mem_diagonal (hΔ k), dist_self]
      change (∑ j : ι₂, match m.symm j with
          | some _ => 0 | none => dist (D₂ j) (diagonalProj (D₂ j))) +
        (∑ k : κ, dist (ΔK k) (diagonalProj (ΔK k))) = _
      rw [hzero, add_zero]
  -- Step 2: Restrict an optimal `(D₁, D₂ ⊕ ΔK)` matching to `ι₂`, projecting `κ`-pairs to `Δ`.
  · obtain ⟨m', hm'⟩ := exists_pequiv_wasserstein1MatchingCost_eq D₁ (Sum.elim D₂ ΔK)
    rw [← hm']
    let m : ι₁ ≃. ι₂ :=
      { toFun := fun i ↦ match m' i with
          | some (Sum.inl j) => some j
          | _ => none
        invFun := fun j ↦ m'.symm (Sum.inl j)
        inv := fun i j ↦ by
          rw [m'.eq_some_iff]
          rcases m' i with _ | (j' | k) <;> simp }
    refine (wasserstein1DiagramDist_le_wasserstein1MatchingCost D₁ D₂ m).trans ?_
    rw [wasserstein1MatchingCost_def, wasserstein1MatchingCost_def, Fintype.sum_sum_type]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · rcases h : m' i with _ | (j | k)
      · have hmi : m i = none := by simp [m, h]
        simp [hmi]
      · have hmi : m i = some j := by simp [m, h]
        simp [hmi]
      · have hmi : m i = none := by simp [m, h]
        simp only [hmi]
        exact dist_diagonalProj_le_of_mem_diagonal (D₁ i) (hΔ k)
    · refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ ↦ ?_)
        (Finset.sum_nonneg fun k _ ↦ by cases m'.symm (Sum.inr k) <;> simp [dist_nonneg])
      have hms : m.symm j = m'.symm (Sum.inl j) := rfl
      rw [hms]
      cases m'.symm (Sum.inl j) <;> rfl

/-- Left diagonal disjoint-union invariance: $W_1(\Delta_K \sqcup D_1, D_2) = W_1(D_1, D_2)$. -/
theorem wasserstein1DiagramDist_sumElim_diagonal_left [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) {ΔK : κ → ℝ × ℝ}
    (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    wasserstein1DiagramDist (Sum.elim ΔK D₁) D₂ = wasserstein1DiagramDist D₁ D₂ := by
  have hswap : Sum.elim ΔK D₁ = Sum.elim D₁ ΔK ∘ Equiv.sumComm κ ι₁ :=
    funext fun x ↦ by rcases x with k | i <;> rfl
  rw [hswap, wasserstein1DiagramDist_comp_equiv_left, wasserstein1DiagramDist_comm,
    wasserstein1DiagramDist_sumElim_diagonal_right D₂ D₁ hΔ, wasserstein1DiagramDist_comm]

/-- Comparison between planar $\ell_1$ bottleneck distance and $1$-Wasserstein distance:
$d_B(D_1, D_2) \le 2\,W_1(D_1, D_2)$. -/
theorem planarBottleneckDist_le_two_mul_wasserstein1DiagramDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist D₁ D₂ ≤ 2 * wasserstein1DiagramDist D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_wasserstein1MatchingCost_eq D₁ D₂
  rw [← hm]
  refine (planarBottleneckDist_le_planarMatchingCost D₁ D₂ m).trans ?_
  refine planarMatchingCost_le_of_bounds
    (mul_nonneg zero_le_two (wasserstein1MatchingCost_nonneg D₁ D₂ m))
    (fun i j hij ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · exact (planarL1Dist_le_two_mul_dist (D₁ i) (D₂ j)).trans
      (mul_le_mul_of_nonneg_left (left_some_dist_le_wasserstein1MatchingCost hij) zero_le_two)
  · rw [planarDiagL1Dist_eq_two_mul_dist_diagonalProj]
    exact mul_le_mul_of_nonneg_left (left_none_dist_le_wasserstein1MatchingCost hi) zero_le_two
  · rw [planarDiagL1Dist_eq_two_mul_dist_diagonalProj]
    exact mul_le_mul_of_nonneg_left (right_none_dist_le_wasserstein1MatchingCost hj) zero_le_two

/-- Zero-distance characterization: $W_1(D_1, D_2) = 0$ if and only if $D_1$ and $D_2$ have the
same off-diagonal multiset $\mathrm{OffDiag}(D_1) = \mathrm{OffDiag}(D_2)$. -/
theorem wasserstein1DiagramDist_eq_zero_iff_offDiagMultiset_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    wasserstein1DiagramDist D₁ D₂ = 0 ↔ offDiagMultiset D₁ = offDiagMultiset D₂ := by
  constructor
  · intro h0
    have hb0 : planarBottleneckDist D₁ D₂ = 0 :=
      le_antisymm ((planarBottleneckDist_le_two_mul_wasserstein1DiagramDist D₁ D₂).trans
        (by rw [h0]; norm_num)) (planarBottleneckDist_nonneg D₁ D₂)
    exact (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq D₁ D₂).mp hb0
  · intro hoff
    have hb0 : planarBottleneckDist D₁ D₂ = 0 :=
      (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq D₁ D₂).mpr hoff
    obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
    rw [hb0] at hm
    refine le_antisymm
      ((wasserstein1DiagramDist_le_wasserstein1MatchingCost D₁ D₂ m).trans ?_)
      (wasserstein1DiagramDist_nonneg D₁ D₂)
    rw [wasserstein1MatchingCost_def]
    have hsum1 :
        (∑ i : ι₁, match m i with
          | some j => dist (D₁ i) (D₂ j)
          | none => dist (D₁ i) (diagonalProj (D₁ i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hmi : m i with _ | j
      · have hL := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i
        rw [hm, planarMatchingLeftCost_of_eq_none _ _ _ hmi,
          planarDiagL1Dist_eq_two_mul_dist_diagonalProj] at hL
        linarith [dist_nonneg (x := D₁ i) (y := diagonalProj (D₁ i))]
      · have hL := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i
        rw [hm, planarMatchingLeftCost_of_eq_some _ _ _ hmi] at hL
        have hd := dist_le_planarL1Dist (D₁ i) (D₂ j)
        linarith [dist_nonneg (x := D₁ i) (y := D₂ j)]
    have hsum2 :
        (∑ j : ι₂, match m.symm j with
          | some _ => 0
          | none => dist (D₂ j) (diagonalProj (D₂ j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases hmj : m.symm j with _ | i
      · have hR := planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m j
        rw [hm, planarMatchingRightCost_of_symm_eq_none _ _ _ hmj,
          planarDiagL1Dist_eq_two_mul_dist_diagonalProj] at hR
        linarith [dist_nonneg (x := D₂ j) (y := diagonalProj (D₂ j))]
      · rfl
    linarith

end Wasserstein1Matching

/-! ### Quotient metric space of finite persistence diagrams under $W_1$ -/

section Wasserstein1Space

variable {ι ι₁ ι₂ κ : Type*}

/-- $1$-Wasserstein zero-distance equivalence relation on `RawPlanarDiagram`. -/
@[expose]
noncomputable def rawWasserstein1Setoid : Setoid RawPlanarDiagram where
  r x y := wasserstein1DiagramDist x.2 y.2 = 0
  iseqv :=
    { refl := fun x ↦ wasserstein1DiagramDist_self x.2
      symm := fun {x y} h ↦ wasserstein1DiagramDist_comm x.2 y.2 ▸ h
      trans := fun {x y z} hxy hyz ↦
        le_antisymm
          ((wasserstein1DiagramDist_triangle x.2 y.2 z.2).trans_eq (by rw [hxy, hyz, zero_add]))
          (wasserstein1DiagramDist_nonneg x.2 z.2) }

/-- Characterization of setoid equivalence on `RawPlanarDiagram` under $W_1$. -/
@[simp, grind =]
lemma rawWasserstein1Setoid_r_iff (x y : RawPlanarDiagram) :
    rawWasserstein1Setoid.r x y ↔ wasserstein1DiagramDist x.2 y.2 = 0 := Iff.rfl

/-- Congruence of `wasserstein1DiagramDist` modulo zero-$W_1$-distance equivalence. -/
lemma wasserstein1DiagramDist_congr_of_eq_zero {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {A₁ : α₁ → ℝ × ℝ} {B₁ : β₁ → ℝ × ℝ} {A₂ : α₂ → ℝ × ℝ} {B₂ : β₂ → ℝ × ℝ}
    (h₁ : wasserstein1DiagramDist A₁ B₁ = 0) (h₂ : wasserstein1DiagramDist A₂ B₂ = 0) :
    wasserstein1DiagramDist A₁ A₂ = wasserstein1DiagramDist B₁ B₂ := by
  apply le_antisymm
  · calc wasserstein1DiagramDist A₁ A₂
        ≤ wasserstein1DiagramDist A₁ B₁ + wasserstein1DiagramDist B₁ A₂ :=
          wasserstein1DiagramDist_triangle A₁ B₁ A₂
      _ ≤ wasserstein1DiagramDist A₁ B₁ +
            (wasserstein1DiagramDist B₁ B₂ + wasserstein1DiagramDist B₂ A₂) :=
          add_le_add_right (wasserstein1DiagramDist_triangle B₁ B₂ A₂) _
      _ = wasserstein1DiagramDist B₁ B₂ := by
          rw [wasserstein1DiagramDist_comm B₂ A₂, h₁, h₂]; ring
  · calc wasserstein1DiagramDist B₁ B₂
        ≤ wasserstein1DiagramDist B₁ A₁ + wasserstein1DiagramDist A₁ B₂ :=
          wasserstein1DiagramDist_triangle B₁ A₁ B₂
      _ ≤ wasserstein1DiagramDist B₁ A₁ +
            (wasserstein1DiagramDist A₁ A₂ + wasserstein1DiagramDist A₂ B₂) :=
          add_le_add_right (wasserstein1DiagramDist_triangle A₁ A₂ B₂) _
      _ = wasserstein1DiagramDist A₁ A₂ := by
          rw [wasserstein1DiagramDist_comm B₁ A₁, h₁, h₂]; ring

/-- Quotient metric space $\mathcal{D}_{W_1}$ of finite planar persistence diagrams modulo zero
$1$-Wasserstein distance (Edelsbrunner and Harer, *Computational Topology*, p. 202). -/
@[expose]
def Wasserstein1DiagramSpace : Type := Quotient rawWasserstein1Setoid

/-- Definitional unfolding of `Wasserstein1DiagramSpace`. -/
lemma wasserstein1DiagramSpace_def :
    Wasserstein1DiagramSpace = Quotient rawWasserstein1Setoid := rfl

namespace Wasserstein1DiagramSpace

/-- Quotient class $[D] \in \mathcal{D}_{W_1}$ of any finite planar diagram
$D : \iota \to \mathbb{R} \times \mathbb{R}$. -/
@[expose]
noncomputable def ofFamily [Fintype ι] (D : ι → ℝ × ℝ) : Wasserstein1DiagramSpace :=
  Quotient.mk rawWasserstein1Setoid
    (⟨Fintype.card ι, D ∘ (Fintype.equivFin ι).symm⟩ : RawPlanarDiagram)

/-- Definitional unfolding of `Wasserstein1DiagramSpace.ofFamily`. -/
lemma ofFamily_def [Fintype ι] (D : ι → ℝ × ℝ) :
    ofFamily D =
      Quotient.mk rawWasserstein1Setoid
        (⟨Fintype.card ι, D ∘ (Fintype.equivFin ι).symm⟩ : RawPlanarDiagram) := rfl

/-- Metric space structure on `Wasserstein1DiagramSpace` with
$\mathrm{dist}([D_1], [D_2]) = W_1(D_1, D_2)$. -/
noncomputable instance instMetricSpace : MetricSpace Wasserstein1DiagramSpace where
  dist := Quotient.lift₂ (fun x y : RawPlanarDiagram ↦ wasserstein1DiagramDist x.2 y.2)
    fun _ _ _ _ hx hy ↦ wasserstein1DiagramDist_congr_of_eq_zero hx hy
  dist_self p := by
    induction p using Quotient.ind
    exact wasserstein1DiagramDist_self _
  dist_comm p q := by
    induction p using Quotient.ind; induction q using Quotient.ind
    exact wasserstein1DiagramDist_comm _ _
  dist_triangle p q r := by
    induction p using Quotient.ind; induction q using Quotient.ind
    induction r using Quotient.ind
    exact wasserstein1DiagramDist_triangle _ _ _
  eq_of_dist_eq_zero {p q} h := by
    induction p using Quotient.ind; induction q using Quotient.ind
    exact Quotient.sound h

/-- Exact distance formula `dist (ofFamily D₁) (ofFamily D₂) = wasserstein1DiagramDist D₁ D₂`. -/
@[simp, grind =]
theorem dist_ofFamily [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    dist (ofFamily D₁) (ofFamily D₂) = wasserstein1DiagramDist D₁ D₂ := by
  change wasserstein1DiagramDist (D₁ ∘ (Fintype.equivFin ι₁).symm)
    (D₂ ∘ (Fintype.equivFin ι₂).symm) = wasserstein1DiagramDist D₁ D₂
  exact wasserstein1DiagramDist_comp_equiv D₁ D₂
    (Fintype.equivFin ι₁).symm (Fintype.equivFin ι₂).symm

/-- Equality criterion in `Wasserstein1DiagramSpace`: `ofFamily D₁ = ofFamily D₂` iff
`wasserstein1DiagramDist D₁ D₂ = 0`. -/
@[simp, grind =]
theorem ofFamily_eq_ofFamily_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ofFamily D₁ = ofFamily D₂ ↔ wasserstein1DiagramDist D₁ D₂ = 0 := by
  rw [← dist_eq_zero, dist_ofFamily]

/-- `Wasserstein1DiagramSpace` is nontrivial: $[\emptyset] \neq [\{(0, 1)\}]$. -/
instance instNontrivial : Nontrivial Wasserstein1DiagramSpace := by
  classical
  refine ⟨ofFamily (isEmptyElim : Fin 0 → ℝ × ℝ), ofFamily (fun _ : Fin 1 ↦ yAxisPoint 1), ?_⟩
  rw [ne_eq, ofFamily_eq_ofFamily_iff, wasserstein1DiagramDist_eq_zero_iff_offDiagMultiset_eq]
  intro h
  rw [AlgebraicTopology.offDiagMultiset_of_isEmpty, AlgebraicTopology.offDiagMultiset_def] at h
  have hc := congrArg Multiset.card h
  simp [yAxisPoint_def, Multiset.filter_singleton] at hc

/-- Well-defined off-diagonal multiset invariant descended to `Wasserstein1DiagramSpace`. -/
@[expose]
noncomputable def offDiagMultiset : Wasserstein1DiagramSpace → Multiset (ℝ × ℝ) :=
  Quotient.lift (fun x : RawPlanarDiagram ↦ AlgebraicTopology.offDiagMultiset x.2)
    fun x y h ↦ (wasserstein1DiagramDist_eq_zero_iff_offDiagMultiset_eq x.2 y.2).mp h

/-- Evaluation of `Wasserstein1DiagramSpace.offDiagMultiset` on `ofFamily D`. -/
@[simp, grind =]
theorem offDiagMultiset_ofFamily [Fintype ι] (D : ι → ℝ × ℝ) :
    offDiagMultiset (ofFamily D) = AlgebraicTopology.offDiagMultiset D := by
  change AlgebraicTopology.offDiagMultiset (D ∘ (Fintype.equivFin ι).symm) =
    AlgebraicTopology.offDiagMultiset D
  rw [← wasserstein1DiagramDist_eq_zero_iff_offDiagMultiset_eq,
    wasserstein1DiagramDist_comp_equiv_left, wasserstein1DiagramDist_self]

/-- The descended off-diagonal multiset map on `Wasserstein1DiagramSpace` is injective. -/
theorem offDiagMultiset_injective : Function.Injective offDiagMultiset := by
  intro p q h
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact Quotient.sound ((wasserstein1DiagramDist_eq_zero_iff_offDiagMultiset_eq _ _).mpr h)

/-- Bijective reindexing preserves classes in `Wasserstein1DiagramSpace`: $[D \circ e] = [D]$. -/
@[simp, grind =]
theorem ofFamily_comp_equiv [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ) (e : κ ≃ ι) :
    ofFamily (D ∘ e) = ofFamily D := by
  rw [ofFamily_eq_ofFamily_iff, wasserstein1DiagramDist_comp_equiv_left,
    wasserstein1DiagramDist_self]

/-- Appending any diagonal family preserves classes in `Wasserstein1DiagramSpace`:
$[D \sqcup \Delta_K] = [D]$. -/
theorem ofFamily_sumElim_diagonal_right [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    ofFamily (Sum.elim D ΔK) = ofFamily D := by
  rw [ofFamily_eq_ofFamily_iff, wasserstein1DiagramDist_comm,
    wasserstein1DiagramDist_sumElim_diagonal_right D D hΔ, wasserstein1DiagramDist_self]

/-- The quotient map $D \mapsto [D]$ from $(\iota \to \mathbb{R} \times \mathbb{R}, L^\infty)$ to
`Wasserstein1DiagramSpace` is `(Fintype.card ι)`-Lipschitz. -/
theorem lipschitzWith_ofFamily [Fintype ι] :
    LipschitzWith (Fintype.card ι) (ofFamily : (ι → ℝ × ℝ) → Wasserstein1DiagramSpace) := by
  refine LipschitzWith.of_dist_le_mul fun D₁ D₂ ↦ ?_
  rw [NNReal.coe_natCast, dist_ofFamily]
  refine (wasserstein1DiagramDist_le_wasserstein1MatchingCost D₁ D₂ (PEquiv.refl ι)).trans ?_
  rw [wasserstein1MatchingCost_def]
  have hrefl : (PEquiv.refl ι).symm = PEquiv.refl ι := rfl
  rw [hrefl]
  simp only [PEquiv.refl_apply, Finset.sum_const_zero, add_zero]
  calc
    ∑ i : ι, dist (D₁ i) (D₂ i) ≤ ∑ _i : ι, dist D₁ D₂ :=
      Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist D₁ D₂ i
    _ = (Fintype.card ι : ℝ) * dist D₁ D₂ := by simp [nsmul_eq_mul]

/-- `Wasserstein1DiagramSpace` is second-countable (separable metric space), witnessed by the
countable dense image of rational finite diagrams $\bigsqcup_{n \in \mathbb{N}} (\mathrm{Fin}\,n \to
\mathbb{Q} \times \mathbb{Q})$. -/
instance instSecondCountableTopology : SecondCountableTopology Wasserstein1DiagramSpace := by
  let embedQ : (Σ n : ℕ, Fin n → ℚ × ℚ) → Wasserstein1DiagramSpace :=
    fun q ↦ ofFamily (fun i : Fin q.1 ↦ (((q.2 i).1 : ℝ), ((q.2 i).2 : ℝ)))
  have hsep : TopologicalSpace.SeparableSpace Wasserstein1DiagramSpace := by
    refine ⟨⟨Set.range embedQ, Set.countable_range embedQ, ?_⟩⟩
    change DenseRange embedQ
    rw [Metric.denseRange_iff]
    intro x r hr
    refine Quotient.inductionOn x fun x ↦ ?_
    let n : ℕ := x.1
    let D : Fin n → ℝ × ℝ := x.2
    have hmk : Quotient.mk rawWasserstein1Setoid x = ofFamily D := by
      rw [ofFamily_def]
      refine Quotient.sound ?_
      change wasserstein1DiagramDist D (D ∘ (Fintype.equivFin (Fin n)).symm) = 0
      rw [wasserstein1DiagramDist_comp_equiv_right, wasserstein1DiagramDist_self]
    rw [hmk]
    by_cases hn : n = 0
    -- Step 1: Empty diagram (`n = 0`) is hit exactly by `⟨0, isEmptyElim⟩`.
    · refine ⟨⟨0, isEmptyElim⟩, ?_⟩
      have hIsEmpty : IsEmpty (Fin n) := hn ▸ inferInstanceAs (IsEmpty (Fin 0))
      have heq : embedQ ⟨0, isEmptyElim⟩ = ofFamily D := by
        change ofFamily (fun i : Fin 0 ↦ _) = ofFamily D
        rw [ofFamily_eq_ofFamily_iff, wasserstein1DiagramDist_eq_zero_iff_offDiagMultiset_eq,
          AlgebraicTopology.offDiagMultiset_of_isEmpty,
          AlgebraicTopology.offDiagMultiset_of_isEmpty]
      rw [heq, dist_self]
      exact hr
    -- Step 2: For `n > 0`, approximate each coordinate within `r / (2 * n)` and use `n`-Lipschitz.
    · let ε : ℝ := r / (2 * (n : ℝ))
      have hε : 0 < ε := by positivity
      have hexQ : ∀ i : Fin n, ∃ q : ℚ × ℚ,
          dist (((q.1 : ℝ), (q.2 : ℝ))) (D i) < ε := fun i ↦ by
        obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (sub_lt_self (D i).1 hε)
        obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (sub_lt_self (D i).2 hε)
        refine ⟨(q₁, q₂), ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
        exact ⟨abs_lt.mpr ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩,
          abs_lt.mpr ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩⟩
      choose qD hqD using hexQ
      refine ⟨⟨n, qD⟩, ?_⟩
      have hlip := (lipschitzWith_ofFamily (ι := Fin n)).dist_le_mul
        (fun i : Fin n ↦ (((qD i).1 : ℝ), ((qD i).2 : ℝ))) D
      rw [Fintype.card_fin, NNReal.coe_natCast] at hlip
      have hpi : dist (fun i : Fin n ↦ (((qD i).1 : ℝ), ((qD i).2 : ℝ))) D ≤ ε :=
        (dist_pi_le_iff hε.le).mpr fun i ↦ (hqD i).le
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [dist_comm]
      calc
        dist (embedQ ⟨n, qD⟩) (ofFamily D) ≤ (n : ℝ) * dist _ D := hlip
        _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg n)
        _ = r / 2 := by dsimp only [ε]; field_simp [hn_ne]
        _ < r := half_lt_self hr
  let _ : TopologicalSpace.SeparableSpace Wasserstein1DiagramSpace := hsep
  exact UniformSpace.secondCountable_of_separable Wasserstein1DiagramSpace

/-- Borel measurable space on `Wasserstein1DiagramSpace`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace Wasserstein1DiagramSpace :=
  borel Wasserstein1DiagramSpace

instance instBorelSpace : BorelSpace Wasserstein1DiagramSpace := ⟨rfl⟩

/-- **Separation between bottleneck distance and $1$-Wasserstein distance on persistence diagrams**:
for two copies of `(0, 2)` vs. two copies of `(0, 4)`, the planar $\ell_1$ bottleneck distance is at
most `2`, whereas the $1$-Wasserstein distance sums multiplicities to `4`. -/
theorem exists_bottleneck_lt_wasserstein1 :
    let D₁ : Fin 2 → ℝ × ℝ := ![(0, 2), (0, 2)]
    let D₂ : Fin 2 → ℝ × ℝ := ![(0, 4), (0, 4)]
    planarBottleneckDist D₁ D₂ ≤ 2 ∧
      dist (ofFamily D₁) (ofFamily D₂) = 4 := by
  dsimp only
  let D₁ : Fin 2 → ℝ × ℝ := ![(0, 2), (0, 2)]
  let D₂ : Fin 2 → ℝ × ℝ := ![(0, 4), (0, 4)]
  -- Step 1: Bound the bottleneck distance above by `2` via `PEquiv.refl`.
  have hb : planarBottleneckDist D₁ D₂ ≤ 2 := by
    refine (planarBottleneckDist_le_planarMatchingCost D₁ D₂ (PEquiv.refl (Fin 2))).trans ?_
    refine planarMatchingCost_le_of_bounds zero_le_two
      (fun i j hij ↦ by
        simp only [PEquiv.refl_apply, Option.some.injEq] at hij
        subst hij
        fin_cases i <;>
          (change planarL1Dist (0, 2) (0, 4) ≤ 2; rw [planarL1Dist_def]; norm_num))
      (fun i hi ↦ by simp at hi)
      (fun j hj ↦ by
        have hs : (PEquiv.refl (Fin 2)).symm = PEquiv.refl (Fin 2) := rfl
        rw [hs] at hj
        simp at hj)
  -- Step 2: Evaluate pairwise and diagonal distances and prove `W₁(D₁, D₂) ≤ 4`.
  have hd_pair : dist ((0 : ℝ), (2 : ℝ)) ((0 : ℝ), (4 : ℝ)) = 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  have hd_diag1 : dist ((0 : ℝ), (2 : ℝ)) (diagonalProj ((0 : ℝ), (2 : ℝ))) = 1 := by
    rw [dist_diagonalProj]
    norm_num
  have hd_diag2 : dist ((0 : ℝ), (4 : ℝ)) (diagonalProj ((0 : ℝ), (4 : ℝ))) = 2 := by
    rw [dist_diagonalProj]
    norm_num
  have hD₁_eq : ∀ i : Fin 2, D₁ i = ((0 : ℝ), (2 : ℝ)) := fun i ↦ by fin_cases i <;> rfl
  have hD₂_eq : ∀ j : Fin 2, D₂ j = ((0 : ℝ), (4 : ℝ)) := fun j ↦ by fin_cases j <;> rfl
  have hw_le : wasserstein1DiagramDist D₁ D₂ ≤ 4 := by
    refine (wasserstein1DiagramDist_le_wasserstein1MatchingCost D₁ D₂ (PEquiv.refl (Fin 2))).trans
      ?_
    rw [wasserstein1MatchingCost_def]
    have hrefl : (PEquiv.refl (Fin 2)).symm = PEquiv.refl (Fin 2) := rfl
    rw [hrefl, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PEquiv.refl_apply, hD₁_eq, hD₂_eq, hd_pair]
    norm_num
  -- Step 3: Check every partial equivalence `m : Fin 2 ≃. Fin 2` has `W₁` cost at least `4`.
  have hw_ge : 4 ≤ wasserstein1DiagramDist D₁ D₂ := by
    rw [le_wasserstein1DiagramDist_iff]
    intro m
    rw [wasserstein1MatchingCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases hm0 : m 0 with _ | j0 <;> rcases hm1 : m 1 with _ | j1
    · have hs0 := pequiv_symm_eq_none_of_forall_ne m 0 fun i ↦ by fin_cases i <;> simp [hm0, hm1]
      have hs1 := pequiv_symm_eq_none_of_forall_ne m 1 fun i ↦ by fin_cases i <;> simp [hm0, hm1]
      simp [hs0, hs1, hD₁_eq, hD₂_eq, hd_diag1, hd_diag2]
      norm_num
    · fin_cases j1
      · have hs0 : m.symm 0 = some 1 := (m.eq_some_iff).mpr hm1
        have hs1 := pequiv_symm_eq_none_of_forall_ne m 1 fun i ↦ by fin_cases i <;> simp [hm0, hm1]
        simp [hs0, hs1, hD₁_eq, hD₂_eq, hd_pair, hd_diag1, hd_diag2]
        norm_num
      · have hs1 : m.symm 1 = some 1 := (m.eq_some_iff).mpr hm1
        have hs0 := pequiv_symm_eq_none_of_forall_ne m 0 fun i ↦ by fin_cases i <;> simp [hm0, hm1]
        simp [hs0, hs1, hD₁_eq, hD₂_eq, hd_pair, hd_diag1, hd_diag2]
        norm_num
    · fin_cases j0
      · have hs0 : m.symm 0 = some 0 := (m.eq_some_iff).mpr hm0
        have hs1 := pequiv_symm_eq_none_of_forall_ne m 1 fun i ↦ by fin_cases i <;> simp [hm0, hm1]
        simp [hs0, hs1, hD₁_eq, hD₂_eq, hd_pair, hd_diag1, hd_diag2]
        norm_num
      · have hs1 : m.symm 1 = some 0 := (m.eq_some_iff).mpr hm0
        have hs0 := pequiv_symm_eq_none_of_forall_ne m 0 fun i ↦ by fin_cases i <;> simp [hm0, hm1]
        simp [hs0, hs1, hD₁_eq, hD₂_eq, hd_pair, hd_diag1, hd_diag2]
        norm_num
    · simp only [hD₁_eq, hD₂_eq, hd_pair, hd_diag2]
      cases m.symm 0 <;> cases m.symm 1 <;> norm_num
  rw [dist_ofFamily]
  exact ⟨hb, le_antisymm hw_le hw_ge⟩

end Wasserstein1DiagramSpace

end Wasserstein1Space

end AlgebraicTopology
