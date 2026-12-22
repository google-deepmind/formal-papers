/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.CantorEngelking

import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.CantorScheme
import TauCeti.Topology.Baire.Mycielski
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.MetricSpace.Perfect
import TauCeti.Topology.MetricSpace.PiNat

/-!
# Generalized $\sigma$-Cantor Mycielski Theorem and Dense Independent Sets

This module develops $\sigma$-Cantor sets (`TopologicalSpace.IsSigmaCantor`), proves a generalized
$\sigma$-Cantor version of Mycielski's theorem (`TopologicalSpace.mycielski_sigmaCantor`) placing
countably many pairwise disjoint Cantor copies inside prescribed nonempty open sets while jointly
avoiding countably many meagre finitary relations, deduces binary and dense $\sigma$-Cantor
corollaries for comeagre and dense $G_\delta$ subsets of `X × X`, and supplies concrete positive
and sharpness witnesses on `ℝ` and `ℕ`. All results are proved under standard Lean axioms.

## Main definitions

- `TopologicalSpace.IsSigmaCantor`: a subset of a topological space that is a countable union of
  Cantor sets (`Descriptive.IsCantorSet`).

## Main results

- `TopologicalSpace.IsSigmaCantor.nonempty`, `TopologicalSpace.IsSigmaCantor.not_countable`,
  `TopologicalSpace.isSigmaCantor_of_isCantorSet`,
  `TopologicalSpace.IsSigmaCantor.image_homeomorph`,
  `TopologicalSpace.isSigmaCantor_iUnion_range_of_continuous_injective`: basic closure properties
  and generation of $\sigma$-Cantor sets from sequences of continuous injections of `ℕ → Bool`
  into a Hausdorff space.
- `TopologicalSpace.mycielski_sigmaCantor`: generalized $\sigma$-Cantor Mycielski theorem for a
  countable family of meagre finitary relations and a sequence of nonempty open target sets in a
  perfect completely metrizable space.
- `TopologicalSpace.exists_isSigmaCantor_prod_of_mem_residual`,
  `TopologicalSpace.exists_isSigmaCantor_prod_of_isGδ_dense`,
  `TopologicalSpace.exists_dense_isSigmaCantor_prod_of_mem_residual`,
  `TopologicalSpace.exists_dense_isSigmaCantor_prod_of_isGδ_dense`: binary and dense $\sigma$-Cantor
  independent sets for residual and dense $G_\delta$ subsets of `X × X`.
- `TopologicalSpace.exists_dense_isSigmaCantor_ratDiff_real`,
  `TopologicalSpace.not_exists_isSigmaCantor_nat`: positive witness on `ℝ` avoiding rational
  differences and sharpness witness on `ℕ`.

## References

- J. Mycielski, *Independent sets in topological algebras*, Fundamenta Mathematicae **55** (1964),
  no. 2, 139–147, doi:10.4064/fm-55-2-139-147.
- K. Kuratowski, *Applications of the Baire-category method to the problem of independent sets*,
  Fundamenta Mathematicae **81** (1973), no. 1, 65–72, doi:10.4064/fm-81-1-65-72.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, ISBN 0-387-94374-9, doi:10.1007/978-1-4612-4190-4.
- S. M. Srivastava, *A Course on Borel Sets*, Graduate Texts in Mathematics **180**,
  Springer-Verlag, New York, 1998, doi:10.1007/b98956.
* Jian Li, Xinsheng Wang, Jianjie Zhao, *Mean Li-Yorke chaos for a sequence of operators on
  Banach spaces*, arXiv:2511.06207 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology CantorScheme
open scoped ENNReal

namespace TopologicalSpace

/-! ### $\sigma$-Cantor sets -/

section SigmaCantor

/-- A subset `K` of a topological space `X` is **$\sigma$-Cantor** (`IsSigmaCantor K`) if it is a
countable union of Cantor sets `Descriptive.IsCantorSet (C n)` indexed by `ℕ`. -/
@[expose]
def IsSigmaCantor {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∃ C : ℕ → Set X, (∀ n, Descriptive.IsCantorSet (C n)) ∧ K = ⋃ n, C n

/-- Definitional unfolding of `TopologicalSpace.IsSigmaCantor`. -/
lemma isSigmaCantor_def {X : Type*} [TopologicalSpace X] (K : Set X) :
    IsSigmaCantor K = (∃ C : ℕ → Set X, (∀ n, Descriptive.IsCantorSet (C n)) ∧ K = ⋃ n, C n) := by
  unfold IsSigmaCantor
  rfl

/-- Characterization of `TopologicalSpace.IsSigmaCantor`. -/
lemma isSigmaCantor_iff {X : Type*} [TopologicalSpace X] {K : Set X} :
    IsSigmaCantor K ↔ ∃ C : ℕ → Set X, (∀ n, Descriptive.IsCantorSet (C n)) ∧ K = ⋃ n, C n := by
  unfold IsSigmaCantor
  rfl

/-- Every $\sigma$-Cantor set is nonempty. -/
theorem IsSigmaCantor.nonempty {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsSigmaCantor K) : K.Nonempty := by
  obtain ⟨C, hC, rfl⟩ := hK
  obtain ⟨x, hx⟩ := (hC 0).nonempty
  exact ⟨x, mem_iUnion.mpr ⟨0, hx⟩⟩

/-- Every $\sigma$-Cantor subset of a Hausdorff space is uncountable. -/
theorem IsSigmaCantor.not_countable {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsSigmaCantor K) : ¬ K.Countable := fun hcnt ↦ by
  obtain ⟨C, hC, rfl⟩ := hK
  exact (hC 0).not_countable (hcnt.mono (subset_iUnion C 0))

/-- Every Cantor set is a $\sigma$-Cantor set. -/
theorem isSigmaCantor_of_isCantorSet {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : Descriptive.IsCantorSet C) : IsSigmaCantor C :=
  ⟨fun _ ↦ C, fun _ ↦ hC, (iUnion_const C).symm⟩

/-- Pushing forward a $\sigma$-Cantor set along a homeomorphism yields a $\sigma$-Cantor set. -/
theorem IsSigmaCantor.image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {K : Set X} (hK : IsSigmaCantor K) : IsSigmaCantor (e '' K) := by
  obtain ⟨C, hC, rfl⟩ := hK
  exact ⟨fun n ↦ e '' C n, fun n ↦ (hC n).image_homeomorph e, image_iUnion⟩

/-- The countable union of the ranges of continuous injections from Cantor space `ℕ → Bool` into a
Hausdorff space `X` is a $\sigma$-Cantor subset of `X`. -/
theorem isSigmaCantor_iUnion_range_of_continuous_injective {X : Type*} [TopologicalSpace X]
    [T2Space X] {f : ℕ → (ℕ → Bool) → X} (hf : ∀ m, Continuous (f m))
    (hinj : ∀ m, Injective (f m)) : IsSigmaCantor (⋃ m, range (f m)) := by
  refine ⟨fun m ↦ range (f m), fun m ↦ ?_, rfl⟩
  let eEquiv : (ℕ → Bool) ≃ range (f m) :=
    Equiv.ofBijective (rangeFactorization (f m))
      ⟨fun x y h ↦ hinj m (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have heCont : Continuous eEquiv := (hf m).subtype_mk _
  exact Descriptive.isCantorSet_of_homeomorph_cantorSpace ⟨heCont.homeoOfEquivCompactToT2.symm⟩

end SigmaCantor

/-! ### Generalized $\sigma$-Cantor Mycielski theorem -/

section SigmaMycielski

/-- The set of active tree nodes `(m, l)` at stage `j`, satisfying `m + l.length = j`, is finite. -/
private lemma finite_active_nodes (j : ℕ) :
    Finite {p : ℕ × List Bool // p.1 + p.2.length = j} := by
  have : ∀ m : Fin (j + 1), Finite {l : List Bool // l.length = j - m.val} :=
    fun m ↦ (List.finite_length_eq Bool (j - m.val)).to_subtype
  let φ : {p : ℕ × List Bool // p.1 + p.2.length = j} →
      Σ m : Fin (j + 1), {l : List Bool // l.length = j - m.val} :=
    fun p ↦ ⟨⟨p.val.1, by have := p.property; omega⟩,
      ⟨p.val.2, by have := p.property; dsimp only; omega⟩⟩
  refine Finite.of_injective φ ?_
  rintro ⟨⟨pm, pl⟩, hp⟩ ⟨⟨qm, ql⟩, hq⟩ hpq
  have hpm : pm = qm := congrArg (fun z ↦ z.1.val) hpq
  subst hpm
  have hpl : pl = ql := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp hpq).2)
  exact Subtype.ext (Prod.ext rfl hpl)

/-- In a perfect `T1` space (in particular a perfect metric space), no finite set can cover a
nonempty open set. -/
private lemma exists_mem_sdiff_finite_of_isOpen {X : Type*} [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] {U F : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) (hF : F.Finite) :
    (U \ F).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  obtain ⟨x, hx⟩ := hUne
  have hfin : (U \ {x}).Finite := hF.subset (sdiff_subset.trans h)
  have hopen : IsOpen (U \ (U \ {x})) := hUo.sdiff hfin.isClosed
  have hx_mem : x ∈ U \ (U \ {x}) := ⟨hx, fun h' ↦ h'.2 rfl⟩
  obtain ⟨y, hy, hyx⟩ :=
    (𝓝[≠] x).nonempty_of_mem (sdiff_mem_nhdsWithin_compl (hopen.mem_nhds hx_mem) {x})
  exact hy.2 ⟨hy.1, hyx⟩

/-- One stage of the interleaved $\sigma$-Cantor Mycielski scheme. Given pairwise disjoint nonempty
open sets `S m l` indexed by active nodes `m + l.length = j`, we introduce a fresh nonempty open
node inside `U (j + 1)`, split each existing node into two disjoint children of diameter at most
`(j + 1)⁻¹` with closures in their parent, and shrink all stage-`(j + 1)` nodes simultaneously so
that products along injective tuples lie in `D n r` for `n, r ≤ j`. -/
private theorem sigma_mycielski_step {X : Type*} [MetricSpace X] [PerfectSpace X] {k : ℕ → ℕ}
    {D : ∀ n, ℕ → Set (Fin (k n) → X)} (hDo : ∀ n r, IsOpen (D n r))
    (hDd : ∀ n r, Dense (D n r)) {U : ℕ → Set X} (hUo : ∀ m, IsOpen (U m))
    (hUne : ∀ m, (U m).Nonempty) (j : ℕ) {S : ℕ → List Bool → Set X}
    (hSo : ∀ m l, m + l.length = j → IsOpen (S m l))
    (hSne : ∀ m l, m + l.length = j → (S m l).Nonempty)
    (hSdisj : Pairwise fun p q : {p : ℕ × List Bool // p.1 + p.2.length = j} ↦
      Disjoint (S p.val.1 p.val.2) (S q.val.1 q.val.2)) :
    ∃ S' : ℕ → List Bool → Set X,
      (∀ m l, m + l.length = j + 1 → IsOpen (S' m l)) ∧
      (∀ m l, m + l.length = j + 1 → (S' m l).Nonempty) ∧
      (Pairwise fun p q : {p : ℕ × List Bool // p.1 + p.2.length = j + 1} ↦
        Disjoint (S' p.val.1 p.val.2) (S' q.val.1 q.val.2)) ∧
      S' (j + 1) [] ⊆ U (j + 1) ∧
      (∀ m l b, m + l.length = j → closure (S' m (b :: l)) ⊆ S m l) ∧
      (∀ m l b, m + l.length = j → Metric.ediam (S' m (b :: l)) ≤ ((j : ℝ≥0∞) + 1)⁻¹) ∧
      ∀ n ≤ j, ∀ r ≤ j, ∀ t : Fin (k n) → ℕ × List Bool, Injective t →
        (∀ i, (t i).1 + (t i).2.length = j + 1) →
          univ.pi (fun i ↦ S' (t i).1 (t i).2) ⊆ D n r := by
  classical
  let I := {p : ℕ × List Bool // p.1 + p.2.length = j}
  let I' := {p : ℕ × List Bool // p.1 + p.2.length = j + 1}
  have : Finite I := finite_active_nodes j
  have : Finite I' := finite_active_nodes (j + 1)
  have : Fintype I := Fintype.ofFinite I
  -- Step 1: Pick one witness in each stage-`j` node and a fresh center `q ∈ U (j + 1)`.
  choose pt hpt using fun a : I ↦ hSne a.val.1 a.val.2 a.property
  obtain ⟨q, hqU, hq_not_pt⟩ :=
    exists_mem_sdiff_finite_of_isOpen (hUo (j + 1)) (hUne (j + 1)) (finite_range pt)
  have hq_ne : ∀ a : I, q ≠ pt a := fun a h ↦ hq_not_pt ⟨a, h.symm⟩
  -- Step 2: Choose a uniform radius `δ > 0` separating `q` from all `pt a` and fitting inside
  -- `U (j + 1)` and each `S a.1.1 a.1.2`.
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp (hUo (j + 1)) q hqU
  choose r hr_pos hr_sub using fun a : I ↦
    Metric.isOpen_iff.mp (hSo a.val.1 a.val.2 a.property) (pt a) (hpt a)
  let aInit : I := ⟨(j, []), by simp⟩
  obtain ⟨a₀, -, ha₀⟩ := Finset.univ.exists_min_image
    (fun a : I ↦ min (r a) (dist q (pt a))) ⟨aInit, Finset.mem_univ _⟩
  let δ : ℝ := min r₀ (min (r a₀) (dist q (pt a₀))) / 2
  have hδ_pos : 0 < δ :=
    half_pos (lt_min hr₀ (lt_min (hr_pos a₀) (dist_pos.mpr (hq_ne a₀))))
  have hδ_le_r₀ : δ ≤ r₀ := by
    have h1 : min r₀ (min (r a₀) (dist q (pt a₀))) ≤ r₀ := min_le_left _ _
    dsimp only [δ]
    linarith
  have h2δ_le_min (a : I) : δ + δ ≤ min (r a) (dist q (pt a)) := by
    have h1 : min r₀ (min (r a₀) (dist q (pt a₀))) ≤ min (r a) (dist q (pt a)) :=
      (min_le_right _ _).trans (ha₀ a (Finset.mem_univ a))
    dsimp only [δ]
    linarith
  have hδ_le_r (a : I) : δ ≤ r a := by
    linarith [h2δ_le_min a, min_le_left (r a) (dist q (pt a)), hδ_pos]
  have h2δ_le_dist (a : I) : δ + δ ≤ dist q (pt a) :=
    (h2δ_le_min a).trans (min_le_right _ _)
  have hball_disj : ∀ a : I, Disjoint (Metric.ball q δ) (Metric.ball (pt a) δ) := fun a ↦
    disjoint_left.mpr fun x hxq hxa ↦ by
      have htri := dist_triangle q x (pt a)
      rw [dist_comm q x] at htri
      linarith [Metric.mem_ball.mp hxq, Metric.mem_ball.mp hxa, h2δ_le_dist a]
  -- Step 3: Split each ball `Metric.ball (pt a) δ` into two disjoint small-diameter children and
  -- assemble the pairwise disjoint family `W` on stage `j + 1`.
  choose child hchild_o hchild_ne hchild_cl hchild_d hchild_disj using fun a : I ↦
    (Metric.isOpen_ball (x := pt a) (ε := δ)).exists_disjoint_closure_subset
      (Metric.nonempty_ball.mpr hδ_pos) (ε := ((j : ℝ≥0∞) + 1)⁻¹) (by simp)
  let W : I' → Set X := fun p ↦
    match hl : p.val.2 with
    | [] => Metric.ball q δ
    | b :: l => child ⟨(p.val.1, l), by
        have := p.property; simp only [hl, List.length_cons] at this; dsimp only; omega⟩ b
  have hWo : ∀ p : I', IsOpen (W p) := by
    rintro ⟨⟨m, l⟩, hl⟩
    cases l with
    | nil => exact Metric.isOpen_ball
    | cons b l => exact hchild_o _ b
  have hWne : ∀ p : I', (W p).Nonempty := by
    rintro ⟨⟨m, l⟩, hl⟩
    cases l with
    | nil => exact Metric.nonempty_ball.mpr hδ_pos
    | cons b l => exact hchild_ne _ b
  have hW_ball_sub : ∀ (a : I) (b : Bool), child a b ⊆ Metric.ball (pt a) δ :=
    fun a b ↦ subset_closure.trans (hchild_cl a b)
  have hW_S_sub : ∀ (a : I) (b : Bool), child a b ⊆ S a.val.1 a.val.2 :=
    fun a b ↦ (hW_ball_sub a b).trans ((Metric.ball_subset_ball (hδ_le_r a)).trans (hr_sub a))
  have hWdisj : Pairwise fun p q : I' ↦ Disjoint (W p) (W q) := by
    rintro ⟨⟨m₁, l₁⟩, h₁⟩ ⟨⟨m₂, l₂⟩, h₂⟩ hne
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil =>
        have hm : m₁ = m₂ := by simp only [List.length_nil, add_zero] at h₁ h₂; omega
        exact False.elim (hne (Subtype.ext (Prod.ext hm rfl)))
      | cons b₂ l₂ =>
        let a₂ : I := ⟨(m₂, l₂), by dsimp only at h₂ ⊢; simp only [List.length_cons] at h₂; omega⟩
        exact (hball_disj a₂).mono_right (hW_ball_sub a₂ b₂)
    | cons b₁ l₁ =>
      cases l₂ with
      | nil =>
        let a₁ : I := ⟨(m₁, l₁), by dsimp only at h₁ ⊢; simp only [List.length_cons] at h₁; omega⟩
        exact ((hball_disj a₁).mono_right (hW_ball_sub a₁ b₁)).symm
      | cons b₂ l₂ =>
        let a₁ : I := ⟨(m₁, l₁), by dsimp only at h₁ ⊢; simp only [List.length_cons] at h₁; omega⟩
        let a₂ : I := ⟨(m₂, l₂), by dsimp only at h₂ ⊢; simp only [List.length_cons] at h₂; omega⟩
        by_cases ha : a₁ = a₂
        · have hm : m₁ = m₂ := congrArg (fun z : I ↦ z.val.1) ha
          have hl : l₁ = l₂ := congrArg (fun z : I ↦ z.val.2) ha
          have hb : b₁ ≠ b₂ := fun hbeq ↦
            hne (Subtype.ext (Prod.ext hm (congrArg₂ List.cons hbeq hl)))
          change Disjoint (child a₁ b₁) (child a₂ b₂)
          rw [← ha]
          cases b₁ <;> cases b₂
          · exact False.elim (hb rfl)
          · exact hchild_disj a₁
          · exact (hchild_disj a₁).symm
          · exact False.elim (hb rfl)
        · exact (hSdisj ha).mono (hW_S_sub a₁ b₁) (hW_S_sub a₂ b₂)
  -- Step 4: Shrink all stage-`(j + 1)` nodes simultaneously into `D n r` for `n, r ≤ j`.
  obtain ⟨W', hW'o, hW'ne, hW'W, hW'D⟩ := TauCeti.exists_forall_univ_pi_subset
    hWo hWne (κ := fun c : Fin (j + 1) × Fin (j + 1) ↦ Fin (k c.1))
    (U := fun c ↦ D c.1 c.2) (fun _ ↦ hDo _ _) (fun _ ↦ hDd _ _)
  let S' : ℕ → List Bool → Set X := fun m l ↦ if h : m + l.length = j + 1 then W' ⟨(m, l), h⟩ else ∅
  have hS' (m : ℕ) (l : List Bool) (h : m + l.length = j + 1) : S' m l = W' ⟨(m, l), h⟩ := by
    simp only [S', h, ↓reduceDIte]
  have hS'W (m : ℕ) (l : List Bool) (h : m + l.length = j + 1) : S' m l ⊆ W ⟨(m, l), h⟩ := by
    rw [hS' m l h]
    exact hW'W _
  refine ⟨S', fun m l h ↦ hS' m l h ▸ hW'o _, fun m l h ↦ hS' m l h ▸ hW'ne _, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    exact (hWdisj hpq).mono (hS'W p.val.1 p.val.2 p.property) (hS'W q.val.1 q.val.2 q.property)
  · have hsub : S' (j + 1) [] ⊆ Metric.ball q δ := hS'W (j + 1) [] (by simp)
    exact hsub.trans ((Metric.ball_subset_ball hδ_le_r₀).trans hr₀_sub)
  · intro m l b hml
    let a : I := ⟨(m, l), hml⟩
    have hsub : S' m (b :: l) ⊆ child a b :=
      hS'W m (b :: l) (by simp only [List.length_cons]; omega)
    exact ((closure_mono hsub).trans (hchild_cl a b)).trans
      ((Metric.ball_subset_ball (hδ_le_r a)).trans (hr_sub a))
  · intro m l b hml
    let a : I := ⟨(m, l), hml⟩
    have hsub : S' m (b :: l) ⊆ child a b :=
      hS'W m (b :: l) (by simp only [List.length_cons]; omega)
    exact (Metric.ediam_mono hsub).trans (hchild_d a b)
  · intro n hn r hr t ht htl
    have h := hW'D (⟨n, by omega⟩, ⟨r, by omega⟩) (fun i ↦ ⟨t i, htl i⟩)
      (fun i i' hii' ↦ ht (congrArg Subtype.val hii'))
    simpa [hS' _ _ (htl _)] using h

/-- The interleaved $\sigma$-Cantor Mycielski scheme: for every `m : ℕ`, `A m` is a Cantor scheme
of nonempty open sets rooted inside `U m`, pairwise disjoint across all active nodes `(m, l)` at
every diagonal stage `m + l.length = j`, and sending products along injective tuples of stage-`j`
nodes into `D n r` for `n, r < j`. -/
private theorem exists_sigma_mycielski_scheme {X : Type*} [MetricSpace X] [PerfectSpace X]
    {k : ℕ → ℕ} {D : ∀ n, ℕ → Set (Fin (k n) → X)} (hDo : ∀ n r, IsOpen (D n r))
    (hDd : ∀ n r, Dense (D n r)) {U : ℕ → Set X} (hUo : ∀ m, IsOpen (U m))
    (hUne : ∀ m, (U m).Nonempty) :
    ∃ A : ℕ → List Bool → Set X,
      (∀ m l, (A m l).Nonempty) ∧
      (∀ m, ClosureAntitone (A m)) ∧
      (∀ m, VanishingDiam (A m)) ∧
      (∀ m, CantorScheme.Disjoint (A m)) ∧
      (∀ m, A m [] ⊆ U m) ∧
      (∀ j, Pairwise fun p q : {p : ℕ × List Bool // p.1 + p.2.length = j} ↦
        Disjoint (A p.val.1 p.val.2) (A q.val.1 q.val.2)) ∧
      ∀ n r j, n < j → r < j → ∀ t : Fin (k n) → ℕ × List Bool, Injective t →
        (∀ i, (t i).1 + (t i).2.length = j) →
          univ.pi (fun i ↦ A (t i).1 (t i).2) ⊆ D n r := by
  choose! next hnexto hnextne hnextdisj hnextU hnextcl hnextd hnextD using
    fun j (S : ℕ → List Bool → Set X) ↦ sigma_mycielski_step hDo hDd hUo hUne j (S := S)
  let lvl : ℕ → ℕ → List Bool → Set X := fun j ↦ Nat.rec (fun _ _ ↦ U 0) next j
  have hlvl (j : ℕ) : lvl (j + 1) = next j (lvl j) := rfl
  have hgood (j : ℕ) :
      (∀ m l, m + l.length = j → IsOpen (lvl j m l)) ∧
      (∀ m l, m + l.length = j → (lvl j m l).Nonempty) ∧
      (Pairwise fun p q : {p : ℕ × List Bool // p.1 + p.2.length = j} ↦
        Disjoint (lvl j p.val.1 p.val.2) (lvl j q.val.1 q.val.2)) := by
    induction j with
    | zero =>
      refine ⟨fun _ _ _ ↦ hUo 0, fun _ _ _ ↦ hUne 0, fun p q hpq ↦ False.elim (hpq ?_)⟩
      have hp1 : p.val.1 = 0 := by have := p.property; omega
      have hq1 : q.val.1 = 0 := by have := q.property; omega
      have hp2 : p.val.2 = [] := List.length_eq_zero_iff.mp (by have := p.property; omega)
      have hq2 : q.val.2 = [] := List.length_eq_zero_iff.mp (by have := q.property; omega)
      exact Subtype.ext (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
    | succ j ih =>
      exact ⟨hlvl j ▸ hnexto j _ ih.1 ih.2.1 ih.2.2,
        hlvl j ▸ hnextne j _ ih.1 ih.2.1 ih.2.2,
        hlvl j ▸ hnextdisj j _ ih.1 ih.2.1 ih.2.2⟩
  let A : ℕ → List Bool → Set X := fun m l ↦ lvl (m + l.length) m l
  have hAcons (m : ℕ) (b : Bool) (l : List Bool) :
      A m (b :: l) = next (m + l.length) (lvl (m + l.length)) m (b :: l) := rfl
  refine ⟨A, fun m l ↦ (hgood (m + l.length)).2.1 m l rfl, fun m l b ↦ ?_, fun m x ↦ ?_,
    fun m ↦ ?_, fun m ↦ ?_, fun j p q hpq ↦ ?_, fun n r j hn hr t ht htl ↦ ?_⟩
  · rw [hAcons]
    exact hnextcl _ _ (hgood _).1 (hgood _).2.1 (hgood _).2.2 m l b rfl
  · have hle (l : List Bool) : Metric.ediam (A m l) ≤ (l.length : ℝ≥0∞)⁻¹ := by
      cases l with
      | nil => simp
      | cons b l =>
        rw [hAcons, List.length_cons, Nat.cast_succ]
        refine (hnextd _ _ (hgood _).1 (hgood _).2.1 (hgood _).2.2 m l b rfl).trans ?_
        rw [ENNReal.inv_le_inv]
        norm_cast
        omega
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ bot_le) fun n ↦ ?_
    simpa [PiNat.res_length] using hle (PiNat.res x n)
  · rintro l b₁ b₂ hne
    let p₁ : {p : ℕ × List Bool // p.1 + p.2.length = m + l.length + 1} :=
      ⟨(m, b₁ :: l), by simp only [List.length_cons]; omega⟩
    let p₂ : {p : ℕ × List Bool // p.1 + p.2.length = m + l.length + 1} :=
      ⟨(m, b₂ :: l), by simp only [List.length_cons]; omega⟩
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (List.cons.inj (congrArg (fun z ↦ z.val.2) h)).1
    have hdisj := (hgood (m + l.length + 1)).2.2 hpne
    simpa [A, p₁, p₂, Nat.add_assoc] using hdisj
  · cases m with
    | zero => exact subset_rfl
    | succ m =>
      change lvl (m + 1) (m + 1) [] ⊆ U (m + 1)
      rw [hlvl]
      exact hnextU m (lvl m) (hgood m).1 (hgood m).2.1 (hgood m).2.2
  · have h := (hgood j).2.2 hpq
    simpa [A, p.property, q.property] using h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
    have h := hnextD j (lvl j) (hgood j).1 (hgood j).2.1 (hgood j).2.2 n (by omega) r (by omega)
      t ht htl
    simpa [A, htl, hlvl] using h

/-- **Generalized $\sigma$-Cantor Mycielski theorem.** Let `X` be a perfect completely metrizable
space, let `R n ⊆ (Fin (k n) → X)` be a countable family of meagre finitary relations, and let
`U m ⊆ X` be a sequence of nonempty open sets. Then there exists a sequence of continuous maps
`f m : (ℕ → Bool) → X` with `range (f m) ⊆ U m` and pairwise disjoint ranges (jointly injective
`Function.uncurry f`) such that for every `n` and every injective tuple
`a : Fin (k n) → ℕ × (ℕ → Bool)`, the tuple `fun i ↦ f (a i).1 (a i).2` lies outside `R n`. -/
theorem mycielski_sigmaCantor {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X]
    (k : ℕ → ℕ) (R : ∀ n, Set (Fin (k n) → X)) (hR : ∀ n, IsMeagre (R n))
    (U : ℕ → Set X) (hUo : ∀ m, IsOpen (U m)) (hUne : ∀ m, (U m).Nonempty) :
    ∃ f : ℕ → (ℕ → Bool) → X,
      (∀ m, Continuous (f m)) ∧
      (∀ m, range (f m) ⊆ U m) ∧
      Injective (uncurry f) ∧
      ∀ n (a : Fin (k n) → ℕ × (ℕ → Bool)), Injective a →
        (fun i ↦ f (a i).1 (a i).2) ∉ R n := by
  let := upgradeIsCompletelyMetrizable X
  -- Step 1: Cover each `(R n)ᶜ` from inside by a countable intersection of dense open sets.
  have hD (n : ℕ) : ∃ D : ℕ → Set (Fin (k n) → X), (∀ r, IsOpen (D r)) ∧ (∀ r, Dense (D r)) ∧
      ⋂ r, D r ⊆ (R n)ᶜ := by
    obtain ⟨T, hTo, hTd, hTc, hT⟩ := mem_residual_iff.1 (hR n)
    obtain ⟨D, hD⟩ := (hTc.insert univ).exists_eq_range (insert_nonempty _ _)
    have hDT (r : ℕ) : D r = univ ∨ D r ∈ T := by
      rw [← mem_insert_iff, hD]
      exact mem_range_self r
    refine ⟨D, fun r ↦ ?_, fun r ↦ ?_, fun x hx ↦ hT fun s hs ↦ ?_⟩
    · rcases hDT r with h | h
      exacts [h ▸ isOpen_univ, hTo _ h]
    · rcases hDT r with h | h
      exacts [h ▸ dense_univ, hTd _ h]
    · obtain ⟨r, rfl⟩ : s ∈ range D := hD ▸ mem_insert_of_mem _ hs
      exact mem_iInter.1 hx r
  choose D hDo hDd hDR using hD
  -- Step 2: Build the interleaved Cantor scheme `A` and its induced continuous maps `f m`.
  obtain ⟨A, hAne, hanti, hdiam, hdisj, hAU, hstageDisj, hAD⟩ :=
    exists_sigma_mycielski_scheme hDo hDd hUo hUne
  have hdom (m : ℕ) (x : ℕ → Bool) : x ∈ (inducedMap (A m)).1 := by
    rw [(hanti m).map_of_vanishingDiam (hdiam m) (hAne m)]
    exact mem_univ x
  let f : ℕ → (ℕ → Bool) → X := fun m x ↦ (inducedMap (A m)).2 ⟨x, hdom m x⟩
  have hlt_disj {m₁ m₂ : ℕ} {x₁ x₂ : ℕ → Bool} (hlt : m₁ < m₂) (hfx : f m₁ x₁ = f m₂ x₂) :
      False := by
    let p₁ : {p : ℕ × List Bool // p.1 + p.2.length = m₂} :=
      ⟨(m₁, PiNat.res x₁ (m₂ - m₁)), by simp only [PiNat.res_length]; omega⟩
    let p₂ : {p : ℕ × List Bool // p.1 + p.2.length = m₂} := ⟨(m₂, []), by simp⟩
    have hpne : p₁ ≠ p₂ := fun h ↦ by
      have hm : m₁ = m₂ := congrArg (fun z ↦ z.val.1) h
      omega
    have hx₁ : f m₁ x₁ ∈ A m₁ (PiNat.res x₁ (m₂ - m₁)) := map_mem ⟨x₁, hdom m₁ x₁⟩ (m₂ - m₁)
    have hx₂ : f m₂ x₂ ∈ A m₂ [] := map_mem ⟨x₂, hdom m₂ x₂⟩ 0
    exact disjoint_left.mp (hstageDisj m₂ hpne) hx₁ (hfx ▸ hx₂)
  refine ⟨f, fun m ↦ (hdiam m).map_continuous.comp (by fun_prop),
    fun m ↦ ?_, ?_, fun n a ha hRn ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hAU m (map_mem ⟨x, hdom m x⟩ 0)
  · rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ hfx
    change f m₁ x₁ = f m₂ x₂ at hfx
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact False.elim (hlt_disj hlt hfx)
    · have hx : x₁ = x₂ := by simpa using (hdisj m₁).map_injective hfx
      rw [hx]
    · exact False.elim (hlt_disj hgt hfx.symm)
  · -- Step 3: Avoid `R n` by passing to a diagonal stage `j > max n r` separating all branches.
    refine hDR n (mem_iInter.2 fun r ↦ ?_) hRn
    have hsep : ∀ p : Fin (k n) × Fin (k n), ∀ᶠ j in atTop,
        ((a p.1).1, PiNat.res (a p.1).2 (j - (a p.1).1)) =
          ((a p.2).1, PiNat.res (a p.2).2 (j - (a p.2).1)) → p.1 = p.2 := by
      rintro ⟨i₁, i₂⟩
      by_cases hi : i₁ = i₂
      · exact Eventually.of_forall fun _ _ ↦ hi
      · by_cases hm : (a i₁).1 = (a i₂).1
        · have hxne : (a i₁).2 ≠ (a i₂).2 := fun hxeq ↦
            hi (ha (Prod.ext hm hxeq))
          obtain ⟨q, hq⟩ := ne_iff.mp hxne
          filter_upwards [eventually_gt_atTop ((a i₁).1 + q)] with j hj hres
          have hres' : PiNat.res (a i₁).2 (j - (a i₁).1) = PiNat.res (a i₂).2 (j - (a i₁).1) := by
            have h2 := congrArg Prod.snd hres
            rwa [← hm] at h2
          exact False.elim (hq (PiNat.res_eq_res.mp hres' (by omega)))
        · exact Eventually.of_forall fun _ hres ↦
            False.elim (hm (by simpa using congrArg Prod.fst hres))
    have hle_all : ∀ᶠ j in atTop, ∀ i : Fin (k n), (a i).1 ≤ j :=
      eventually_all.2 fun i ↦ eventually_ge_atTop (a i).1
    have hinj_ev : ∀ᶠ j in atTop,
        Injective fun i : Fin (k n) ↦ ((a i).1, PiNat.res (a i).2 (j - (a i).1)) := by
      filter_upwards [eventually_all.2 hsep] with j hj i₁ i₂ hii'
      exact hj (i₁, i₂) hii'
    obtain ⟨j, ⟨⟨hj_inj, hj_le⟩, hjn⟩, hjr⟩ :=
      (((hinj_ev.and hle_all).and (eventually_gt_atTop n)).and (eventually_gt_atTop r)).exists
    exact hAD n r j hjn hjr (fun i ↦ ((a i).1, PiNat.res (a i).2 (j - (a i).1))) hj_inj
      (fun i ↦ by have := hj_le i; simp only [PiNat.res_length]; omega) fun i _ ↦
        map_mem ⟨(a i).2, hdom (a i).1 (a i).2⟩ (j - (a i).1)

end SigmaMycielski

/-! ### Binary and dense $\sigma$-Cantor corollaries -/

section DenseSigmaCantor

/-- Auxiliary binary $\sigma$-Cantor construction meeting a prescribed sequence of nonempty open
sets `U m` while keeping all distinct pairs inside a comeagre set `R ⊆ X × X`. -/
private theorem exists_sigmaCantor_prod_of_mem_residual_open_family {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X]
    {R : Set (X × X)} (hR : R ∈ residual (X × X))
    (U : ℕ → Set X) (hUo : ∀ m, IsOpen (U m)) (hUne : ∀ m, (U m).Nonempty) :
    ∃ K : Set X, IsSigmaCantor K ∧ (∀ m, (K ∩ U m).Nonempty) ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x, y) ∈ R := by
  let := upgradeIsCompletelyMetrizable X
  let e := Homeomorph.finTwoArrow (X := X)
  have hM : IsMeagre Rᶜ := by
    change Rᶜᶜ ∈ residual (X × X)
    rwa [compl_compl]
  obtain ⟨f, hf_cont, hf_sub, hf_inj, hf_avoid⟩ := mycielski_sigmaCantor (fun _ ↦ 2)
    (fun _ ↦ e ⁻¹' Rᶜ) (fun _ ↦ hM.preimage_of_isOpenMap e.continuous e.isOpenMap) U hUo hUne
  have hinj_each : ∀ m, Injective (f m) := fun m x y hxy ↦
    congrArg Prod.snd (hf_inj (a₁ := (m, x)) (a₂ := (m, y)) hxy)
  refine ⟨⋃ m, range (f m), isSigmaCantor_iUnion_range_of_continuous_injective hf_cont hinj_each,
    fun m ↦ ⟨f m (fun _ ↦ false), mem_iUnion.mpr ⟨m, mem_range_self _⟩,
      hf_sub m (mem_range_self _)⟩, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨m₁, u₁, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨m₂, u₂, rfl⟩ := mem_iUnion.mp hy
  have hpair_ne : (m₁, u₁) ≠ (m₂, u₂) := fun h ↦
    hxy (by cases h; rfl)
  have ha_inj : Injective (![(m₁, u₁), (m₂, u₂)] : Fin 2 → ℕ × (ℕ → Bool)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hnot := hf_avoid 0 ![(m₁, u₁), (m₂, u₂)] ha_inj
  have hnot' : (f m₁ u₁, f m₂ u₂) ∉ Rᶜ := hnot
  exact not_not.mp hnot'

/-- Every comeagre subset `R` of `X × X`, for a nonempty perfect completely metrizable space `X`,
contains all off-diagonal pairs of some $\sigma$-Cantor subset `K ⊆ X`. -/
theorem exists_isSigmaCantor_prod_of_mem_residual {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X]
    {R : Set (X × X)} (hR : R ∈ residual (X × X)) :
    ∃ K : Set X, IsSigmaCantor K ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x, y) ∈ R := by
  obtain ⟨K, hK, -, hKR⟩ := exists_sigmaCantor_prod_of_mem_residual_open_family hR
    (fun _ ↦ univ) (fun _ ↦ isOpen_univ) (fun _ ↦ univ_nonempty)
  exact ⟨K, hK, hKR⟩

/-- Every dense $G_\delta$ subset `R` of `X × X`, for a nonempty perfect completely metrizable
space `X`, contains all off-diagonal pairs of some $\sigma$-Cantor subset `K ⊆ X`. -/
theorem exists_isSigmaCantor_prod_of_isGδ_dense {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X]
    {R : Set (X × X)} (hG : IsGδ R) (hd : Dense R) :
    ∃ K : Set X, IsSigmaCantor K ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x, y) ∈ R :=
  exists_isSigmaCantor_prod_of_mem_residual (residual_of_dense_Gδ hG hd)

/-- Every comeagre subset `R` of `X × X`, for a nonempty separable perfect completely metrizable
space `X` (i.e., a nonempty perfect Polish space), contains all off-diagonal pairs of some dense
$\sigma$-Cantor subset `K ⊆ X`. -/
theorem exists_dense_isSigmaCantor_prod_of_mem_residual {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SeparableSpace X] [PerfectSpace X] [Nonempty X]
    {R : Set (X × X)} (hR : R ∈ residual (X × X)) :
    ∃ K : Set X, IsSigmaCantor K ∧ Dense K ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x, y) ∈ R := by
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let U : ℕ → Set X := fun q ↦ Metric.ball (d (Nat.unpair q).1) (1 / (((Nat.unpair q).2 : ℝ) + 1))
  have hUo : ∀ q, IsOpen (U q) := fun _ ↦ Metric.isOpen_ball
  have hUne : ∀ q, (U q).Nonempty := fun _ ↦ Metric.nonempty_ball.mpr (by positivity)
  obtain ⟨K, hK, hKU, hKR⟩ := exists_sigmaCantor_prod_of_mem_residual_open_family hR U hUo hUne
  refine ⟨K, hK, Metric.dense_iff.mpr fun x r hr ↦ ?_, hKR⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x (half_pos hr)
  rw [dist_comm] at hi
  obtain ⟨y, hyK, hyU⟩ := hKU (Nat.pair i k)
  have hy_dist : dist y (d i) < 1 / ((k : ℝ) + 1) := by
    simpa [U, Nat.unpair_pair] using Metric.mem_ball.mp hyU
  refine ⟨y, ?_, hyK⟩
  rw [Metric.mem_ball]
  calc dist y x ≤ dist y (d i) + dist (d i) x := dist_triangle y (d i) x
    _ < r / 2 + r / 2 := add_lt_add (hy_dist.trans hk) hi
    _ = r := add_halves r

/-- Every dense $G_\delta$ subset `R` of `X × X`, for a nonempty separable perfect completely
metrizable space `X`, contains all off-diagonal pairs of some dense $\sigma$-Cantor subset
`K ⊆ X`. -/
theorem exists_dense_isSigmaCantor_prod_of_isGδ_dense {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SeparableSpace X] [PerfectSpace X] [Nonempty X]
    {R : Set (X × X)} (hG : IsGδ R) (hd : Dense R) :
    ∃ K : Set X, IsSigmaCantor K ∧ Dense K ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x, y) ∈ R :=
  exists_dense_isSigmaCantor_prod_of_mem_residual (residual_of_dense_Gδ hG hd)

end DenseSigmaCantor

/-! ### Concrete witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: there exists a dense $\sigma$-Cantor subset `K ⊆ ℝ` whose distinct
elements never differ by a rational number. -/
theorem exists_dense_isSigmaCantor_ratDiff_real :
    ∃ K : Set ℝ, IsSigmaCantor K ∧ Dense K ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x - y ∉ range ((↑) : ℚ → ℝ) := by
  let R : Set (ℝ × ℝ) := {p | p.1 - p.2 ∉ range ((↑) : ℚ → ℝ)}
  have hR_eq : R = ⋂ q : ℚ, {p : ℝ × ℝ | p.1 - p.2 ≠ (q : ℝ)} := by
    ext ⟨x, y⟩
    simp [R, eq_comm]
  have hR_res : R ∈ residual (ℝ × ℝ) := by
    rw [hR_eq]
    refine countable_iInter_mem.mpr fun q ↦ residual_of_dense_open ?_ ?_
    · exact isOpen_ne_fun (continuous_fst.sub continuous_snd) continuous_const
    · refine Metric.dense_iff.mpr fun ⟨x, y⟩ r hr ↦ ?_
      by_cases hxy : x - y = (q : ℝ)
      · refine ⟨(x + r / 2, y), ?_, ?_⟩
        · rw [Metric.mem_ball, Prod.dist_eq]
          simp [abs_of_pos hr, half_lt_self hr, hr]
        · change (x + r / 2) - y ≠ (q : ℝ)
          linarith
      · exact ⟨(x, y), Metric.mem_ball_self hr, hxy⟩
  exact exists_dense_isSigmaCantor_prod_of_mem_residual hR_res

/-- Sharpness witness on `ℕ`: the countable discrete space `ℕ` contains no $\sigma$-Cantor
subset. -/
theorem not_exists_isSigmaCantor_nat : ¬ ∃ K : Set ℕ, IsSigmaCantor K := by
  rintro ⟨K, hK⟩
  exact hK.not_countable (to_countable K)

end Witnesses

end TopologicalSpace
