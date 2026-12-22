/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Baire.BanachCategory
public import PaperLib.Topology.Baire.ChoquetGame
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Topology.Baire.StrongChoquet
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Banach Category Baire Kernel, White's Product Baire Theorem, and Calbrix–Troallic's Theorem

This module develops three foundational Baire-category theorems driving joint continuity of
separately continuous maps:

1. **Banach-category nonempty open residual Baire kernel**: whenever a topological space $S$ is not
   meagre in itself, the interior of its Scheeffer–Kuratowski support
   $B := \mathrm{interior}(\mathrm{meagreSupport}(\mathrm{univ}))$ is open, nonempty, residual in
   $S$, and a Baire subspace (`TopologicalSpace.exists_nonempty_isOpen_baireSpace_of_not_isMeagre`).
2. **White's 1974 product Baire theorem**: the binary Cartesian product $X \times B$ (and
   symmetrically $B \times X$) of a Choquet space $X$ (`TopologicalSpace.IsChoquetSpace`) and an
   arbitrary Baire space $B$ (`BaireSpace`) is a Baire space
   (`TopologicalSpace.IsChoquetSpace.baireSpace_prod` and
   `TopologicalSpace.IsChoquetSpace.baireSpace_prod_right`), proved by Zorn's lemma construction of
   trees of pairwise disjoint open refinements guided by a winning Player II strategy in the Choquet
   game $G_X$.
3. **Calbrix–Troallic's 1979 joint continuity theorem**: for any separately continuous map
   $f : G \to Y \to Z$ into a pseudometrizable space $Z$ and any point $b \in Y$ with countably
   generated neighborhood filter $\mathcal{N}(b)$, the locus
   $\{x \in G \mid \mathrm{ContinuousAt}\ (\mathrm{uncurry}\ f)\ (x, b)\}$ is residual in $G$
   (`TopologicalSpace.residual_continuousAt_of_separatelyContinuous`); when $G$ is a nonempty Baire
   space, this locus is dense in $G$ and in particular nonempty
   (`TopologicalSpace.dense_continuousAt_of_separatelyContinuous_of_baireSpace` and
   `TopologicalSpace.exists_continuousAt_of_separatelyContinuous_of_baireSpace`).

We conclude with sharpness counterexamples on $\mathbb{Q}$ showing that neither White's product
theorem nor Calbrix–Troallic's joint continuity conclusion survives when the Baire hypothesis on
the second or domain factor is dropped.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `TopologicalSpace.nonempty_interior_meagreSupport_univ`,
  `TopologicalSpace.interior_meagreSupport_univ_mem_residual`,
  `TopologicalSpace.baireSpace_interior_meagreSupport_univ`,
  `TopologicalSpace.exists_nonempty_isOpen_baireSpace_of_not_isMeagre`: Banach-category open
  residual Baire kernel.
- `TopologicalSpace.IsChoquetSpace.baireSpace_prod`,
  `TopologicalSpace.IsChoquetSpace.baireSpace_prod_right`: White's 1974 product Baire theorem.
- `TopologicalSpace.residual_continuousAt_of_separatelyContinuous`,
  `TopologicalSpace.dense_continuousAt_of_separatelyContinuous_of_baireSpace`,
  `TopologicalSpace.exists_continuousAt_of_separatelyContinuous_of_baireSpace`: Calbrix–Troallic
  1979 joint continuity theorem.
- `TopologicalSpace.not_baireSpace_real_prod_rat`,
  `TopologicalSpace.exists_separatelyContinuous_rat_real_nowhere_continuousAt_zero`: sharpness
  counterexamples on $\mathbb{Q}$.

## References

- S. Banach, *Théorème sur les ensembles de première catégorie*, Fundamenta Mathematicae **16**
  (1930), 395–398, doi:10.4064/fm-16-1-395-398.
- J. C. Oxtoby, *Cartesian products of Baire spaces*, Fundamenta Mathematicae **49** (1961), no. 2,
  157–166, doi:10.4064/fm-49-2-157-166.
- H. E. White Jr., *Topological spaces that are $\alpha$-favorable for a player with perfect
  information*, TOPO 72 — General Topology and its Applications, Lecture Notes in Mathematics
  **378**, Springer, 1974, pp. 426–431, doi:10.1007/bfb0068507.
- J. Calbrix and J.-P. Troallic, *Applications séparément continues*, C. R. Acad. Sci. Paris Sér.
  A-B **288** (1979), no. 13, A647–A648.
- J. C. Oxtoby, *Measure and Category*, 2nd ed., Graduate Texts in Mathematics **2**,
  Springer-Verlag, New York, 1980, doi:10.1007/978-1-4684-9339-9.
- R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics **6**, Heldermann
  Verlag, Berlin, 1989, ISBN 3-88538-006-4, MR1039321.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.
* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).

## Tags

Baire space, Banach category theorem, Choquet space, product Baire theorem, separate continuity,
joint continuity
-/

public section

open Filter Function Set Topology

namespace TopologicalSpace

/-! ### Banach-category nonempty open residual Baire kernel -/

section BanachKernel

/-- If $S$ is non-meagre in itself, then `interior (meagreSupport Set.univ)` is nonempty. -/
theorem nonempty_interior_meagreSupport_univ {S : Type*} [TopologicalSpace S]
    (hS : ¬ IsMeagre (Set.univ : Set S)) :
    (interior (meagreSupport (Set.univ : Set S))).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hsup : meagreSupport (Set.univ : Set S) = ∅ := by
    rw [← closure_interior_meagreSupport_eq (Set.univ : Set S), hempty, closure_empty]
  exact hS (meagreSupport_eq_empty_iff.mp hsup)

/-- In any topological space $S$, `interior (meagreSupport Set.univ)` is residual in $S$. -/
theorem interior_meagreSupport_univ_mem_residual (S : Type*) [TopologicalSpace S] :
    interior (meagreSupport (Set.univ : Set S)) ∈ residual S := by
  have h1 : (meagreInterior (Set.univ : Set S))ᶜ ∈ residual S := by
    change IsMeagre (meagreInterior (Set.univ : Set S))
    simpa only [inter_univ] using isMeagre_meagreInterior_inter (Set.univ : Set S)
  have hnd : IsNowhereDense (frontier (meagreInterior (Set.univ : Set S))) := by
    rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
    exact interior_frontier (isOpen_meagreInterior (Set.univ : Set S)).isClosed_compl
  have h2 : (frontier (meagreInterior (Set.univ : Set S)))ᶜ ∈ residual S := hnd.isMeagre
  have heq : (meagreInterior (Set.univ : Set S))ᶜ ∩
      (frontier (meagreInterior (Set.univ : Set S)))ᶜ =
      interior (meagreSupport (Set.univ : Set S)) := by
    rw [← compl_union, (isOpen_meagreInterior (Set.univ : Set S)).frontier_eq, union_sdiff_self,
      union_eq_right.mpr subset_closure, ← interior_compl, meagreSupport_def]
  exact heq ▸ inter_mem h1 h2

/-- In any topological space $S$, the open kernel `interior (meagreSupport Set.univ)` is a Baire
space in the subspace topology. -/
theorem baireSpace_interior_meagreSupport_univ (S : Type*) [TopologicalSpace S] :
    BaireSpace ↥(interior (meagreSupport (Set.univ : Set S))) := by
  rw [baireSpace_iff_forall_isOpen_nonempty_not_isMeagre]
  intro U hUo hUne hUm
  let B : Set S := interior (meagreSupport (Set.univ : Set S))
  have hBo : IsOpen B := isOpen_interior
  have hV_open : IsOpen (((↑) : B → S) '' U) := hBo.isOpenEmbedding_subtypeVal.isOpenMap U hUo
  have hV_meagre : IsMeagre (((↑) : B → S) '' U) := hUm.image_val
  have hV_sub : (((↑) : B → S) '' U) ⊆ meagreInterior (Set.univ : Set S) :=
    subset_meagreInterior_of_isOpen hV_open (by rwa [inter_univ])
  obtain ⟨x, hxU⟩ := hUne
  have hx_supp : x.val ∈ meagreSupport (Set.univ : Set S) := interior_subset x.property
  obtain ⟨U', hU'o, hxU', hU'm⟩ := mem_meagreInterior_iff.mp (hV_sub (mem_image_of_mem _ hxU))
  exact mem_meagreSupport_iff.mp hx_supp U' (hU'o.mem_nhds hxU') hU'm

/-- **Banach-category nonempty open residual Baire kernel**: if $S$ is not meagre in itself, then
$S$ contains a nonempty open residual subset $B$ (specifically
$B = \mathrm{interior}(\mathrm{meagreSupport}(\mathrm{univ}))$) that is a Baire space in the
subspace topology. -/
theorem exists_nonempty_isOpen_baireSpace_of_not_isMeagre
    {S : Type*} [TopologicalSpace S] (hS : ¬ IsMeagre (Set.univ : Set S)) :
    ∃ B : Set S, IsOpen B ∧ B.Nonempty ∧ B ∈ residual S ∧ BaireSpace B :=
  ⟨interior (meagreSupport (Set.univ : Set S)), isOpen_interior,
    nonempty_interior_meagreSupport_univ hS,
    interior_meagreSupport_univ_mem_residual S,
    baireSpace_interior_meagreSupport_univ S⟩

end BanachKernel

/-! ### White's 1974 product Baire theorem -/

section WhiteProductBaire

private lemma exists_pairwiseDisjoint_dense_open_prod_subset
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (U : Opens X) (hUne : (U : Set X).Nonempty)
    (V : Opens B) (D : Set (X × B)) (hDo : IsOpen D) (hDd : Dense D) :
    ∃ 𝒞 : Set (Opens B),
      (∀ V' ∈ 𝒞, (V' : Set B).Nonempty ∧ V' ≤ V ∧
        ∃ U' : Opens X, (U' : Set X).Nonempty ∧ U' ≤ U ∧
          (U' : Set X) ×ˢ (V' : Set B) ⊆ D) ∧
      𝒞.PairwiseDisjoint (fun V' ↦ (V' : Set B)) ∧
      ∀ O : Opens B, (O : Set B).Nonempty → O ≤ V →
        ((O : Set B) ∩ ⋃ V' ∈ 𝒞, (V' : Set B)).Nonempty := by
  let Admissible : Set (Opens B) → Prop := fun 𝒞 ↦
    (∀ V' ∈ 𝒞, (V' : Set B).Nonempty ∧ V' ≤ V ∧
      ∃ U' : Opens X, (U' : Set X).Nonempty ∧ U' ≤ U ∧
        (U' : Set X) ×ˢ (V' : Set B) ⊆ D) ∧
    𝒞.PairwiseDisjoint (fun V' ↦ (V' : Set B))
  obtain ⟨𝒞, h𝒞_max⟩ := zorn_subset {𝒞 | Admissible 𝒞} fun c hc hchain ↦ by
    refine ⟨⋃₀ c, ⟨fun V' ⟨s, hsc, hVs⟩ ↦ (hc hsc).1 V' hVs, ?_⟩,
      fun _ hs ↦ subset_sUnion_of_mem hs⟩
    rintro V₁ ⟨s₁, hs₁c, hV₁⟩ V₂ ⟨s₂, hs₂c, hV₂⟩ hne
    rcases hchain.total hs₁c hs₂c with hle | hle
    · exact (hc hs₂c).2 (hle hV₁) hV₂ hne
    · exact (hc hs₁c).2 hV₁ (hle hV₂) hne
  refine ⟨𝒞, h𝒞_max.prop.1, h𝒞_max.prop.2, fun O hOne hOle ↦ ?_⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hOdisj : ∀ W ∈ 𝒞, Disjoint (O : Set B) (W : Set B) := fun W hWC ↦ by
    have hsub : (W : Set B) ⊆ ⋃ V' ∈ 𝒞, (V' : Set B) :=
      subset_biUnion_of_mem (u := fun V' : Opens B ↦ (V' : Set B)) hWC
    exact disjoint_iff_inter_eq_empty.mpr
      (eq_empty_of_subset (inter_subset_inter_right _ hsub) hempty)
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨b₀, hb₀⟩ := hOne
  obtain ⟨⟨x, b⟩, ⟨hxU, hbO⟩, hxbD⟩ := hDd.inter_open_nonempty ((U : Set X) ×ˢ (O : Set B))
    (U.isOpen.prod O.isOpen) ⟨(x₀, b₀), hx₀, hb₀⟩
  obtain ⟨U'', V'', hU''o, hV''o, hxU'', hbV'', hsubD⟩ := isOpen_prod_iff.mp hDo x b hxbD
  let U' : Opens X := U ⊓ ⟨U'', hU''o⟩
  let V' : Opens B := O ⊓ ⟨V'', hV''o⟩
  have hU'ne : (U' : Set X).Nonempty := ⟨x, hxU, hxU''⟩
  have hV'ne : (V' : Set B).Nonempty := ⟨b, hbO, hbV''⟩
  have hV'leO : V' ≤ O := inf_le_left
  have hV'not : V' ∉ 𝒞 := fun hV'C ↦
    let ⟨z, hz⟩ := hV'ne
    disjoint_left.mp ((hOdisj V' hV'C).mono_left hV'leO) hz hz
  have hins : Admissible (insert V' 𝒞) := by
    refine ⟨fun W hW ↦ hW.elim (fun hEq ↦ hEq ▸ ⟨hV'ne, hV'leO.trans hOle, U', hU'ne,
      inf_le_left, fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ hsubD ⟨hu.2, hv.2⟩⟩) (h𝒞_max.prop.1 W), ?_⟩
    exact pairwiseDisjoint_insert.mpr
      ⟨h𝒞_max.prop.2, fun W hWC _ ↦ (hOdisj W hWC).mono_left hV'leO⟩
  exact hV'not (h𝒞_max.eq_of_subset hins (subset_insert V' 𝒞) ▸ mem_insert V' 𝒞)

/-- **White's 1974 product Baire theorem**: the Cartesian product $X \times B$ of a Choquet space
$X$ and a Baire space $B$ is a Baire space. -/
instance (priority := 50) IsChoquetSpace.baireSpace_prod {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] [IsChoquetSpace X] [BaireSpace B] : BaireSpace (X × B) := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · exact baire_of_finite
  rcases isEmpty_or_nonempty B with _ | _
  · exact baire_of_finite
  obtain ⟨τ, hτ⟩ := IsChoquetSpace.exists_winningStrategy (X := X)
  refine ⟨fun D hDo hDd ↦ dense_iff_inter_open.mpr fun W hWo ⟨⟨x₀, b₀⟩, hx₀b₀⟩ ↦ ?_⟩
  obtain ⟨U₀s, V₀s, hU₀o, hV₀o, hx₀, hb₀, hUV₀⟩ := isOpen_prod_iff.mp hWo x₀ b₀ hx₀b₀
  let U₀ : Opens X := ⟨U₀s, hU₀o⟩
  let V₀ : Opens B := ⟨V₀s, hV₀o⟩
  have hU₀ne : (U₀ : Set X).Nonempty := ⟨x₀, hx₀⟩
  have hV₀ne : (V₀ : Set B).Nonempty := ⟨b₀, hb₀⟩
  -- Step 1: build the single-step pairwise disjoint open refinement selector.
  have hstep : ∀ (n : ℕ) (U : Opens X) (V : Opens B),
      ∃ (𝒞 : Set (Opens B)) (U' : Opens B → Opens X),
        ((U : Set X).Nonempty →
          (∀ V' ∈ 𝒞, (V' : Set B).Nonempty ∧ V' ≤ V ∧
            (U' V' : Set X).Nonempty ∧ U' V' ≤ U ∧
            (U' V' : Set X) ×ˢ (V' : Set B) ⊆ D n) ∧
          𝒞.PairwiseDisjoint (fun V' ↦ (V' : Set B)) ∧
          ∀ O : Opens B, (O : Set B).Nonempty → O ≤ V →
            ((O : Set B) ∩ ⋃ V' ∈ 𝒞, (V' : Set B)).Nonempty) := by
    intro n U V
    by_cases hUne : (U : Set X).Nonempty
    · obtain ⟨𝒞, hC1, hCpd, hCdense⟩ :=
        exists_pairwiseDisjoint_dense_open_prod_subset U hUne V (D n) (hDo n) (hDd n)
      have hchoose : ∀ V' : Opens B, ∃ U' : Opens X,
          V' ∈ 𝒞 → (U' : Set X).Nonempty ∧ U' ≤ U ∧ (U' : Set X) ×ˢ (V' : Set B) ⊆ D n := by
        intro V'
        by_cases hV' : V' ∈ 𝒞
        · obtain ⟨U', hU'⟩ := (hC1 V' hV').2.2
          exact ⟨U', fun _ ↦ hU'⟩
        · exact ⟨⊥, fun h ↦ False.elim (hV' h)⟩
      choose U' hU' using hchoose
      exact ⟨𝒞, U', fun _ ↦ ⟨fun V' hV' ↦ ⟨(hC1 V' hV').1, (hC1 V' hV').2.1, hU' V' hV'⟩,
        hCpd, hCdense⟩⟩
    · exact ⟨∅, fun _ ↦ ⊥, fun h ↦ False.elim (hUne h)⟩
  choose nextC nextU hnext using hstep
  -- Step 2: inductively construct the refinement tree `T` and verify pairwise disjointness.
  let T : ℕ → Set (List (Opens X) × Opens B) := fun n ↦
    Nat.rec {([U₀], V₀)} (fun k Tk ↦
      {q | ∃ p ∈ Tk, ∃ V' ∈ nextC k (τ.move p.1) p.2,
        q = (p.1 ++ [nextU k (τ.move p.1) p.2 V'], V')}) n
  have hT_props : ∀ n,
      (∀ p ∈ T n, (τ.move p.1 : Set X).Nonempty ∧ (p.2 : Set B).Nonempty ∧ p.2 ≤ V₀) ∧
      (T n).PairwiseDisjoint (fun p ↦ (p.2 : Set B)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p hp ↦ ?_, pairwiseDisjoint_singleton ([U₀], V₀) _⟩
      obtain rfl : p = ([U₀], V₀) := hp
      exact ⟨τ.move_concat_nonempty [] U₀ hU₀ne, hV₀ne, le_rfl⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rintro q ⟨p, hp, V', hV'C, rfl⟩
        obtain ⟨hp_ne, _, hp_le⟩ := ih.1 p hp
        obtain ⟨hV'ne, hV'le, hU'ne, _, _⟩ := (hnext k (τ.move p.1) p.2 hp_ne).1 V' hV'C
        exact ⟨τ.move_concat_nonempty p.1 _ hU'ne, hV'ne, hV'le.trans hp_le⟩
      · rintro q₁ ⟨p₁, hp₁, V₁', hV₁', rfl⟩ q₂ ⟨p₂, hp₂, V₂', hV₂', rfl⟩ hne
        obtain ⟨hp₁_ne, _, _⟩ := ih.1 p₁ hp₁
        obtain ⟨hp₂_ne, _, _⟩ := ih.1 p₂ hp₂
        by_cases hp : p₁ = p₂
        · subst hp
          have hVne : V₁' ≠ V₂' := fun hV ↦ hne (by simp [hV])
          exact (hnext k (τ.move p₁.1) p₁.2 hp₁_ne).2.1 hV₁' hV₂' hVne
        · have h1 := ((hnext k (τ.move p₁.1) p₁.2 hp₁_ne).1 V₁' hV₁').2.1
          have h2 := ((hnext k (τ.move p₂.1) p₂.2 hp₂_ne).1 V₂' hV₂').2.1
          exact (ih.2 hp₁ hp₂ hp).mono h1 h2
  -- Step 3: show each level union is dense in `V₀` and use `BaireSpace B` to pick `b ∈ V₀`.
  let G : ℕ → Set B := fun n ↦ ⋃ p ∈ T n, (p.2 : Set B)
  have hG_rel_dense : ∀ n (O : Opens B), (O : Set B).Nonempty → O ≤ V₀ →
      ((O : Set B) ∩ G n).Nonempty := by
    intro n
    induction n with
    | zero =>
      intro O hOne hOle
      have hG0 : G 0 = (V₀ : Set B) := by simp [G, T]
      rwa [hG0, inter_eq_self_of_subset_left hOle]
    | succ k ih =>
      intro O hOne hOle
      obtain ⟨y, hyO, hyGk⟩ := ih O hOne hOle
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hyGk
      obtain ⟨hp_ne, _, _⟩ := (hT_props k).1 p hp
      obtain ⟨z, ⟨hzO, _⟩, hzU⟩ :=
        (hnext k (τ.move p.1) p.2 hp_ne).2.2 (O ⊓ p.2) ⟨y, hyO, hyp⟩ inf_le_right
      obtain ⟨V', hV'C, hzV'⟩ := mem_iUnion₂.mp hzU
      exact ⟨z, hzO, mem_iUnion₂.mpr
        ⟨(p.1 ++ [nextU k (τ.move p.1) p.2 V'], V'), ⟨p, hp, V', hV'C, rfl⟩, hzV'⟩⟩
  let E : ℕ → Set B := fun n ↦ G n ∪ (closure (V₀ : Set B))ᶜ
  have hE_open : ∀ n, IsOpen (E n) := fun n ↦
    (isOpen_biUnion fun p _ ↦ p.2.isOpen).union isClosed_closure.isOpen_compl
  have hE_dense : ∀ n, Dense (E n) := fun n ↦ dense_iff_inter_open.mpr fun O hO hOne ↦ by
    by_cases hOV₀ : (O ∩ (V₀ : Set B)).Nonempty
    · obtain ⟨y, ⟨hyO, _⟩, hyGn⟩ := hG_rel_dense n (⟨O, hO⟩ ⊓ V₀) hOV₀ inf_le_right
      exact ⟨y, hyO, Or.inl hyGn⟩
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hOV₀
      obtain ⟨y, hyO⟩ := hOne
      exact ⟨y, hyO, Or.inr (disjoint_left.mp (hOV₀.closure_right hO) hyO)⟩
  obtain ⟨b, hbV₀, hbE⟩ := (dense_iInter_of_isOpen_nat hE_open hE_dense).inter_open_nonempty
    V₀ V₀.isOpen hV₀ne
  -- Step 4: trace the unique tree branch through `b` and apply the winning strategy `τ`.
  have hbG : ∀ n, ∃ p ∈ T n, b ∈ (p.2 : Set B) := fun n ↦
    (mem_iInter.mp hbE n).elim
      (fun hbGn ↦ let ⟨p, hp, hbp⟩ := mem_iUnion₂.mp hbGn; ⟨p, hp, hbp⟩)
      fun hbCompl ↦ False.elim (hbCompl (subset_closure hbV₀))
  choose pSeq hpSeq using hbG
  have hpSeq_uniq : ∀ n {p : List (Opens X) × Opens B},
      p ∈ T n → b ∈ (p.2 : Set B) → p = pSeq n := fun n p hp hbp ↦ by_contra fun hne ↦
    disjoint_left.mp ((hT_props n).2 hp (hpSeq n).1 hne) hbp (hpSeq n).2
  have hpSeq_zero : pSeq 0 = ([U₀], V₀) := (hpSeq 0).1
  have hStep : ∀ n, ∃ V' ∈ nextC n (τ.move (pSeq n).1) (pSeq n).2,
      pSeq (n + 1) =
        ((pSeq n).1 ++ [nextU n (τ.move (pSeq n).1) (pSeq n).2 V'], V') := by
    intro n
    obtain ⟨p', hp', V', hV'C, hEq⟩ := (hpSeq (n + 1)).1
    have hp'_ne : (τ.move p'.1 : Set X).Nonempty := ((hT_props n).1 p' hp').1
    have hV'le : V' ≤ p'.2 := ((hnext n (τ.move p'.1) p'.2 hp'_ne).1 V' hV'C).2.1
    have hbp' : b ∈ (p'.2 : Set B) := hV'le (by simpa [hEq] using (hpSeq (n + 1)).2)
    have hp'_eq : p' = pSeq n := hpSeq_uniq n hp' hbp'
    subst hp'_eq
    exact ⟨V', hV'C, hEq⟩
  choose VSeq hVSeq_mem hpSeq_succ using hStep
  let U : ℕ → Opens X := fun n ↦
    Nat.rec U₀ (fun k _ ↦ nextU k (τ.move (pSeq k).1) (pSeq k).2 (VSeq k)) n
  have hpSeq_fst : ∀ n, (pSeq n).1 = List.ofFn (fun i : Fin (n + 1) ↦ U i) := fun n ↦ by
    induction n with
    | zero =>
      rw [hpSeq_zero]
      simp [U]
    | succ k ih =>
      rw [hpSeq_succ k]
      change (pSeq k).1 ++ [U (k + 1)] = _
      rw [ih]
      symm
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
  have hpn_ne : ∀ n, (τ.move (pSeq n).1 : Set X).Nonempty := fun n ↦
    ((hT_props n).1 (pSeq n) (hpSeq n).1).1
  have hU_legal : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦ by
    obtain ⟨_, _, hUne, hUle, _⟩ :=
      (hnext n (τ.move (pSeq n).1) (pSeq n).2 (hpn_ne n)).1 (VSeq n) (hVSeq_mem n)
    rw [← hpSeq_fst n]
    exact ⟨hUne, hUle⟩
  obtain ⟨x, hx⟩ := (τ.isWinning_iff_iInter_nonempty.mp hτ) U hU₀ne hU_legal
  refine ⟨(x, b), hUV₀ ⟨mem_iInter.mp hx 0, hbV₀⟩, mem_iInter.mpr fun n ↦ ?_⟩
  obtain ⟨_, _, _, _, hsubD⟩ :=
    (hnext n (τ.move (pSeq n).1) (pSeq n).2 (hpn_ne n)).1 (VSeq n) (hVSeq_mem n)
  have hbV : b ∈ (VSeq n : Set B) := by
    have hb_succ := (hpSeq (n + 1)).2
    rwa [hpSeq_succ n] at hb_succ
  exact hsubD ⟨mem_iInter.mp hx (n + 1), hbV⟩

/-- Symmetric form of White's 1974 product Baire theorem: the Cartesian product $B \times X$ of a
Baire space $B$ and a Choquet space $X$ is a Baire space. -/
theorem IsChoquetSpace.baireSpace_prod_right {B X : Type*} [TopologicalSpace B]
    [TopologicalSpace X] [BaireSpace B] [IsChoquetSpace X] : BaireSpace (B × X) :=
  (Homeomorph.prodComm B X).isOpenEmbedding.baireSpace

end WhiteProductBaire

/-! ### Calbrix–Troallic's 1979 joint continuity theorem -/

section CalbrixTroallic

private lemma iUnion_interior_mem_residual_of_isClosed_cover {G : Type*} [TopologicalSpace G]
    {F : ℕ → Set G} (hFc : ∀ n, IsClosed (F n)) (hcov : ⋃ n, F n = Set.univ) :
    (⋃ n, interior (F n)) ∈ residual G := by
  have hmem : (⋂ n, (frontier (F n))ᶜ) ∈ residual G :=
    countable_iInter_mem.mpr fun n ↦
      residual_of_dense_open isClosed_frontier.isOpen_compl <| by
        rw [dense_iff_closure_eq, closure_compl, interior_frontier (hFc n), compl_empty]
  refine mem_of_superset hmem fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov.ge (mem_univ x))
  exact mem_iUnion.mpr ⟨n, self_sdiff_frontier (F n) ▸ ⟨hn, mem_iInter.mp hx n⟩⟩

/-- **Calbrix–Troallic's 1979 joint continuity theorem** (unconditional residual form): if
$f : G \to Y \to Z$ is separately continuous into a pseudometrizable space $Z$ and
$\mathcal{N}(b)$ is countably generated at $b \in Y$, then the joint continuity locus
$\{x \in G \mid \mathrm{ContinuousAt}\ (\mathrm{uncurry}\ f)\ (x, b)\}$ belongs to `residual G`.
-/
theorem residual_continuousAt_of_separatelyContinuous
    {G Y Z : Type*} [TopologicalSpace G] [TopologicalSpace Y]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] {b : Y}
    [(𝓝 b).IsCountablyGenerated] {f : G → Y → Z}
    (hfx : ∀ x, Continuous (f x)) (hfy : ∀ y, Continuous (fun x ↦ f x y)) :
    {x : G | ContinuousAt (Function.uncurry f) (x, b)} ∈ residual G := by
  let _ : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  obtain ⟨V, hV⟩ := (𝓝 b).exists_antitone_basis
  let F : ℕ → ℕ → Set G := fun k n ↦
    {x : G | ∀ y ∈ V n, dist (f x y) (f x b) ≤ ((k : ℝ) + 1)⁻¹}
  have hFc : ∀ k n, IsClosed (F k n) := fun k n ↦ by
    have heq : F k n = ⋂ y : V n, {x : G | dist (f x y.val) (f x b) ≤ ((k : ℝ) + 1)⁻¹} := by
      ext x
      simp [F]
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_Iic.preimage ((hfy y.val).dist (hfy b))
  have hFcov : ∀ k, ⋃ n, F k n = Set.univ := fun k ↦ eq_univ_iff_forall.mpr fun x ↦ by
    have hmem : {y : Y | dist (f x y) (f x b) < ((k : ℝ) + 1)⁻¹} ∈ 𝓝 b :=
      ((hfx x).continuousAt.dist continuousAt_const)
        (Iio_mem_nhds (by simp only [dist_self]; positivity))
    obtain ⟨n, hn⟩ := hV.mem_iff.mp hmem
    exact mem_iUnion.mpr ⟨n, fun y hy ↦ (hn hy).le⟩
  have hres : (⋂ k, ⋃ n, interior (F k n)) ∈ residual G :=
    countable_iInter_mem.mpr fun k ↦
      iUnion_interior_mem_residual_of_isClosed_cover (hFc k) (hFcov k)
  refine mem_of_superset hres fun x hx ↦ ?_
  rw [mem_ofPred_eq, ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have hk' : ((k : ℝ) + 1)⁻¹ < ε / 3 := by simpa only [one_div] using hk
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
  have hU₁ : (fun x' ↦ f x' b) ⁻¹' Metric.ball (f x b) (ε / 3) ∈ 𝓝 x :=
    (hfy b).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (f x b) (show 0 < ε / 3 by positivity))
  filter_upwards [prod_mem_nhds (inter_mem (isOpen_interior.mem_nhds hxn) hU₁) (hV.mem n)]
    with ⟨x', y'⟩ ⟨⟨hx'int, hx'U⟩, hy'V⟩
  have h1 : dist (f x' y') (f x' b) ≤ ((k : ℝ) + 1)⁻¹ := interior_subset hx'int y' hy'V
  have h2 : dist (f x' b) (f x b) < ε / 3 := Metric.mem_ball.mp hx'U
  calc
    dist (Function.uncurry f (x', y')) (Function.uncurry f (x, b))
      = dist (f x' y') (f x b) := rfl
    _ ≤ dist (f x' y') (f x' b) + dist (f x' b) (f x b) := dist_triangle _ _ _
    _ < ε / 3 + ε / 3 := add_lt_add (h1.trans_lt hk') h2
    _ < ε := by linarith

/-- Dense joint continuity locus in Calbrix–Troallic's 1979 theorem on a Baire domain. -/
theorem dense_continuousAt_of_separatelyContinuous_of_baireSpace
    {G Y Z : Type*} [TopologicalSpace G] [BaireSpace G] [TopologicalSpace Y]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] {b : Y}
    [(𝓝 b).IsCountablyGenerated] {f : G → Y → Z}
    (hfx : ∀ x, Continuous (f x)) (hfy : ∀ y, Continuous (fun x ↦ f x y)) :
    Dense {x : G | ContinuousAt (Function.uncurry f) (x, b)} :=
  dense_of_mem_residual (residual_continuousAt_of_separatelyContinuous hfx hfy)

/-- **Calbrix–Troallic's 1979 joint continuity theorem** (point-existence corollary): if $G$ is a
nonempty Baire space, $f : G \to Y \to Z$ is separately continuous into a pseudometrizable space
$Z$, and $\mathcal{N}(b)$ is countably generated at $b \in Y$, then there exists $a \in G$ such
that $\mathrm{uncurry}\ f$ is jointly continuous at $(a, b)$. -/
theorem exists_continuousAt_of_separatelyContinuous_of_baireSpace
    {G Y Z : Type*} [TopologicalSpace G] [BaireSpace G] [Nonempty G] [TopologicalSpace Y]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] {b : Y}
    [(𝓝 b).IsCountablyGenerated] {f : G → Y → Z}
    (hfx : ∀ x, Continuous (f x)) (hfy : ∀ y, Continuous (fun x ↦ f x y)) :
    ∃ a : G, ContinuousAt (Function.uncurry f) (a, b) :=
  (dense_continuousAt_of_separatelyContinuous_of_baireSpace hfx hfy).nonempty

end CalbrixTroallic

/-! ### Sharpness counterexamples -/

section Counterexamples

/-- Sharpness counterexample for White's product Baire theorem: dropping the Baire hypothesis on
the second factor fails on $\mathbb{R} \times \mathbb{Q}$ (even though $\mathbb{R}$ is a strong
Choquet space). -/
theorem not_baireSpace_real_prod_rat : ¬ BaireSpace (ℝ × ℚ) := fun h ↦ by
  let _ : BaireSpace (ℝ × ℚ) := h
  have hq : BaireSpace ℚ := IsOpenQuotientMap.baireSpace (X := ℝ × ℚ) (Y := ℚ) (f := Prod.snd)
    { continuous := continuous_snd
      isOpenMap := isOpenMap_snd
      surjective := Prod.snd_surjective }
  exact not_baireSpace_rat hq

private lemma exists_rat_gt_encode_btwn (q : ℚ) (n : ℕ) :
    ∃ x : ℚ, n < Encodable.encode x ∧ (q : ℝ) < (x : ℝ) ∧
      (x : ℝ) < (q : ℝ) + 1 / ((n : ℝ) + 1) := by
  let S : Set ℚ := {x : ℚ | Encodable.encode x ≤ n}
  have hS_fin : S.Finite := (finite_le_nat n).preimage Encodable.encode_injective.injOn
  let seq : ℕ → ℚ := fun k ↦ q + 1 / ((n : ℚ) + (k : ℚ) + 2)
  have hseq_inj : Injective seq := fun k₁ k₂ h ↦ by
    have h1 : (1 : ℚ) / ((n : ℚ) + (k₁ : ℚ) + 2) = 1 / ((n : ℚ) + (k₂ : ℚ) + 2) :=
      add_left_cancel h
    have hden : (n : ℚ) + (k₁ : ℚ) + 2 = (n : ℚ) + (k₂ : ℚ) + 2 := by
      simpa only [one_div, inv_inj] using h1
    exact Nat.cast_injective (add_left_cancel (add_right_cancel hden))
  obtain ⟨_, ⟨k, rfl⟩, hkS⟩ :=
    ((Set.infinite_range_of_injective hseq_inj).sdiff hS_fin).nonempty
  refine ⟨seq k, not_le.mp hkS, ?_, ?_⟩
  · change ((q : ℚ) : ℝ) < ((q + 1 / ((n : ℚ) + (k : ℚ) + 2) : ℚ) : ℝ)
    push_cast
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + (k : ℝ) + 2) := by positivity
    linarith
  · change ((q + 1 / ((n : ℚ) + (k : ℚ) + 2) : ℚ) : ℝ) < (q : ℝ) + 1 / ((n : ℝ) + 1)
    push_cast
    have hlt : 1 / ((n : ℝ) + (k : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith

private lemma pairwise_disjoint_Ioo_harmonic :
    Pairwise (Disjoint on fun n : ℕ ↦ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) := by
  have hlt_disj : ∀ {i j : ℕ}, i < j →
      Disjoint (Set.Ioo (1 / ((i : ℝ) + 2)) (1 / ((i : ℝ) + 1)))
        (Set.Ioo (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) := by
    intro i j hlt
    refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
    have hij' : (j : ℝ) + 1 ≥ (i : ℝ) + 2 := by
      exact_mod_cast (show i + 2 ≤ j + 1 by omega)
    have hbj_le_ai : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hij'
    linarith [hyi.1, hyj.2]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- Sharpness counterexample for Calbrix–Troallic's theorem: dropping `BaireSpace` on the domain
fails on $\mathbb{Q}$, which admits a separately continuous function
$f : \mathbb{Q} \to \mathbb{R} \to \mathbb{R}$ that is jointly discontinuous at $(x, 0)$ for every
$x \in \mathbb{Q}$. -/
theorem exists_separatelyContinuous_rat_real_nowhere_continuousAt_zero :
    ∃ f : ℚ → ℝ → ℝ,
      (∀ x, Continuous (f x)) ∧
      (∀ y, Continuous (fun x ↦ f x y)) ∧
      ∀ x : ℚ, ¬ ContinuousAt (Function.uncurry f) (x, 0) := by
  classical
  -- Step 1: enumerate `ℚ × ℕ`, pick `x n` approximating `q n` outside `{z | encode z ≤ n}`,
  -- and build rational tent functions `ψ n`.
  obtain ⟨p, hp⟩ := exists_surjective_nat (ℚ × ℕ)
  let q : ℕ → ℚ := fun n ↦ (p n).1
  let S : ℕ → Set ℚ := fun n ↦ {x : ℚ | Encodable.encode x ≤ n}
  have hS_fin : ∀ n, (S n).Finite := fun n ↦
    (finite_le_nat n).preimage Encodable.encode_injective.injOn
  have hx_ex : ∀ n : ℕ, ∃ x : ℚ,
      n < Encodable.encode x ∧ (q n : ℝ) < (x : ℝ) ∧ (x : ℝ) < (q n : ℝ) + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_rat_gt_encode_btwn (q n) n
  choose x hx_enc hx_gt hx_lt using hx_ex
  have hx_notS : ∀ n, x n ∉ S n := fun n h ↦ not_le_of_gt (hx_enc n) h
  have hr_ex : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ Metric.ball (x n) r ⊆ (S n)ᶜ := fun n ↦
    Metric.isOpen_iff.mp (hS_fin n).isClosed.isOpen_compl (x n) (hx_notS n)
  choose r hr_pos hr_sub using hr_ex
  let ψ : ℕ → ℚ → ℝ := fun n z ↦ max 0 (1 - dist z (x n) / r n)
  have hψ_cont : ∀ n, Continuous (ψ n) := fun n ↦
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const _))
  have hψ_self : ∀ n, ψ n (x n) = 1 := fun n ↦ by simp [ψ]
  have hψ_zero_S : ∀ n z, z ∈ S n → ψ n z = 0 := fun n z hzS ↦ by
    have hge : r n ≤ dist z (x n) := by
      by_contra hlt
      exact hr_sub n (Metric.mem_ball.mpr (not_le.mp hlt)) hzS
    have hle : 1 - dist z (x n) / r n ≤ 0 := by
      rw [sub_nonpos, one_le_div (hr_pos n)]
      exact hge
    simp [ψ, hle]
  -- Step 2: build real tent functions `θ n` supported on pairwise disjoint intervals `(a n, b n)`.
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let m : ℕ → ℝ := fun n ↦ (a n + b n) / 2
  let ρ : ℕ → ℝ := fun n ↦ (b n - a n) / 2
  have ha_lt_b : ∀ n, a n < b n := fun n ↦
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ half_pos (sub_pos.mpr (ha_lt_b n))
  let θ : ℕ → ℝ → ℝ := fun n y ↦ max 0 (1 - |y - m n| / ρ n)
  have hθ_cont : ∀ n, Continuous (θ n) := fun n ↦
    continuous_const.max
      (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))
  have hθ_mid : ∀ n, θ n (m n) = 1 := fun n ↦ by simp [θ]
  have hθ_supp : ∀ n y, θ n y ≠ 0 → y ∈ Set.Ioo (a n) (b n) := fun n y hy ↦ by
    have hpos : 0 < 1 - |y - m n| / ρ n := by
      by_contra hle
      exact hy (by simp [θ, not_lt.mp hle])
    have hlt : |y - m n| < ρ n := (div_lt_one (hρ_pos n)).mp (by linarith)
    rw [abs_sub_lt_iff] at hlt
    exact ⟨by dsimp [m, ρ] at hlt; linarith, by dsimp [m, ρ] at hlt; linarith⟩
  have hIoo_disj : Pairwise (Disjoint on fun n ↦ Set.Ioo (a n) (b n)) :=
    pairwise_disjoint_Ioo_harmonic
  -- Step 3: assemble the finite-sum kernel `f` and verify separate continuity in each variable.
  let f : ℚ → ℝ → ℝ := fun z y ↦ ∑ n ∈ Finset.range (Encodable.encode z), ψ n z * θ n y
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z
    have hsum : ∀ s : Finset ℕ, Continuous fun y : ℝ ↦ ∑ n ∈ s, ψ n z * θ n y := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | insert k t hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact (continuous_const.mul (hθ_cont k)).add ih
    exact hsum (Finset.range (Encodable.encode z))
  · intro y
    by_cases hex : ∃ N : ℕ, θ N y ≠ 0
    · obtain ⟨N, hNy⟩ := hex
      have hzero : ∀ n : ℕ, n ≠ N → θ n y = 0 := fun n hnN ↦ by
        by_contra hny
        exact Set.disjoint_left.mp (hIoo_disj hnN) (hθ_supp n y hny) (hθ_supp N y hNy)
      have heq : (fun z : ℚ ↦ f z y) = fun z : ℚ ↦ ψ N z * θ N y := by
        funext z
        dsimp only [f]
        by_cases hN : N ∈ Finset.range (Encodable.encode z)
        · exact Finset.sum_eq_single N (fun n _ hn ↦ by simp [hzero n hn])
            fun h ↦ False.elim (h hN)
        · have hzS : z ∈ S N := not_lt.mp (by simpa only [Finset.mem_range] using hN)
          have hsum0 : ∑ n ∈ Finset.range (Encodable.encode z), ψ n z * θ n y = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              have hnN : n ≠ N := fun h ↦ hN (h ▸ hn)
              simp [hzero n hnN]
          rw [hsum0, hψ_zero_S N z hzS, zero_mul]
      rw [heq]
      exact (hψ_cont N).mul continuous_const
    · push Not at hex
      have heq : (fun z : ℚ ↦ f z y) = fun _ ↦ 0 := by
        funext z
        exact Finset.sum_eq_zero fun n _ ↦ by simp [hex n]
      rw [heq]
      exact continuous_const
  -- Step 4: refute joint continuity at `(z, 0)` using `(x n, m n)` with `q n = z` and `n > M`.
  · intro z hc
    have hfz0 : f z 0 = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have h0 : θ n 0 = 0 := by
        by_contra hnz
        have hmem := hθ_supp n 0 hnz
        have hpos : (0 : ℝ) < a n := by positivity
        linarith [hmem.1]
      simp [h0]
    rw [ContinuousAt, Metric.tendsto_nhds] at hc
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hc 1 zero_lt_one)
    obtain ⟨δ₁, hδ₁, hUball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ₂, hδ₂, hVball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (lt_min hδ₁ hδ₂)
    choose g hg using fun k : ℕ ↦ hp (z, k)
    have hg_inj : Injective g := fun k₁ k₂ heq ↦
      congrArg Prod.snd ((hg k₁).symm.trans (congrArg p heq |>.trans (hg k₂)))
    have hT_inf : {n : ℕ | q n = z}.Infinite :=
      (Set.infinite_range_of_injective hg_inj).mono <| by
        rintro _ ⟨k, rfl⟩
        exact congrArg Prod.fst (hg k)
    obtain ⟨n, hqn, hnM⟩ := (hT_inf.sdiff (finite_le_nat M)).nonempty
    have hMn : M < n := Nat.lt_of_not_ge hnM
    have hinv_lt : 1 / ((n : ℝ) + 1) < min δ₁ δ₂ := by
      refine lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity) ?_) hM.le
      exact_mod_cast (by omega : M + 1 < n + 1)
    have hx_mem : x n ∈ U := hUball <| by
      rw [Metric.mem_ball, Rat.dist_eq, abs_of_pos (sub_pos.mpr ((hqn ▸ hx_gt n)))]
      linarith [hqn ▸ hx_lt n, hinv_lt.trans_le (min_le_left δ₁ δ₂)]
    have hm_mem : m n ∈ V := hVball <| by
      have hm_pos : 0 < m n := by dsimp [m, a, b]; positivity
      have hm_lt : m n < b n := by dsimp [m]; linarith [ha_lt_b n]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hm_pos]
      exact hm_lt.trans (hinv_lt.trans_le (min_le_right δ₁ δ₂))
    have hn_mem : n ∈ Finset.range (Encodable.encode (x n)) := Finset.mem_range.mpr (hx_enc n)
    have hf_val : f (x n) (m n) = 1 := by
      have hzero : ∀ k : ℕ, k ≠ n → θ k (m n) = 0 := fun k hkn ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hIoo_disj hkn) (hθ_supp k (m n) hne)
          (hθ_supp n (m n) (by simp [hθ_mid n]))
      dsimp only [f]
      rw [Finset.sum_eq_single n (fun k _ hk ↦ by simp [hzero k hk])
        (fun h ↦ False.elim (h hn_mem)), hψ_self n, hθ_mid n, mul_one]
    have hdist : dist (Function.uncurry f (x n, m n)) (Function.uncurry f (z, 0)) < 1 :=
      hUV (Set.mk_mem_prod hx_mem hm_mem)
    change dist (f (x n) (m n)) (f z 0) < 1 at hdist
    rw [hf_val, hfz0, Real.dist_eq, sub_zero, abs_one] at hdist
    exact lt_irrefl (1 : ℝ) hdist

end Counterexamples

end TopologicalSpace
