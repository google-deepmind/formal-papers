module

public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.Compactness.Michael
public import PaperLib.Topology.Separation.PSpace

import Mathlib.Topology.TietzeExtension

/-!
# Countably Paracompact Spaces, Feebly Compact Spaces, and Pseudocompactness

This module develops countably paracompact spaces (`CountablyParacompactSpace`) and feebly compact
spaces (`FeeblyCompactSpace`), proving Ishikawa's separation-free four-way characterization,
permanence properties (closed embeddings, homeomorphisms, Lindelöf upgrading, and compact products),
Dowker's normal shrinking and closed-refinement theorem, separation-free equivalences and extreme
value attainment for feebly compact and pseudocompact spaces (`TopologicalSpace.IsPseudocompact`),
the Colmez--Hewitt--Glicksberg theorem on completely regular spaces, Hewitt's theorem on normal
$T_1$, normal $T_1$ metacompact, and paracompact Hausdorff spaces, and strictness witnesses on
`TopologicalSpace.CocountableSetNat`.

## Main declarations

- `CountablyParacompactSpace`, `countablyParacompactSpace_iff`, `FeeblyCompactSpace`,
  `feeblyCompactSpace_iff`: countable paracompactness and feeble compactness.
- `CountablyParacompactSpace.precise_refinement`,
  `CountablyParacompactSpace.precise_refinement_set`,
  `countablyParacompactSpace_tfae`, `countablyParacompactSpace_tfae_of_normalSpace`: precise
  refinements, Ishikawa's four-way characterization, and Dowker's normal three-way characterization.
- `ParacompactSpace.toCountablyParacompactSpace`,
  `CountablyCompactSpace.toCountablyParacompactSpace`,
  `paracompactSpace_of_lindelofSpace_countablyParacompactSpace`,
  `Topology.IsClosedEmbedding.countablyParacompactSpace`, `IsClosed.countablyParacompactSpace`,
  `Homeomorph.countablyParacompactSpace_iff`,
  `instCountablyParacompactSpaceProdOfCompactSpaceLeft`,
  `instCountablyParacompactSpaceProdOfCompactSpaceRight`: hierarchy and permanence.
- `feeblyCompactSpace_tfae`, `TopologicalSpace.isPseudocompact_iff_forall_isCompact_range`,
  `TopologicalSpace.IsPseudocompact.exists_isMaxOn`,
  `TopologicalSpace.IsPseudocompact.exists_isMinOn`,
  `CountablyCompactSpace.toFeeblyCompactSpace`, `FeeblyCompactSpace.toIsPseudocompact`:
  separation-free equivalences and hierarchy for feebly compact and pseudocompact spaces.
- `FeeblyCompactSpace.of_isPseudocompact`, `feeblyCompactSpace_iff_isPseudocompact`,
  `TopologicalSpace.isPseudocompact_tfae_of_completelyRegularSpace`,
  `CountablyCompactSpace.of_isPseudocompact`, `countablyCompactSpace_tfae_of_normalSpace`,
  `compactSpace_tfae_of_normalSpace_metacompactSpace`,
  `compactSpace_tfae_of_paracompactSpace_t2Space`: Colmez--Hewitt--Glicksberg and Hewitt theorems.
- `TopologicalSpace.instT1SpaceCocountableSetNat`,
  `TopologicalSpace.instLindelofSpaceCocountableSetNat`,
  `TopologicalSpace.instFeeblyCompactSpaceCocountableSetNat`,
  `TopologicalSpace.not_countablyCompactSpace_cocountableSetNat`,
  `TopologicalSpace.not_countablyParacompactSpace_cocountableSetNat`,
  `TopologicalSpace.not_metacompactSpace_cocountableSetNat`: cocountable witnesses.
-/

public section

open Filter Function Set Topology

universe u v w

section Definitions

/-- A topological space $X$ is *countably paracompact* if every countable open cover
$(U_n)_{n \in \mathbb{N}}$ of $X$ admits a locally finite open refinement covering $X$. -/
class CountablyParacompactSpace (X : Type v) [TopologicalSpace X] : Prop where
  /-- Every $\mathbb{N}$-indexed open cover of $X$ admits a locally finite open refinement. -/
  locallyFinite_refinement_nat :
    ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
      ∃ (β : Type v) (V : β → Set X),
        (∀ b, IsOpen (V b)) ∧ (⋃ b, V b = univ) ∧ LocallyFinite V ∧ ∀ b, ∃ n, V b ⊆ U n

/-- Unfolding characterization of `CountablyParacompactSpace`. -/
@[simp, grind =]
theorem countablyParacompactSpace_iff {X : Type v} [TopologicalSpace X] :
    CountablyParacompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
        ∃ (β : Type v) (V : β → Set X),
          (∀ b, IsOpen (V b)) ∧ (⋃ b, V b = univ) ∧ LocallyFinite V ∧ ∀ b, ∃ n, V b ⊆ U n :=
  ⟨fun h ↦ h.locallyFinite_refinement_nat, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is *feebly compact* if every locally finite sequence
$(U_n)_{n \in \mathbb{N}}$ of open subsets of $X$ has only finitely many nonempty terms. -/
class FeeblyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every locally finite $\mathbb{N}$-indexed open family in $X$ has finitely many nonempty
  members. -/
  finite_nonempty_of_locallyFinite_nat :
    ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → LocallyFinite U → {n : ℕ | (U n).Nonempty}.Finite

/-- Unfolding characterization of `FeeblyCompactSpace`. -/
@[simp, grind =]
theorem feeblyCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    FeeblyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → LocallyFinite U →
        {n : ℕ | (U n).Nonempty}.Finite :=
  ⟨fun h ↦ h.finite_nonempty_of_locallyFinite_nat, fun h ↦ ⟨h⟩⟩

end Definitions

section IshikawaRefinement

variable {X : Type v} [TopologicalSpace X]

/-- In a countably paracompact space, every countable open cover $(u_i)_{i \in \iota}$ admits a
precise locally finite open refinement $(v_i)_{i \in \iota}$ with $v_i \subseteq u_i$. -/
theorem CountablyParacompactSpace.precise_refinement [CountablyParacompactSpace X]
    {ι : Type*} [Countable ι] (u : ι → Set X) (uo : ∀ i, IsOpen (u i)) (uc : ⋃ i, u i = univ) :
    ∃ v : ι → Set X,
      (∀ i, IsOpen (v i)) ∧ (⋃ i, v i = univ) ∧ LocallyFinite v ∧ ∀ i, v i ⊆ u i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨u, uo, uc, locallyFinite_of_finite u, fun _ ↦ Subset.rfl⟩
  | inr _ =>
    obtain ⟨g, hg⟩ := exists_surjective_nat ι
    obtain ⟨β, W, hWo, hWcov, hWlf, hWu⟩ :=
      CountablyParacompactSpace.locallyFinite_refinement_nat (fun n ↦ u (g n))
        (fun n ↦ uo (g n)) (by rw [hg.iUnion_comp, uc])
    choose σ hσ using hWu
    let ind : β → ι := fun b ↦ g (σ b)
    choose b_of hb_of using iUnion_eq_univ_iff.mp hWcov
    refine ⟨fun i ↦ ⋃ (b : β) (_ : ind b = i), W b,
      fun _ ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hWo b, ?_, ?_, ?_⟩
    · simp only [eq_univ_iff_forall, mem_iUnion]
      exact fun x ↦ ⟨ind (b_of x), b_of x, rfl, hb_of x⟩
    · intro x
      obtain ⟨O, hxO, hOfin⟩ := hWlf x
      refine ⟨O, hxO, (hOfin.image ind).subset fun i ⟨y, hyV, hyO⟩ ↦ ?_⟩
      obtain ⟨b, rfl, hyWb⟩ := mem_iUnion₂.mp hyV
      exact mem_image_of_mem ind ⟨y, hyWb, hyO⟩
    · rintro i x hx
      obtain ⟨b, rfl, hxWb⟩ := mem_iUnion₂.mp hx
      exact hσ b hxWb

/-- In a countably paracompact space, every countable open cover of a closed subset $s \subseteq X$
admits a precise locally finite open refinement indexed by the same countable type. -/
theorem CountablyParacompactSpace.precise_refinement_set [CountablyParacompactSpace X]
    {ι : Type*} [Countable ι] {s : Set X} (hs : IsClosed s) (u : ι → Set X)
    (uo : ∀ i, IsOpen (u i)) (us : s ⊆ ⋃ i, u i) :
    ∃ v : ι → Set X,
      (∀ i, IsOpen (v i)) ∧ (s ⊆ ⋃ i, v i) ∧ LocallyFinite v ∧ ∀ i, v i ⊆ u i := by
  have uc : (⋃ i : Option ι, Option.elim' sᶜ u i) = univ :=
    Subset.antisymm (subset_univ _) (by
      rw [← compl_union_self s, iUnion_option]; exact union_subset_union_right sᶜ us)
  obtain ⟨v, vo, vc, vf, vu⟩ :=
    CountablyParacompactSpace.precise_refinement (Option.elim' sᶜ u)
      (Option.forall.mpr ⟨hs.isOpen_compl, uo⟩) uc
  refine ⟨v ∘ some, fun i ↦ vo (some i), ?_, vf.comp_injective (Option.some_injective ι),
    fun i ↦ vu (some i)⟩
  rw [iUnion_option, ← compl_subset_iff_union] at vc
  exact (subset_compl_comm.mp (vu none)).trans vc

private lemma countablyParacompact_of_precise_refinement
    (h : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
      ∃ V : ℕ → Set X,
        (∀ n, IsOpen (V n)) ∧ (⋃ n, V n = univ) ∧ LocallyFinite V ∧ ∀ n, V n ⊆ U n) :
    CountablyParacompactSpace X := ⟨fun U hUo hUcov ↦ by
  obtain ⟨V, hVo, hVcov, hVlf, hVU⟩ := h U hUo hUcov
  refine ⟨ULift.{v} ℕ, V ∘ Equiv.ulift, fun b ↦ hVo (Equiv.ulift b), ?_,
    Equiv.ulift.locallyFinite_comp_iff.mpr hVlf, fun b ↦ ⟨Equiv.ulift b, hVU (Equiv.ulift b)⟩⟩
  rw [Function.comp_def, Equiv.ulift.surjective.iUnion_comp, hVcov]⟩

private lemma monotone_open_cover_of_precise_refinement
    (h : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
      ∃ V : ℕ → Set X,
        (∀ n, IsOpen (V n)) ∧ (⋃ n, V n = univ) ∧ LocallyFinite V ∧ ∀ n, V n ⊆ U n)
    (W : ℕ → Set X) (hWo : ∀ n, IsOpen (W n)) (hWmono : Monotone W) (hWcov : ⋃ n, W n = univ) :
    ∃ F : ℕ → Set X,
      (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ W n) ∧ (⋃ n, interior (F n) = univ) := by
  obtain ⟨V, hVo, hVcov, hVlf, hVW⟩ := h W hWo hWcov
  refine ⟨fun n ↦ (⋃ m > n, V m)ᶜ,
    fun _ ↦ (isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ hVo m).isClosed_compl,
    fun n x hxF ↦ ?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · obtain ⟨k, hxk⟩ := iUnion_eq_univ_iff.mp hVcov x
    exact hWmono (by by_contra hlt; exact hxF (mem_iUnion₂.mpr ⟨k, Nat.lt_of_not_ge hlt, hxk⟩))
      (hVW k hxk)
  · obtain ⟨t, htx, htfin⟩ := hVlf x
    obtain ⟨N, hN⟩ := htfin.bddAbove
    refine mem_iUnion.mpr ⟨N, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset htx ?_)⟩
    intro y hyt hyU
    obtain ⟨m, hmN, hyVm⟩ := mem_iUnion₂.mp hyU
    exact Nat.not_le.mpr hmN (hN ⟨y, hyVm, hyt⟩)

private lemma precise_refinement_of_monotone_open_cover
    (h : ∀ W : ℕ → Set X, (∀ n, IsOpen (W n)) → Monotone W → (⋃ n, W n = univ) →
      ∃ F : ℕ → Set X,
        (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ W n) ∧ (⋃ n, interior (F n) = univ))
    (U : ℕ → Set X) (hUo : ∀ n, IsOpen (U n)) (hUcov : ⋃ n, U n = univ) :
    ∃ V : ℕ → Set X,
      (∀ n, IsOpen (V n)) ∧ (⋃ n, V n = univ) ∧ LocallyFinite V ∧ ∀ n, V n ⊆ U n := by
  classical
  let W : ℕ → Set X := fun n ↦ ⋃ k ∈ {k | k ≤ n}, U k
  have hWcov : ⋃ n, W n = univ := eq_univ_iff_forall.mpr fun x ↦
    let ⟨n, hxn⟩ := iUnion_eq_univ_iff.mp hUcov x
    mem_iUnion.mpr ⟨n, mem_biUnion (le_refl n) hxn⟩
  obtain ⟨F, hFc, hFW, hFint⟩ := h W (fun _ ↦ isOpen_biUnion fun k _ ↦ hUo k)
    (fun _ _ hmn ↦ biUnion_subset_biUnion_left fun _ hk ↦ hk.trans hmn) hWcov
  let H : ℕ → Set X := fun n ↦ ⋃ k ∈ {k | k < n}, F k
  refine ⟨fun n ↦ U n \ H n,
    fun n ↦ (hUo n).sdiff ((finite_lt_nat n).isClosed_biUnion fun k _ ↦ hFc k),
    eq_univ_iff_forall.mpr fun x ↦ ?_, fun x ↦ ?_, fun _ ↦ sdiff_subset⟩
  · have hex : ∃ n, x ∈ U n := iUnion_eq_univ_iff.mp hUcov x
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, fun hxH ↦ ?_⟩
    obtain ⟨k, hkn₀, hxFk⟩ := mem_iUnion₂.mp hxH
    obtain ⟨j, hjk, hxUj⟩ := mem_iUnion₂.mp (hFW k hxFk)
    exact Nat.find_min hex (Nat.lt_of_le_of_lt hjk hkn₀) hxUj
  · obtain ⟨m, hxm⟩ := iUnion_eq_univ_iff.mp hFint x
    refine ⟨interior (F m), isOpen_interior.mem_nhds hxm, (finite_le_nat m).subset ?_⟩
    rintro n ⟨y, ⟨-, hyHn⟩, hyFm⟩
    by_contra hnm
    exact hyHn (mem_biUnion (s := {k | k < n}) (Nat.lt_of_not_ge hnm) (interior_subset hyFm))

variable (X) in
/-- **Ishikawa's separation-free characterization** of countably paracompact spaces: equivalence of
(1) `CountablyParacompactSpace X`, (2) precise $\mathbb{N}$-indexed locally finite open refinements,
(3) closed-interior refinements of monotone open covers, and (4) open-closure expansions of
antitone closed sequences with empty intersection. -/
theorem countablyParacompactSpace_tfae :
    List.TFAE
      [CountablyParacompactSpace X,
       ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
         ∃ V : ℕ → Set X,
           (∀ n, IsOpen (V n)) ∧ (⋃ n, V n = univ) ∧ LocallyFinite V ∧ ∀ n, V n ⊆ U n,
       ∀ W : ℕ → Set X, (∀ n, IsOpen (W n)) → Monotone W → (⋃ n, W n = univ) →
         ∃ F : ℕ → Set X,
           (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ W n) ∧ (⋃ n, interior (F n) = univ),
       ∀ D : ℕ → Set X, (∀ n, IsClosed (D n)) → Antitone D → (⋂ n, D n = ∅) →
         ∃ G : ℕ → Set X,
           (∀ n, IsOpen (G n)) ∧ (∀ n, D n ⊆ G n) ∧ (⋂ n, closure (G n) = ∅)] := by
  tfae_have 1 → 2 := fun h U hUo hUcov ↦
    @CountablyParacompactSpace.precise_refinement X _ h ℕ _ U hUo hUcov
  tfae_have 2 → 1 := countablyParacompact_of_precise_refinement
  tfae_have 2 → 3 := monotone_open_cover_of_precise_refinement
  tfae_have 3 → 2 := precise_refinement_of_monotone_open_cover
  tfae_have 3 → 4 := fun h3 D hDc hDanti hDempty ↦ by
    obtain ⟨F, hFc, hFD, hFint⟩ := h3 (fun n ↦ (D n)ᶜ) (fun n ↦ (hDc n).isOpen_compl)
      (fun _ _ hmn ↦ compl_subset_compl.mpr (hDanti hmn))
      (by rw [← compl_iInter, hDempty, compl_empty])
    refine ⟨fun n ↦ (F n)ᶜ, fun n ↦ (hFc n).isOpen_compl,
      fun n ↦ subset_compl_comm.mp (hFD n), ?_⟩
    simp_rw [closure_compl]; rw [← compl_iUnion, hFint, compl_univ]
  tfae_have 4 → 3 := fun h4 W hWo hWmono hWcov ↦ by
    obtain ⟨G, hGo, hGW, hGcl⟩ := h4 (fun n ↦ (W n)ᶜ) (fun n ↦ (hWo n).isClosed_compl)
      (fun _ _ hmn ↦ compl_subset_compl.mpr (hWmono hmn))
      (by rw [← compl_iUnion, hWcov, compl_univ])
    refine ⟨fun n ↦ (G n)ᶜ, fun n ↦ (hGo n).isClosed_compl,
      fun n ↦ compl_subset_comm.mp (hGW n), ?_⟩
    simp_rw [interior_compl]; rw [← compl_iInter, hGcl, compl_empty]
  tfae_finish

/-- A space $X$ is countably paracompact iff every $\mathbb{N}$-indexed open cover admits a precise
locally finite open refinement. -/
theorem countablyParacompactSpace_iff_precise_refinement :
    CountablyParacompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
        ∃ V : ℕ → Set X,
          (∀ n, IsOpen (V n)) ∧ (⋃ n, V n = univ) ∧ LocallyFinite V ∧ ∀ n, V n ⊆ U n :=
  (countablyParacompactSpace_tfae X).out 1 2

/-- Ishikawa's monotone-open-cover criterion for `CountablyParacompactSpace`. -/
theorem countablyParacompactSpace_iff_monotone_open_cover :
    CountablyParacompactSpace X ↔
      ∀ W : ℕ → Set X, (∀ n, IsOpen (W n)) → Monotone W → (⋃ n, W n = univ) →
        ∃ F : ℕ → Set X,
          (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ W n) ∧ (⋃ n, interior (F n) = univ) :=
  (countablyParacompactSpace_tfae X).out 1 3

/-- Ishikawa's antitone-closed criterion for `CountablyParacompactSpace`. -/
theorem countablyParacompactSpace_iff_antitone_closed :
    CountablyParacompactSpace X ↔
      ∀ D : ℕ → Set X, (∀ n, IsClosed (D n)) → Antitone D → (⋂ n, D n = ∅) →
        ∃ G : ℕ → Set X,
          (∀ n, IsOpen (G n)) ∧ (∀ n, D n ⊆ G n) ∧ (⋂ n, closure (G n) = ∅) :=
  (countablyParacompactSpace_tfae X).out 1 4

end IshikawaRefinement

section Permanence

/-- Every paracompact space is countably paracompact. -/
instance (priority := 100) ParacompactSpace.toCountablyParacompactSpace
    {X : Type v} [TopologicalSpace X] [ParacompactSpace X] : CountablyParacompactSpace X :=
  countablyParacompactSpace_iff_precise_refinement.mpr fun U hUo hUcov ↦
    precise_refinement U hUo hUcov

/-- Every countably compact space is countably paracompact. -/
instance (priority := 100) CountablyCompactSpace.toCountablyParacompactSpace
    {X : Type v} [TopologicalSpace X] [CountablyCompactSpace X] :
    CountablyParacompactSpace X := by
  rw [countablyParacompactSpace_iff_precise_refinement]
  intro U hUo hUcov
  classical
  obtain ⟨t, ht⟩ := isCountablyCompact_univ.elim_finite_subcover hUo hUcov.ge
  refine ⟨fun n ↦ if n ∈ t then U n else ∅,
    fun n ↦ by dsimp only; split_ifs; exacts [hUo n, isOpen_empty],
    eq_univ_iff_forall.mpr fun x ↦ ?_, fun _ ↦ ⟨univ, univ_mem, t.finite_toSet.subset ?_⟩,
    fun n ↦ by dsimp only; split_ifs; exacts [Subset.rfl, empty_subset _]⟩
  · obtain ⟨n, hnt, hxn⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion.mpr ⟨n, by simpa [hnt] using hxn⟩
  · rintro n ⟨y, hy, -⟩
    by_contra hnt; rw [Finset.mem_coe] at hnt; simp [hnt] at hy

/-- Every Lindelöf countably paracompact space is paracompact. -/
theorem paracompactSpace_of_lindelofSpace_countablyParacompactSpace
    {X : Type v} [TopologicalSpace X] [LindelofSpace X] [CountablyParacompactSpace X] :
    ParacompactSpace X where
  locallyFinite_refinement α s ho hu := by
    obtain ⟨r, hr_count, hr_cov⟩ := isLindelof_univ.elim_countable_subcover s ho hu.ge
    have : Countable r := hr_count.to_subtype
    have hcov_r : (⋃ i : r, s i.val) = univ := eq_univ_iff_forall.mpr fun x ↦
      let ⟨i, hir, hxi⟩ := mem_iUnion₂.mp (hr_cov (mem_univ x))
      mem_iUnion.mpr ⟨⟨i, hir⟩, hxi⟩
    obtain ⟨v, hvo, hvc, hvf, hvs⟩ :=
      CountablyParacompactSpace.precise_refinement (fun i : r ↦ s i.val) (fun i ↦ ho i.val) hcov_r
    exact ⟨r, v, hvo, hvc, hvf, fun i ↦ ⟨i.val, hvs i⟩⟩

/-- Closed embeddings pull back countable paracompactness. -/
theorem Topology.IsClosedEmbedding.countablyParacompactSpace
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CountablyParacompactSpace Y] {e : X → Y} (he : Topology.IsClosedEmbedding e) :
    CountablyParacompactSpace X := by
  rw [countablyParacompactSpace_iff_precise_refinement]
  intro s ho hu
  choose U hUo hU using fun n ↦ he.isOpen_iff.mp (ho n)
  simp only [← hU] at hu ⊢
  have heU : range e ⊆ ⋃ n, U n := by
    simpa only [range_subset_iff, mem_iUnion, iUnion_eq_univ_iff, mem_preimage] using hu
  obtain ⟨V, hVo, heV, hVf, hVU⟩ :=
    CountablyParacompactSpace.precise_refinement_set he.isClosed_range U hUo heU
  refine ⟨fun n ↦ e ⁻¹' V n, fun n ↦ (hVo n).preimage he.continuous, ?_,
    hVf.preimage_continuous he.continuous, fun n ↦ preimage_mono (hVU n)⟩
  simpa only [range_subset_iff, mem_iUnion, iUnion_eq_univ_iff, mem_preimage] using heV

/-- Every closed subset of a countably paracompact space is countably paracompact. -/
theorem IsClosed.countablyParacompactSpace
    {X : Type v} [TopologicalSpace X] [CountablyParacompactSpace X] {s : Set X}
    (hs : IsClosed s) : CountablyParacompactSpace s :=
  hs.isClosedEmbedding_subtypeVal.countablyParacompactSpace

/-- Countable paracompactness is invariant under homeomorphisms. -/
theorem Homeomorph.countablyParacompactSpace_iff
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    CountablyParacompactSpace X ↔ CountablyParacompactSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.countablyParacompactSpace,
    fun _ ↦ e.isClosedEmbedding.countablyParacompactSpace⟩

/-- The product $X \times Y$ of a compact space $X$ and a countably paracompact space $Y$ is
countably paracompact. -/
instance (priority := 200) instCountablyParacompactSpaceProdOfCompactSpaceLeft
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CountablyParacompactSpace Y] : CountablyParacompactSpace (X × Y) := by
  rw [countablyParacompactSpace_iff_monotone_open_cover]
  intro W hWo hWmono hWcov
  let V : ℕ → Set Y := fun n ↦ {y : Y | univ ×ˢ {y} ⊆ W n}
  have hVo : ∀ n, IsOpen (V n) := fun n ↦ isOpen_iff_forall_mem_open.mpr fun y hy ↦ by
    choose A B hAo hBo hxA hyB hAB using fun x : X ↦
      isOpen_prod_iff.mp (hWo n) x y (hy ⟨mem_univ x, mem_singleton y⟩)
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover A hAo fun x _ ↦ mem_iUnion.mpr ⟨x, hxA x⟩
    refine ⟨⋂ x ∈ S, B x, ?_, isOpen_biInter_finset fun x _ ↦ hBo x,
      mem_iInter₂.mpr fun x _ ↦ hyB x⟩
    rintro y' hy' ⟨x', y₀⟩ ⟨-, hy₀⟩
    change y₀ ∈ {y'} at hy₀; rw [mem_singleton_iff.mp hy₀]
    obtain ⟨x₀, hx₀S, hx'A⟩ := mem_iUnion₂.mp (hS (mem_univ x'))
    exact hAB x₀ ⟨hx'A, mem_iInter₂.mp hy' x₀ hx₀S⟩
  have hVcov : ⋃ n, V n = univ := eq_univ_iff_forall.mpr fun y ↦ by
    have hK : IsCompact ((univ : Set X) ×ˢ ({y} : Set Y)) :=
      isCompact_univ.prod isCompact_singleton
    obtain ⟨T, hT⟩ := hK.elim_finite_subcover W hWo (hWcov.symm ▸ subset_univ _)
    classical
    refine mem_iUnion.mpr ⟨T.sup id, fun p hp ↦ ?_⟩
    obtain ⟨n, hnT, hpn⟩ := mem_iUnion₂.mp (hT hp)
    exact hWmono (Finset.le_sup (f := id) hnT) hpn
  obtain ⟨E, hEc, hEV, hEint⟩ :=
    countablyParacompactSpace_iff_monotone_open_cover.mp ‹CountablyParacompactSpace Y›
      V hVo (fun _ _ hmn _ hy ↦ hy.trans (hWmono hmn)) hVcov
  refine ⟨fun n ↦ univ ×ˢ E n, fun n ↦ isClosed_univ.prod (hEc n),
    fun n ⟨x, y⟩ ⟨_, hyE⟩ ↦ hEV n hyE ⟨mem_univ x, mem_singleton y⟩,
    eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ ?_⟩
  obtain ⟨n, hyn⟩ := iUnion_eq_univ_iff.mp hEint y
  exact mem_iUnion.mpr ⟨n, interior_maximal (Set.prod_mono Subset.rfl interior_subset)
    (isOpen_univ.prod isOpen_interior) ⟨mem_univ x, hyn⟩⟩

/-- The product $X \times Y$ of a countably paracompact space $X$ and a compact space $Y$ is
countably paracompact. -/
instance (priority := 200) instCountablyParacompactSpaceProdOfCompactSpaceRight
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CountablyParacompactSpace X] [CompactSpace Y] : CountablyParacompactSpace (X × Y) :=
  (Homeomorph.prodComm X Y).countablyParacompactSpace_iff.mpr inferInstance

end Permanence

section DowkerNormal

variable {X : Type v} [TopologicalSpace X] [NormalSpace X]

variable (X) in
/-- **Dowker's normal shrinking characterization**: on a normal space $X$, countable
paracompactness is equivalent to shrinking every countable open cover $(U_n)_{n \in \mathbb{N}}$ to
a locally finite open cover with $\overline{V_n} \subseteq U_n$, and to admitting a locally finite
closed cover $(E_n)_{n \in \mathbb{N}}$ with $E_n \subseteq U_n$. -/
theorem countablyParacompactSpace_tfae_of_normalSpace :
    List.TFAE
      [CountablyParacompactSpace X,
       ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
         ∃ V : ℕ → Set X,
           (∀ n, IsOpen (V n)) ∧ (⋃ n, V n = univ) ∧ LocallyFinite V ∧ ∀ n, closure (V n) ⊆ U n,
       ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
         ∃ E : ℕ → Set X,
           (∀ n, IsClosed (E n)) ∧ (⋃ n, E n = univ) ∧ LocallyFinite E ∧ ∀ n, E n ⊆ U n] := by
  tfae_have 1 → 2 := fun h U hUo hUcov ↦ by
    obtain ⟨W, hWo, hWcov, hWlf, hWU⟩ :=
      @CountablyParacompactSpace.precise_refinement X _ h ℕ _ U hUo hUcov
    obtain ⟨V, hVcov, hVo, hVW⟩ :=
      hWlf.pointFinite.exists_iUnion_eq_closure_subset hWo hWcov
    exact ⟨V, hVo, hVcov, hWlf.subset fun n ↦ subset_closure.trans (hVW n),
      fun n ↦ (hVW n).trans (hWU n)⟩
  tfae_have 2 → 3 := fun h2 U hUo hUcov ↦ by
    obtain ⟨V, _, hVcov, hVlf, hVU⟩ := h2 U hUo hUcov
    exact ⟨fun n ↦ closure (V n), fun _ ↦ isClosed_closure,
      Subset.antisymm (subset_univ _) (hVcov ▸ iUnion_mono fun _ ↦ subset_closure),
      hVlf.closure, hVU⟩
  tfae_have 3 → 1 := fun h3 ↦ countablyParacompactSpace_iff_monotone_open_cover.mpr
    fun W hWo hWmono hWcov ↦ by
      obtain ⟨E, hEc, hEcov, hElf, hEW⟩ := h3 W hWo hWcov
      refine ⟨fun n ↦ ⋃ k ∈ {k | k ≤ n}, E k,
        fun n ↦ (finite_le_nat n).isClosed_biUnion fun k _ ↦ hEc k,
        fun n ↦ iUnion₂_subset fun k hk ↦ (hEW k).trans (hWmono hk),
        eq_univ_iff_forall.mpr fun x ↦ ?_⟩
      obtain ⟨t, htx, htfin⟩ := hElf x
      obtain ⟨N, hN⟩ := htfin.bddAbove
      refine mem_iUnion.mpr ⟨N, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset htx ?_)⟩
      intro y hyt
      obtain ⟨k, hyEk⟩ := iUnion_eq_univ_iff.mp hEcov y
      exact mem_biUnion (s := {k | k ≤ N}) (hN ⟨y, hyEk, hyt⟩) hyEk
  tfae_finish

/-- On a normal space $X$, countable paracompactness is equivalent to shrinking every countable open
cover $(U_n)_{n \in \mathbb{N}}$ to a locally finite open cover with $\overline{V_n} \subseteq U_n$.
-/
theorem countablyParacompactSpace_iff_closure_subset_of_normalSpace :
    CountablyParacompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
        ∃ V : ℕ → Set X,
          (∀ n, IsOpen (V n)) ∧ (⋃ n, V n = univ) ∧ LocallyFinite V ∧ ∀ n, closure (V n) ⊆ U n :=
  (countablyParacompactSpace_tfae_of_normalSpace X).out 1 2

/-- On a normal space $X$, countable paracompactness is equivalent to refining every countable open
cover $(U_n)_{n \in \mathbb{N}}$ by a locally finite closed cover $(E_n)_{n \in \mathbb{N}}$. -/
theorem countablyParacompactSpace_iff_closed_refinement_of_normalSpace :
    CountablyParacompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n = univ) →
        ∃ E : ℕ → Set X,
          (∀ n, IsClosed (E n)) ∧ (⋃ n, E n = univ) ∧ LocallyFinite E ∧ ∀ n, E n ⊆ U n :=
  (countablyParacompactSpace_tfae_of_normalSpace X).out 1 3

end DowkerNormal

section FeeblyCompactAndPseudocompact

private lemma not_isPseudocompact_of_forall_nat_le {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) (x : ℕ → X) (hx : ∀ n : ℕ, (n : ℝ) ≤ f (x n)) :
    ¬ TopologicalSpace.IsPseudocompact X := fun h ↦ by
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (h.isBounded_range f)
  let m : ℕ := ⌈max M 0⌉₊ + 1
  have habs : |f (x m)| ≤ M := by
    simpa [dist_zero_right, Real.norm_eq_abs] using
      Metric.mem_closedBall.mp (hM (mem_range_self (x m)))
  have hm_le : (m : ℝ) ≤ M := (hx m).trans ((le_abs_self _).trans habs)
  push_cast [m] at hm_le
  linarith [le_max_left M 0, Nat.le_ceil (max M 0)]

/-- In a feebly compact space $X$, every locally finite open family $(U_i)_{i \in \iota}$ (for an
arbitrary index type $\iota$) has only finitely many nonempty members. -/
theorem FeeblyCompactSpace.finite_nonempty_of_locallyFinite
    {X : Type*} [TopologicalSpace X] [FeeblyCompactSpace X]
    {ι : Type*} {U : ι → Set X} (hUo : ∀ i, IsOpen (U i)) (hUlf : LocallyFinite U) :
    {i : ι | (U i).Nonempty}.Finite := by
  by_contra hinf
  change {i : ι | (U i).Nonempty}.Infinite at hinf
  let e := hinf.natEmbedding
  let f : ℕ → ι := Subtype.val ∘ e
  have hfin := FeeblyCompactSpace.finite_nonempty_of_locallyFinite_nat (U ∘ f)
    (fun n ↦ hUo (f n)) (hUlf.comp_injective (Subtype.val_injective.comp e.injective))
  exact infinite_univ (hfin.subset fun n _ ↦ (e n).property)

/-- Separation-free three-way characterization of feebly compact spaces:
(1) `FeeblyCompactSpace X`;
(2) finiteness of nonempty members for every locally finite open family $(U_i)_{i \in \iota}$;
(3) $\bigcap_{n \in \mathbb{N}} \overline{V_n} \neq \emptyset$ for every antitone sequence of
nonempty open sets. -/
theorem feeblyCompactSpace_tfae (X : Type u) [TopologicalSpace X] :
    List.TFAE
      [FeeblyCompactSpace X,
       ∀ (ι : Type w) (U : ι → Set X), (∀ i, IsOpen (U i)) → LocallyFinite U →
         {i : ι | (U i).Nonempty}.Finite,
       ∀ V : ℕ → Set X, (∀ n, IsOpen (V n)) → (∀ n, (V n).Nonempty) → Antitone V →
         (⋂ n, closure (V n)).Nonempty] := by
  tfae_have 1 → 2 := fun h ι U hUo hUlf ↦
    @FeeblyCompactSpace.finite_nonempty_of_locallyFinite X _ h ι U hUo hUlf
  tfae_have 2 → 1 := fun h2 ↦ ⟨fun U hUo hUlf ↦ by
    have hfin := h2 (ULift.{w} ℕ) (U ∘ Equiv.ulift) (fun i ↦ hUo (Equiv.ulift i))
      (Equiv.ulift.locallyFinite_comp_iff.mpr hUlf)
    exact (hfin.image Equiv.ulift).subset fun n hn ↦ ⟨ULift.up n, hn, rfl⟩⟩
  tfae_have 1 → 3 := fun h1 V hVo hVne hVanti ↦ by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hVlf : LocallyFinite V := fun x ↦ by
      obtain ⟨N, hxN⟩ := not_forall.mp (mt mem_iInter.mpr (hempty ▸ notMem_empty x))
      refine ⟨(closure (V N))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxN,
        (finite_lt_nat N).subset fun n ⟨y, hyVn, hycompl⟩ ↦ ?_⟩
      by_contra hge
      exact hycompl (subset_closure (hVanti (Nat.le_of_not_lt hge) hyVn))
    exact infinite_univ
      ((h1.finite_nonempty_of_locallyFinite_nat V hVo hVlf).subset fun n _ ↦ hVne n)
  tfae_have 3 → 1 := fun h3 ↦ ⟨fun U hUo hUlf ↦ by
    by_contra hinf
    change {n : ℕ | (U n).Nonempty}.Infinite at hinf
    let e := hinf.natEmbedding
    let U' : ℕ → Set X := U ∘ Subtype.val ∘ e
    have hU'lf : LocallyFinite U' := hUlf.comp_injective (Subtype.val_injective.comp e.injective)
    let V : ℕ → Set X := fun n ↦ ⋃ k ∈ {k | n ≤ k}, U' k
    obtain ⟨x, hx⟩ := h3 V (fun _ ↦ isOpen_biUnion fun k _ ↦ hUo (e k).val)
      (fun n ↦ ((e n).property).mono (subset_biUnion_of_mem (s := {k | n ≤ k}) (le_refl n)))
      (fun _ _ hmn ↦ biUnion_subset_biUnion_left fun _ hk ↦ hmn.trans hk)
    obtain ⟨t, htx, htfin⟩ := hU'lf x
    obtain ⟨O, hOt, hOo, hxO⟩ := mem_nhds_iff.mp htx
    have hOfin : {k : ℕ | (U' k ∩ O).Nonempty}.Finite :=
      htfin.subset fun k hk ↦ hk.mono (inter_subset_inter_right _ hOt)
    obtain ⟨N, hN⟩ := hOfin.bddAbove
    obtain ⟨y, hyO, hyV⟩ := mem_closure_iff.mp (mem_iInter.mp hx (N + 1)) O hOo hxO
    obtain ⟨k, hkN, hyUk⟩ := mem_iUnion₂.mp hyV
    exact Nat.not_le.mpr hkN (hN ⟨y, hyUk, hyO⟩)⟩
  tfae_finish

/-- A space $X$ is feebly compact iff every antitone sequence of nonempty open sets has nonempty
intersection of closures. -/
theorem feeblyCompactSpace_iff_antitone_open_closure_nonempty {X : Type*} [TopologicalSpace X] :
    FeeblyCompactSpace X ↔
      ∀ V : ℕ → Set X, (∀ n, IsOpen (V n)) → (∀ n, (V n).Nonempty) → Antitone V →
        (⋂ n, closure (V n)).Nonempty :=
  (feeblyCompactSpace_tfae.{_, 0} X).out 1 3

/-- Continuous surjections preserve feeble compactness. -/
theorem Function.Surjective.feeblyCompactSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FeeblyCompactSpace X]
    {f : X → Y} (hf : Surjective f) (hc : Continuous f) : FeeblyCompactSpace Y where
  finite_nonempty_of_locallyFinite_nat U hUo hUlf :=
    (FeeblyCompactSpace.finite_nonempty_of_locallyFinite_nat (fun n ↦ f ⁻¹' U n)
      (fun n ↦ (hUo n).preimage hc) (hUlf.preimage_continuous hc)).subset
      fun _ ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hf y; ⟨x, by simpa [hx] using hy⟩

/-- Feeble compactness is invariant under homeomorphisms. -/
theorem Homeomorph.feeblyCompactSpace_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    FeeblyCompactSpace X ↔ FeeblyCompactSpace Y :=
  ⟨fun _ ↦ e.surjective.feeblyCompactSpace e.continuous,
    fun _ ↦ e.symm.surjective.feeblyCompactSpace e.symm.continuous⟩

/-- Pseudocompactness is invariant under homeomorphisms. -/
theorem Homeomorph.isPseudocompact_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsPseudocompact X ↔ TopologicalSpace.IsPseudocompact Y := by
  simp only [TopologicalSpace.isPseudocompact_iff]
  exact ⟨fun h f ↦ (by ext; simp [e.surjective.exists] :
      range f = range (f.comp e.toContinuousMap)) ▸ h _,
    fun h f ↦ (by ext; simp [e.symm.surjective.exists] :
      range f = range (f.comp e.symm.toContinuousMap)) ▸ h _⟩

section CompactRangeAndHierarchy

variable {X : Type*} [TopologicalSpace X]

/-- A topological space $X$ is pseudocompact if and only if every $f \in C(X, \mathbb{R})$ has
compact range in $\mathbb{R}$. -/
theorem TopologicalSpace.isPseudocompact_iff_forall_isCompact_range :
    TopologicalSpace.IsPseudocompact X ↔ ∀ f : C(X, ℝ), IsCompact (range f) := by
  rw [TopologicalSpace.isPseudocompact_iff]
  refine ⟨fun h f ↦ Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, h f⟩,
    fun h f ↦ (h f).isBounded⟩
  rw [← closure_subset_iff_isClosed]
  intro r hr
  by_contra hnot
  have hne : ∀ x : X, f x - r ≠ 0 := fun x hsub ↦ hnot ⟨x, sub_eq_zero.mp hsub⟩
  let g : C(X, ℝ) := ⟨fun x ↦ (f x - r)⁻¹, (f.continuous.sub continuous_const).inv₀ hne⟩
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (h g)
  let B : ℝ := max M 0 + 1
  have hBpos : 0 < B := by positivity
  obtain ⟨_, ⟨x, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hr B⁻¹ (inv_pos.mpr hBpos)
  have hfx_lt : |f x - r| < B⁻¹ := by rwa [Real.dist_eq, abs_sub_comm] at hdist
  have hB_lt : B < |g x| := by
    change B < |(f x - r)⁻¹|; rw [abs_inv]
    exact (lt_inv_comm₀ hBpos (abs_pos.mpr (hne x))).mpr hfx_lt
  have hg_le : |g x| ≤ M := by
    simpa [dist_zero_right, Real.norm_eq_abs] using Metric.mem_closedBall.mp (hM (mem_range_self x))
  linarith [le_max_left M 0]

/-- In a pseudocompact space $X$, every $f \in C(X, \mathbb{R})$ has compact range. -/
theorem TopologicalSpace.IsPseudocompact.isCompact_range
    [TopologicalSpace.IsPseudocompact X] (f : C(X, ℝ)) : IsCompact (range f) :=
  TopologicalSpace.isPseudocompact_iff_forall_isCompact_range.mp ‹_› f

/-- On a nonempty pseudocompact space $X$, every $f \in C(X, \mathbb{R})$ attains its global
maximum on $X$. -/
theorem TopologicalSpace.IsPseudocompact.exists_isMaxOn
    [TopologicalSpace.IsPseudocompact X] [Nonempty X] (f : C(X, ℝ)) :
    ∃ x : X, IsMaxOn f univ x := by
  obtain ⟨_, ⟨x, rfl⟩, hmax⟩ :=
    (TopologicalSpace.IsPseudocompact.isCompact_range f).exists_isGreatest (range_nonempty f)
  exact ⟨x, fun y _ ↦ hmax (mem_range_self y)⟩

/-- On a nonempty pseudocompact space $X$, every $f \in C(X, \mathbb{R})$ attains its global
minimum on $X$. -/
theorem TopologicalSpace.IsPseudocompact.exists_isMinOn
    [TopologicalSpace.IsPseudocompact X] [Nonempty X] (f : C(X, ℝ)) :
    ∃ x : X, IsMinOn f univ x := by
  obtain ⟨_, ⟨x, rfl⟩, hmin⟩ :=
    (TopologicalSpace.IsPseudocompact.isCompact_range f).exists_isLeast (range_nonempty f)
  exact ⟨x, fun y _ ↦ hmin (mem_range_self y)⟩

/-- A nonempty space $X$ is pseudocompact iff every $f \in C(X, \mathbb{R})$ attains both its
global maximum and its global minimum on $X$. -/
theorem TopologicalSpace.isPseudocompact_iff_forall_exists_isMaxOn_isMinOn [Nonempty X] :
    TopologicalSpace.IsPseudocompact X ↔
      ∀ f : C(X, ℝ), (∃ x : X, IsMaxOn f univ x) ∧ (∃ x : X, IsMinOn f univ x) := by
  refine ⟨fun h f ↦ ⟨@IsPseudocompact.exists_isMaxOn X _ h _ f,
      @IsPseudocompact.exists_isMinOn X _ h _ f⟩,
    fun h ↦ TopologicalSpace.isPseudocompact_iff.mpr fun f ↦ ?_⟩
  obtain ⟨⟨x_max, hmax⟩, ⟨x_min, hmin⟩⟩ := h f
  exact Metric.isBounded_Icc (f x_min) (f x_max) |>.subset
    (range_subset_iff.mpr fun x ↦ ⟨hmin (mem_univ x), hmax (mem_univ x)⟩)

/-- Every countably compact space is feebly compact. -/
instance (priority := 100) CountablyCompactSpace.toFeeblyCompactSpace
    [CountablyCompactSpace X] : FeeblyCompactSpace X := by
  rw [feeblyCompactSpace_iff_antitone_open_closure_nonempty]
  intro V _ hVne hVanti
  choose x hx using hVne
  obtain ⟨a, -, hac⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt x
    (Eventually.of_forall fun _ ↦ mem_univ _)
  refine ⟨a, mem_iInter.mpr fun n ↦ ?_⟩
  exact closure_mono (by rintro _ ⟨k, hk, rfl⟩; exact hVanti hk (hx k))
    (mapClusterPt_atTop_iff_forall_mem_closure.mp hac n)

/-- Every feebly compact space is pseudocompact. -/
instance (priority := 100) FeeblyCompactSpace.toIsPseudocompact
    [FeeblyCompactSpace X] : TopologicalSpace.IsPseudocompact X := by
  rw [TopologicalSpace.isPseudocompact_iff]
  intro f
  by_contra hunb
  have hex : ∀ n : ℕ, ∃ x : X, (n : ℝ) < |f x| := fun n ↦ by
    by_contra! hle
    refine hunb (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := n) |>.subset ?_)
    rintro _ ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hle x
  choose x hx using hex
  let I : ℕ → Set ℝ := fun n ↦ Ioo (|f (x n)| - 1) (|f (x n)| + 1)
  have hIlf : LocallyFinite I := fun t ↦
    ⟨Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_one t),
      (finite_le_nat ⌈t + 2⌉₊).subset fun n ⟨y, hyI, hyt⟩ ↦ (Nat.ceil_natCast n).symm.le.trans <|
        Nat.ceil_mono (by linarith [hx n, hyI.1, show y < t + 1 from hyt])⟩
  have hcont_abs : Continuous fun z : X ↦ |f z| := continuous_abs.comp f.continuous
  let U : ℕ → Set X := fun n ↦ (fun z ↦ |f z|) ⁻¹' I n
  have hfin := FeeblyCompactSpace.finite_nonempty_of_locallyFinite_nat U
    (fun _ ↦ isOpen_Ioo.preimage hcont_abs) (hIlf.preimage_continuous hcont_abs)
  exact infinite_univ (hfin.subset fun n _ ↦ ⟨x n, by simp [U, I]⟩)

/-- **Colmez--Hewitt--Glicksberg theorem**: every completely regular pseudocompact space is feebly
compact. -/
theorem FeeblyCompactSpace.of_isPseudocompact
    [CompletelyRegularSpace X] [TopologicalSpace.IsPseudocompact X] : FeeblyCompactSpace X where
  finite_nonempty_of_locallyFinite_nat U hUo hUlf := by
    by_contra hinf
    change {n : ℕ | (U n).Nonempty}.Infinite at hinf
    let e := hinf.natEmbedding
    let W : ℕ → Set X := U ∘ Subtype.val ∘ e
    have hWlf : LocallyFinite W := hUlf.comp_injective (Subtype.val_injective.comp e.injective)
    choose x hx using fun n : ℕ ↦ (e n).property
    choose ψ hψ_cont hψ_x hψ_compl using fun n : ℕ ↦
      CompletelyRegularSpace.completely_regular_isOpen (x n) (W n) (hUo (e n).val) (hx n)
    let φ : ℕ → X → ℝ := fun n y ↦ ((n : ℝ) + 1) * (1 - (ψ n y : ℝ))
    have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦
      continuous_const.mul (continuous_const.sub (continuous_subtypeVal.comp (hψ_cont n)))
    have hφ_nonneg : ∀ n y, 0 ≤ φ n y := fun n y ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (ψ n y).property.2)
    have hφ_zero : ∀ n y, y ∉ W n → φ n y = 0 := fun n y hyW ↦ by simp [φ, hψ_compl n hyW]
    let F : X → ℝ := fun y ↦ ∑' n : ℕ, φ n y
    have hF_local : ∀ y : X, ∃ (O : Set X) (T : Finset ℕ),
        IsOpen O ∧ y ∈ O ∧ (∀ n, y ∈ W n → n ∈ T) ∧ ∀ z ∈ O, F z = ∑ n ∈ T, φ n z := fun y ↦ by
      classical
      obtain ⟨t, hty, htfin⟩ := hWlf y
      obtain ⟨O, hOt, hOo, hyO⟩ := mem_nhds_iff.mp hty
      have hOfin : {n : ℕ | (W n ∩ O).Nonempty}.Finite :=
        htfin.subset fun n ⟨z, hzW, hzO⟩ ↦ ⟨z, hzW, hOt hzO⟩
      refine ⟨O, hOfin.toFinset, hOo, hyO, fun _ hyW ↦ hOfin.mem_toFinset.mpr ⟨y, hyW, hyO⟩,
        fun z hzO ↦ tsum_eq_sum fun n hnT ↦ ?_⟩
      exact hφ_zero n z fun hzW ↦ hnT (hOfin.mem_toFinset.mpr ⟨z, hzW, hzO⟩)
    have hsum_cont : ∀ S : Finset ℕ, Continuous fun z ↦ ∑ n ∈ S, φ n z := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hφ_cont a).add ih
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y ↦ by
      obtain ⟨O, T, hOo, hyO, -, hF_eq⟩ := hF_local y
      refine (hsum_cont T).continuousAt.congr ?_
      filter_upwards [hOo.mem_nhds hyO] with z hzO using (hF_eq z hzO).symm
    refine not_isPseudocompact_of_forall_nat_le ⟨F, hF_cont⟩ x (fun m ↦ ?_) inferInstance
    obtain ⟨O, T, -, hxmO, hmT, hF_eq⟩ := hF_local (x m)
    change (m : ℝ) ≤ F (x m)
    have hle : φ m (x m) ≤ F (x m) := (hF_eq (x m) hxmO).symm ▸
      Finset.single_le_sum (fun n _ ↦ hφ_nonneg n (x m)) (hmT m (hx m))
    linarith [show φ m (x m) = (m : ℝ) + 1 by simp [φ, hψ_x m]]

/-- On a completely regular space $X$, feeble compactness and pseudocompactness are equivalent. -/
theorem feeblyCompactSpace_iff_isPseudocompact [CompletelyRegularSpace X] :
    FeeblyCompactSpace X ↔ TopologicalSpace.IsPseudocompact X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ FeeblyCompactSpace.of_isPseudocompact⟩

/-- **Hewitt's theorem**: every normal $T_1$ pseudocompact space is countably compact. -/
theorem CountablyCompactSpace.of_isPseudocompact
    [NormalSpace X] [T1Space X] [TopologicalSpace.IsPseudocompact X] : CountablyCompactSpace X := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_infinite_subset_has_accPt]
  intro B _ hBinf
  by_contra! hnoacc
  let e := hBinf.natEmbedding
  let x : ℕ → X := Subtype.val ∘ e
  have hx_inj : Injective x := Subtype.val_injective.comp e.injective
  let D : Set X := range x
  have hD_noacc : ∀ a : X, ¬ AccPt a (𝓟 D) := fun a ha ↦
    hnoacc a (mem_univ a) (ha.mono (principal_mono.mpr (range_subset_iff.mpr fun n ↦
        (e n).property)))
  have hsub_closed : ∀ S : Set X, S ⊆ D → IsClosed S := fun S hSD ↦ by
    rw [← closure_subset_iff_isClosed]
    intro a haS
    by_contra ha_not_S
    have ha_cl : a ∈ closure ({a}ᶜ ∩ D) :=
      closure_mono (t := {a}ᶜ ∩ D) (fun y hyS ↦ ⟨fun hya ↦ ha_not_S (hya ▸ hyS), hSD hyS⟩) haS
    have hclpt : ClusterPt a (𝓟 {a}ᶜ ⊓ 𝓟 D) := by
      rw [inf_principal]; exact mem_closure_iff_clusterPt.mp ha_cl
    exact hD_noacc a (accPt_iff_clusterPt.mpr hclpt)
  have hD_closed : IsClosed D := hsub_closed D Subset.rfl
  have : DiscreteTopology D := discreteTopology_iff_forall_isClosed.mpr fun T ↦ by
    have hT := hsub_closed (Subtype.val '' T) (Subtype.coe_image_subset D T)
    exact preimage_image_eq T Subtype.val_injective ▸ hT.preimage continuous_subtypeVal
  choose idx hidx using fun y : D ↦ mem_range.mp y.property
  let f₀ : C(D, ℝ) := ⟨fun y ↦ (idx y : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨g, hg⟩ := f₀.exists_restrict_eq hD_closed
  refine not_isPseudocompact_of_forall_nat_le g x (fun n ↦ ?_) inferInstance
  let yn : D := ⟨x n, mem_range_self n⟩
  have h_eq : g (x n) = f₀ yn := congr_arg (fun h : C(D, ℝ) ↦ h yn) hg
  have hn_eq : idx yn = n := hx_inj (hidx yn)
  exact (by simpa [f₀, hn_eq] using h_eq : g (x n) = (n : ℝ)).ge

variable (X) in
/-- On a normal $T_1$ space $X$, countable compactness, feeble compactness, and pseudocompactness
are equivalent. -/
theorem countablyCompactSpace_tfae_of_normalSpace [NormalSpace X] [T1Space X] :
    List.TFAE
      [CountablyCompactSpace X, FeeblyCompactSpace X, TopologicalSpace.IsPseudocompact X] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 1 := fun _ ↦ CountablyCompactSpace.of_isPseudocompact
  tfae_finish

/-- Every paracompact feebly compact space is compact (with no separation axioms required). -/
theorem CompactSpace.of_paracompactSpace_feeblyCompactSpace
    [ParacompactSpace X] [FeeblyCompactSpace X] : CompactSpace X := by
  refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hUcov ↦ ?_⟩
  classical
  obtain ⟨V, hVo, hVcov, hVlf, hVU⟩ := precise_refinement U hUo (univ_subset_iff.mp hUcov)
  have hfin := FeeblyCompactSpace.finite_nonempty_of_locallyFinite hVo hVlf
  refine ⟨hfin.toFinset, fun x _ ↦ ?_⟩
  obtain ⟨i, hxi⟩ := iUnion_eq_univ_iff.mp hVcov x
  exact mem_biUnion (hfin.mem_toFinset.mpr ⟨x, hxi⟩) (hVU i hxi)

variable (X) in
/-- On a normal $T_1$ metacompact space $X$, compactness, countable compactness, feeble
compactness, and pseudocompactness are all equivalent. -/
theorem compactSpace_tfae_of_normalSpace_metacompactSpace
    [NormalSpace X] [T1Space X] [MetacompactSpace X] :
    List.TFAE
      [CompactSpace X, CountablyCompactSpace X, FeeblyCompactSpace X,
       TopologicalSpace.IsPseudocompact X] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 1 := fun _ ↦ by
    have : CountablyCompactSpace X := CountablyCompactSpace.of_isPseudocompact
    exact compactSpace_of_countablyCompactSpace_metacompactSpace
  tfae_finish

variable (X) in
/-- On a paracompact Hausdorff space $X$, compactness, countable compactness, feeble compactness,
and pseudocompactness are all equivalent. -/
theorem compactSpace_tfae_of_paracompactSpace_t2Space [ParacompactSpace X] [T2Space X] :
    List.TFAE
      [CompactSpace X, CountablyCompactSpace X, FeeblyCompactSpace X,
       TopologicalSpace.IsPseudocompact X] := by
  have : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  exact compactSpace_tfae_of_normalSpace_metacompactSpace X

end CompactRangeAndHierarchy

/-- Five-way **Colmez--Hewitt--Glicksberg characterization** of pseudocompactness on a completely
regular space $X$. -/
theorem TopologicalSpace.isPseudocompact_tfae_of_completelyRegularSpace
    (X : Type u) [TopologicalSpace X] [CompletelyRegularSpace X] :
    List.TFAE
      [TopologicalSpace.IsPseudocompact X,
       ∀ f : C(X, ℝ), IsCompact (range f),
       FeeblyCompactSpace X,
       ∀ (ι : Type w) (U : ι → Set X), (∀ i, IsOpen (U i)) → LocallyFinite U →
         {i : ι | (U i).Nonempty}.Finite,
       ∀ V : ℕ → Set X, (∀ n, IsOpen (V n)) → (∀ n, (V n).Nonempty) → Antitone V →
         (⋂ n, closure (V n)).Nonempty] := by
  have ht := feeblyCompactSpace_tfae.{u, w} X
  tfae_have 1 ↔ 2 := TopologicalSpace.isPseudocompact_iff_forall_isCompact_range (X := X)
  tfae_have 3 ↔ 1 := feeblyCompactSpace_iff_isPseudocompact (X := X)
  tfae_have 3 ↔ 4 := ht.out 1 2
  tfae_have 3 ↔ 5 := ht.out 1 3
  tfae_finish

end FeeblyCompactAndPseudocompact

section CocountableWitnesses

namespace TopologicalSpace

/-- The uncountable cocountable space `TopologicalSpace.CocountableSetNat` is $T_1$. -/
instance instT1SpaceCocountableSetNat : T1Space CocountableSetNat :=
  ⟨fun _ ↦ isOpen_compl_iff.mp (isOpen_cocountableSetNat_iff.mpr (Or.inr (by simp)))⟩

/-- The uncountable cocountable space `TopologicalSpace.CocountableSetNat` is Lindelöf. -/
instance instLindelofSpaceCocountableSetNat : LindelofSpace CocountableSetNat where
  isLindelof_univ := isLindelof_of_countable_subcover fun {_} U hUo hUcov ↦ by
    let x₀ : CocountableSetNat := ⟨∅⟩
    obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hUcov (mem_univ x₀))
    rcases isOpen_cocountableSetNat_iff.mp (hUo i₀) with h_empty | hUc
    · rw [h_empty] at hxi₀; exact False.elim hxi₀
    · choose f hf using fun y : CocountableSetNat ↦ mem_iUnion.mp (hUcov (mem_univ y))
      refine ⟨insert i₀ (f '' (U i₀)ᶜ), (hUc.image f).insert i₀, fun y _ ↦ ?_⟩
      by_cases hy : y ∈ U i₀
      · exact mem_biUnion (mem_insert i₀ _) hy
      · exact mem_biUnion (mem_insert_of_mem _ (mem_image_of_mem f hy)) (hf y)

/-- The uncountable cocountable space `TopologicalSpace.CocountableSetNat` is feebly compact. -/
instance instFeeblyCompactSpaceCocountableSetNat : FeeblyCompactSpace CocountableSetNat where
  finite_nonempty_of_locallyFinite_nat _ hUo hUlf :=
    (finite_of_locallyFinite_open_nonempty_cocountableSetNat hUlf).subset fun n hn ↦ ⟨hUo n, hn⟩

/-- `TopologicalSpace.CocountableSetNat` is pseudocompact. -/
theorem isPseudocompact_cocountableSetNat : IsPseudocompact CocountableSetNat :=
  inferInstance

private lemma exists_cocountable_singleton_cover :
    ∃ (s : ℕ → CocountableSetNat) (U : ℕ → Set CocountableSetNat),
      (∀ n, IsOpen (U n)) ∧ (⋃ n, U n = univ) ∧ ∀ n m, s n ∈ U m → m = n := by
  let s : ℕ → CocountableSetNat := fun n ↦ ⟨{n}⟩
  have hs_inj : Injective s := fun _ _ h ↦
    singleton_eq_singleton_iff.mp (congr_arg CocountableSetNat.val h)
  refine ⟨s, fun n ↦ (range s)ᶜ ∪ {s n}, fun n ↦ isOpen_cocountableSetNat_iff.mpr
      (Or.inr ((countable_range s).mono fun x hx ↦ by
        simp only [compl_union, compl_compl, mem_inter_iff] at hx; exact hx.1)),
    eq_univ_iff_forall.mpr fun x ↦ ?_, fun n m h ↦ ?_⟩
  · by_cases hxD : x ∈ range s
    · rcases hxD with ⟨n, rfl⟩; exact mem_iUnion.mpr ⟨n, Or.inr (mem_singleton (s n))⟩
    · exact mem_iUnion.mpr ⟨0, Or.inl hxD⟩
  · exact h.elim (fun hnotD ↦ False.elim (hnotD (mem_range_self n))) fun heq ↦
      (hs_inj (mem_singleton_iff.mp heq)).symm

/-- `TopologicalSpace.CocountableSetNat` is not countably compact. -/
theorem not_countablyCompactSpace_cocountableSetNat :
    ¬ CountablyCompactSpace CocountableSetNat := fun hcc ↦ by
  obtain ⟨s, U, hUo, hUcov, hsU⟩ := exists_cocountable_singleton_cover
  obtain ⟨t, ht⟩ := hcc.isCountablyCompact_univ.elim_finite_subcover hUo hUcov.ge
  obtain ⟨n, hnt, hsm⟩ := mem_iUnion₂.mp (ht (mem_univ (s (t.sup id + 1))))
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
  have heq : n = t.sup id + 1 := hsU (t.sup id + 1) n hsm
  omega

/-- `TopologicalSpace.CocountableSetNat` is not countably paracompact. -/
theorem not_countablyParacompactSpace_cocountableSetNat :
    ¬ CountablyParacompactSpace CocountableSetNat := fun _ ↦
  not_paracompactSpace_cocountableSetNat paracompactSpace_of_lindelofSpace_countablyParacompactSpace

/-- `TopologicalSpace.CocountableSetNat` is not metacompact. -/
theorem not_metacompactSpace_cocountableSetNat :
    ¬ MetacompactSpace CocountableSetNat := fun hmc ↦ by
  obtain ⟨s, U, hUo, hUcov, hsU⟩ := exists_cocountable_singleton_cover
  obtain ⟨V, hVo, hVcov, hVpf, hVU⟩ := @MetacompactSpace.precise_refinement _ _ _ hmc U hUo hUcov
  have hsV : ∀ n, s n ∈ V n := fun n ↦ by
    obtain ⟨m, hm⟩ := iUnion_eq_univ_iff.mp hVcov (s n)
    exact hsU n m (hVU m hm) ▸ hm
  have hVc : ∀ n, (V n)ᶜ.Countable := fun n ↦ (isOpen_cocountableSetNat_iff.mp (hVo n)).resolve_left
    (ne_empty_iff_nonempty.mpr ⟨s n, hsV n⟩)
  obtain ⟨y, hy⟩ : (⋃ n, (V n)ᶜ)ᶜ.Nonempty := nonempty_compl.mpr fun heq ↦
    not_countable_univ_cocountableSetNat (heq ▸ countable_iUnion hVc)
  exact infinite_univ ((pointFinite_iff.mp hVpf y).subset fun n _ ↦
    by_contra fun hyn ↦ hy (mem_iUnion.mpr ⟨n, hyn⟩))

/-- Explicit strictness witness packaging `TopologicalSpace.CocountableSetNat`: there exists a
nontrivial $T_1$, Lindelöf, feebly compact, pseudocompact space that is neither countably compact,
countably paracompact, nor metacompact. -/
theorem exists_cocountable_strictness_witness :
    ∃ (X : Type) (tX : TopologicalSpace X),
      Nontrivial X ∧ @T1Space X tX ∧ @LindelofSpace X tX ∧ @FeeblyCompactSpace X tX ∧
        @IsPseudocompact X tX ∧ ¬ @CountablyCompactSpace X tX ∧
        ¬ @CountablyParacompactSpace X tX ∧ ¬ @MetacompactSpace X tX :=
  ⟨CocountableSetNat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_countablyCompactSpace_cocountableSetNat,
    not_countablyParacompactSpace_cocountableSetNat, not_metacompactSpace_cocountableSetNat⟩

end TopologicalSpace

/-- The Euclidean real line $\mathbb{R}$ is not feebly compact. -/
theorem Real.not_feeblyCompactSpace : ¬ FeeblyCompactSpace ℝ :=
  fun _ ↦ Real.not_isPseudocompact inferInstance

/-- Non-vacuity witness for `CountablyParacompactSpace` on a nontrivial space ($\mathbb{R}$). -/
theorem exists_nontrivial_countablyParacompactSpace :
    ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ @CountablyParacompactSpace X tX :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance⟩

/-- Non-tautology witness for `CountablyParacompactSpace` on a nontrivial space
(`TopologicalSpace.CocountableSetNat`). -/
theorem exists_nontrivial_not_countablyParacompactSpace :
    ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ ¬ @CountablyParacompactSpace X tX :=
  ⟨TopologicalSpace.CocountableSetNat, inferInstance, inferInstance,
    TopologicalSpace.not_countablyParacompactSpace_cocountableSetNat⟩

/-- Non-vacuity witness for `FeeblyCompactSpace` on a nontrivial space
(`TopologicalSpace.CocountableSetNat`). -/
theorem exists_nontrivial_feeblyCompactSpace :
    ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ @FeeblyCompactSpace X tX :=
  ⟨TopologicalSpace.CocountableSetNat, inferInstance, inferInstance, inferInstance⟩

/-- Non-tautology witness for `FeeblyCompactSpace` on a nontrivial space ($\mathbb{R}$). -/
theorem exists_nontrivial_not_feeblyCompactSpace :
    ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ ¬ @FeeblyCompactSpace X tX :=
  ⟨ℝ, inferInstance, inferInstance, Real.not_feeblyCompactSpace⟩

end CocountableWitnesses
