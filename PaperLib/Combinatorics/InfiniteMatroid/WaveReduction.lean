module

public import PaperLib.Combinatorics.InfiniteMatroid.AugmentingPath
public import PaperLib.Combinatorics.InfiniteMatroid.Finitarization
public import PaperLib.Combinatorics.InfiniteMatroid.Wave

import Mathlib.Topology.Compactness.Compact

/-!
# Wave-Condition Reductions and Mixed Infinite Matroid Intersection

This module establishes the wave-condition and finite-corank reductions for infinite matroid
intersection together with the unconditional intersection property for mixed nearly finitary and
nearly cofinitary matroids on arbitrary ground sets:

1. **Single-edge contraction wave lemma**: under the strong wave condition
   `M.HasStrongWaveCondition N`, whenever `W ⊆ M.E \ {e}` is a wave of `(M ／ {e}, N ／ {e})`
   witnessed by a base `B` of `(M ／ {e}) ↾ W` independent in `(N ／ {e}).contractTo W`, the set `B`
   is already a base of `(N ／ {e}).contractTo W = N.contractTo W`.
2. **Minor-closed wave reductions**: when `(M, N)` satisfies `M.HasIntersectionProperty N`,
   Aharoni's wave condition `M.HasWaveCondition N` is necessary and sufficient for `N` to admit an
   `M`-independent base; conversely, across contraction-closed and deletion-closed matroid classes,
   existence of `M`-independent `N`-bases under `HasWaveCondition` implies
   `HasIntersectionProperty` via the quotient minor pair `(M ／ M.maxWave N, N ＼ M.maxWave N)`.
3. **Nearly (co)finitary reduction**: if each of `M₀, M₁` is nearly finitary or nearly cofinitary
   and their respective finitarizations or cofinitarizations `M₀', M₁'` satisfy
   `M₀'.HasIntersectionProperty M₁'`, finite trimming and finite-corank descent along augmenting
   paths yield `M₀.HasIntersectionProperty M₁`.
4. **Mixed intersection on arbitrary ground sets**: using Tychonoff compactness of `α → Bool` for
   finite-circuit independence in `M` and finite-cocircuit closure constraints in `N`, together
   with Zorn's lemma and augmenting-path optimality, every finitary matroid `M` and cofinitary
   matroid `N` on a common ground set `M.E = N.E` satisfy `M.HasIntersectionProperty N`, extending
   by the nearly (co)finitary reduction to all nearly finitary / nearly cofinitary pairs regardless
   of ground-set cardinality.

## Main declarations

- `Matroid.HasStrongWaveCondition.isBase_contractTo_of_contract_singleton`,
  `Matroid.HasStrongWaveCondition.isBase_contract_singleton_contractTo`,
  `Matroid.HasStrongWaveCondition.exists_isBase_of_isWave_contract_singleton`: single-edge
  contraction wave lemma under `HasStrongWaveCondition`.
- `Matroid.HasIntersectionProperty.exists_isBase_indep_of_hasWaveCondition`,
  `Matroid.HasIntersectionProperty.exists_isBase_indep_iff_hasWaveCondition`,
  `Matroid.HasIntersectionProperty.of_exists_isBase_indep_contract_maxWave_delete`,
  `Matroid.forall_hasIntersectionProperty_iff_forall_exists_isBase_indep`: minor-closed equivalence
  between `HasIntersectionProperty` and `M`-independent `N`-bases under `HasWaveCondition`.
- `Matroid.HasIntersectionProperty.of_nearly`,
  `Matroid.HasIntersectionProperty.of_finitarize`,
  `Matroid.HasIntersectionProperty.of_finitarize_cofinitarize`,
  `Matroid.HasIntersectionProperty.of_cofinitarize_finitarize`,
  `Matroid.HasIntersectionProperty.of_cofinitarize`: reduction of `HasIntersectionProperty` from
  finitarizations and cofinitarizations to nearly finitary and nearly cofinitary matroids.
- `Matroid.notMem_closure_iff_exists_isCocircuit`,
  `Matroid.mem_closure_iff_forall_isCocircuit`,
  `Matroid.HasIntersectionProperty.of_finitary_cofinitary`,
  `Matroid.HasIntersectionProperty.of_cofinitary_finitary`,
  `Matroid.HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary`,
  `Matroid.HasIntersectionProperty.of_nearlyCofinitary_nearlyFinitary`,
  `Matroid.exists_isBase_indep_iff_hasWaveCondition_of_nearlyFinitary_nearlyCofinitary`,
  `Matroid.exists_isBase_indep_iff_hasWaveCondition_of_nearlyCofinitary_nearlyFinitary`:
  unconditional mixed intersection property and independent-base wave equivalences on arbitrary
  ground sets.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Single-Edge Contraction Wave Lemma -/

section SingleEdgeContraction

variable {α : Type*} {M N : Matroid α} {W B : Set α} {e : α}

private lemma contract_singleton_restrict_eq_of_notMem_closure_or_isLoop
    (hW : W ⊆ M.E \ {e}) (h : e ∉ M.closure W ∨ M.IsLoop e) :
    (M ／ {e}) ↾ W = M ↾ W := by
  have heW : e ∉ W := fun heW ↦ (hW heW).2 rfl
  refine ext_indep rfl fun I (hIW : I ⊆ W) ↦ ?_
  rw [restrict_indep_iff, restrict_indep_iff, and_iff_left hIW, and_iff_left hIW]
  have heI : e ∉ I := fun heI ↦ heW (hIW heI)
  have hdj : Disjoint {e} I := disjoint_singleton_left.mpr heI
  by_cases heE : e ∈ M.E
  · rcases h with hecl | heL
    · by_cases heL' : M.IsLoop e
      · have hbas : M.IsBasis ∅ {e} :=
          (isBasis_iff_empty_of_subset_loops (singleton_subset_iff.mpr heL')).mpr rfl
        rw [hbas.isBasis'.contract_indep_iff, union_empty, and_iff_left hdj]
      · have he_nl : M.IsNonloop e := ⟨heL', heE⟩
        rw [he_nl.indep.contract_indep_iff, and_iff_right hdj.symm, union_singleton]
        refine ⟨fun hI ↦ hI.subset (subset_insert e I), fun hI ↦ ?_⟩
        exact hI.insert_indep_iff.mpr
          (Or.inl ⟨heE, fun heclI ↦ hecl (M.closure_subset_closure hIW heclI)⟩)
    · have hbas : M.IsBasis ∅ {e} :=
        (isBasis_iff_empty_of_subset_loops (singleton_subset_iff.mpr heL)).mpr rfl
      rw [hbas.isBasis'.contract_indep_iff, union_empty, and_iff_left hdj]
  · have hcon : M ／ {e} = M := by
      rw [← M.contract_inter_ground_eq {e}, singleton_inter_eq_empty.mpr heE, contract_empty]
    rw [hcon]

/-- **Single-edge contraction wave lemma**: if `M.HasStrongWaveCondition N`, `W ⊆ M.E \ {e}`,
`B` is a base of `(M ／ {e}) ↾ W`, and `B` is independent in `N.contractTo W`, then `B` is a base
of `N.contractTo W`. -/
theorem HasStrongWaveCondition.isBase_contractTo_of_contract_singleton
    (hcond : M.HasStrongWaveCondition N) (hW : W ⊆ M.E \ {e})
    (hBM : ((M ／ {e}) ↾ W).IsBase B) (hBN : (N.contractTo W).Indep B) :
    (N.contractTo W).IsBase B := by
  have hWM : W ⊆ M.E := hW.trans sdiff_subset
  have hWN : W ⊆ N.E := hWM.trans_eq hcond.ground_eq
  have hBW : B ⊆ W := by simpa using hBM.subset_ground
  by_cases hcase : e ∈ M.closure W ∧ ¬ M.IsLoop e
  · obtain ⟨heclW, he_nloop⟩ := hcase
    have heE : e ∈ M.E := M.closure_subset_ground W heclW
    have he_nl : M.IsNonloop e := ⟨he_nloop, heE⟩
    have hbasis_con : (M ／ {e}).IsBasis B W :=
      (isBase_restrict_iff (by rwa [contract_ground])).mp hBM
    have hBe_ind : M.Indep (insert e B) := by
      have h1 := (he_nl.indep.contract_indep_iff.mp hbasis_con.indep).2
      rwa [union_singleton] at h1
    have hB_indM : M.Indep B := hBe_ind.subset (subset_insert e B)
    have hW_cl : W ⊆ M.closure (insert e B) := by
      intro x hx
      have hxcl := hbasis_con.subset_closure hx
      rw [contract_closure_eq, union_singleton] at hxcl
      exact hxcl.1
    set M' := M ↾ W
    set N' := N.contractTo W
    have hE' : M'.E = N'.E := by
      rw [restrict_ground_eq, contractTo_ground_of_subset hWN]
    have hBM' : M'.Indep B := hB_indM.indep_restrict_of_subset hBW
    have hno_aug : ¬ ∃ P, M'.IsAugmentingPath N' B P := by
      rintro ⟨P, hP⟩
      set z := augmentingPathEnd hP
      have hz_mem : z ∈ M'.E \ M'.closure B := (augmentingPathEnd_mem hP).2
      have hzW : z ∈ W := by simpa [M'] using hz_mem.1
      have hz_ncl : z ∉ M.closure B := fun hzcl ↦ hz_mem.2 (by
        rw [M.restrict_closure_eq hBW]
        exact ⟨hzcl, hzW⟩)
      have he_cl_z : e ∈ M.closure (insert z B) :=
        mem_closure_insert hz_ncl (hW_cl hzW)
      have hBe_sub : insert e B ⊆ M.closure (insert z B) :=
        insert_subset he_cl_z
          (M.subset_closure_of_subset' (subset_insert z B) hB_indM.subset_ground)
      have hW_cl_z : W ⊆ M.closure (insert z B) :=
        hW_cl.trans (closure_subset_closure_of_subset_closure hBe_sub)
      obtain ⟨hJM', hJN'⟩ := hP.indep_symmDiff hE' hBM' hBN
      have hJ_span : M'.Spanning (symmDiff B P) := by
        rw [spanning_iff_closure_eq hJM'.subset_ground, hP.closure_symmDiff_insert_end hE' hBM']
        have hinsW : insert z B ⊆ W := insert_subset hzW hBW
        rw [M.restrict_closure_eq hinsW, restrict_ground_eq]
        exact inter_eq_self_of_subset_right hW_cl_z
      have hw : M.IsWave N W := ⟨hWM, hWN, symmDiff B P, hJM'.isBase_of_spanning hJ_span, hJN'⟩
      have htriv : M.IsTrivialWave N W := hcond.isTrivialWave_of_isWave hw
      have hcl_loops : M.closure W ⊆ M.loops := by
        have hsub : W ⊆ M.closure ∅ := htriv.subset_loops
        exact closure_subset_closure_of_subset_closure hsub
      exact he_nloop (hcl_loops heclW)
    obtain ⟨hW₀M', hbM', hbN'⟩ :=
      exists_bipartition_of_not_exists_isAugmentingPath hE' hBM' hBN hno_aug
    set W₀ :=
      {y ∈ M'.E | ∃ x ∈ M'.E \ N'.closure B, Relation.ReflTransGen (M'.exchangeArc N' B) x y}
    have hW₀W : W₀ ⊆ W := by simpa [M'] using hW₀M'
    have hW₀_baseM : (M ↾ W₀).IsBase (B ∩ W₀) := by
      have hb : (M' ↾ W₀).IsBase (B ∩ W₀) := (isBase_restrict_iff hW₀M').mpr hbM'
      rwa [M.restrict_restrict_eq hW₀W] at hb
    have hW₀_indN : (N.contractTo W₀).Indep (B ∩ W₀) := by
      have hbN_W : N'.IsBasis (B \ W₀) (W \ W₀) := by simpa [M'] using hbN'
      have hconN : (N' ／ (W \ W₀)).Indep (B ∩ W₀) := by
        rw [hbN_W.isBasis'.contract_indep_iff, inter_union_sdiff]
        exact ⟨hBN, disjoint_sdiff_left.mono_right inter_subset_right⟩
      rwa [contractTo_contract_sdiff hW₀W] at hconN
    have hw₀ : M.IsWave N W₀ := ⟨hW₀W.trans hWM, hW₀W.trans hWN, B ∩ W₀, hW₀_baseM, hW₀_indN⟩
    have htriv₀ : M.IsTrivialWave N W₀ := hcond.isTrivialWave_of_isWave hw₀
    have hBW₀_emp : B ∩ W₀ = ∅ :=
      (hB_indM.subset inter_subset_left).eq_empty_of_subset_loops
        (inter_subset_right.trans htriv₀.subset_loops)
    have hBsdiff : B \ W₀ = B := sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr hBW₀_emp)
    have hdel_base : ((N.contractTo W) ＼ W₀).IsBase B := by
      rw [delete_eq_restrict, isBase_restrict_iff sdiff_subset, contractTo_ground_of_subset hWN]
      simpa [M', hBsdiff] using hbN'
    exact hcond.hasWaveCondition.isBase_contractTo_of_delete_loops
      (fun _ hx ↦ htriv₀.isLoop hx) hdel_base
  · have hcase' : e ∉ M.closure W ∨ M.IsLoop e := by tauto
    have hres_eq := contract_singleton_restrict_eq_of_notMem_closure_or_isLoop hW hcase'
    have hBM_W : (M ↾ W).IsBase B := by rwa [← hres_eq]
    have hw : M.IsWave N W := ⟨hWM, hWN, B, hBM_W, hBN⟩
    have htriv : M.IsTrivialWave N W := hcond.isTrivialWave_of_isWave hw
    have hB_emp : B = ∅ :=
      hBM_W.indep.of_restrict.eq_empty_of_subset_loops (hBW.trans htriv.subset_loops)
    subst hB_emp
    have hdel_empty : (N.contractTo W) ＼ W = emptyOn α := by
      rw [← ground_eq_empty_iff, delete_ground, contractTo_ground,
        sdiff_eq_empty.mpr inter_subset_right]
    have hdel_base : ((N.contractTo W) ＼ W).IsBase ∅ := by simp [hdel_empty]
    exact hcond.hasWaveCondition.isBase_contractTo_of_delete_loops
      (fun _ hx ↦ htriv.isLoop hx) hdel_base

/-- Contraction-minor form of `HasStrongWaveCondition.isBase_contractTo_of_contract_singleton`:
under `M.HasStrongWaveCondition N` and `W ⊆ M.E \ {e}`, any `((N ／ {e}).contractTo W)`-independent
base `B` of `(M ／ {e}) ↾ W` is a common base of `(M ／ {e}) ↾ W` and `(N ／ {e}).contractTo W`. -/
theorem HasStrongWaveCondition.isBase_contract_singleton_contractTo
    (hcond : M.HasStrongWaveCondition N) (hW : W ⊆ M.E \ {e})
    (hBM : ((M ／ {e}) ↾ W).IsBase B) (hBN : ((N ／ {e}).contractTo W).Indep B) :
    ((N ／ {e}).contractTo W).IsBase B := by
  have hWN : W ⊆ N.E \ {e} := by rwa [← hcond.ground_eq]
  rw [contract_contractTo_of_subset hWN] at hBN ⊢
  exact hcond.isBase_contractTo_of_contract_singleton hW hBM hBN

/-- Under `M.HasStrongWaveCondition N`, every `(M ／ {e}, N ／ {e})`-wave `W` admits a common base
of `(M ／ {e}) ↾ W` and `(N ／ {e}).contractTo W`. -/
theorem HasStrongWaveCondition.exists_isBase_of_isWave_contract_singleton
    (hcond : M.HasStrongWaveCondition N) (hW : (M ／ {e}).IsWave (N ／ {e}) W) :
    ∃ B, ((M ／ {e}) ↾ W).IsBase B ∧ ((N ／ {e}).contractTo W).IsBase B := by
  obtain ⟨B, hBM, hBN⟩ := hW.exists_isBase_indep
  exact ⟨B, hBM, hcond.isBase_contract_singleton_contractTo hW.subset_ground_left hBM hBN⟩

end SingleEdgeContraction

/-! ### 2. Minor-Closed Wave Reductions -/

section WaveReductions

variable {α : Type*} {M N : Matroid α}

/-- If `M.HasIntersectionProperty N` and `M.HasWaveCondition N` both hold, then `N` admits a base
that is independent in `M`. -/
theorem HasIntersectionProperty.exists_isBase_indep_of_hasWaveCondition
    (h : M.HasIntersectionProperty N) (hcond : M.HasWaveCondition N) :
    ∃ B, N.IsBase B ∧ M.Indep B := by
  obtain ⟨hE, I, E_M, hEM, hIM, hIN, hbM, hbN⟩ := hasIntersectionProperty_iff_restrict_isBase.mp h
  have hIconN : (N.contractTo E_M).Indep (I ∩ E_M) := by
    have hbasN : N.IsBasis (I \ E_M) (N.E \ E_M) := (isBase_restrict_iff sdiff_subset).mp hbN
    rw [contractTo_def, hbasN.isBasis'.contract_indep_iff, inter_union_sdiff]
    exact ⟨hIN, disjoint_sdiff_left.mono_right inter_subset_right⟩
  have hw : M.IsWave N E_M := ⟨hEM, hEM.trans_eq hE, I ∩ E_M, hbM, hIconN⟩
  obtain ⟨J, hJN, hJM⟩ := hcond.exists_isBase_indep hw
  have hdelN : (N ＼ E_M).IsBase (I \ E_M) := by rwa [delete_eq_restrict]
  have hIconM : (M ／ E_M).Indep (I \ E_M) := by
    have hbasM : M.IsBasis (I ∩ E_M) E_M := (isBase_restrict_iff hEM).mp hbM
    rw [hbasM.isBasis'.contract_indep_iff, sdiff_union_inter]
    exact ⟨hIM, disjoint_sdiff_right⟩
  have hJ_sub : J ⊆ E_M := (restrict_indep_iff.mp hJM).2
  refine ⟨J ∪ (I \ E_M), hJN.union_of_contractTo_isBase_delete hdelN, ?_⟩
  rw [union_comm]
  exact hIconM.union_of_contract_indep hJM.of_restrict hJ_sub

/-- When `M.HasIntersectionProperty N` holds, `N` admits an `M`-independent base if and only if
`M.HasWaveCondition N` holds. -/
theorem HasIntersectionProperty.exists_isBase_indep_iff_hasWaveCondition
    (h : M.HasIntersectionProperty N) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ M.HasWaveCondition N :=
  ⟨hasWaveCondition_of_exists_isBase_indep h.ground_eq,
    h.exists_isBase_indep_of_hasWaveCondition⟩

/-- If `M.E = N.E` and `N ＼ M.maxWave N` admits a base independent in `M ／ M.maxWave N`, then
`M` and `N` satisfy `Matroid.HasIntersectionProperty`. -/
theorem HasIntersectionProperty.of_exists_isBase_indep_contract_maxWave_delete
    (hE : M.E = N.E) (h : ∃ B, (N ＼ M.maxWave N).IsBase B ∧ (M ／ M.maxWave N).Indep B) :
    M.HasIntersectionProperty N := by
  set W := M.maxWave N
  have hw : M.IsWave N W := M.maxWave_isWave N
  obtain ⟨B_W, hBWM, hBWN⟩ := hw.exists_isBase_indep
  have hBWW : B_W ⊆ W := by simpa using hBWM.subset_ground
  obtain ⟨B, hBN, hBM⟩ := h
  have hdj : Disjoint B W := disjoint_of_subset_left hBN.subset_ground disjoint_sdiff_left
  have hIM : M.Indep (B_W ∪ B) := by
    rw [union_comm]
    exact hBM.union_of_contract_indep hBWM.indep.of_restrict hBWW
  obtain ⟨B_W', hBW'_base, hBW_sub⟩ := hBWN.exists_isBase_superset
  have hIN : N.Indep (B_W ∪ B) :=
    (hBW'_base.union_of_contractTo_isBase_delete hBN).indep.subset
      (union_subset_union_left B hBW_sub)
  have hinter : (B_W ∪ B) ∩ W = B_W := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hBWW, hdj.inter_eq, union_empty]
  have hsdiff : (B_W ∪ B) \ W = B := by
    rw [union_sdiff_distrib, sdiff_eq_empty.mpr hBWW, empty_union, sdiff_eq_left.mpr hdj]
  refine hasIntersectionProperty_iff_restrict_isBase.mpr
    ⟨hE, B_W ∪ B, W, hw.subset_ground_left, hIM, hIN, by rwa [hinter], ?_⟩
  rw [hsdiff, ← delete_eq_restrict]
  exact hBN

/-- **Minor-closed wave equivalence**: for a contraction-closed matroid class `P` and a
deletion-closed matroid class `Q`, every pair `(M, N) ∈ P × Q` on a common ground set satisfies
`M.HasIntersectionProperty N` if and only if every pair `(M, N) ∈ P × Q` satisfying
`M.HasWaveCondition N` admits an `M`-independent base of `N`. -/
theorem forall_hasIntersectionProperty_iff_forall_exists_isBase_indep
    {P Q : Matroid α → Prop} (hP : ∀ ⦃M : Matroid α⦄ (C : Set α), P M → P (M ／ C))
    (hQ : ∀ ⦃N : Matroid α⦄ (D : Set α), Q N → Q (N ＼ D)) :
    (∀ ⦃M N : Matroid α⦄, P M → Q N → M.E = N.E → M.HasIntersectionProperty N) ↔
      (∀ ⦃M N : Matroid α⦄, P M → Q N → M.HasWaveCondition N → ∃ B, N.IsBase B ∧ M.Indep B) :=
  ⟨fun hall _ _ hPM hQN hcond ↦
      (hall hPM hQN hcond.ground_eq).exists_isBase_indep_of_hasWaveCondition hcond,
    fun hwave M N hPM hQN hE ↦
      HasIntersectionProperty.of_exists_isBase_indep_contract_maxWave_delete hE
        (hwave (hP (M.maxWave N) hPM) (hQ (M.maxWave N) hQN)
          (hasWaveCondition_contract_maxWave_delete hE))⟩

end WaveReductions

/-! ### 3. Nearly Finitary and Nearly Cofinitary Reduction -/

section NearlyReduction

variable {α : Type*} {M N M₀ M₁ M₀' M₁' : Matroid α}

private lemma contract_eRank_add_ncard_of_indep_finite {K : Matroid α} {F : Set α}
    (hF : K.Indep F) (hFfin : F.Finite) :
    (K ／ F).eRank + (F.ncard : ℕ∞) = K.eRank := by
  have h := K.contract_eRk_add_eRk F K.E
  have h1 : (K ／ F).eRk K.E = (K ／ F).eRank := by
    have hsub : (K ／ F).E ⊆ K.E := by rw [contract_ground]; exact sdiff_subset
    rw [← eRk_inter_ground, inter_eq_self_of_subset_right hsub, eRank_def]
  have h2 : K.E ∪ F = K.E := union_eq_self_of_subset_right hF.subset_ground
  rw [h1, h2, eRk_ground, hF.eRk_eq_encard, ← hFfin.cast_ncard_eq] at h
  exact h

private lemma contract_eRank_lt_top_and_toNat_eq {K : Matroid α} {A A' : Set α}
    (hA : K.Indep A) (hA' : K.Indep A') (hAA' : (symmDiff A A').Finite)
    (hr : (K ／ A).eRank < ⊤) :
    (K ／ A').eRank < ⊤ ∧
      (K ／ A).eRank.toNat + (A \ A').ncard = (K ／ A').eRank.toNat + (A' \ A).ncard := by
  set A₀ := A ∩ A'
  have hfin₁ : (A \ A').Finite := hAA'.subset fun _ hx ↦ Or.inl hx
  have hfin₂ : (A' \ A).Finite := hAA'.subset fun _ hx ↦ Or.inr hx
  have hu₂ : A₀ ∪ (A' \ A) = A' := by dsimp only [A₀]; rw [inter_comm, inter_union_sdiff]
  have hcon₁ : (K ／ A₀) ／ (A \ A') = K ／ A := by
    rw [contract_contract, inter_union_sdiff]
  have hcon₂ : (K ／ A₀) ／ (A' \ A) = K ／ A' := by
    rw [contract_contract, hu₂]
  have hind₁ : (K ／ A₀).Indep (A \ A') := by
    rw [(hA.subset inter_subset_left).contract_indep_iff, sdiff_union_inter]
    exact ⟨disjoint_sdiff_left.mono_right inter_subset_right, hA⟩
  have hind₂ : (K ／ A₀).Indep (A' \ A) := by
    rw [(hA.subset inter_subset_left).contract_indep_iff, union_comm, hu₂]
    exact ⟨disjoint_sdiff_left.mono_right (inter_subset_left : A₀ ⊆ A), hA'⟩
  have heq₁ : (K ／ A).eRank + ((A \ A').ncard : ℕ∞) = (K ／ A₀).eRank := by
    rw [← hcon₁]; exact contract_eRank_add_ncard_of_indep_finite hind₁ hfin₁
  have heq₂ : (K ／ A').eRank + ((A' \ A).ncard : ℕ∞) = (K ／ A₀).eRank := by
    rw [← hcon₂]; exact contract_eRank_add_ncard_of_indep_finite hind₂ hfin₂
  have hr₀ : (K ／ A₀).eRank < ⊤ := by
    rw [← heq₁]; exact WithTop.add_lt_top.mpr ⟨hr, WithTop.coe_lt_top _⟩
  have hr' : (K ／ A').eRank < ⊤ :=
    (le_self_add.trans_eq heq₂).trans_lt hr₀
  refine ⟨hr', ?_⟩
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, Nat.cast_add, ENat.natCast_toNat hr.ne,
    ENat.natCast_toNat hr'.ne, heq₁, heq₂]

private lemma symmDiff_inter_subset {J P E₀ : Set α} :
    symmDiff (J ∩ E₀) (symmDiff J P ∩ E₀) ⊆ P := by
  intro x hx
  rcases hx with ⟨⟨hxJ, hxE₀⟩, hxJ'⟩ | ⟨⟨hxJ', hxE₀⟩, hxJ⟩
  · by_contra hxP
    exact hxJ' ⟨Or.inl ⟨hxJ, hxP⟩, hxE₀⟩
  · rcases hxJ' with ⟨hxJm, _⟩ | ⟨hxP, _⟩
    · exact False.elim (hxJ ⟨hxJm, hxE₀⟩)
    · exact hxP

private lemma hasIntersectionProperty_of_eRank_restrict_contract_lt_top
    (hE : M₀.E = M₁.E) {E₀ E₁ I₀ : Set α} (hdj : Disjoint E₀ E₁) (hU : E₀ ∪ E₁ = M₀.E)
    (hI₀M₀ : M₀.Indep I₀) (hI₀M₁ : M₁.Indep I₀)
    (hr₀ : ((M₀ ↾ E₀) ／ (I₀ ∩ E₀)).eRank < ⊤) (hr₁ : ((M₁ ↾ E₁) ／ (I₀ ∩ E₁)).eRank < ⊤) :
    M₀.HasIntersectionProperty M₁ := by
  suffices ∀ (k : ℕ) (J : Set α), M₀.Indep J → M₁.Indep J →
      ((M₀ ↾ E₀) ／ (J ∩ E₀)).eRank < ⊤ → ((M₁ ↾ E₁) ／ (J ∩ E₁)).eRank < ⊤ →
      ((M₀ ↾ E₀) ／ (J ∩ E₀)).eRank.toNat + ((M₁ ↾ E₁) ／ (J ∩ E₁)).eRank.toNat = k →
      M₀.HasIntersectionProperty M₁ from
    this _ I₀ hI₀M₀ hI₀M₁ hr₀ hr₁ rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro J hJM₀ hJM₁ hJr₀ hJr₁ hk
    by_cases hex : ∃ P, M₀.IsAugmentingPath M₁ J P
    · obtain ⟨P, hP⟩ := hex
      set J' := symmDiff J P
      obtain ⟨hJ'M₀, hJ'M₁⟩ := hP.indep_symmDiff hE hJM₀ hJM₁
      obtain ⟨hJ'r₀, heq₀⟩ := contract_eRank_lt_top_and_toNat_eq
        ((hJM₀.inter_right E₀).indep_restrict_of_subset inter_subset_right)
        ((hJ'M₀.inter_right E₀).indep_restrict_of_subset inter_subset_right)
        (hP.finite.subset symmDiff_inter_subset) hJr₀
      obtain ⟨hJ'r₁, heq₁⟩ := contract_eRank_lt_top_and_toNat_eq
        ((hJM₁.inter_right E₁).indep_restrict_of_subset inter_subset_right)
        ((hJ'M₁.inter_right E₁).indep_restrict_of_subset inter_subset_right)
        (hP.finite.subset symmDiff_inter_subset) hJr₁
      have hs₀_l : (J ∩ E₀) \ (J' ∩ E₀) = (J \ J') ∩ E₀ := by
        ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
      have hs₀_r : (J' ∩ E₀) \ (J ∩ E₀) = (J' \ J) ∩ E₀ := by
        ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
      have hs₁_l : (J ∩ E₁) \ (J' ∩ E₁) = (J \ J') ∩ E₁ := by
        ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
      have hs₁_r : (J' ∩ E₁) \ (J ∩ E₁) = (J' \ J) ∩ E₁ := by
        ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
      rw [hs₀_l, hs₀_r] at heq₀
      rw [hs₁_l, hs₁_r] at heq₁
      have hJJ'_sub : J \ J' ⊆ E₀ ∪ E₁ :=
        (sdiff_subset.trans hJM₀.subset_ground).trans_eq hU.symm
      have hJ'J_sub : J' \ J ⊆ E₀ ∪ E₁ :=
        (sdiff_subset.trans hJ'M₀.subset_ground).trans_eq hU.symm
      have hJJ'_fin : (J \ J').Finite :=
        hP.finite.subset fun x hx ↦ by
          by_contra hxP; exact hx.2 (Or.inl ⟨hx.1, hxP⟩)
      have hJ'J_fin : (J' \ J).Finite :=
        hP.finite.subset fun x hx ↦
          hx.1.elim (fun h ↦ False.elim (hx.2 h.1)) fun h ↦ h.1
      have hcard_JJ' : ((J \ J') ∩ E₀).ncard + ((J \ J') ∩ E₁).ncard = (J \ J').ncard := by
        rw [← ncard_union_eq (hdj.mono inter_subset_right inter_subset_right)
          (hJJ'_fin.inter_of_left E₀) (hJJ'_fin.inter_of_left E₁), ← inter_union_distrib_left,
          inter_eq_self_of_subset_left hJJ'_sub]
      have hcard_J'J : ((J' \ J) ∩ E₀).ncard + ((J' \ J) ∩ E₁).ncard = (J' \ J).ncard := by
        rw [← ncard_union_eq (hdj.mono inter_subset_right inter_subset_right)
          (hJ'J_fin.inter_of_left E₀) (hJ'J_fin.inter_of_left E₁), ← inter_union_distrib_left,
          inter_eq_self_of_subset_left hJ'J_sub]
      have hstep_card := hP.ncard_symmDiff_sdiff_eq hE
      have hlt : ((M₀ ↾ E₀) ／ (J' ∩ E₀)).eRank.toNat +
          ((M₁ ↾ E₁) ／ (J' ∩ E₁)).eRank.toNat < k := by
        dsimp only [J'] at *
        omega
      exact ih _ hlt J' hJ'M₀ hJ'M₁ hJ'r₀ hJ'r₁ rfl
    · exact HasIntersectionProperty.of_not_exists_isAugmentingPath hE hJM₀ hJM₁ hex

private lemma exists_indep_finite_diff_of_nearly {M M' : Matroid α} {I' : Set α}
    (h : (M.NearlyFinitary ∧ M' = M.finitarize) ∨ (M.NearlyCofinitary ∧ M' = M.cofinitarize))
    (hI' : M'.Indep I') :
    M'.E = M.E ∧ ∃ K ⊆ I', M.Indep K ∧ (I' \ K).Finite := by
  rcases h with ⟨hNF, rfl⟩ | ⟨_, rfl⟩
  · have hI'E : I' ⊆ M.E := finitarize_ground M ▸ hI'.subset_ground
    obtain ⟨K, hK⟩ := M.exists_isBasis I' hI'E
    exact ⟨finitarize_ground M, K, hK.subset, hK.indep,
      @NearlyFinitary.finite_diff_of_finitarize_indep_isBasis _ M _ _ hNF hI' hK⟩
  · exact ⟨cofinitarize_ground M, I', Subset.rfl, hI'.of_cofinitarize, by simp⟩

private lemma eRank_restrict_contract_lt_top_of_nearly {M M' : Matroid α} {E_i I' I₀ : Set α}
    (h : (M.NearlyFinitary ∧ M' = M.finitarize) ∨ (M.NearlyCofinitary ∧ M' = M.cofinitarize))
    (hB' : (M' ↾ E_i).IsBase (I' ∩ E_i)) (hI₀ : I₀ ⊆ I') (hfin : (I' \ I₀).Finite) :
    ((M ↾ E_i) ／ (I₀ ∩ E_i)).eRank < ⊤ := by
  have hsub : I₀ ∩ E_i ⊆ I' ∩ E_i := inter_subset_inter_left E_i hI₀
  have hXind : (M' ↾ E_i).Indep (I₀ ∩ E_i) := hB'.indep.subset hsub
  have hB'con : ((M' ↾ E_i) ／ (I₀ ∩ E_i)).IsBase ((I' ∩ E_i) \ (I₀ ∩ E_i)) :=
    hXind.contract_isBase_iff.mpr ⟨by rwa [sdiff_union_of_subset hsub], disjoint_sdiff_left⟩
  have hfin' : ((I' ∩ E_i) \ (I₀ ∩ E_i)).Finite :=
    hfin.subset fun x hx ↦ ⟨hx.1.1, fun hx₀ ↦ hx.2 ⟨hx₀, hx.1.2⟩⟩
  have hr' : ((M' ↾ E_i) ／ (I₀ ∩ E_i)).eRank < ⊤ :=
    eRank_lt_top_iff.mpr ⟨(I' ∩ E_i) \ (I₀ ∩ E_i), hB'con, hfin'⟩
  rcases h with ⟨_, rfl⟩ | ⟨hNC, rfl⟩
  · exact (restrict_contract_eRank_le_finitarize M E_i (I₀ ∩ E_i)).trans_lt hr'
  · exact @NearlyCofinitary.eRank_restrict_contract_lt_top _ M _ _ hNC hr'

/-- **Nearly (co)finitary intersection reduction**: if for each `i ∈ {0, 1}` either `M_i` is
nearly finitary with `M_i' = M_i.finitarize` or `M_i` is nearly cofinitary with
`M_i' = M_i.cofinitarize`, then `M₀'.HasIntersectionProperty M₁'` implies
`M₀.HasIntersectionProperty M₁`. -/
theorem HasIntersectionProperty.of_nearly
    (h₀ : (M₀.NearlyFinitary ∧ M₀' = M₀.finitarize) ∨
      (M₀.NearlyCofinitary ∧ M₀' = M₀.cofinitarize))
    (h₁ : (M₁.NearlyFinitary ∧ M₁' = M₁.finitarize) ∨
      (M₁.NearlyCofinitary ∧ M₁' = M₁.cofinitarize))
    (h : M₀'.HasIntersectionProperty M₁') :
    M₀.HasIntersectionProperty M₁ := by
  obtain ⟨hE', I', E₀, hE₀', hI'₀, hI'₁, hb₀, hb₁⟩ :=
    hasIntersectionProperty_iff_restrict_isBase.mp h
  obtain ⟨hE₀_eq, K₀, hK₀_sub, hK₀_ind, hK₀_fin⟩ := exists_indep_finite_diff_of_nearly h₀ hI'₀
  obtain ⟨hE₁_eq, K₁, -, hK₁_ind, hK₁_fin⟩ := exists_indep_finite_diff_of_nearly h₁ hI'₁
  have hE : M₀.E = M₁.E := hE₀_eq.symm.trans (hE'.trans hE₁_eq)
  have hE₀ : E₀ ⊆ M₀.E := hE₀'.trans_eq hE₀_eq
  set E₁ := M₁'.E \ E₀
  set I₀ := K₀ ∩ K₁
  have hI₀_sub : I₀ ⊆ I' := inter_subset_left.trans hK₀_sub
  have hI₀_fin : (I' \ I₀).Finite :=
    (hK₀_fin.union hK₁_fin).subset fun x ⟨hxI', hxI₀⟩ ↦ by
      by_cases hxK₀ : x ∈ K₀
      · exact Or.inr ⟨hxI', fun hxK₁ ↦ hxI₀ ⟨hxK₀, hxK₁⟩⟩
      · exact Or.inl ⟨hxI', hxK₀⟩
  have hI'E₁ : I' \ E₀ = I' ∩ E₁ := by
    have hI'G : I' ⊆ M₁'.E := hI'₁.subset_ground
    ext x; simp only [E₁, mem_sdiff, mem_inter_iff]
    exact ⟨fun ⟨hx, hxE₀⟩ ↦ ⟨hx, hI'G hx, hxE₀⟩, fun ⟨hx, _, hxE₀⟩ ↦ ⟨hx, hxE₀⟩⟩
  rw [hI'E₁] at hb₁
  have hr₀ := eRank_restrict_contract_lt_top_of_nearly h₀ hb₀ hI₀_sub hI₀_fin
  have hr₁ := eRank_restrict_contract_lt_top_of_nearly h₁ hb₁ hI₀_sub hI₀_fin
  have hU : E₀ ∪ E₁ = M₀.E := by
    dsimp only [E₁]
    rw [hE₁_eq, ← hE, union_sdiff_cancel hE₀]
  exact hasIntersectionProperty_of_eRank_restrict_contract_lt_top hE disjoint_sdiff_self_right hU
    (hK₀_ind.subset inter_subset_left) (hK₁_ind.subset inter_subset_right) hr₀ hr₁

/-- If `M` and `N` are nearly finitary and `(M.finitarize, N.finitarize)` has the intersection
property, then `(M, N)` has the intersection property. -/
theorem HasIntersectionProperty.of_finitarize [M.NearlyFinitary] [N.NearlyFinitary]
    (h : M.finitarize.HasIntersectionProperty N.finitarize) :
    M.HasIntersectionProperty N :=
  HasIntersectionProperty.of_nearly (.inl ⟨‹_›, rfl⟩) (.inl ⟨‹_›, rfl⟩) h

/-- If `M` is nearly finitary, `N` is nearly cofinitary, and `(M.finitarize, N.cofinitarize)` has
the intersection property, then `(M, N)` has the intersection property. -/
theorem HasIntersectionProperty.of_finitarize_cofinitarize [M.NearlyFinitary] [N.NearlyCofinitary]
    (h : M.finitarize.HasIntersectionProperty N.cofinitarize) :
    M.HasIntersectionProperty N :=
  HasIntersectionProperty.of_nearly (.inl ⟨‹_›, rfl⟩) (.inr ⟨‹_›, rfl⟩) h

/-- If `M` is nearly cofinitary, `N` is nearly finitary, and `(M.cofinitarize, N.finitarize)` has
the intersection property, then `(M, N)` has the intersection property. -/
theorem HasIntersectionProperty.of_cofinitarize_finitarize [M.NearlyCofinitary] [N.NearlyFinitary]
    (h : M.cofinitarize.HasIntersectionProperty N.finitarize) :
    M.HasIntersectionProperty N :=
  HasIntersectionProperty.of_nearly (.inr ⟨‹_›, rfl⟩) (.inl ⟨‹_›, rfl⟩) h

/-- If `M` and `N` are nearly cofinitary and `(M.cofinitarize, N.cofinitarize)` has the
intersection property, then `(M, N)` has the intersection property. -/
theorem HasIntersectionProperty.of_cofinitarize [M.NearlyCofinitary] [N.NearlyCofinitary]
    (h : M.cofinitarize.HasIntersectionProperty N.cofinitarize) :
    M.HasIntersectionProperty N :=
  HasIntersectionProperty.of_nearly (.inr ⟨‹_›, rfl⟩) (.inr ⟨‹_›, rfl⟩) h

end NearlyReduction

/-! ### 4. Mixed Nearly Finitary / Nearly Cofinitary Intersection on Arbitrary Ground Sets -/

section MixedIntersection

variable {α : Type*} {M N : Matroid α} {X : Set α} {s : α}

/-- An element `s ∈ N.E` lies outside `N.closure X` if and only if there exists a cocircuit of `N`
containing `s` and disjoint from `X`. -/
theorem notMem_closure_iff_exists_isCocircuit (hs : s ∈ N.E) :
    s ∉ N.closure X ↔ ∃ K, N.IsCocircuit K ∧ s ∈ K ∧ Disjoint K X := by
  by_cases hsX : s ∈ X
  · exact iff_of_false (fun h ↦ h (N.mem_closure_of_mem' hsX hs))
      fun ⟨_, _, hsK, hdj⟩ ↦ hdj.notMem_of_mem_left hsK hsX
  · have hsE' : s ∈ (N ／ X)✶.E := by
      rw [dual_ground, contract_ground]; exact ⟨hs, hsX⟩
    have hloop : s ∈ N.closure X ↔ (N ／ X)✶.IsColoop s := by
      rw [dual_isColoop_iff_isLoop, contract_isLoop_iff_mem_closure, and_iff_left hsX]
    rw [hloop, isColoop_iff_forall_notMem_isCircuit hsE']
    push Not
    simp_rw [← isCocircuit_def, contract_isCocircuit_iff]
    exact ⟨fun ⟨K, ⟨hK, hdj⟩, hsK⟩ ↦ ⟨K, hK, hsK, hdj⟩,
      fun ⟨K, hK, hsK, hdj⟩ ↦ ⟨K, ⟨hK, hdj⟩, hsK⟩⟩

/-- An element `s ∈ N.E` belongs to `N.closure X` if and only if every cocircuit of `N` containing
`s` intersects `X`. -/
theorem mem_closure_iff_forall_isCocircuit (hs : s ∈ N.E) :
    s ∈ N.closure X ↔ ∀ ⦃K⦄, N.IsCocircuit K → s ∈ K → (K ∩ X).Nonempty := by
  refine ⟨fun hscl K hK hsK ↦ not_disjoint_iff_nonempty_inter.mp fun hdj ↦
      (notMem_closure_iff_exists_isCocircuit hs).mpr ⟨K, hK, hsK, hdj⟩ hscl,
    fun hall ↦ by_contra fun hscl ↦ ?_⟩
  obtain ⟨K, hK, hsK, hdj⟩ := (notMem_closure_iff_exists_isCocircuit hs).mp hscl
  obtain ⟨x, hxK, hxX⟩ := hall hK hsK
  exact hdj.notMem_of_mem_left hxK hxX

private lemma isClosed_indep_bool [M.Finitary] :
    IsClosed {f : α → Bool | M.Indep {x | f x = true}} := by
  have heq : {f : α → Bool | M.Indep {x | f x = true}} =
      (⋂ (C : Set α) (_ : M.IsCircuit C), ⋃ c ∈ C, {f : α → Bool | f c = false}) ∩
        (⋂ (x : α) (_ : x ∉ M.E), {f : α → Bool | f x = false}) := by
    ext f
    simp only [mem_ofPred_eq, indep_iff_forall_subset_not_isCircuit', mem_inter_iff, mem_iInter,
      mem_iUnion]
    refine ⟨fun ⟨hC, hE⟩ ↦ ⟨fun C hCM ↦ ?_, fun x hxE ↦ ?_⟩,
      fun ⟨hC, hE⟩ ↦ ⟨fun C hCf hCM ↦ ?_, fun x hx ↦ ?_⟩⟩
    · obtain ⟨c, hcC, hcf⟩ := not_subset.mp fun hsub ↦ hC C hsub hCM
      exact ⟨c, hcC, Bool.eq_false_iff.mpr hcf⟩
    · exact Bool.eq_false_iff.mpr fun hfx ↦ hxE (hE hfx)
    · obtain ⟨c, hcC, hcf⟩ := hC C hCM
      exact Bool.false_ne_true (hcf.symm.trans (hCf hcC))
    · by_contra hxE
      exact Bool.false_ne_true ((hE x hxE).symm.trans hx)
  rw [heq]
  have hcl_eval : ∀ x : α, IsClosed {f : α → Bool | f x = false} := fun x ↦
    IsClosed.preimage (continuous_apply (A := fun _ : α ↦ Bool) x)
      (isClosed_discrete ({false} : Set Bool))
  exact IsClosed.inter
    (isClosed_iInter fun C ↦ isClosed_iInter fun hC ↦
      hC.finite.isClosed_biUnion fun c _ ↦ hcl_eval c)
    (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ hcl_eval x)

private lemma isClosed_cocircuit_hit_bool [N.Cofinitary] (s : α) :
    IsClosed (⋂ (K : Set α) (_ : N.IsCocircuit K) (_ : s ∈ K),
      ⋃ c ∈ K, {f : α → Bool | f c = true}) := by
  have hcl_eval : ∀ c : α, IsClosed {f : α → Bool | f c = true} := fun c ↦
    IsClosed.preimage (continuous_apply (A := fun _ : α ↦ Bool) c)
      (isClosed_discrete ({true} : Set Bool))
  exact isClosed_iInter fun K ↦ isClosed_iInter fun hK ↦ isClosed_iInter fun _ ↦
    hK.finite.isClosed_biUnion fun c _ ↦ hcl_eval c

/-- **Mixed finitary–cofinitary matroid intersection**: every finitary matroid `M` and cofinitary
matroid `N` on a common ground set `M.E = N.E` satisfy `Matroid.HasIntersectionProperty`
unconditionally (for arbitrary, possibly uncountable ground sets). -/
theorem HasIntersectionProperty.of_finitary_cofinitary [M.Finitary] [N.Cofinitary]
    (hE : M.E = N.E) : M.HasIntersectionProperty N := by
  classical
  let ℱ : Set (Set α) := {S | ∃ I, M.Indep I ∧ S = N.closure I}
  let K_M : Set (α → Bool) := {f | M.Indep {x | f x = true}}
  let L_N : α → Set (α → Bool) := fun s ↦
    ⋂ (K : Set α) (_ : N.IsCocircuit K) (_ : s ∈ K), ⋃ c ∈ K, {f : α → Bool | f c = true}
  have hKM_compact : IsCompact K_M := (isClosed_indep_bool (M := M)).isCompact
  have hLN_iff : ∀ {s : α}, s ∈ N.E → ∀ {f : α → Bool},
      f ∈ L_N s ↔ s ∈ N.closure {x | f x = true} := by
    intro s hs f
    rw [mem_closure_iff_forall_isCocircuit hs]
    simp only [L_N, mem_iInter, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h K hK hsK ↦ let ⟨c, hcK, hcf⟩ := h K hK hsK; ⟨c, hcK, hcf⟩,
      fun h K hK hsK ↦ let ⟨c, hcK, hcf⟩ := h hK hsK; ⟨c, hcK, hcf⟩⟩
  have hzorn : ∃ S, Maximal (· ∈ ℱ) S := by
    refine zorn_subset ℱ fun 𝒞 h𝒞_sub h𝒞_chain ↦ ?_
    by_cases h𝒞_ne : 𝒞.Nonempty
    · let U : Set α := ⋃₀ 𝒞
      have hUN : U ⊆ N.E := sUnion_subset fun S hS ↦ by
        obtain ⟨I, -, rfl⟩ := h𝒞_sub hS
        exact N.closure_subset_ground I
      have hfin_inter : ∀ u : Finset ↑U, (K_M ∩ ⋂ s ∈ u, L_N s.val).Nonempty := by
        intro u
        have hex_mem : ∃ S₀ ∈ 𝒞, ∀ s ∈ u, s.val ∈ S₀ := by
          induction u using Finset.induction_on with
          | empty =>
            obtain ⟨S₀, hS₀⟩ := h𝒞_ne
            exact ⟨S₀, hS₀, by simp⟩
          | @insert a u' _ ih =>
            obtain ⟨S₁, hS₁, hu'⟩ := ih
            obtain ⟨S₂, hS₂, haS₂⟩ := mem_sUnion.mp a.property
            obtain ⟨S₀, hS₀, h1, h2⟩ := h𝒞_chain.directedOn S₁ hS₁ S₂ hS₂
            refine ⟨S₀, hS₀, fun s hs ↦ ?_⟩
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · exact h2 haS₂
            · exact h1 (hu' s hs')
        obtain ⟨S₀, hS₀, huS₀⟩ := hex_mem
        obtain ⟨I₀, hI₀M, rfl⟩ := h𝒞_sub hS₀
        let f₀ : α → Bool := fun x ↦ decide (x ∈ I₀)
        have hset₀ : {x | f₀ x = true} = I₀ := by ext x; simp [f₀]
        refine ⟨f₀, by simpa [K_M, hset₀] using hI₀M, mem_iInter₂.mpr fun s hs ↦ ?_⟩
        rw [hLN_iff (hUN s.property), hset₀]
        exact huS₀ s hs
      obtain ⟨f, hfK, hfL⟩ :=
        hKM_compact.inter_iInter_nonempty (fun s : ↑U ↦ L_N s.val)
          (fun s ↦ isClosed_cocircuit_hit_bool (N := N) s.val) hfin_inter
      refine ⟨N.closure {x | f x = true}, ⟨{x | f x = true}, hfK, rfl⟩, fun S hS y hyS ↦ ?_⟩
      have hyU : y ∈ U := mem_sUnion_of_mem hyS hS
      exact (hLN_iff (hUN hyU)).mp (mem_iInter.mp hfL ⟨y, hyU⟩)
    · rw [not_nonempty_iff_eq_empty] at h𝒞_ne
      subst h𝒞_ne
      exact ⟨N.closure ∅, ⟨∅, M.empty_indep, rfl⟩, by simp⟩
  obtain ⟨S_max, hmax⟩ := hzorn
  obtain ⟨I₀, hI₀M, rfl⟩ := hmax.prop
  have hI₀N : I₀ ⊆ N.E := hI₀M.subset_ground.trans_eq hE
  obtain ⟨I, hI⟩ := N.exists_isBasis I₀ hI₀N
  have hIM : M.Indep I := hI₀M.subset hI.subset
  have hIN : N.Indep I := hI.indep
  have hIcl : N.closure I = N.closure I₀ := hI.closure_eq_closure
  refine HasIntersectionProperty.of_not_exists_isAugmentingPath hE hIM hIN ?_
  rintro ⟨P, hP⟩
  have hJ_mem : N.closure (symmDiff I P) ∈ ℱ := ⟨symmDiff I P, hP.indep_symmDiff_left hE hIM, rfl⟩
  have hcl_le : N.closure I₀ ⊆ N.closure (symmDiff I P) := by
    rw [← hIcl, hP.closure_symmDiff_insert_start hE hIN]
    exact N.closure_subset_closure (subset_insert _ _)
  have hcl_eq : N.closure (symmDiff I P) ⊆ N.closure I := by
    rw [hIcl]
    exact hmax.2 hJ_mem hcl_le
  have hx₀ : augmentingPathStart hP ∈ M.E \ N.closure I := (augmentingPathStart_mem hP).2
  have hx₀_in : augmentingPathStart hP ∈ N.closure (symmDiff I P) := by
    rw [hP.closure_symmDiff_insert_start hE hIN]
    exact N.mem_closure_of_mem' (mem_insert _ _) (hE ▸ hx₀.1)
  exact hx₀.2 (hcl_eq hx₀_in)

/-- Symmetric counterpart of `HasIntersectionProperty.of_finitary_cofinitary`: every cofinitary
matroid `M` and finitary matroid `N` on a common ground set satisfy
`Matroid.HasIntersectionProperty`. -/
theorem HasIntersectionProperty.of_cofinitary_finitary [M.Cofinitary] [N.Finitary]
    (hE : M.E = N.E) : M.HasIntersectionProperty N :=
  (HasIntersectionProperty.of_finitary_cofinitary hE.symm).symm

/-- **Mixed nearly finitary / nearly cofinitary matroid intersection**: every nearly finitary
matroid `M` and nearly cofinitary matroid `N` on a common ground set `M.E = N.E` satisfy
`Matroid.HasIntersectionProperty` unconditionally on arbitrary ground sets. -/
theorem HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary
    [M.NearlyFinitary] [N.NearlyCofinitary] (hE : M.E = N.E) :
    M.HasIntersectionProperty N :=
  HasIntersectionProperty.of_finitarize_cofinitarize
    (HasIntersectionProperty.of_finitary_cofinitary (by simp [hE]))

/-- Symmetric counterpart of `HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary`: every
nearly cofinitary matroid `M` and nearly finitary matroid `N` on a common ground set satisfy
`Matroid.HasIntersectionProperty`. -/
theorem HasIntersectionProperty.of_nearlyCofinitary_nearlyFinitary
    [M.NearlyCofinitary] [N.NearlyFinitary] (hE : M.E = N.E) :
    M.HasIntersectionProperty N :=
  (HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary hE.symm).symm

/-- For a nearly finitary matroid `M` and a nearly cofinitary matroid `N` on a common ground set
`M.E = N.E`, `N` admits an `M`-independent base if and only if `M.HasWaveCondition N` holds. -/
theorem exists_isBase_indep_iff_hasWaveCondition_of_nearlyFinitary_nearlyCofinitary
    [M.NearlyFinitary] [N.NearlyCofinitary] (hE : M.E = N.E) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ M.HasWaveCondition N :=
  (HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary
    hE).exists_isBase_indep_iff_hasWaveCondition

/-- For a nearly cofinitary matroid `M` and a nearly finitary matroid `N` on a common ground set
`M.E = N.E`, `N` admits an `M`-independent base if and only if `M.HasWaveCondition N` holds. -/
theorem exists_isBase_indep_iff_hasWaveCondition_of_nearlyCofinitary_nearlyFinitary
    [M.NearlyCofinitary] [N.NearlyFinitary] (hE : M.E = N.E) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ M.HasWaveCondition N :=
  (HasIntersectionProperty.of_nearlyCofinitary_nearlyFinitary
    hE).exists_isBase_indep_iff_hasWaveCondition

end MixedIntersection

end Matroid
