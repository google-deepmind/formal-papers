/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.MatroidConnectivity

/-!
# Binary `3`-Connected Matroids, Tutte's Triangle Lemma, and Wheel Matroids

This module develops foundational results for Tutte's Binary Wheels Theorem: basic properties of
finite Tutte `3`-connected matroids, binary circuit-cocircuit orthogonality and symmetric
difference, Weak Bixby's triangle-or-triad lemma, Tutte's triangle and dual triad lemmas, binary
cycle-space recognition, and the wheel graphs `W_n` (`n ≥ 3`).

## Main declarations

- Basic `3`-connected properties: `Matroid.ThreeConnected.not_isLoop`,
  `Matroid.ThreeConnected.not_isColoop`, `Matroid.ThreeConnected.three_le_ncard_isCircuit`,
  `Matroid.ThreeConnected.three_le_ncard_isCocircuit`,
  `Matroid.ThreeConnected.connected_delete_singleton`,
  `Matroid.ThreeConnected.connected_contract_singleton`.
- Binary orthogonality & symmetric difference: `Matroid.IsBinary.even_ncard_inter_isCocircuit`,
  `Matroid.IsBinary.exists_isCircuit_subset_symmDiff`,
  `Matroid.IsBinary.exists_isCocircuit_subset_symmDiff`.
- Bixby and Tutte lemmas: `Matroid.ThreeConnected.exists_triangle_or_triad_of_not_threeConnected`,
  `Matroid.ThreeConnected.exists_triad_of_triangle`,
  `Matroid.ThreeConnected.exists_triangle_of_triad`.
- Wheel graphs & cycle-space recognition: `Matroid.wheelGraph`, `Matroid.wheelGraph_vertexSet`,
  `Matroid.wheelGraph_edgeSet`, `Matroid.wheelGraph_cycleMatroid_rank`,
  `Matroid.wheelGraph_cycleMatroid_isCircuit_triangle`, `Matroid.wheelGraph_cycleMatroid_eq`.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph symmDiff

namespace Matroid

/-! ### 1. Basic Properties of Finite `3`-Connected Matroids -/

section BasicThreeConnected

variable {α : Type*} {M : Matroid α}

/-- In a finite matroid, the cardinality of a subset `X ⊆ M.E` and its complement sum to
`M.E.ncard`. -/
theorem ncard_add_ncard_compl [M.Finite] {X : Set α} (hX : X ⊆ M.E) :
    X.ncard + (M.E \ X).ncard = M.E.ncard := by
  rw [← ncard_union_eq disjoint_sdiff_right (M.ground_finite.subset hX) M.ground_finite.sdiff,
    union_sdiff_cancel hX]

/-- Every circuit `C` of a finite matroid has rank `C.ncard - 1`. -/
theorem isCircuit_rk_add_one [M.Finite] {C : Set α} (hC : M.IsCircuit C) :
    M.rk C + 1 = C.ncard := by
  obtain ⟨e, heC⟩ := hC.nonempty
  have hfin : C.Finite := M.ground_finite.subset hC.subset_ground
  have hcard := ncard_sdiff_singleton_add_one heC hfin
  have hle : M.rk C ≤ (C \ {e}).ncard := by
    obtain ⟨I, hI⟩ := M.exists_isBasis C
    have hss : I ⊂ C :=
      ssubset_iff_subset_ne.mpr ⟨hI.subset, fun hEq ↦ hC.not_indep (hEq ▸ hI.indep)⟩
    have hlt : I.ncard < C.ncard := ncard_lt_ncard hss hfin
    rw [hI.rk_eq_ncard]; omega
  have hge : (C \ {e}).ncard ≤ M.rk C := by
    rw [← (hC.sdiff_singleton_indep heC).rk_eq_ncard]; exact M.rk_mono sdiff_subset
  omega

/-- A finite `3`-connected matroid on at least `4` elements has no loops. -/
theorem ThreeConnected.not_isLoop [M.Finite] (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    {e : α} : ¬ M.IsLoop e := fun he ↦ by
  have _ : M.Connected := h3.connected
  have hE : M.E = {e} := he.eq_singleton_of_connected
  rw [hE, ncard_singleton] at h4; omega

/-- A finite `3`-connected matroid on at least `4` elements has no coloops. -/
theorem ThreeConnected.not_isColoop [M.Finite] (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    {e : α} : ¬ M.IsColoop e := fun he ↦
  h3.dual.not_isLoop (by simpa only [dual_ground] using h4) he

/-- Every circuit of a finite `3`-connected matroid on at least `4` elements has cardinality
at least `3` (the matroid is simple). -/
theorem ThreeConnected.three_le_ncard_isCircuit [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {C : Set α} (hC : M.IsCircuit C) : 3 ≤ C.ncard := by
  by_contra hlt
  have hCfin : C.Finite := M.ground_finite.subset hC.subset_ground
  have hpos : 1 ≤ C.ncard := Nat.one_le_iff_ne_zero.mpr ((ncard_pos hCfin).mpr hC.nonempty).ne'
  rcases (by omega : C.ncard = 1 ∨ C.ncard = 2) with hC1 | hC2
  · obtain ⟨e, rfl⟩ := ncard_eq_one.mp hC1
    exact h3.not_isLoop h4 (singleton_isCircuit.mp hC)
  · have hrk : M.rk C = 1 := by have := isCircuit_rk_add_one hC; omega
    have hcompl : 2 ≤ (M.E \ C).ncard := by
      have := ncard_add_ncard_compl hC.subset_ground; omega
    exact (h3 C).2 ⟨by omega, hC.subset_ground, by omega, hcompl,
      (M.tutteConn_le_rk C).trans_eq hrk⟩

/-- Every cocircuit of a finite `3`-connected matroid on at least `4` elements has cardinality
at least `3` (the matroid is cosimple). -/
theorem ThreeConnected.three_le_ncard_isCocircuit [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {D : Set α} (hD : M.IsCocircuit D) : 3 ≤ D.ncard :=
  h3.dual.three_le_ncard_isCircuit (by simpa only [dual_ground] using h4) hD

private lemma indep_of_ncard_le_two [M.Finite] (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    {X : Set α} (hXE : X ⊆ M.E) (hX : X.ncard ≤ 2) : M.Indep X := by
  by_contra hnot
  obtain ⟨C, hCX, hC⟩ := (dep_iff.mpr ⟨hnot, hXE⟩).exists_isCircuit_subset
  have := h3.three_le_ncard_isCircuit h4 hC
  have := ncard_le_ncard hCX (M.ground_finite.subset hXE); omega

private lemma rk_insert_le_add_one [M.Finite] (e : α) (X : Set α) :
    M.rk (insert e X) ≤ M.rk X + 1 := by
  have hsub := M.rk_submod {e} X
  rw [singleton_union] at hsub
  have h1 : M.rk {e} ≤ 1 := (M.rk_le_ncard (finite_singleton e)).trans (by simp)
  omega

/-- Deleting any element from a finite `3`-connected matroid on at least `4` elements leaves a
connected matroid. -/
theorem ThreeConnected.connected_delete_singleton [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e : α} (he : e ∈ M.E) : (M ＼ {e}).Connected := by
  rw [connected_iff_forall_not_isTutteSeparation_one]
  intro X h1
  set Y : Set α := (M.E \ {e}) \ X
  have hXE : X ⊆ M.E \ {e} := by simpa only [delete_ground] using h1.subset_ground
  have hYE : Y ⊆ M.E \ {e} := sdiff_subset
  have hdisj : Disjoint X Y := disjoint_sdiff_right
  have hunion : X ∪ Y = M.E \ {e} := union_sdiff_cancel hXE
  have hcard : X.ncard + Y.ncard = M.E.ncard - 1 := by
    have h1' := ncard_union_eq hdisj (M.ground_finite.subset (hXE.trans sdiff_subset))
      (M.ground_finite.subset (hYE.trans sdiff_subset))
    rw [hunion] at h1'
    have := ncard_sdiff_singleton_add_one he M.ground_finite; omega
  have hdel_rk : M.rk X + M.rk Y = M.rank := by
    have htc := h1.tutteConn_le
    have hrkX : (M ＼ {e}).rk X = M.rk X := by
      rw [delete_rk_eq, sdiff_singleton_eq_self (fun h ↦ (hXE h).2 rfl)]
    have hrkY : (M ＼ {e}).rk Y = M.rk Y := by
      rw [delete_rk_eq, sdiff_singleton_eq_self (fun h ↦ (hYE h).2 rfl)]
    have hrank : (M ＼ {e}).rank = M.rank :=
      deleteElem_rank_eq_of_not_isColoop (h3.not_isColoop h4)
    rw [tutteConn_def, delete_ground] at htc
    change (M ＼ {e}).rk X + (M ＼ {e}).rk Y - (M ＼ {e}).rank ≤ 0 at htc
    have hle := (M ＼ {e}).rank_le_rk_add_rk_compl X
    rw [delete_ground] at hle
    change (M ＼ {e}).rank ≤ (M ＼ {e}).rk X + (M ＼ {e}).rk Y at hle
    rw [hrkX, hrkY, hrank] at htc hle; omega
  have hX1 : 1 ≤ X.ncard := h1.le_ncard
  have hY1 : 1 ≤ Y.ncard := by simpa only [delete_ground] using h1.le_ncard_compl
  have hbad : ∀ {A B : Set α}, A ⊆ M.E \ {e} → B ⊆ M.E \ {e} → A ∪ B = M.E \ {e} →
      Disjoint A B → 1 ≤ A.ncard → 2 ≤ B.ncard → M.rk A + M.rk B = M.rank → False := by
    intro A B hAE hBE hAB hd hA1 hB2 hrAB
    have heA : e ∉ A := fun h ↦ (hAE h).2 rfl
    have hcompl : M.E \ insert e A = B := by
      ext z; simp only [mem_sdiff, mem_insert_iff, not_or]
      refine ⟨fun ⟨hzE, hzne, hzA⟩ ↦
          (hAB.symm ▸ ⟨hzE, hzne⟩ : z ∈ A ∪ B).resolve_left hzA,
        fun hzB ↦ ⟨(hBE hzB).1, (hBE hzB).2, fun hzA ↦ disjoint_left.mp hd hzA hzB⟩⟩
    have hA2 : 2 ≤ (insert e A).ncard := by
      rw [ncard_insert_of_notMem heA (M.ground_finite.subset (hAE.trans sdiff_subset))]; omega
    have htc : M.tutteConn (insert e A) ≤ 1 := by
      rw [tutteConn_def, hcompl]; have := rk_insert_le_add_one (M := M) e A; omega
    exact (h3 (insert e A)).2
      ⟨by omega, insert_subset he (hAE.trans sdiff_subset), hA2, hcompl ▸ hB2, htc⟩
  by_cases hY2 : 2 ≤ Y.ncard
  · exact hbad hXE hYE hunion hdisj hX1 hY2 hdel_rk
  · exact hbad hYE hXE (union_comm X Y ▸ hunion) hdisj.symm hY1 (by omega)
      (add_comm (M.rk X) (M.rk Y) ▸ hdel_rk)

/-- Contracting any element from a finite `3`-connected matroid on at least `4` elements leaves a
connected matroid. -/
theorem ThreeConnected.connected_contract_singleton [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e : α} (he : e ∈ M.E) : (M ／ {e}).Connected := by
  have hdual : (M✶ ＼ {e}).Connected :=
    h3.dual.connected_delete_singleton (by simpa only [dual_ground] using h4)
      (by simpa only [dual_ground] using he)
  rw [← dual_contract] at hdual; simpa using hdual.dual

end BasicThreeConnected

/-! ### 2. Binary Orthogonality and Symmetric Difference -/

section BinaryOrthogonality

variable {α : Type*} {M : Matroid α}

/-- Every circuit of a finite binary matroid has its `ZMod 2`-indicator vector in
`M.binaryCycleSpace`. -/
theorem exists_indicator_mem_binaryCycleSpace [M.Finite] (hbin : M.IsBinary)
    {C : Set α} (hC : M.IsCircuit C) :
    ∃ t ∈ M.binaryCycleSpace,
      (∀ e : M.E, (e : α) ∈ C → t e = 1) ∧ (∀ e : M.E, (e : α) ∉ C → t e = 0) := by
  have : Finite M.E := M.ground_finite.to_subtype
  have hdep : ¬ (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep C := by
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]; exact hC.not_indep
  rw [ofBinaryCycleSpace_indep_iff] at hdep; push Not at hdep
  obtain ⟨t, ht_mem, htsupp, ht_ne⟩ := hdep hC.subset_ground
  refine ⟨t, ht_mem, fun e heC ↦ ?_, fun e heC ↦ by_contra fun hne ↦ heC (htsupp e hne)⟩
  have hne : t e ≠ 0 := fun h0 ↦ ht_ne <| by
    have hind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep (C \ {(e : α)}) := by
      rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]; exact hC.sdiff_singleton_indep heC
    exact (ofBinaryCycleSpace_indep_iff.mp hind).2 t ht_mem fun x hx ↦
      ⟨htsupp x hx, fun hxe ↦ hx (by rwa [show x = e from Subtype.ext hxe])⟩
  exact (by decide : ∀ u : ZMod 2, u ≠ 0 → u = 1) (t e) hne

private lemma indicator_mem_binaryCycleSpace [M.Finite] (hbin : M.IsBinary)
    {C : Set α} (hC : M.IsCircuit C) :
    (fun e : M.E ↦ by classical exact if (e : α) ∈ C then (1 : ZMod 2) else 0) ∈
      M.binaryCycleSpace := by
  classical
  obtain ⟨t, ht, h1, h0⟩ := exists_indicator_mem_binaryCycleSpace hbin hC
  convert ht using 1; ext e
  by_cases he : (e : α) ∈ C <;> simp [he, h1, h0]

/-- In a binary matroid, every circuit and cocircuit intersect in an even number of elements. -/
theorem IsBinary.even_ncard_inter_isCocircuit (hbin : M.IsBinary)
    {C D : Set α} (hC : M.IsCircuit C) (hD : M.IsCocircuit D) : Even (C ∩ D).ncard :=
  hbin.even_ncard_inter_of_isCircuit_of_isCocircuit hC hD

/-- In a finite binary matroid, the symmetric difference of any two distinct circuits contains a
circuit. -/
theorem IsBinary.exists_isCircuit_subset_symmDiff [M.Finite] (hbin : M.IsBinary)
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂)
    (hne : C₁ ≠ C₂) :
    ∃ C, M.IsCircuit C ∧ C ⊆ C₁ ∆ C₂ := by
  classical
  have : Finite M.E := M.ground_finite.to_subtype
  obtain ⟨t₁, ht₁, ht₁1, ht₁0⟩ := exists_indicator_mem_binaryCycleSpace hbin hC₁
  obtain ⟨t₂, ht₂, ht₂1, ht₂0⟩ := exists_indicator_mem_binaryCycleSpace hbin hC₂
  have hsubE : C₁ ∆ C₂ ⊆ M.E := fun a ha ↦
    (Set.mem_symmDiff.mp ha).elim
      (fun h ↦ hC₁.subset_ground h.1) (fun h ↦ hC₂.subset_ground h.1)
  have hsupp : ∀ e : M.E, (t₁ + t₂) e ≠ 0 → (e : α) ∈ C₁ ∆ C₂ := fun e he ↦ by
    by_cases h1 : (e : α) ∈ C₁ <;> by_cases h2 : (e : α) ∈ C₂
    · exfalso; exact he (by simp only [Pi.add_apply, ht₁1 e h1, ht₂1 e h2]; decide)
    · exact Set.mem_symmDiff.mpr (Or.inl ⟨h1, h2⟩)
    · exact Set.mem_symmDiff.mpr (Or.inr ⟨h2, h1⟩)
    · exfalso; exact he (by simp only [Pi.add_apply, ht₁0 e h1, ht₂0 e h2, add_zero])
  have hne_sd : (C₁ ∆ C₂).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne (Set.ext fun x ↦ by
      have hx : x ∉ C₁ ∆ C₂ := hemp ▸ Set.notMem_empty x
      rw [Set.mem_symmDiff] at hx; tauto)
  obtain ⟨a, ha⟩ := hne_sd
  have htne : t₁ + t₂ ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 ⟨a, hsubE ha⟩
    simp only [Pi.add_apply, Pi.zero_apply] at hv
    rcases Set.mem_symmDiff.mp ha with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rw [ht₁1 ⟨a, hsubE ha⟩ h1, ht₂0 ⟨a, hsubE ha⟩ h2] at hv; simp at hv
    · rw [ht₁0 ⟨a, hsubE ha⟩ h1, ht₂1 ⟨a, hsubE ha⟩ h2] at hv; simp at hv
  have hdep : M.Dep (C₁ ∆ C₂) := by
    rw [dep_iff, and_iff_left hsubE, ← ofBinaryCycleSpace_binaryCycleSpace_eq hbin,
      ofBinaryCycleSpace_indep_iff]
    rintro ⟨_, hzero⟩
    exact htne (hzero (t₁ + t₂) (M.binaryCycleSpace.add_mem ht₁ ht₂) hsupp)
  obtain ⟨C, hCsub, hC⟩ := hdep.exists_isCircuit_subset
  exact ⟨C, hC, hCsub⟩

/-- In a finite binary matroid, the symmetric difference of any two distinct cocircuits contains a
cocircuit. -/
theorem IsBinary.exists_isCocircuit_subset_symmDiff [M.Finite] (hbin : M.IsBinary)
    {D₁ D₂ : Set α} (hD₁ : M.IsCocircuit D₁) (hD₂ : M.IsCocircuit D₂)
    (hne : D₁ ≠ D₂) :
    ∃ D, M.IsCocircuit D ∧ D ⊆ D₁ ∆ D₂ :=
  hbin.dual.exists_isCircuit_subset_symmDiff hD₁ hD₂ hne

end BinaryOrthogonality

/-! ### 3. Weak Bixby's Lemma (Triangle-or-Triad) -/

section WeakBixby

variable {α : Type*} {M : Matroid α}

/-- In a finite `3`-connected matroid on at least `4` elements, every `3`-element subset of rank
at most `2` is a circuit (triangle). -/
theorem isCircuit_of_rk_le_two_ncard_three [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {T : Set α} (hTE : T ⊆ M.E) (hcard : T.ncard = 3)
    (hrk : M.rk T ≤ 2) : M.IsCircuit T := by
  have hdep : M.Dep T := dep_iff.mpr ⟨fun hind ↦ by rw [hind.rk_eq_ncard] at hrk; omega, hTE⟩
  obtain ⟨C, hCT, hC⟩ := hdep.exists_isCircuit_subset
  have := h3.three_le_ncard_isCircuit h4 hC
  exact eq_of_subset_of_ncard_le hCT (by omega) (M.ground_finite.subset hTE) ▸ hC

private lemma isCocircuit_of_rk_compl_lt_rank_ncard_three [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {D : Set α} (hDE : D ⊆ M.E) (hcard : D.ncard = 3)
    (hrk : M.rk (M.E \ D) < M.rank) : M.IsCocircuit D := by
  have := M.dual_rk_add_rank hDE
  exact isCircuit_of_rk_le_two_ncard_three h3.dual (by simpa only [dual_ground] using h4)
    (by simpa only [dual_ground] using hDE) hcard (by omega)

private lemma rk_insert_eq_of_rk_insert_subset [M.Finite] {e : α} {C S : Set α}
    (hCS : C ⊆ S) (heS : e ∉ S) (hC : M.rk (insert e C) = M.rk C) :
    M.rk (insert e S) = M.rk S := by
  have hsub := M.rk_submod S (insert e C)
  have hun : S ∪ insert e C = insert e S := by
    ext x; simp only [mem_union, mem_insert_iff]; constructor
    · rintro (h | rfl | h) <;> [exact Or.inr h; exact Or.inl rfl; exact Or.inr (hCS h)]
    · rintro (rfl | h); exacts [Or.inr (Or.inl rfl), Or.inl h]
  have hint : S ∩ insert e C = C := Set.ext fun x ↦
    ⟨fun ⟨hS, hx⟩ ↦ hx.elim (fun h ↦ (heS (h ▸ hS)).elim) id,
      fun h ↦ ⟨hCS h, Or.inr h⟩⟩
  rw [hun, hint, hC] at hsub; have := M.rk_mono (subset_insert e S); omega

private lemma delete_twoSep_props [M.Finite] (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    {e : α} (he : e ∈ M.E) {A : Set α} (B : Set α) (hA : (M ＼ {e}).IsTutteSeparation 2 A)
    (hB : B = (M.E \ {e}) \ A) :
    A ⊆ M.E \ {e} ∧ B ⊆ M.E \ {e} ∧ Disjoint A B ∧ A ∪ B = M.E \ {e} ∧
      2 ≤ A.ncard ∧ 2 ≤ B.ncard ∧ M.rk A + M.rk B = M.rank + 1 ∧
      M.rk (insert e A) = M.rk A + 1 ∧ M.rk (insert e B) = M.rk B + 1 := by
  subst hB
  have hAE : A ⊆ M.E \ {e} := by simpa only [delete_ground] using hA.subset_ground
  have hBE : (M.E \ {e}) \ A ⊆ M.E \ {e} := sdiff_subset
  have hA2 : 2 ≤ A.ncard := hA.le_ncard
  have hB2 : 2 ≤ ((M.E \ {e}) \ A).ncard := by simpa only [delete_ground] using hA.le_ncard_compl
  have heA : e ∉ A := fun h ↦ (hAE h).2 rfl
  have heB : e ∉ (M.E \ {e}) \ A := fun h ↦ (hBE h).2 rfl
  have hsum_le : M.rk A + M.rk ((M.E \ {e}) \ A) ≤ M.rank + 1 := by
    have htc := hA.tutteConn_le
    rw [tutteConn_def, delete_ground, delete_rk_eq, delete_rk_eq, sdiff_singleton_eq_self heA,
      sdiff_singleton_eq_self heB, deleteElem_rank_eq_of_not_isColoop (h3.not_isColoop h4)] at htc
    omega
  have hge : ∀ {X Y : Set α}, X ⊆ M.E \ {e} → Y ⊆ M.E \ {e} → 2 ≤ X.ncard →
      2 ≤ Y.ncard → M.E \ X = insert e Y → M.rank + 2 ≤ M.rk X + M.rk (insert e Y) := by
    intro X Y hXE hYE hX2 hY2 hcompl; by_contra hlt
    have hY2' : 2 ≤ (M.E \ X).ncard := by
      rw [hcompl, ncard_insert_of_notMem (fun h ↦ (hYE h).2 rfl)
        (M.ground_finite.subset (hYE.trans sdiff_subset))]; omega
    exact (h3 X).2 ⟨by omega, hXE.trans sdiff_subset, hX2, hY2',
      by rw [tutteConn_def, hcompl]; omega⟩
  have hgeA := hge hAE hBE hA2 hB2 (Set.ext fun z ↦ by
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases hze : z = e <;> simp [hze, he, heA])
  have hgeB := hge hBE hAE hB2 hA2 (Set.ext fun z ↦ by
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases hze : z = e
    · subst hze; simp [he]
    · by_cases hzA : z ∈ A <;> simp [hze, hzA, fun h ↦ (hAE h).1])
  have := rk_insert_le_add_one (M := M) e A
  have := rk_insert_le_add_one (M := M) e ((M.E \ {e}) \ A)
  exact ⟨hAE, hBE, disjoint_sdiff_right, union_sdiff_cancel hAE, hA2, hB2, by omega, by omega,
    by omega⟩

private lemma contract_twoSep_props [M.Finite] (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    {e : α} (he : e ∈ M.E) {C : Set α} (D : Set α) (hC : (M ／ {e}).IsTutteSeparation 2 C)
    (hD : D = (M.E \ {e}) \ C) :
    C ⊆ M.E \ {e} ∧ D ⊆ M.E \ {e} ∧ Disjoint C D ∧ C ∪ D = M.E \ {e} ∧
      2 ≤ C.ncard ∧ 2 ≤ D.ncard ∧ M.rk C + M.rk D = M.rank + 2 ∧
      M.rk (insert e C) = M.rk C ∧ M.rk (insert e D) = M.rk D := by
  subst hD
  have hCd : (M✶ ＼ {e}).IsTutteSeparation 2 C := by
    rwa [← dual_contract, isTutteSeparation_dual_iff]
  obtain ⟨hCE, hDE, hdisj, hun, hC2, hD2, hsumD, heC', heD'⟩ :=
    delete_twoSep_props h3.dual (by simpa only [dual_ground] using h4)
      (by simpa only [dual_ground] using he) _ hCd (by rw [dual_ground])
  rw [dual_ground] at hCE hDE hun
  have heC : e ∉ C := fun h ↦ (hCE h).2 rfl
  have h1 := M.dual_rk_add_rank (hCE.trans sdiff_subset)
  have h2 := M.dual_rk_add_rank (hDE.trans sdiff_subset)
  have h3' := M.dual_rk_add_rank (insert_subset he (hCE.trans sdiff_subset))
  have h4' := M.dual_rk_add_rank (insert_subset he (hDE.trans sdiff_subset))
  have hcomplC : M.E \ C = insert e ((M.E \ {e}) \ C) := Set.ext fun z ↦ by
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases hze : z = e <;> simp [hze, he, heC]
  have hcomplD : M.E \ ((M.E \ {e}) \ C) = insert e C := Set.ext fun z ↦ by
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases hze : z = e
    · subst hze; simp [he]
    · by_cases hzC : z ∈ C <;> simp [hze, hzC, fun h ↦ (hCE h).1]
  have hcompl_eC : M.E \ insert e C = (M.E \ {e}) \ C := Set.ext fun z ↦ by
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; by_cases hze : z = e <;> simp [hze]
  have hcompl_eD : M.E \ insert e ((M.E \ {e}) \ C) = C := Set.ext fun z ↦ by
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases hze : z = e
    · subst hze; simp [heC]
    · by_cases hzC : z ∈ C <;> simp [hze, hzC, fun h ↦ (hCE h).1]
  have hc1 := ncard_insert_of_notMem (fun h ↦ (hCE h).2 rfl)
    (M.ground_finite.subset (hCE.trans sdiff_subset))
  have hc2 := ncard_insert_of_notMem (fun h ↦ (hDE h).2 rfl)
    (M.ground_finite.subset (hDE.trans sdiff_subset))
  have hc3 := ncard_union_eq hdisj (M.ground_finite.subset (hCE.trans sdiff_subset))
    (M.ground_finite.subset (hDE.trans sdiff_subset))
  have hc4 := ncard_sdiff_singleton_add_one he M.ground_finite
  have hrr := M.rank_add_dual_rank
  rw [hcomplC] at h1; rw [hcomplD] at h2; rw [hcompl_eC] at h3'; rw [hcompl_eD] at h4'
  rw [hun] at hc3
  exact ⟨hCE, hDE, hdisj, hun, hC2, hD2, by omega, by omega, by omega⟩

private lemma triad_of_delete_twoSep_ncard_two [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e : α} (he : e ∈ M.E) {A : Set α}
    (hA : (M ＼ {e}).IsTutteSeparation 2 A) (hA2 : A.ncard = 2) :
    M.IsCocircuit (insert e A) ∧ (insert e A).ncard = 3 ∧ e ∈ insert e A := by
  obtain ⟨hAE, _, _, _, _, _, hsum, _, _⟩ := delete_twoSep_props h3 h4 he _ hA rfl
  have hcard : (insert e A).ncard = 3 := by
    rw [ncard_insert_of_notMem (fun h ↦ (hAE h).2 rfl)
      (M.ground_finite.subset (hAE.trans sdiff_subset)), hA2]
  have hrkA : M.rk A = 2 := by
    rw [(indep_of_ncard_le_two h3 h4 (hAE.trans sdiff_subset) (by omega)).rk_eq_ncard, hA2]
  have hcompl : M.E \ insert e A = (M.E \ {e}) \ A := Set.ext fun z ↦ by
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; by_cases hze : z = e <;> simp [hze]
  exact ⟨isCocircuit_of_rk_compl_lt_rank_ncard_three h3 h4
    (insert_subset he (hAE.trans sdiff_subset)) hcard (by rw [hcompl]; omega), hcard,
    mem_insert e A⟩

private lemma triangle_of_contract_twoSep_ncard_two [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e : α} (he : e ∈ M.E) {C : Set α}
    (hC : (M ／ {e}).IsTutteSeparation 2 C) (hC2 : C.ncard = 2) :
    M.IsCircuit (insert e C) ∧ (insert e C).ncard = 3 ∧ e ∈ insert e C := by
  have hCd : (M✶ ＼ {e}).IsTutteSeparation 2 C := by
    rwa [← dual_contract, isTutteSeparation_dual_iff]
  simpa only [isCocircuit_def, dual_dual] using triad_of_delete_twoSep_ncard_two h3.dual
    (by simpa only [dual_ground] using h4) (by simpa only [dual_ground] using he) hCd hC2

private lemma ncard_inter_add_ncard_inter [M.Finite] {X P Q : Set α}
    (hXE : X ⊆ M.E) (hdisj : Disjoint P Q) (hsub : X ⊆ P ∪ Q) :
    (X ∩ P).ncard + (X ∩ Q).ncard = X.ncard := by
  rw [← ncard_union_eq (hdisj.mono inter_subset_right inter_subset_right)
    (M.ground_finite.subset (inter_subset_left.trans hXE))
    (M.ground_finite.subset (inter_subset_left.trans hXE)),
    ← inter_union_distrib_left, inter_eq_left.mpr hsub]

/-- **Weak Bixby's Lemma (Triangle-or-Triad)**: in a finite `3`-connected matroid `M` on at least
`4` elements, if neither `M ＼ {e}` nor `M ／ {e}` is `3`-connected for some `e ∈ M.E`, then `e`
belongs to a triangle (`3`-element circuit) or a triad (`3`-element cocircuit) of `M`. -/
theorem ThreeConnected.exists_triangle_or_triad_of_not_threeConnected [M.Finite]
    (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard) {e : α} (he : e ∈ M.E)
    (hdel : ¬ (M ＼ {e}).ThreeConnected) (hcon : ¬ (M ／ {e}).ThreeConnected) :
    (∃ T, M.IsCircuit T ∧ T.ncard = 3 ∧ e ∈ T) ∨
      (∃ D, M.IsCocircuit D ∧ D.ncard = 3 ∧ e ∈ D) := by
  obtain ⟨A, hA⟩ : ∃ A, (M ＼ {e}).IsTutteSeparation 2 A := by
    rw [threeConnected_iff] at hdel; push Not at hdel; obtain ⟨A, hA⟩ := hdel
    exact ⟨A, hA (connected_iff_forall_not_isTutteSeparation_one.mp
      (h3.connected_delete_singleton h4 he) A)⟩
  obtain ⟨C, hC⟩ : ∃ C, (M ／ {e}).IsTutteSeparation 2 C := by
    rw [threeConnected_iff] at hcon; push Not at hcon; obtain ⟨C, hC⟩ := hcon
    exact ⟨C, hC (connected_iff_forall_not_isTutteSeparation_one.mp
      (h3.connected_contract_singleton h4 he) C)⟩
  set B := (M.E \ {e}) \ A; set D := (M.E \ {e}) \ C
  obtain ⟨hAE, hBE, hAB_disj, hAB_un, hA2, hB2, hAB_sum, _, _⟩ :=
    delete_twoSep_props h3 h4 he B hA rfl
  obtain ⟨hCE, hDE, hCD_disj, hCD_un, hC2, hD2, hCD_sum, hclC, hclD⟩ :=
    contract_twoSep_props h3 h4 he D hC rfl
  have hpair : ∀ {C' D' : Set α}, C' ⊆ M.E \ {e} → D' ⊆ M.E \ {e} → Disjoint C' D' →
      C' ∪ D' = M.E \ {e} → M.rk C' + M.rk D' = M.rank + 2 →
      M.rk (insert e C') = M.rk C' → M.rk (insert e D') = M.rk D' →
      (A ∩ C').ncard ≤ 1 ∨ (B ∩ D').ncard ≤ 1 := by
    intro C' D' hC'E hD'E hdisj' hun' hsum' hclC' hclD'
    by_contra hboth; push Not at hboth
    have hAC2 : 2 ≤ (A ∩ C').ncard := by omega
    have hBD2 : 2 ≤ (B ∩ D').ncard := by omega
    have hcompl : ∀ {P Q R S : Set α}, P ⊆ M.E \ {e} → Q ⊆ M.E \ {e} →
        R ⊆ M.E \ {e} → S ⊆ M.E \ {e} → Disjoint P Q → Disjoint R S →
        P ∪ Q = M.E \ {e} → R ∪ S = M.E \ {e} → M.E \ (P ∩ R) = insert e (Q ∪ S) := by
      intro P Q R S hP hQ hR hS hd1 hd2 hu1 hu2
      ext z; simp only [mem_sdiff, mem_inter_iff, mem_insert_iff, mem_union]
      by_cases hze : z = e
      · subst hze
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨he, fun ⟨hp, _⟩ ↦ (hP hp).2 rfl⟩⟩
      · refine ⟨fun ⟨hzE, hnot⟩ ↦ Or.inr ?_, fun h ↦ ?_⟩
        · rcases (hu1.symm ▸ ⟨hzE, hze⟩ : z ∈ P ∪ Q) with hp | hq
          · refine Or.inr ?_
            exact (hu2.symm ▸ ⟨hzE, hze⟩ : z ∈ R ∪ S).resolve_left fun hr ↦ hnot ⟨hp, hr⟩
          · exact Or.inl hq
        · rcases h with rfl | hq | hs
          · exact (hze rfl).elim
          · exact ⟨(hQ hq).1, fun ⟨hp, _⟩ ↦ disjoint_left.mp hd1 hp hq⟩
          · exact ⟨(hS hs).1, fun ⟨_, hr⟩ ↦ disjoint_left.mp hd2 hr hs⟩
    have hge_int : ∀ {P Q R S : Set α}, P ⊆ M.E \ {e} → Q ⊆ M.E \ {e} → Disjoint P Q →
        2 ≤ (P ∩ R).ncard → 2 ≤ (Q ∩ S).ncard →
        M.rank + 2 ≤ M.rk (P ∩ R) + M.rk (M.E \ (P ∩ R)) := by
      intro P Q R S hP hQ hd h1 h2; by_contra hlt
      have hc2 : 2 ≤ (M.E \ (P ∩ R)).ncard := h2.trans (ncard_le_ncard
        (fun z hz ↦ ⟨(hQ hz.1).1, fun h ↦ disjoint_left.mp hd h.1 hz.1⟩)
        M.ground_finite.sdiff)
      exact (h3 (P ∩ R)).2 ⟨by omega, inter_subset_left.trans (hP.trans sdiff_subset), h1, hc2,
        by rw [tutteConn_def]; omega⟩
    have hAC_ge := hge_int hAE hBE hAB_disj hAC2 hBD2
    have hBD_ge := hge_int hBE hAE hAB_disj.symm hBD2 hAC2
    have hsub1 := M.rk_submod A C'; have hsub2 := M.rk_submod B D'
    rw [hcompl hAE hBE hC'E hD'E hAB_disj hdisj' hAB_un hun',
      rk_insert_eq_of_rk_insert_subset (M := M) (S := B ∪ D') subset_union_right
        (fun h ↦ h.elim (fun h1 ↦ (hBE h1).2 rfl) (fun h2 ↦ (hD'E h2).2 rfl)) hclD'] at hAC_ge
    rw [hcompl hBE hAE hD'E hC'E hAB_disj.symm hdisj'.symm (union_comm A B ▸ hAB_un)
      (union_comm C' D' ▸ hun'), rk_insert_eq_of_rk_insert_subset (M := M) (S := A ∪ C')
        subset_union_right
        (fun h ↦ h.elim (fun h1 ↦ (hAE h1).2 rfl) (fun h2 ↦ (hC'E h2).2 rfl)) hclC'] at hBD_ge
    omega
  have hp1 := hpair hCE hDE hCD_disj hCD_un hCD_sum hclC hclD
  have hp2 := hpair hDE hCE hCD_disj.symm (union_comm C D ▸ hCD_un)
    (add_comm (M.rk C) (M.rk D) ▸ hCD_sum) hclD hclC
  have hpartA := ncard_inter_add_ncard_inter (hAE.trans sdiff_subset) hCD_disj
    (hAE.trans hCD_un.symm.subset)
  have hpartB := ncard_inter_add_ncard_inter (hBE.trans sdiff_subset) hCD_disj
    (hBE.trans hCD_un.symm.subset)
  have hpartC : (A ∩ C).ncard + (B ∩ C).ncard = C.ncard := by
    simpa only [inter_comm] using
      ncard_inter_add_ncard_inter (hCE.trans sdiff_subset) hAB_disj (hCE.trans hAB_un.symm.subset)
  have hpartD : (A ∩ D).ncard + (B ∩ D).ncard = D.ncard := by
    simpa only [inter_comm] using
      ncard_inter_add_ncard_inter (hDE.trans sdiff_subset) hAB_disj (hDE.trans hAB_un.symm.subset)
  rcases hp1 with hAC | hBD <;> rcases hp2 with hAD | hBC
  · exact Or.inr ⟨insert e A, triad_of_delete_twoSep_ncard_two h3 h4 he hA (by omega)⟩
  · exact Or.inl ⟨insert e C, triangle_of_contract_twoSep_ncard_two h3 h4 he hC (by omega)⟩
  · exact Or.inl ⟨insert e D, triangle_of_contract_twoSep_ncard_two h3 h4 he
      (by simpa only [contract_ground] using hC.compl) (by omega)⟩
  · exact Or.inr ⟨insert e B, triad_of_delete_twoSep_ncard_two h3 h4 he
      (by simpa only [delete_ground] using hA.compl) (by omega)⟩

end WeakBixby

/-! ### 4. Tutte's Triangle Lemma and Dual Triad Lemma -/

section TutteTriangleLemma

variable {α : Type*} {M : Matroid α}

private lemma rk_insert_eq_of_isCircuit_triple [M.Finite] {a b c : α} {S : Set α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hT : M.IsCircuit {a, b, c})
    (hb : b ∈ S) (hc : c ∈ S) : M.rk (insert a S) = M.rk S := by
  by_cases ha : a ∈ S
  · rw [insert_eq_of_mem ha]
  · have hsub := M.rk_submod S {a, b, c}
    have hun : S ∪ {a, b, c} = insert a S := by
      ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun h ↦ h.elim Or.inr (fun h' ↦ ?_),
        fun h ↦ h.elim (fun hz ↦ Or.inr (Or.inl hz)) Or.inl⟩
      rcases h' with rfl | rfl | rfl <;> simp [hb, hc]
    have hint : S ∩ {a, b, c} = {b, c} := Set.ext fun z ↦
      ⟨fun ⟨hzS, h⟩ ↦ h.elim (fun hza ↦ (ha (hza ▸ hzS)).elim) id,
        fun h ↦ ⟨h.elim (fun hzb ↦ hzb ▸ hb) (fun hzc ↦ hzc ▸ hc), Or.inr h⟩⟩
    have hcardT : ({a, b, c} : Set α).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [hab, hac]), ncard_pair hbc]
    have hrkT : M.rk {a, b, c} = 2 := by have := isCircuit_rk_add_one hT; omega
    have hdiff : ({a, b, c} : Set α) \ {a} = {b, c} := Set.ext fun z ↦
      ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦
        ⟨Or.inr h, h.elim (fun h1 ↦ h1 ▸ hab.symm) (fun h2 ↦ h2 ▸ hac.symm)⟩⟩
    have hrk_bc : M.rk {b, c} = 2 := by
      rw [(hdiff ▸ hT.sdiff_singleton_indep (mem_insert a _) : M.Indep {b, c}).rk_eq_ncard,
        ncard_pair hbc]
    rw [hun, hint, hrkT, hrk_bc] at hsub; have := M.rk_mono (subset_insert a S); omega

private lemma delete_twoSep_separates_triangle [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e f g : α} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hT : M.IsCircuit {e, f, g}) {A : Set α} (hA : (M ＼ {e}).IsTutteSeparation 2 A) :
    (f ∈ A ∧ g ∉ A) ∨ (g ∈ A ∧ f ∉ A) := by
  have he : e ∈ M.E := hT.subset_ground (by simp)
  obtain ⟨_, _, _, _, _, _, _, heA, heB⟩ := delete_twoSep_props h3 h4 he _ hA rfl
  by_cases hfA : f ∈ A <;> by_cases hgA : g ∈ A
  · exfalso; have := rk_insert_eq_of_isCircuit_triple hef heg hfg hT hfA hgA; omega
  · exact Or.inl ⟨hfA, hgA⟩
  · exact Or.inr ⟨hgA, hfA⟩
  · exfalso
    have hfB : f ∈ (M.E \ {e}) \ A := ⟨⟨hT.subset_ground (by simp), hef.symm⟩, hfA⟩
    have hgB : g ∈ (M.E \ {e}) \ A := ⟨⟨hT.subset_ground (by simp), heg.symm⟩, hgA⟩
    have := rk_insert_eq_of_isCircuit_triple hef heg hfg hT hfB hgB; omega

private lemma exists_delete_twoSep_split [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e f g : α} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hT : M.IsCircuit {e, f, g}) (hdel : ¬ (M ＼ {e}).ThreeConnected) :
    ∃ A, (M ＼ {e}).IsTutteSeparation 2 A ∧ f ∈ A ∧ g ∉ A := by
  have he : e ∈ M.E := hT.subset_ground (by simp)
  have hconn := h3.connected_delete_singleton h4 he
  rw [threeConnected_iff] at hdel; push Not at hdel; obtain ⟨A, hA⟩ := hdel
  have hA2 := hA (connected_iff_forall_not_isTutteSeparation_one.mp hconn A)
  rcases delete_twoSep_separates_triangle h3 h4 hef heg hfg hT hA2 with h | ⟨hgA, hfA⟩
  · exact ⟨A, hA2, h⟩
  · exact ⟨(M ＼ {e}).E \ A, hA2.compl,
      by rw [delete_ground]; exact ⟨⟨hT.subset_ground (by simp), hef.symm⟩, hfA⟩,
      fun h ↦ h.2 hgA⟩

private lemma exists_triad_of_twoSep_ncard_two [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e f g : α} (he : e ∈ M.E) {A : Set α}
    (hA : (M ＼ {e}).IsTutteSeparation 2 A) (hfA : f ∈ A) (hgA : g ∉ A) (hA2 : A.ncard = 2) :
    ∃ x ∈ M.E, (x ≠ e ∧ x ≠ f ∧ x ≠ g) ∧ M.IsCocircuit {e, f, x} := by
  have hAE : A ⊆ M.E \ {e} := by simpa only [delete_ground] using hA.subset_ground
  obtain ⟨x, hxEq⟩ := ncard_eq_one.mp (by
    have := ncard_sdiff_singleton_add_one hfA (M.ground_finite.subset (hAE.trans sdiff_subset))
    omega : (A \ {f}).ncard = 1)
  have hxmem : x ∈ A \ {f} := hxEq ▸ mem_singleton x
  have hAeq : A = {f, x} := Set.ext fun z ↦
    ⟨fun hzA ↦ by
      by_cases hzf : z = f
      · exact Or.inl hzf
      · exact Or.inr (mem_singleton_iff.mp (hxEq ▸ ⟨hzA, hzf⟩)),
      fun h ↦ h.elim (fun h' ↦ h' ▸ hfA) (fun h' ↦ h' ▸ hxmem.1)⟩
  have htriad := (triad_of_delete_twoSep_ncard_two h3 h4 he hA hA2).1
  rw [hAeq] at htriad
  exact ⟨x, (hAE hxmem.1).1, ⟨(hAE hxmem.1).2, hxmem.2, fun h ↦ hgA (h ▸ hxmem.1)⟩,
    htriad⟩

private lemma ncard_eq_two_of_twoSep_inter_empty [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e f g : α} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hT : M.IsCircuit {e, f, g}) {A C : Set α}
    (hA : (M ＼ {e}).IsTutteSeparation 2 A) (hfA : f ∈ A) (hgA : g ∉ A)
    (hC : (M ＼ {f}).IsTutteSeparation 2 C) (hAD : A ∩ ((M.E \ {f}) \ C) = ∅) :
    A.ncard = 2 := by
  have he : e ∈ M.E := hT.subset_ground (by simp)
  have hf : f ∈ M.E := hT.subset_ground (by simp)
  have hT_feg : M.IsCircuit {f, e, g} := by convert hT using 1; ext z; simp [or_left_comm]
  set B := (M.E \ {e}) \ A; set D := (M.E \ {f}) \ C
  obtain ⟨hAE, _, _, _, hA2, hB2, hAB_sum, _, hAB_eB⟩ := delete_twoSep_props h3 h4 he B hA rfl
  obtain ⟨hCE, _, _, hCD_un, _, _, _, hCD_fC, _⟩ := delete_twoSep_props h3 h4 hf D hC rfl
  have heA : e ∉ A := fun h ↦ (hAE h).2 rfl
  have hsubC : A \ {f} ⊆ C := fun z ⟨hzA, hzf⟩ ↦
    (hCD_un.symm ▸ ⟨(hAE hzA).1, hzf⟩ : z ∈ C ∪ D).resolve_right fun hzD ↦
      Set.notMem_empty z (hAD ▸ ⟨hzA, hzD⟩)
  have hCA_int : C ∩ A = A \ {f} := Set.ext fun z ↦
    ⟨fun ⟨hzC, hzA⟩ ↦ ⟨hzA, fun hzf ↦ (hCE (hzf ▸ hzC)).2 rfl⟩,
      fun hz ↦ ⟨hsubC hz, hz.1⟩⟩
  have hCA_un : C ∪ A = insert f C := Set.ext fun z ↦
    ⟨fun h ↦ h.elim Or.inr (fun hzA ↦ by
      by_cases hzf : z = f
      · exact Or.inl hzf
      · exact Or.inr (hsubC ⟨hzA, hzf⟩)),
      fun h ↦ h.elim (fun hzf ↦ Or.inr (hzf ▸ hfA)) Or.inl⟩
  have hrk_drop : M.rk (A \ {f}) + 1 ≤ M.rk A := by
    have hsub := M.rk_submod C A; rw [hCA_int, hCA_un, hCD_fC] at hsub; omega
  have hcompl : M.E \ (A \ {f}) = insert f (insert e B) := Set.ext fun z ↦ by
    simp only [B, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases hzf : z = f
    · subst hzf; simp [hf]
    · by_cases hze : z = e <;> simp [hzf, hze, he, heA]
  have hrk_compl : M.rk (M.E \ (A \ {f})) = M.rk B + 1 := by
    rw [hcompl, rk_insert_eq_of_isCircuit_triple hef.symm hfg heg hT_feg
      (mem_insert e B)
      (mem_insert_of_mem e ⟨⟨hT.subset_ground (by simp), heg.symm⟩, hgA⟩), hAB_eB]
  have hc2 : 2 ≤ (M.E \ (A \ {f})).ncard := hB2.trans (ncard_le_ncard
    (by rw [hcompl]; exact (subset_insert e B).trans (subset_insert f _)) M.ground_finite.sdiff)
  have hlt2 : (A \ {f}).ncard < 2 := by
    by_contra hge2
    exact (h3 (A \ {f})).2 ⟨by omega, sdiff_subset.trans (hAE.trans sdiff_subset), by omega, hc2,
      by rw [tutteConn_def, hrk_compl]; omega⟩
  have := ncard_sdiff_singleton_add_one hfA (M.ground_finite.subset (hAE.trans sdiff_subset)); omega

/-- **Tutte's Triangle Lemma**: in a finite `3`-connected matroid `M` on at least `4` elements,
if `{e, f, g}` is a triangle and neither `M ＼ {e}` nor `M ＼ {f}` is `3`-connected, then there
exists `x ∈ M.E \ {e, f, g}` such that `{e, f, x}` or `{e, g, x}` is a triad of `M`. -/
theorem ThreeConnected.exists_triad_of_triangle [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e f g : α} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hT : M.IsCircuit {e, f, g})
    (hdel_e : ¬ (M ＼ {e}).ThreeConnected) (hdel_f : ¬ (M ＼ {f}).ThreeConnected) :
    ∃ x ∈ M.E, (x ≠ e ∧ x ≠ f ∧ x ≠ g) ∧
      (M.IsCocircuit {e, f, x} ∨ M.IsCocircuit {e, g, x}) := by
  classical
  have he : e ∈ M.E := hT.subset_ground (by simp)
  have hf : f ∈ M.E := hT.subset_ground (by simp)
  have hg : g ∈ M.E := hT.subset_ground (by simp)
  have hT_feg : M.IsCircuit {f, e, g} := by convert hT using 1; ext z; simp [or_left_comm]
  have hexA : ∃ n, ∃ A, (M ＼ {e}).IsTutteSeparation 2 A ∧ f ∈ A ∧ g ∉ A ∧
      ((M.E \ {e}) \ A).ncard = n := by
    obtain ⟨A, hA, hfA, hgA⟩ := exists_delete_twoSep_split h3 h4 hef heg hfg hT hdel_e
    exact ⟨_, A, hA, hfA, hgA, rfl⟩
  obtain ⟨A, hA, hfA, hgA, hBcard⟩ := Nat.find_spec hexA
  have hBmin : ∀ A', (M ＼ {e}).IsTutteSeparation 2 A' → f ∈ A' → g ∉ A' →
      ((M.E \ {e}) \ A).ncard ≤ ((M.E \ {e}) \ A').ncard := fun A' hA' hf' hg' ↦
    hBcard ▸ Nat.find_min' hexA ⟨A', hA', hf', hg', rfl⟩
  have hexC : ∃ n, ∃ C, (M ＼ {f}).IsTutteSeparation 2 C ∧ e ∈ C ∧ g ∉ C ∧
      C.ncard = n := by
    obtain ⟨C, hC, heC, hgC⟩ :=
      exists_delete_twoSep_split h3 h4 hef.symm hfg heg hT_feg hdel_f
    exact ⟨_, C, hC, heC, hgC, rfl⟩
  obtain ⟨C, hC, heC, hgC, hCcard⟩ := Nat.find_spec hexC
  have hCmin : ∀ C', (M ＼ {f}).IsTutteSeparation 2 C' → e ∈ C' → g ∉ C' →
      C.ncard ≤ C'.ncard := fun C' hC' he' hg' ↦
    hCcard ▸ Nat.find_min' hexC ⟨C', hC', he', hg', rfl⟩
  set B := (M.E \ {e}) \ A; set D := (M.E \ {f}) \ C
  obtain ⟨hAE, hBE, hAB_disj, hAB_un, hA2, hB2, hAB_sum, _, _⟩ :=
    delete_twoSep_props h3 h4 he B hA rfl
  obtain ⟨hCE, hDE, hCD_disj, hCD_un, hC2, hD2, hCD_sum, _, _⟩ :=
    delete_twoSep_props h3 h4 hf D hC rfl
  have hgB : g ∈ B := ⟨⟨hg, heg.symm⟩, hgA⟩
  have hgD : g ∈ D := ⟨⟨hg, hfg.symm⟩, hgC⟩
  have heA : e ∉ A := fun h ↦ (hAE h).2 rfl; have heB : e ∉ B := fun h ↦ (hBE h).2 rfl
  have hfC : f ∉ C := fun h ↦ (hCE h).2 rfl; have hfD : f ∉ D := fun h ↦ (hDE h).2 rfl
  have hwinC : C.ncard = 2 →
      ∃ x ∈ M.E, (x ≠ e ∧ x ≠ f ∧ x ≠ g) ∧
        (M.IsCocircuit {e, f, x} ∨ M.IsCocircuit {e, g, x}) :=
    fun hCeq ↦ by
      obtain ⟨x, hxE, hne, htri⟩ := exists_triad_of_twoSep_ncard_two h3 h4 hf hC heC hgC hCeq
      exact ⟨x, hxE, ⟨hne.2.1, hne.1, hne.2.2⟩,
        Or.inl (by convert htri using 1; ext z; simp [or_left_comm])⟩
  by_cases hAD : A ∩ D = ∅
  · obtain ⟨x, hxE, hne, htri⟩ := exists_triad_of_twoSep_ncard_two h3 h4 he hA hfA hgA
      (ncard_eq_two_of_twoSep_inter_empty h3 h4 hef heg hfg hT hA hfA hgA hC hAD)
    exact ⟨x, hxE, hne, Or.inl htri⟩
  by_cases hBC : B ∩ C = ∅
  · exact hwinC (ncard_eq_two_of_twoSep_inter_empty h3 h4 hef.symm hfg heg hT_feg hC heC hgC hA
      (by rwa [inter_comm]))
  have hcompl_pair : ∀ {u v : α} {P Q R S : Set α}, u ∈ M.E → v ∈ M.E →
      P ⊆ M.E \ {u} → Q ⊆ M.E \ {u} → R ⊆ M.E \ {v} → S ⊆ M.E \ {v} →
      Disjoint P Q → Disjoint R S → P ∪ Q = M.E \ {u} → R ∪ S = M.E \ {v} → u ∈ R →
      M.E \ (P ∩ S) = insert v (Q ∪ R) := by
    intro u v P Q R S hu hv hP hQ hR hS hd1 hd2 hu1 hu2 huR
    ext z; simp only [mem_sdiff, mem_inter_iff, mem_insert_iff, mem_union]
    by_cases hzv : z = v
    · subst hzv
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hv, fun ⟨_, h2⟩ ↦ (hS h2).2 rfl⟩⟩
    · by_cases hzu : z = u
      · subst hzu
        exact ⟨fun _ ↦ Or.inr (Or.inr huR),
          fun _ ↦ ⟨hu, fun ⟨h1, _⟩ ↦ (hP h1).2 rfl⟩⟩
      · refine ⟨fun ⟨hzE, hnot⟩ ↦ Or.inr ?_, fun h ↦ ?_⟩
        · rcases (hu1.symm ▸ ⟨hzE, hzu⟩ : z ∈ P ∪ Q) with hzP | hzQ
          · refine Or.inr ?_
            exact (hu2.symm ▸ ⟨hzE, hzv⟩ : z ∈ R ∪ S).resolve_right fun hzS ↦ hnot ⟨hzP, hzS⟩
          · exact Or.inl hzQ
        · rcases h with rfl | hzQ | hzR
          · exact (hzv rfl).elim
          · exact ⟨(hQ hzQ).1, fun ⟨hzP, _⟩ ↦ disjoint_left.mp hd1 hzP hzQ⟩
          · exact ⟨(hR hzR).1, fun ⟨_, hzS⟩ ↦ disjoint_left.mp hd2 hzR hzS⟩
  have hcomplAD : M.E \ (A ∩ D) = insert f (B ∪ C) :=
    hcompl_pair he hf hAE hBE hCE hDE hAB_disj hCD_disj hAB_un hCD_un heC
  have hcomplBC : M.E \ (B ∩ C) = insert e (A ∪ D) := by
    rw [inter_comm, union_comm A D]
    exact hcompl_pair hf he hCE hDE hAE hBE hCD_disj hAB_disj hCD_un hAB_un hfA
  have htc_sum : M.tutteConn (A ∩ D) + M.tutteConn (B ∩ C) ≤ 2 := by
    have := M.rk_submod A D; have := M.rk_submod B C
    have hr1 := M.tutteConn_add_rank (A ∩ D); have hr2 := M.tutteConn_add_rank (B ∩ C)
    rw [hcomplAD,
      rk_insert_eq_of_isCircuit_triple hef.symm hfg heg hT_feg (Or.inr heC) (Or.inl hgB)] at hr1
    rw [hcomplBC,
      rk_insert_eq_of_isCircuit_triple hef heg hfg hT (Or.inl hfA) (Or.inr hgD)] at hr2
    omega
  have hAD_pos : 1 ≤ M.tutteConn (A ∩ D) := by
    by_contra h0
    have hsep : M.IsSeparator (A ∩ D) := isSeparator_iff_tutteConn_eq_zero.mpr
      ⟨inter_subset_left.trans (hAE.trans sdiff_subset), by omega⟩
    have _ : M.Connected := h3.connected
    exact hsep.eq_empty_or_eq_ground.elim hAD fun hEq ↦ heA ((hEq ▸ he : e ∈ A ∩ D).1)
  have hBC_card1 : (B ∩ C).ncard = 1 := by
    have hpos : 1 ≤ (B ∩ C).ncard := Nat.one_le_iff_ne_zero.mpr ((ncard_pos
      (M.ground_finite.subset (inter_subset_left.trans (hBE.trans sdiff_subset)))).mpr
      (ne_empty_iff_nonempty.mp hBC)).ne'
    have hsub_ef : {e, f} ⊆ M.E \ (B ∩ C) := by
      rw [hcomplBC]; exact insert_subset (mem_insert e _)
        (singleton_subset_iff.mpr (mem_insert_of_mem e (Or.inl hfA)))
    have hcompl2 : 2 ≤ (M.E \ (B ∩ C)).ncard := by
      rw [← ncard_pair hef]; exact ncard_le_ncard hsub_ef M.ground_finite.sdiff
    have hlt2 : (B ∩ C).ncard < 2 := by
      by_contra hge2
      exact (h3 (B ∩ C)).2 ⟨by omega, inter_subset_left.trans (hBE.trans sdiff_subset),
        by omega, hcompl2, by omega⟩
    omega
  obtain ⟨y, hyEq⟩ := ncard_eq_one.mp hBC_card1
  have hyBC : y ∈ B ∩ C := hyEq ▸ mem_singleton y
  have hyB : y ∈ B := hyBC.1; have hyC : y ∈ C := hyBC.2
  have hye : y ≠ e := (hBE hyB).2; have hyf : y ≠ f := (hCE hyC).2
  have hyg : y ≠ g := fun h ↦ hgC (h ▸ hyC)
  have hyD : y ∉ D := fun h ↦ disjoint_left.mp hCD_disj hyC h
  have hYD : B \ {y} ⊆ D := fun z ⟨hzB, hzy⟩ ↦
    (hCD_un.symm ▸ ⟨(hBE hzB).1, fun h ↦ disjoint_left.mp hAB_disj hfA (h ▸ hzB)⟩ :
      z ∈ C ∪ D).resolve_left fun hzC ↦ hzy (mem_singleton_iff.mp (hyEq ▸ ⟨hzB, hzC⟩))
  by_cases hcl : M.rk (insert y D) = M.rk D
  · have hcardC' :=
      ncard_sdiff_singleton_add_one hyC (M.ground_finite.subset (hCE.trans sdiff_subset))
    by_cases hC'2 : 2 ≤ (C \ {y}).ncard
    · exfalso
      have hC'compl : (M ＼ {f}).E \ (C \ {y}) = insert y D := by
        rw [delete_ground]; ext z; simp only [D, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        by_cases hzy : z = y <;> simp [hzy, hyC, (hCE hyC).1, hyf]
      have hD'2 : 2 ≤ ((M ＼ {f}).E \ (C \ {y})).ncard := by
        rw [hC'compl]; exact hD2.trans (ncard_le_ncard (subset_insert y D)
          (M.ground_finite.subset (insert_subset (hCE hyC).1 (hDE.trans sdiff_subset))))
      have htc' : (M ＼ {f}).tutteConn (C \ {y}) ≤ 1 := by
        have hf_not1 : f ∉ C \ {y} := fun h ↦ hfC h.1
        have hf_not2 : f ∉ insert y D := fun h ↦ h.elim (fun h' ↦ hyf h'.symm) hfD
        rw [tutteConn_def, hC'compl, delete_rk_eq, delete_rk_eq,
          sdiff_singleton_eq_self hf_not1, sdiff_singleton_eq_self hf_not2,
          deleteElem_rank_eq_of_not_isColoop (h3.not_isColoop h4), hcl]
        have := M.rk_mono (sdiff_subset (s := C) (t := {y})); omega
      have := hCmin (C \ {y}) ⟨by omega, by rw [delete_ground]; exact sdiff_subset.trans hCE,
        hC'2, hD'2, htc'⟩ ⟨heC, hye.symm⟩ (fun h ↦ hgC h.1); omega
    · exact hwinC (by omega)
  · have hDB_int : D ∩ B = B \ {y} := Set.ext fun z ↦
      ⟨fun ⟨hzD, hzB⟩ ↦ ⟨hzB, fun hzy ↦ hyD (hzy ▸ hzD)⟩,
        fun hz ↦ ⟨hYD hz, hz.1⟩⟩
    have hDB_un : D ∪ B = insert y D := Set.ext fun z ↦
      ⟨fun h ↦ h.elim Or.inr (fun hzB ↦ by
        by_cases hzy : z = y
        · exact Or.inl hzy
        · exact Or.inr (hYD ⟨hzB, hzy⟩)),
        fun h ↦ h.elim (fun hzy ↦ Or.inr (hzy ▸ hyB)) Or.inl⟩
    have hrkY : M.rk (B \ {y}) + 1 ≤ M.rk B := by
      have hsub := M.rk_submod D B; rw [hDB_int, hDB_un] at hsub
      have := M.rk_mono (subset_insert y D); omega
    have hcardY :=
      ncard_sdiff_singleton_add_one hyB (M.ground_finite.subset (hBE.trans sdiff_subset))
    by_cases hY2 : 2 ≤ (B \ {y}).ncard
    · exfalso
      have hA'compl : (M.E \ {e}) \ insert y A = B \ {y} := by
        ext z; simp only [B, mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
      have hA'2 : 2 ≤ (insert y A).ncard := hA2.trans (ncard_le_ncard (subset_insert y A)
        (M.ground_finite.subset (insert_subset (hBE hyB).1 (hAE.trans sdiff_subset))))
      have htc' : (M ＼ {e}).tutteConn (insert y A) ≤ 1 := by
        have he_not1 : e ∉ insert y A := fun h ↦ h.elim (fun h' ↦ hye h'.symm) heA
        have he_not2 : e ∉ B \ {y} := fun h ↦ heB h.1
        rw [tutteConn_def, delete_ground, hA'compl, delete_rk_eq, delete_rk_eq,
          sdiff_singleton_eq_self he_not1, sdiff_singleton_eq_self he_not2,
          deleteElem_rank_eq_of_not_isColoop (h3.not_isColoop h4)]
        have := rk_insert_le_add_one (M := M) y A; omega
      have hmin := hBmin (insert y A)
        ⟨by omega, by rw [delete_ground]; exact insert_subset (hBE hyB) hAE, hA'2,
          by rw [delete_ground, hA'compl]; exact hY2, htc'⟩
        (mem_insert_of_mem y hfA) (fun h ↦ h.elim (fun h' ↦ hyg h'.symm) hgA)
      rw [hA'compl] at hmin; omega
    · obtain ⟨x, hxE, hne, htri⟩ := exists_triad_of_twoSep_ncard_two h3 h4 he
        (by simpa only [delete_ground] using hA.compl) hgB
        (fun h ↦ disjoint_left.mp hAB_disj hfA h) (by omega)
      exact ⟨x, hxE, ⟨hne.1, hne.2.2, hne.2.1⟩, Or.inr htri⟩

/-- **Tutte's Triad Lemma** (dual of Tutte's Triangle Lemma): in a finite `3`-connected matroid
`M` on at least `4` elements, if `{e, f, g}` is a triad and neither `M ／ {e}` nor `M ／ {f}` is
`3`-connected, then there exists `x ∈ M.E \ {e, f, g}` such that `{e, f, x}` or `{e, g, x}` is
a triangle of `M`. -/
theorem ThreeConnected.exists_triangle_of_triad [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {e f g : α} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hD : M.IsCocircuit {e, f, g})
    (hcon_e : ¬ (M ／ {e}).ThreeConnected) (hcon_f : ¬ (M ／ {f}).ThreeConnected) :
    ∃ x ∈ M.E, (x ≠ e ∧ x ≠ f ∧ x ≠ g) ∧
      (M.IsCircuit {e, f, x} ∨ M.IsCircuit {e, g, x}) := by
  have hdel_e : ¬ (M✶ ＼ {e}).ThreeConnected := fun h ↦ by
    rw [← dual_contract, threeConnected_dual_iff] at h; exact hcon_e h
  have hdel_f : ¬ (M✶ ＼ {f}).ThreeConnected := fun h ↦ by
    rw [← dual_contract, threeConnected_dual_iff] at h; exact hcon_f h
  simpa only [dual_ground, isCocircuit_def, dual_dual] using
    h3.dual.exists_triad_of_triangle (by simpa only [dual_ground] using h4) hef heg hfg hD
      hdel_e hdel_f

end TutteTriangleLemma

/-! ### 5. Binary Cycle-Space Recognition and Wheel Graphs -/

section SmallBinaryAndWheels

variable {α : Type*}

private lemma linearIndependent_indicators {E : Set α} {k : ℕ}
    (C : Fin k → Set α) (r : Fin k → α) (hrE : ∀ j, r j ∈ E)
    (hdiag : ∀ i j, r j ∈ C i ↔ i = j) :
    LinearIndependent (ZMod 2)
      (fun i (e : E) ↦ by classical exact if (e : α) ∈ C i then (1 : ZMod 2) else 0) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval := congr_fun hc ⟨r j, hrE j⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hsum : (∑ i : Fin k, c i * if r j ∈ C i then (1 : ZMod 2) else 0) = c j := by
    rw [Finset.sum_eq_single j]
    · simp [(hdiag j j).mpr rfl]
    · intro i _ hij; simp [(hdiag i j).not.mpr hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hsum] at hval; exact hval

/-- In a finite binary matroid, `k` circuits inside `S ⊆ M.E` with diagonal distinguishing
elements imply `M.rk S + k ≤ S.ncard`. -/
theorem rk_add_le_of_independent_circuits {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) {S : Set α} (hSE : S ⊆ M.E) {k : ℕ}
    (C : Fin k → Set α) (r : Fin k → α)
    (hC : ∀ i, M.IsCircuit (C i)) (hCS : ∀ i, C i ⊆ S)
    (hdiag : ∀ i j, r j ∈ C i ↔ i = j) :
    M.rk S + k ≤ S.ncard := by
  classical
  have _ : Finite M.E := M.ground_finite.to_subtype
  let v : Fin k → (M.E → ZMod 2) := fun i e ↦ if (e : α) ∈ C i then 1 else 0
  have hv_mem : ∀ i, v i ∈ M.binaryCycleSpace ⊓ supportSubmodule M.E S := fun i ↦
    ⟨indicator_mem_binaryCycleSpace hbin (hC i),
      mem_supportSubmodule.mpr fun e he ↦ hCS i (by by_contra h; exact he (by simp [v, h]))⟩
  let u : Fin k → ↥(M.binaryCycleSpace ⊓ supportSubmodule M.E S) :=
    fun i ↦ ⟨v i, hv_mem i⟩
  have hli_v : LinearIndependent (ZMod 2) v :=
    linearIndependent_indicators C r (fun j ↦ hSE (hCS j ((hdiag j j).mpr rfl))) hdiag
  have hli_u : LinearIndependent (ZMod 2) u := by
    rw [Fintype.linearIndependent_iff] at hli_v ⊢
    intro c hc; exact hli_v c (by simpa [u, Subtype.ext_iff] using congr_arg Subtype.val hc)
  have hle : k ≤ Module.finrank (ZMod 2) ↥(M.binaryCycleSpace ⊓ supportSubmodule M.E S) := by
    simpa only [Fintype.card_fin] using hli_u.fintype_card_le_finrank
  have hrk := ofBinaryCycleSpace_rk_add_finrank (E := M.E) M.binaryCycleSpace hSE
  rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin] at hrk; omega

private lemma eq_of_isBinary_of_independent_circuits {M₁ M₂ : Matroid α}
    [M₁.Finite] [M₂.Finite] (hbin₁ : M₁.IsBinary) (hbin₂ : M₂.IsBinary)
    (hE : M₁.E = M₂.E) {k : ℕ} (C : Fin k → Set α) (r : Fin k → α)
    (hC₁ : ∀ i, M₁.IsCircuit (C i)) (hC₂ : ∀ i, M₂.IsCircuit (C i))
    (hdiag : ∀ i j, r j ∈ C i ↔ i = j)
    (hcard₁ : M₁.E.ncard ≤ M₁.rank + k) (hcard₂ : M₂.E.ncard ≤ M₂.rank + k) :
    M₁ = M₂ := by
  classical
  have hind_char : ∀ {M : Matroid α} [M.Finite], M.IsBinary → (∀ i, M.IsCircuit (C i)) →
      M.E.ncard ≤ M.rank + k → ∀ {I : Set α}, I ⊆ M.E →
      (M.Indep I ↔ ∀ c : Fin k → ZMod 2,
        (∀ a ∈ M.E, (∑ i : Fin k, if a ∈ C i then c i else (0 : ZMod 2)) ≠ 0 →
          a ∈ I) → c = 0) := by
    intro M _ hbin hC hcard I hIE
    have _ : Finite M.E := M.ground_finite.to_subtype
    let v : Fin k → (M.E → ZMod 2) := fun i e ↦ if (e : α) ∈ C i then 1 else 0
    have hle : Submodule.span (ZMod 2) (Set.range v) ≤ M.binaryCycleSpace :=
      Submodule.span_le.mpr
        (Set.range_subset_iff.mpr fun i ↦ indicator_mem_binaryCycleSpace hbin (hC i))
    have hli : LinearIndependent (ZMod 2) v :=
      linearIndependent_indicators C r (fun j ↦ (hC j).subset_ground ((hdiag j j).mpr rfl)) hdiag
    have hfr_span : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range v)) = k := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hfr_le : k ≤ Module.finrank (ZMod 2) ↥M.binaryCycleSpace :=
      hfr_span ▸ Submodule.finrank_mono hle
    have hrk := ofBinaryCycleSpace_rank_add_finrank (E := M.E) M.binaryCycleSpace
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin] at hrk
    have hZ : M.binaryCycleSpace = Submodule.span (ZMod 2) (Set.range v) :=
      (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    rw [← ofBinaryCycleSpace_binaryCycleSpace_eq hbin, ofBinaryCycleSpace_indep_iff,
      and_iff_right hIE, hZ]
    constructor
    · intro h c hc
      have hmem : (∑ i : Fin k, c i • v i) ∈ Submodule.span (ZMod 2) (Set.range v) :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have h0 : ∑ i : Fin k, c i • v i = 0 := h _ hmem fun e he ↦ hc e.val e.property (by
        simpa [v, Finset.sum_apply, Pi.smul_apply, mul_ite] using he)
      exact funext (Fintype.linearIndependent_iff.mp hli c h0)
    · intro h z hz hsupp
      rw [Submodule.mem_span_range_iff_exists_fun] at hz; obtain ⟨c, rfl⟩ := hz
      have hc0 : c = 0 := h c fun a haE ha ↦ hsupp ⟨a, haE⟩ (by
        simpa [v, Finset.sum_apply, Pi.smul_apply, mul_ite] using ha)
      simp [hc0]
  refine ext_indep hE fun I hIE ↦ ?_
  rw [hind_char hbin₁ hC₁ hcard₁ hIE, hind_char hbin₂ hC₂ hcard₂ (hE ▸ hIE), hE]

private lemma cycleMatroid_isCircuit_triangle {V : Type*} (G : Graph V α)
    {e₁ e₂ e₃ : α} {u v w : V}
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (h₃ : G.IsLink e₃ w u)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) :
    G.cycleMatroid.IsCircuit {e₁, e₂, e₃} :=
  Graph.cycleMatroid_isCircuit_iff.mpr
    ⟨u, h₁.left_mem, Graph.Walk.cons e₁ h₁ (Graph.Walk.cons e₂ h₂ h₃.toWalk),
      (Graph.Walk.cons_isCycle_iff _ _ _).mpr
        ⟨(Graph.Walk.isPath_cons _ _ _).mpr
          ⟨h₃.isPath_toWalk_iff.mpr hwu, by simp [huv.symm, hvw]⟩, by simp [h12, h13]⟩,
      by ext d; simp⟩

/-- The wheel graph `W_n` (`n ≥ 3`) on vertex set `Option (Fin n)` (hub `none` and rim vertices
`some i`) and edge set `Set.range f`, where even indices `2 * i` are spokes `(none, some i)` and
odd indices `2 * i + 1` are rim edges `(some i, some ((i + 1) % n))`. -/
def wheelGraph (n : ℕ) (hn : 3 ≤ n) (f : Fin (2 * n) ↪ α) : Graph (Option (Fin n)) α where
  vertexSet := Set.univ
  edgeSet := Set.range f
  IsLink e u v := ∃ k : Fin (2 * n), f k = e ∧
    let p : Option (Fin n) := if k.val % 2 = 0 then none else some ⟨k.val / 2, by omega⟩
    let q : Option (Fin n) := if k.val % 2 = 0 then some ⟨k.val / 2, by omega⟩
      else some ⟨(k.val / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩
    (u = p ∧ v = q) ∨ (u = q ∧ v = p)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by
    rcases h with ⟨k, hk, h⟩
    exact ⟨k, hk, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
    rcases h₁ with ⟨k₁, hk₁, h₁⟩; rcases h₂ with ⟨k₂, hk₂, h₂⟩
    obtain rfl : k₁ = k₂ := f.injective (hk₁.trans hk₂.symm)
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨_, _, k, hk, Or.inl ⟨rfl, rfl⟩⟩,
      fun h ↦ by rcases h with ⟨_, _, k, hk, _⟩; exact ⟨k, hk⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `wheelGraph n hn f` is `Set.univ`. -/
@[simp]
theorem wheelGraph_vertexSet (n : ℕ) (hn : 3 ≤ n) (f : Fin (2 * n) ↪ α) :
    V(wheelGraph n hn f) = Set.univ := rfl

/-- The edge set of `wheelGraph n hn f` is `Set.range f`. -/
@[simp]
theorem wheelGraph_edgeSet (n : ℕ) (hn : 3 ≤ n) (f : Fin (2 * n) ↪ α) :
    E(wheelGraph n hn f) = Set.range f := rfl

private lemma wheelGraph_isLink_spoke (n : ℕ) (hn : 3 ≤ n) (f : Fin (2 * n) ↪ α)
    (i : Fin n) :
    (wheelGraph n hn f).IsLink (f ⟨2 * i.val, by omega⟩) none (some i) :=
  ⟨⟨2 * i.val, by omega⟩, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheelGraph_isLink_rim (n : ℕ) (hn : 3 ≤ n) (f : Fin (2 * n) ↪ α) (i : Fin n) :
    (wheelGraph n hn f).IsLink (f ⟨2 * i.val + 1, by omega⟩) (some i)
      (some ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  refine ⟨⟨2 * i.val + 1, by omega⟩, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]
  · simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]

/-- The wheel graph `wheelGraph n hn f` (`n ≥ 3`) is connected and its cycle matroid has rank
`n`. -/
theorem wheelGraph_cycleMatroid_rank (n : ℕ) (hn : 3 ≤ n) (f : Fin (2 * n) ↪ α) :
    (wheelGraph n hn f).cycleMatroid.rank = n := by
  have _ : Finite V(wheelGraph n hn f) := (Set.finite_univ : V(wheelGraph n hn f).Finite).to_subtype
  have _ : Finite E(wheelGraph n hn f) :=
    (Set.finite_range f : E(wheelGraph n hn f).Finite).to_subtype
  have hconn : (wheelGraph n hn f).Connected := Graph.connected_iff_forall_reachable.mpr
    ⟨⟨none, Set.mem_univ _⟩, fun x y _ _ ↦ by
      have hr : ∀ z : Option (Fin n), (wheelGraph n hn f).Reachable none z := fun z ↦ by
        cases z with
        | none => exact Graph.Reachable.refl (Set.mem_univ _)
        | some i => exact (wheelGraph_isLink_spoke n hn f i).reachable
      exact (hr x).symm.trans (hr y)⟩
  have h := (wheelGraph n hn f).cycleMatroid_rank_add_componentCount
  rw [Graph.componentCount_eq_one_iff.mpr hconn, wheelGraph_vertexSet, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  omega

/-- Every sector `{f (2i), f (2i + 1), f (2((i + 1) % n))}` of the wheel graph `wheelGraph n hn f`
is a triangle (`3`-element circuit) of its cycle matroid. -/
theorem wheelGraph_cycleMatroid_isCircuit_triangle (n : ℕ) (hn : 3 ≤ n)
    (f : Fin (2 * n) ↪ α) (i : Fin n) :
    (wheelGraph n hn f).cycleMatroid.IsCircuit
      {f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩,
        f ⟨2 * ((i.val + 1) % n),
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩} := by
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := fun h ↦ by
    have hv : i.val = (i.val + 1) % n := congr_arg Fin.val h
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv; omega
  exact cycleMatroid_isCircuit_triangle (wheelGraph n hn f)
    (wheelGraph_isLink_spoke n hn f i) (wheelGraph_isLink_rim n hn f i)
    (wheelGraph_isLink_spoke n hn f j).symm
    (by simp) (by simpa using hij) (by simp)
    (f.injective.ne (by simp [Fin.ext_iff]))
    (f.injective.ne fun h ↦ hij (Fin.ext (by simp only [Fin.ext_iff] at h; dsimp [j]; omega)))

/-- A finite binary matroid `M` on `Set.range f` (`f : Fin (2 * n) ↪ α`, `n ≥ 3`) with rank at
least `n` in which every sector `{f (2i), f (2i + 1), f (2((i + 1) % n))}` is a circuit equals the
cycle matroid of the wheel graph `wheelGraph n hn f`. -/
theorem wheelGraph_cycleMatroid_eq {M : Matroid α} [M.Finite] (hbin : M.IsBinary)
    (n : ℕ) (hn : 3 ≤ n) (f : Fin (2 * n) ↪ α) (hE : M.E = Set.range f)
    (hrank : n ≤ M.rank)
    (htri : ∀ i : Fin n, M.IsCircuit
      {f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩,
        f ⟨2 * ((i.val + 1) % n),
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩}) :
    M = (wheelGraph n hn f).cycleMatroid := by
  let G := wheelGraph n hn f
  have hGfin : G.cycleMatroid.Finite :=
    ⟨by rw [Graph.cycleMatroid_ground, wheelGraph_edgeSet]; exact Set.finite_range f⟩
  have _ : Finite E(G) := (Set.finite_range f : E(G).Finite).to_subtype
  have hGbin : G.cycleMatroid.IsBinary := (cycleMatroid_isRegular G).isBinary
  have hGrank : G.cycleMatroid.rank = n := wheelGraph_cycleMatroid_rank n hn f
  have hcard : (Set.range f).ncard = 2 * n := by
    rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine eq_of_isBinary_of_independent_circuits hbin hGbin
    (by rw [Graph.cycleMatroid_ground, wheelGraph_edgeSet, hE])
    (fun i : Fin n ↦ {f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩,
      f ⟨2 * ((i.val + 1) % n), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩})
    (fun j : Fin n ↦ f ⟨2 * j.val + 1, by omega⟩) htri
    (wheelGraph_cycleMatroid_isCircuit_triangle n hn f) (fun i j ↦ ?_)
    (by rw [hE, hcard]; omega)
    (by rw [Graph.cycleMatroid_ground, wheelGraph_edgeSet, hcard, hGrank]; omega)
  simp only [mem_insert_iff, mem_singleton_iff, f.injective.eq_iff, Fin.ext_iff]
  exact ⟨fun h ↦ by rcases h with h | h | h <;> omega, fun h ↦ Or.inr (Or.inl (by omega))⟩

end SmallBinaryAndWheels

end Matroid
