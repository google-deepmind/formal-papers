module

public import PaperLib.Combinatorics.SignedMatroid.Orientation

import PaperLib.Combinatorics.Matroid.Flat

/-!
# Binary Oriented Matroids and Orthogonality Inner-Sum Characterization

This module proves the binary inner-product orthogonality characterization for finitary oriented
matroids: a finitary oriented matroid `(M, O)` is binary if and only if `C.innerSum D = 0` for
every signed circuit `C ∈ O.circuits` and every signed cocircuit `D ∈ O.cocircuits`. It also
provides positive and negative concrete witnesses on `unif 2 3` (`U_{2,3}`) and `unif 2 4`
(`U_{2,4}`), exhibiting orthogonal pairs on `unif 2 4` with nonzero inner sum.

## Main declarations

- `Matroid.Orientation.innerSum_eq_zero_of_isBinary`: in any binary oriented matroid `(M, O)`,
  every `C ∈ O.circuits` and `D ∈ O.cocircuits` satisfy `C.innerSum D = 0`.
- `Matroid.Orientation.isBinary_iff_forall_innerSum_eq_zero`: `M.IsBinary` holds if and only if
  `C.innerSum D = 0` for all `C ∈ O.circuits` and `D ∈ O.cocircuits`.
- `Matroid.unifTwoFourOrientation`: explicit alternating orientation of `unif 2 4` ($U_{2,4}$).
- `Matroid.Orientation.exists_benchmark_isBinary_and_not_isBinary_innerSum`: combined concrete
  witness separating `unif 2 3` (all circuit–cocircuit inner sums vanish) from `unif 2 4`
  (orthogonal circuit–cocircuit pair with nonzero inner sum).

## References

* Nathan Bowler, Attila Joó, *Circuit-partition of infinite matroids*, arXiv:2406.12811 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Reduction Lemmas and Finite-Matroid Inner-Sum Vanishing -/

section Helpers

variable {α : Type*}

private lemma sdiff_sdiff_eq_restrict (X : SignedSet α) (S : Set α) :
    X.sdiff (X.supp \ S) = X.restrict S := by
  apply SignedSet.ext_apply; intro e
  by_cases heS : e ∈ S
  · have he_not : e ∉ X.supp \ S := fun h ↦ h.2 heS
    simp [heS, he_not]
  · by_cases heX : e ∈ X.supp
    · simp [heS, heX]
    · rw [SignedSet.sdiff_apply_of_notMem (fun (h : e ∈ X.supp \ S) ↦ heX h.1),
        SignedSet.restrict_apply_of_notMem heS, SignedSet.apply_of_notMem_supp heX]

private lemma sdiff_eq_self_of_disjoint {X : SignedSet α} {F : Set α} (hdisj : Disjoint X.supp F) :
    X.sdiff F = X := by
  apply SignedSet.ext_apply; intro e
  by_cases heF : e ∈ F
  · rw [SignedSet.sdiff_apply_of_mem heF,
      SignedSet.apply_of_notMem_supp (disjoint_right.mp hdisj heF)]
  · rw [SignedSet.sdiff_apply_of_notMem heF]

private lemma restrict_inter_innerSum_eq (C D : SignedSet α) :
    (C.restrict (C.supp ∩ D.supp)).innerSum (D.restrict (C.supp ∩ D.supp)) = C.innerSum D := by
  rw [SignedSet.innerSum_def, SignedSet.innerSum_def]
  refine finsum_congr fun e ↦ ?_
  by_cases he : e ∈ C.supp ∩ D.supp
  · rw [SignedSet.restrict_apply_of_mem he, SignedSet.restrict_apply_of_mem he]
  · rw [SignedSet.restrict_apply_of_notMem he, zero_mul]
    rw [mem_inter_iff, not_and] at he
    by_cases heC : e ∈ C.supp
    · rw [SignedSet.apply_of_notMem_supp (he heC), mul_zero]
    · rw [SignedSet.apply_of_notMem_supp heC, zero_mul]

private lemma finite_reduction_of_same_supp {M : Matroid α} [M.Finitary] (hM : M.IsBinary)
    (O : M.Orientation) {C D : SignedSet α} (hC : C ∈ O.circuits) (hD : D ∈ O.cocircuits)
    (hsupp : C.supp = D.supp) :
    ∃ (N₂ : Matroid α) (_ : N₂.Finite) (O₂ : N₂.Orientation),
      N₂.IsBinary ∧ C ∈ O₂.circuits ∧ D ∈ O₂.cocircuits := by
  let K := C.supp
  have hKfin : K.Finite := (O.isCircuit_of_mem hC).finite
  have hK_circ : M.IsCircuit K := O.isCircuit_of_mem hC
  have hK_coc : M.IsCocircuit K := by rw [show K = D.supp from hsupp]; exact O.isCocircuit_of_mem hD
  obtain ⟨a, haK⟩ := hK_circ.nonempty
  obtain ⟨hH, hKE⟩ := isCocircuit_iff_compl_isHyperplane.mp hK_coc
  let H₁ := M.E \ K
  obtain ⟨I, hI⟩ := M.exists_isBasis H₁ sdiff_subset
  have haI : a ∉ I := fun h ↦ (hI.subset h).2 haK
  have ha_cl : a ∉ M.closure I := fun h ↦
    ((M.closure_subset_closure hI.subset).trans_eq hH.isFlat.closure h).2 haK
  have hB_cl : M.closure (insert a I) = M.E := by
    rw [← closure_insert_closure_eq_closure_insert, hI.closure_eq_closure, hH.isFlat.closure]
    exact hH.closure_insert_eq_ground ⟨hKE haK, fun h ↦ h.2 haK⟩
  let B := insert a I
  have hB : M.IsBase B := isBase_iff_indep_closure_eq.mpr
    ⟨(hI.indep.insert_indep_iff_of_notMem haI).mpr ⟨hKE haK, ha_cl⟩, hB_cl⟩
  have hBK : B ∩ K = {a} := by
    ext z; simp only [B, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hz, hzK⟩ ↦ hz.elim id fun h ↦ ((hI.subset h).2 hzK).elim,
      fun h ↦ ⟨Or.inl h, h ▸ haK⟩⟩
  let I₀ := ⋃ x ∈ K \ {a}, (M.fundCircuit x B ∩ I)
  have hI₀fin : I₀.Finite := hKfin.sdiff.biUnion fun x hx ↦
    (hB.fundCircuit_isCircuit (hKE hx.1) fun h ↦
      hx.2 (mem_singleton_iff.mp (hBK ▸ ⟨h, hx.1⟩))).finite.subset inter_subset_left
  have hI₀I : I₀ ⊆ I := iUnion₂_subset fun _ _ ↦ inter_subset_right
  let X₀ := insert a I₀
  have hB_split : B = X₀ ∪ (I \ I₀) := by
    ext z; simp only [B, X₀, mem_union, mem_insert_iff, mem_sdiff]
    exact ⟨fun hz ↦ hz.elim (fun h ↦ Or.inl (Or.inl h)) fun hzI ↦
      (em (z ∈ I₀)).elim (fun h ↦ Or.inl (Or.inr h)) fun h ↦ Or.inr ⟨hzI, h⟩,
      fun hz ↦ hz.elim (fun h ↦ h.elim Or.inl fun hI₀ ↦ Or.inr (hI₀I hI₀)) fun h ↦ Or.inr h.1⟩
  have hdisj_X₀ : Disjoint X₀ (I \ I₀) := disjoint_left.mpr fun z hzX₀ hzII ↦
    hzX₀.elim (fun h ↦ haI (h ▸ hzII.1)) fun h ↦ hzII.2 h
  have hK_cl_X₀ : K ⊆ M.closure X₀ := fun x hxK ↦ by
    obtain rfl | hxa := eq_or_ne x a
    · exact M.mem_closure_of_mem' (mem_insert _ _) (hKE haK)
    · have hxB : x ∉ B := fun h ↦ hxa (mem_singleton_iff.mp (hBK ▸ ⟨h, hxK⟩))
      have hsub : M.fundCircuit x B \ {x} ⊆ X₀ := fun z ⟨hzF, hzx⟩ ↦ by
        rcases M.fundCircuit_subset_insert x B hzF with rfl | rfl | hzI
        · exact (hzx rfl).elim
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (mem_biUnion ⟨hxK, hxa⟩ ⟨hzF, hzI⟩)
      exact M.closure_subset_closure hsub
        ((hB.fundCircuit_isCircuit (hKE hxK) hxB).mem_closure_sdiff_singleton_of_mem
          (M.mem_fundCircuit x B))
  let N₁ := M ／ (I \ I₀)
  let N₂ := N₁ ＼ (H₁ \ I)
  have hN₂E : N₂.E = K ∪ I₀ := by
    rw [delete_ground, contract_ground]; ext x; simp only [H₁, mem_sdiff, mem_union]
    constructor
    · rintro ⟨⟨hxE, hx1⟩, hx2⟩
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      · exact Or.inr (by_contra fun hxI₀ ↦ hx1 ⟨by_contra fun hxI ↦ hx2 ⟨⟨hxE, hxK⟩, hxI⟩, hxI₀⟩)
    · rintro (hxK | hxI₀)
      · exact ⟨⟨hKE hxK, fun h ↦ (hI.subset h.1).2 hxK⟩, fun h ↦ h.1.2 hxK⟩
      · exact ⟨⟨(hI.subset (hI₀I hxI₀)).1, fun h ↦ h.2 hxI₀⟩, fun h ↦ h.2 (hI₀I hxI₀)⟩
  have hN₂fin : N₂.Finite := ⟨by rw [hN₂E]; exact hKfin.union hI₀fin⟩
  have hdisj_cl : Disjoint (M.closure X₀) (I \ I₀) := disjoint_left.mpr fun z hzcl hzII ↦ by
    have hX₀_sub : X₀ ⊆ B \ {z} := fun w hw ↦ ⟨insert_subset_insert hI₀I hw, fun hzw ↦ by
      subst hzw; exact (disjoint_left.mp hdisj_X₀ hw hzII).elim⟩
    exact hB.indep.notMem_closure_sdiff_of_mem (mem_insert_of_mem a hzII.1)
      (M.closure_subset_closure hX₀_sub hzcl)
  have hcl_ind : (M ／ (M.closure X₀)).Indep (I \ I₀) := by
    rw [(hB.indep.subset (insert_subset_insert hI₀I)).isBasis_closure.contract_indep_iff,
      union_comm, ← hB_split]
    exact ⟨hB.indep, hdisj_cl⟩
  have hdisj_KI : Disjoint K (I \ I₀) :=
    disjoint_left.mpr fun z hzK hzII ↦ (hI.subset hzII.1).2 hzK
  have hN₁K_circ : N₁.IsCircuit K := by
    rw [isCircuit_iff_forall_ssubset]
    refine ⟨hK_circ.contract_dep hdisj_KI.symm, fun J hJK ↦ ?_⟩
    obtain ⟨J', hJ', hJJ'⟩ := (hK_circ.ssubset_indep hJK).subset_isBasis_of_subset
      (hJK.subset.trans hK_cl_X₀) (M.closure_subset_ground X₀)
    exact (hI.indep.sdiff I₀).contract_indep_iff.mpr ⟨disjoint_of_subset_left hJK.subset hdisj_KI,
      (hJ'.contract_indep_iff.mp hcl_ind).1.subset
        (union_subset (hJJ'.trans subset_union_right) subset_union_left)⟩
  have hN₁_base : N₁.IsBase X₀ :=
    (hI.indep.sdiff I₀).contract_isBase_iff.mpr ⟨hB_split ▸ hB, hdisj_X₀⟩
  have hN₂_base : N₂.IsBase X₀ := by
    have hX₀N₁ : X₀ ⊆ N₁.E \ (H₁ \ I) := by
      rw [← delete_ground N₁ (H₁ \ I), hN₂E]; exact insert_subset (Or.inl haK) subset_union_right
    rw [delete_isBase_iff]
    exact hN₁_base.isBasis_of_subset sdiff_subset hX₀N₁
  have hN₂_cl_I₀ : N₂.closure I₀ = I₀ := by
    refine Subset.antisymm (fun z hzcl ↦ ?_) (N₂.subset_closure I₀ (hN₂E ▸ subset_union_right))
    have hzE : z ∈ K ∪ I₀ := hN₂E ▸ N₂.closure_subset_ground _ hzcl
    rw [delete_closure_eq, contract_closure_eq] at hzcl
    have hI_eq : I₀ \ (H₁ \ I) ∪ (I \ I₀) = I := by
      ext w; simp only [mem_union, mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ hI₀I h1.1) And.left, fun hwI ↦ (em (w ∈ I₀)).elim
        (fun hwI₀ ↦ Or.inl ⟨hwI₀, fun h ↦ h.2 hwI⟩) (fun hwI₀ ↦ Or.inr ⟨hwI, hwI₀⟩)⟩
    rw [hI_eq, hI.closure_eq_closure, hH.isFlat.closure] at hzcl
    exact hzE.resolve_left fun hzK ↦ hzcl.1.1.2 hzK
  have hN₂K_coc : N₂.IsCocircuit K := by
    have hcoc := hN₂_base.compl_closure_sdiff_singleton_isCocircuit (mem_insert a I₀)
    have hsdiff_eq : X₀ \ {a} = I₀ := insert_sdiff_self_of_notMem (fun h ↦ haI (hI₀I h))
    have hKI₀_eq : N₂.E \ I₀ = K := by
      rw [hN₂E]; ext z; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hz, hn⟩ ↦ hz.resolve_right hn,
        fun hzK ↦ ⟨Or.inl hzK, fun hzI₀ ↦ (hI.subset (hI₀I hzI₀)).2 hzK⟩⟩
    rwa [hsdiff_eq, hN₂_cl_I₀, hKI₀_eq] at hcoc
  let O₁ := O.contract (I \ I₀)
  let O₂ := O₁.delete (H₁ \ I)
  have hC₁ : C ∈ O₁.circuits := (O.mem_contract_circuits_iff _).mpr
    ⟨hN₁K_circ, C, hC, (sdiff_eq_self_of_disjoint hdisj_KI).symm⟩
  have hC₂ : C ∈ O₂.circuits := (O₁.mem_delete_circuits_iff _).mpr
    ⟨hC₁, disjoint_sdiff_right.mono_right sdiff_subset⟩
  have hD₁ : D ∈ O₁.cocircuits := (O.mem_contract_cocircuits_iff _).mpr ⟨hD, hsupp ▸ hdisj_KI⟩
  have hD₂ : D ∈ O₂.cocircuits := (O₁.mem_delete_cocircuits_iff _).mpr
    ⟨hsupp ▸ hN₂K_coc, D, hD₁,
      (sdiff_eq_self_of_disjoint (hsupp ▸ disjoint_sdiff_right.mono_right sdiff_subset)).symm⟩
  exact ⟨N₂, hN₂fin, O₂, (hM.contract _).delete _, hC₂, hD₂⟩

private lemma two_point_innerSum_eq_zero {C D : SignedSet α} {x y : α} (hne : x ≠ y)
    (hinter : C.supp ∩ D.supp = {x, y}) (horth : C.Orthogonal D) : C.innerSum D = 0 := by
  classical
  have hfin : (C.supp ∩ D.supp).Finite := by rw [hinter]; exact (finite_singleton y).insert x
  rw [SignedSet.innerSum_eq_sum_toFinset hfin]
  have htoFin : hfin.toFinset = {x, y} := by ext z; simp [hinter]
  rw [htoFin, Finset.sum_pair hne]
  have hp := (SignedSet.orthogonal_pair_iff hinter).mp horth
  omega

private lemma empty_compl_impossible_of_four_le {N : Matroid α} {K : Set α}
    (hK_circ : N.IsCircuit K) (hK_coc : N.IsCocircuit K) (hK4 : 4 ≤ K.ncard) :
    (N.E \ K).Nonempty := by
  by_contra hnot
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hnot
  have hEK : N.E = K := Subset.antisymm hnot hK_circ.subset_ground
  obtain ⟨a, haK⟩ := hK_circ.nonempty
  have mk_base {M' : Matroid α} (hM'E : M'.E = K) (hKc : M'.IsCircuit K) : M'.IsBase (K \ {a}) :=
    (hKc.sdiff_singleton_indep haK).isBase_of_forall_insert fun z hz ↦ by
      have hza : z = a := by by_contra hne; exact hz.2 ⟨hM'E ▸ hz.1, hne⟩
      rw [hza, insert_sdiff_self_of_mem haK]; exact hKc.not_indep
  have hB₁ := mk_base hEK hK_circ
  have hB₂_dual := mk_base (by rw [dual_ground, hEK]) hK_coc.isCircuit
  have hB₂ : N.IsBase {a} := by
    have hcomp := hB₂_dual.compl_isBase_of_dual
    have hEq : N.E \ (K \ {a}) = {a} := by
      rw [hEK]; ext z; simp only [mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨hzK, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨hzK, hne⟩,
        fun h ↦ ⟨h ▸ haK, fun h2 ↦ h2.2 h⟩⟩
    rwa [hEq] at hcomp
  have hcard_eq := hB₁.ncard_eq_ncard_of_isBase hB₂
  rw [ncard_sdiff_singleton_of_mem haK, ncard_singleton] at hcard_eq
  omega

private lemma contract_branch_innerSum_eq_zero {N' : Matroid α} (hN'fin : N'.E.Finite)
    (hN'bin : N'.IsBinary) (O' : N'.Orientation) {K K_a : Set α} {e : α}
    {C D_a : SignedSet α} (hC : C ∈ O'.circuits) (hCK : C.supp = K) (hK_a_ss : K_a ⊂ K)
    (hK_a_ne : K_a.Nonempty) (hDa_supp : D_a.supp = insert e K_a)
    (heK : e ∉ K) (hDa_del : D_a.sdiff {e} ∈ O'.cocircuits)
    (ih : ∀ {M' : Matroid α}, M'.E.Finite → M'.IsBinary → ∀ (O'' : M'.Orientation)
      {C'' D'' : SignedSet α}, C'' ∈ O''.circuits → D'' ∈ O''.cocircuits →
      C''.supp = D''.supp → C''.supp.ncard + (M'.E \ C''.supp).ncard <
        K.ncard + (N'.E \ K).ncard + 1 → C''.innerSum D'' = 0)
    (hK_a_fin : K_a.Finite) :
    ∑ x ∈ hK_a_fin.toFinset, C x * D_a x = 0 := by
  let _ : N'.Finite := ⟨hN'fin⟩
  let K_b := K \ K_a
  let N'' := N' ／ K_b
  let O'' := O'.contract K_b
  have hC_sdiff_supp : (C.sdiff K_b).supp = K_a := by
    rw [SignedSet.supp_sdiff, hCK, sdiff_sdiff_eq_self hK_a_ss.subset]
  have hC'' : C.sdiff K_b ∈ O''.circuits := by
    rw [O'.mem_contract_circuits_iff]
    refine ⟨?_, C, hC, rfl⟩
    rw [hC_sdiff_supp]
    exact (hCK ▸ O'.isCircuit_of_mem hC).contract_sdiff_isCircuit hK_a_ne hK_a_ss.subset
  have hDa_sdiff_supp : (D_a.sdiff {e}).supp = K_a := by
    rw [SignedSet.supp_sdiff, hDa_supp,
      insert_sdiff_self_of_notMem fun h ↦ heK (hK_a_ss.subset h)]
  have hD'' : D_a.sdiff {e} ∈ O''.cocircuits :=
    (O'.mem_contract_cocircuits_iff _).mpr ⟨hDa_del, hDa_sdiff_supp ▸ disjoint_sdiff_right⟩
  have hlt_K : K_a.ncard < K.ncard := ncard_lt_ncard hK_a_ss (hN'fin.subset (hCK ▸
    (O'.isCircuit_of_mem hC).subset_ground))
  have hsub_E : N''.E \ K_a ⊆ N'.E \ K := fun z ⟨hz1, hz2⟩ ↦ by
    dsimp only [N''] at hz1; rw [contract_ground] at hz1
    exact ⟨hz1.1, fun hzK ↦ hz1.2 ⟨hzK, hz2⟩⟩
  have hle_E : (N''.E \ K_a).ncard ≤ (N'.E \ K).ncard := ncard_le_ncard hsub_E hN'fin.sdiff
  have hlt_m : (C.sdiff K_b).supp.ncard + (N''.E \ (C.sdiff K_b).supp).ncard <
      K.ncard + (N'.E \ K).ncard + 1 := by
    rw [hC_sdiff_supp]; omega
  have h0 := ih hN'fin.sdiff (hN'bin.contract K_b) O'' hC'' hD''
    (hC_sdiff_supp.trans hDa_sdiff_supp.symm) hlt_m
  have hinter : (C.sdiff K_b).supp ∩ (D_a.sdiff {e}).supp = K_a := by
    rw [hC_sdiff_supp, hDa_sdiff_supp, inter_self]
  have hfin_int : ((C.sdiff K_b).supp ∩ (D_a.sdiff {e}).supp).Finite := by
    rw [hinter]; exact hK_a_fin
  rw [SignedSet.innerSum_eq_sum_toFinset hfin_int] at h0
  have htoFin : hfin_int.toFinset = hK_a_fin.toFinset := by
    ext z; simp only [Set.Finite.mem_toFinset]; rw [hinter]
  rw [htoFin] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzKa : z ∈ K_a := hK_a_fin.mem_toFinset.mp hz
  have hzKb : z ∉ K_b := fun h ↦ h.2 hzKa
  have hze : z ≠ e := fun h ↦ heK (h ▸ hK_a_ss.subset hzKa)
  rw [SignedSet.sdiff_apply_of_notMem hzKb, SignedSet.sdiff_apply_of_notMem hze]

private lemma split_cocircuit_pair_of_not_delete {N : Matroid α} [N.Finite] (hNbin : N.IsBinary)
    {K : Set α} {e : α} (hK_coc : N.IsCocircuit K) (heK : e ∉ K)
    (hnot_coc' : ¬ (N ＼ {e}).IsCocircuit K) :
    ∃ K₁ K₂ : Set α, K₁ ⊂ K ∧ K₂ = K \ K₁ ∧ K₁.Nonempty ∧ K₂.Nonempty ∧
      N.IsCocircuit (insert e K₁) ∧ N.IsCocircuit (insert e K₂) ∧
      (N ＼ {e}).IsCocircuit K₁ ∧ (N ＼ {e}).IsCocircuit K₂ := by
  have hK_dep_dual : (N✶ ／ {e}).Dep K :=
    hK_coc.isCircuit.contract_dep (disjoint_singleton_left.mpr heK)
  obtain ⟨K₁, hK₁K, hK₁_circ'⟩ := hK_dep_dual.exists_isCircuit_subset
  have hK₁_ss : K₁ ⊂ K := hK₁K.ssubset_of_ne fun hEq ↦ hnot_coc' (by
    rw [isCocircuit_def, dual_delete]; exact hEq ▸ hK₁_circ')
  obtain ⟨D₁_supp, hD₁_coc, hK₁_eq⟩ := hK₁_circ'.exists_isCircuit_sdiff_eq_of_contract
  have heD₁ : e ∈ D₁_supp := by
    by_contra he_not
    have hD₁_eq_K₁ : D₁_supp = K₁ := by rw [hK₁_eq, sdiff_singleton_eq_self he_not]
    rw [hD₁_eq_K₁] at hD₁_coc
    exact hK₁_ss.ne (hD₁_coc.eq_of_subset_isCircuit hK_coc.isCircuit hK₁_ss.subset)
  have hD₁_supp_eq : D₁_supp = insert e K₁ := by rw [hK₁_eq, insert_sdiff_self_of_mem heD₁]
  let K₂ := K \ K₁
  have hK₂_ne : K₂.Nonempty := exists_of_ssubset hK₁_ss
  have hK₁_ne : K₁.Nonempty := hK₁_circ'.nonempty
  have hsymm_eq : symmDiff K D₁_supp = insert e K₂ := by
    rw [hD₁_supp_eq]; ext z; simp only [K₂, mem_symmDiff, mem_insert_iff, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hzK, hn⟩ ↦ Or.inr ⟨hzK, fun h1 ↦ hn (Or.inr h1)⟩)
        (fun ⟨hz, hn⟩ ↦ hz.elim Or.inl fun h1 ↦ (hn (hK₁_ss.subset h1)).elim),
      fun h ↦ h.elim (fun hz ↦ Or.inr ⟨Or.inl hz, hz ▸ heK⟩)
        (fun ⟨hzK, hz1⟩ ↦ Or.inl ⟨hzK, fun h2 ↦ h2.elim (fun h3 ↦ heK (h3 ▸ hzK)) hz1⟩)⟩
  obtain ⟨𝒜, _, h𝒜circ, h𝒜disj, h𝒜union⟩ :=
    hNbin.dual.exists_disjoint_isCircuit_union_eq_symmDiff hK_coc.isCircuit hD₁_coc
  obtain ⟨A, hA, heA⟩ := mem_sUnion.mp (h𝒜union ▸ hsymm_eq ▸ mem_insert e K₂)
  have h𝒜_eq : A = insert e K₂ := by
    have hA_sub : A ⊆ insert e K₂ := by rw [← hsymm_eq, ← h𝒜union]; exact subset_sUnion_of_mem hA
    refine Subset.antisymm hA_sub fun z hz ↦ ?_
    obtain ⟨B, hB, hzB⟩ := mem_sUnion.mp (h𝒜union ▸ hsymm_eq ▸ hz)
    obtain rfl | hBA := eq_or_ne B A
    · exact hzB
    · exfalso
      have he_not_B : e ∉ B := fun heB ↦ disjoint_left.mp (h𝒜disj hB hA hBA) heB heA
      have hB_sub : B ⊆ insert e K₂ := by rw [← hsymm_eq, ← h𝒜union]; exact subset_sUnion_of_mem hB
      have hB_K₂ : B ⊆ K₂ := fun w hw ↦
        (hB_sub hw).elim (fun h ↦ (he_not_B (h ▸ hw)).elim) id
      have hB_sub_K : B ⊂ K := ssubset_iff_subset_ne.mpr
        ⟨hB_K₂.trans sdiff_subset, fun hEq ↦ by
          obtain ⟨w, hwK₁⟩ := hK₁_ne
          have hwK₂ : w ∈ K₂ := hB_K₂ (hEq.symm ▸ hK₁_ss.subset hwK₁)
          exact hwK₂.2 hwK₁⟩
      exact (h𝒜circ B hB).not_indep (hK_coc.isCircuit.ssubset_indep hB_sub_K)
  have hD₂_coc : N.IsCocircuit (insert e K₂) := h𝒜_eq ▸ h𝒜circ A hA
  have hK₂_coc' : (N ＼ {e}).IsCocircuit K₂ := by
    rw [isCocircuit_def, dual_delete]
    have hss_e : ({e} : Set α) ⊂ insert e K₂ :=
      ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (mem_insert e K₂), fun hEq ↦ by
        obtain ⟨w, hw⟩ := hK₂_ne
        exact heK (mem_singleton_iff.mp (hEq ▸ mem_insert_of_mem e hw) ▸ hw.1)⟩
    have hc := hD₂_coc.isCircuit.contract_isCircuit hss_e
    rwa [insert_sdiff_self_of_notMem (fun (h : e ∈ K₂) ↦ heK h.1)] at hc
  exact ⟨K₁, K₂, hK₁_ss, rfl, hK₁_ne, hK₂_ne, hD₁_supp_eq ▸ hD₁_coc, hD₂_coc,
    by rwa [isCocircuit_def, dual_delete], hK₂_coc'⟩

private lemma innerSum_eq_zero_of_finite_isBinary_of_supp_eq (m : ℕ) :
    ∀ (N : Matroid α), N.E.Finite → N.IsBinary →
      ∀ (O : N.Orientation) {C D : SignedSet α}, C ∈ O.circuits → D ∈ O.cocircuits →
      C.supp = D.supp → C.supp.ncard + (N.E \ C.supp).ncard = m → C.innerSum D = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  intro N hNfin hNbin O C D hC hD hsupp hm
  let _ : N.Finite := ⟨hNfin⟩
  let K := C.supp
  change K.ncard + (N.E \ K).ncard = m at hm
  have hK_circ : N.IsCircuit K := O.isCircuit_of_mem hC
  have hK_coc : N.IsCocircuit K := by rw [show K = D.supp from hsupp]; exact O.isCocircuit_of_mem hD
  have hKfin : K.Finite := hNfin.subset hK_circ.subset_ground
  have heven : Even K.ncard := by
    simpa only [inter_self] using hNbin.even_ncard_inter_of_isCircuit_of_isCocircuit hK_circ hK_coc
  have hKpos : 0 < K.ncard := (ncard_pos hKfin).mpr hK_circ.nonempty
  rcases le_or_gt K.ncard 2 with hle2 | hgt2
  · have hK2 : K.ncard = 2 := by obtain ⟨k, hk⟩ := heven; omega
    obtain ⟨x, y, hne, hKxy⟩ := ncard_eq_two.mp hK2
    exact two_point_innerSum_eq_zero hne (by rw [← hsupp, inter_self]; exact hKxy)
      (O.orthogonal_of_mem hC hD)
  · have hK4 : 4 ≤ K.ncard := by obtain ⟨k, hk⟩ := heven; omega
    obtain ⟨e, heE, heK⟩ := empty_compl_impossible_of_four_le hK_circ hK_coc hK4
    let N' := N ＼ {e}
    let O' := O.delete {e}
    have hN'fin : N'.E.Finite := hNfin.sdiff
    have hN'bin : N'.IsBinary := hNbin.delete {e}
    have hdisj_Ke : Disjoint K {e} := disjoint_singleton_right.mpr heK
    have hC' : C ∈ O'.circuits := (O.mem_delete_circuits_iff {e}).mpr ⟨hC, hdisj_Ke⟩
    by_cases hK_coc' : N'.IsCocircuit K
    · have hD' : D ∈ O'.cocircuits := (O.mem_delete_cocircuits_iff {e}).mpr
        ⟨hsupp ▸ hK_coc', D, hD, (sdiff_eq_self_of_disjoint (hsupp ▸ hdisj_Ke)).symm⟩
      have hlt : K.ncard + (N'.E \ K).ncard < m := by
        rw [show N'.E \ K = (N.E \ K) \ {e} by rw [delete_ground, sdiff_right_comm],
          ncard_sdiff_singleton_of_mem (show e ∈ N.E \ K from ⟨heE, heK⟩), ← hm]
        have hpos : 0 < (N.E \ K).ncard := (ncard_pos hNfin.sdiff).mpr ⟨e, heE, heK⟩
        omega
      exact ih (K.ncard + (N'.E \ K).ncard) hlt N' hN'fin hN'bin O' hC' hD' hsupp rfl
    · obtain ⟨K₁, K₂, hK₁_ss, hK₂_eq, hK₁_ne, hK₂_ne, hD₁_coc, hD₂_coc, hK₁_coc', hK₂_coc'⟩ :=
        split_cocircuit_pair_of_not_delete hNbin hK_coc heK hK_coc'
      have hO_coc_sig := O.isSignature_cocircuits
      obtain ⟨D₁, hD₁, hD₁supp, heD₁_pos⟩ :
          ∃ D₁ ∈ O.cocircuits, D₁.supp = insert e K₁ ∧ e ∈ D₁.pos := by
        obtain ⟨D₁, hD₁, hD₁s⟩ := hO_coc_sig.exists_mem_supp_eq hD₁_coc
        rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp (hD₁s ▸ mem_insert e K₁) with hp | hn
        · exact ⟨D₁, hD₁, hD₁s, SignedSet.apply_eq_one_iff.mp hp⟩
        · exact ⟨-D₁, hO_coc_sig.neg_mem hD₁, by simpa using hD₁s,
            SignedSet.apply_eq_one_iff.mp (by simp [hn])⟩
      obtain ⟨D₂, hD₂, hD₂supp, heD₂_neg⟩ :
          ∃ D₂ ∈ O.cocircuits, D₂.supp = insert e K₂ ∧ e ∈ D₂.neg := by
        obtain ⟨D₂, hD₂, hD₂s⟩ := hO_coc_sig.exists_mem_supp_eq hD₂_coc
        rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp (hD₂s ▸ mem_insert e K₂) with hp | hn
        · exact ⟨-D₂, hO_coc_sig.neg_mem hD₂, by simpa using hD₂s,
            SignedSet.apply_eq_neg_one_iff.mp (by simp [hp])⟩
        · exact ⟨D₂, hD₂, hD₂s, SignedSet.apply_eq_neg_one_iff.mp hn⟩
      have hD₁₂_ne : D₂ ≠ D₁ := fun h ↦ by
        have hv := congr_arg (fun Z : SignedSet α ↦ Z e) h
        rw [SignedSet.apply_of_mem_neg heD₂_neg, SignedSet.apply_of_mem_pos heD₁_pos] at hv; omega
      have hD₁₂_neg : D₂ ≠ -D₁ := fun h ↦ by
        obtain ⟨x, hxK₁⟩ := hK₁_ne
        have hx2 : x ∈ D₂.supp :=
          h ▸ (SignedSet.supp_neg D₁).symm ▸ hD₁supp ▸ mem_insert_of_mem e hxK₁
        rw [hD₂supp, hK₂_eq] at hx2
        exact hx2.elim (fun hxe ↦ heK (hxe ▸ hK₁_ss.subset hxK₁)) fun hxK₂ ↦ hxK₂.2 hxK₁
      obtain ⟨D₃, hD₃, hD₃p, hD₃n⟩ :=
        O.dual.circuit_elim hD₁ hD₂ hD₁₂_ne hD₁₂_neg ⟨heD₁_pos, heD₂_neg⟩
      have hD₃_sub : D₃.supp ⊆ K := fun x hx ↦ by
        have hx12 : x ∈ (D₁.supp ∪ D₂.supp) \ {e} := hx.elim
          (fun hp ↦ ⟨(hD₃p hp).1.imp (fun h ↦ D₁.pos_subset_supp h) (fun h ↦ D₂.pos_subset_supp h),
            (hD₃p hp).2⟩)
          (fun hn ↦ ⟨(hD₃n hn).1.imp (fun h ↦ D₁.neg_subset_supp h) (fun h ↦ D₂.neg_subset_supp h),
            (hD₃n hn).2⟩)
        rcases hx12 with ⟨hx1 | hx2, hxe⟩
        · rw [hD₁supp] at hx1; exact hx1.elim (fun h ↦ (hxe h).elim) (fun h ↦ hK₁_ss.subset h)
        · rw [hD₂supp, hK₂_eq] at hx2; exact hx2.elim (fun h ↦ (hxe h).elim) And.left
      have hD₃_supp : D₃.supp = K :=
        (O.isCocircuit_of_mem hD₃).isCircuit.eq_of_subset_isCircuit hK_coc.isCircuit hD₃_sub
      have hK₁fin : K₁.Finite := hKfin.subset hK₁_ss.subset
      have hK₂fin : K₂.Finite := hK₂_eq ▸ hKfin.sdiff
      have hK₂_ss : K₂ ⊂ K := (hK₂_eq ▸ sdiff_subset).ssubset_of_ne fun hEq ↦ by
        obtain ⟨w, hw⟩ := hK₁_ne; exact (hK₂_eq ▸ hEq ▸ hK₁_ss.subset hw).2 hw
      have mk_del {K_a : Set α} {D_a : SignedSet α} (hD_a : D_a ∈ O.cocircuits)
          (hKa_ss : K_a ⊆ K) (hDa_s : D_a.supp = insert e K_a) (hKa_coc : N'.IsCocircuit K_a) :
          D_a.sdiff {e} ∈ O'.cocircuits := (O.mem_delete_cocircuits_iff {e}).mpr
        ⟨by rwa [SignedSet.supp_sdiff, hDa_s,
            insert_sdiff_self_of_notMem fun h ↦ heK (hKa_ss h)], D_a, hD_a, rfl⟩
      have ih' : ∀ {M' : Matroid α}, M'.E.Finite → M'.IsBinary → ∀ (O'' : M'.Orientation)
          {C'' D'' : SignedSet α}, C'' ∈ O''.circuits → D'' ∈ O''.cocircuits →
          C''.supp = D''.supp → C''.supp.ncard + (M'.E \ C''.supp).ncard <
            K.ncard + (N'.E \ K).ncard + 1 → C''.innerSum D'' = 0 := by
        intro M' hM'fin hM'bin O'' C'' D'' hC'' hD'' hsupp'' hlt''
        have hdec : (N'.E \ K).ncard + 1 = (N.E \ K).ncard := by
          rw [show N'.E \ K = (N.E \ K) \ {e} by rw [delete_ground, sdiff_right_comm]]
          exact ncard_sdiff_singleton_add_one (show e ∈ N.E \ K from ⟨heE, heK⟩) hNfin.sdiff
        exact ih _ (by omega) M' hM'fin hM'bin O'' hC'' hD'' hsupp'' rfl
      have hsum₁ := contract_branch_innerSum_eq_zero hN'fin hN'bin O' hC' rfl hK₁_ss hK₁_ne hD₁supp
        heK (mk_del hD₁ hK₁_ss.subset hD₁supp hK₁_coc') ih' hK₁fin
      have hsum₂ := contract_branch_innerSum_eq_zero hN'fin hN'bin O' hC' rfl hK₂_ss hK₂_ne hD₂supp
        heK (mk_del hD₂ hK₂_ss.subset hD₂supp hK₂_coc') ih' hK₂fin
      have hCD₃_zero : C.innerSum D₃ = 0 := by
        classical
        have hfin_int : (C.supp ∩ D₃.supp).Finite := by rw [hD₃_supp, inter_self]; exact hKfin
        rw [SignedSet.innerSum_eq_sum_toFinset hfin_int]
        have htoFin : hfin_int.toFinset = hK₁fin.toFinset ∪ hK₂fin.toFinset := by
          ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_union, mem_inter_iff, hK₂_eq,
            mem_sdiff, hD₃_supp]
          exact ⟨fun ⟨hzK, _⟩ ↦ (em (z ∈ K₁)).imp_right (fun hn ↦ ⟨hzK, hn⟩),
            fun h ↦ h.elim (fun h1 ↦ ⟨hK₁_ss.subset h1, hK₁_ss.subset h1⟩) fun h2 ↦ ⟨h2.1, h2.1⟩⟩
        have hdisj_fin : Disjoint hK₁fin.toFinset hK₂fin.toFinset := Finset.disjoint_left.mpr
          fun z h1 h2 ↦ (hK₂_eq ▸ hK₂fin.mem_toFinset.mp h2).2 (hK₁fin.mem_toFinset.mp h1)
        rw [htoFin, Finset.sum_union hdisj_fin]
        have h1 : ∑ x ∈ hK₁fin.toFinset, C x * D₃ x = ∑ x ∈ hK₁fin.toFinset, C x * D₁ x :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hxK₁ := hK₁fin.mem_toFinset.mp hx
            have hx_not_D₂ : x ∉ D₂.supp := fun h ↦ (hD₂supp ▸ h).elim
              (fun hxe ↦ heK (hxe ▸ hK₁_ss.subset hxK₁)) fun hx2 ↦ (hK₂_eq ▸ hx2).2 hxK₁
            rcases (hD₃_supp ▸ hK₁_ss.subset hxK₁ : x ∈ D₃.supp) with hxp | hxn
            · rw [SignedSet.apply_of_mem_pos hxp, SignedSet.apply_of_mem_pos
                (((hD₃p hxp).1).resolve_right fun h ↦ hx_not_D₂ (D₂.pos_subset_supp h))]
            · rw [SignedSet.apply_of_mem_neg hxn, SignedSet.apply_of_mem_neg
                (((hD₃n hxn).1).resolve_right fun h ↦ hx_not_D₂ (D₂.neg_subset_supp h))]
        have h2 : ∑ x ∈ hK₂fin.toFinset, C x * D₃ x = ∑ x ∈ hK₂fin.toFinset, C x * D₂ x :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hxK₂ := hK₂fin.mem_toFinset.mp hx
            have hx_not_D₁ : x ∉ D₁.supp := fun h ↦ (hD₁supp ▸ h).elim
              (fun hxe ↦ heK (hxe ▸ hK₂_ss.subset hxK₂)) fun hx1 ↦ (hK₂_eq ▸ hxK₂).2 hx1
            rcases (hD₃_supp ▸ hK₂_ss.subset hxK₂ : x ∈ D₃.supp) with hxp | hxn
            · rw [SignedSet.apply_of_mem_pos hxp, SignedSet.apply_of_mem_pos
                (((hD₃p hxp).1).resolve_left fun h ↦ hx_not_D₁ (D₁.pos_subset_supp h))]
            · rw [SignedSet.apply_of_mem_neg hxn, SignedSet.apply_of_mem_neg
                (((hD₃n hxn).1).resolve_left fun h ↦ hx_not_D₁ (D₁.neg_subset_supp h))]
        rw [h1, h2, hsum₁, hsum₂, add_zero]
      rcases hO_coc_sig.eq_or_eq_neg_of_supp_eq hD hD₃ (hsupp.symm.trans hD₃_supp.symm) with
        rfl | hneg
      · exact hCD₃_zero
      · rw [hneg, SignedSet.innerSum_neg_right, neg_eq_zero] at hCD₃_zero; exact hCD₃_zero

end Helpers

/-! ### 2. Binary Inner-Sum Characterization -/

namespace Orientation

section BinaryChar

variable {α : Type*} {M : Matroid α}

/-- In any finitary binary oriented matroid `(M, O)`, every signed circuit `C ∈ O.circuits` and
every signed cocircuit `D ∈ O.cocircuits` have zero integer inner product `C.innerSum D = 0`. -/
theorem innerSum_eq_zero_of_isBinary [M.Finitary] (hM : M.IsBinary) (O : M.Orientation)
    {C D : SignedSet α} (hC : C ∈ O.circuits) (hD : D ∈ O.cocircuits) :
    C.innerSum D = 0 := by
  let K := C.supp ∩ D.supp
  rcases K.eq_empty_or_nonempty with hKempty | hKne
  · exact SignedSet.innerSum_eq_zero_of_disjoint (disjoint_iff_inter_eq_empty.mpr hKempty)
  · let N₀ := M ＼ (D.supp \ K)
    let O₀ := O.delete (D.supp \ K)
    have hC₀ : C ∈ O₀.circuits := (O.mem_delete_circuits_iff _).mpr
      ⟨hC, disjoint_left.mpr fun x hxC hxS ↦ hxS.2 ⟨hxC, hxS.1⟩⟩
    have hDK_supp : (D.restrict K).supp = K := by
      rw [SignedSet.supp_restrict, inter_eq_right.mpr inter_subset_right]
    have hD₀ : D.restrict K ∈ O₀.cocircuits := by
      rw [O.mem_delete_cocircuits_iff, hDK_supp]
      exact ⟨(O.isCocircuit_of_mem hD).delete_sdiff_isCocircuit inter_subset_right hKne,
        D, hD, (sdiff_sdiff_eq_restrict D K).symm⟩
    let O₁ := O₀.contract (C.supp \ K)
    have hCK_supp : (C.restrict K).supp = K := by
      rw [SignedSet.supp_restrict, inter_eq_right.mpr inter_subset_left]
    have hC₁ : C.restrict K ∈ O₁.circuits := by
      rw [O₀.mem_contract_circuits_iff]
      refine ⟨?_, C, hC₀, (sdiff_sdiff_eq_restrict C K).symm⟩
      rw [hCK_supp]
      exact (O₀.isCircuit_of_mem hC₀).contract_sdiff_isCircuit hKne inter_subset_left
    have hD₁ : D.restrict K ∈ O₁.cocircuits := by
      rw [O₀.mem_contract_cocircuits_iff, hDK_supp]; exact ⟨hD₀, disjoint_sdiff_right⟩
    obtain ⟨N₂, hN₂fin, O₂, hN₂bin, hC₂, hD₂⟩ :=
      finite_reduction_of_same_supp ((hM.delete _).contract _) O₁ hC₁ hD₁
        (hCK_supp.trans hDK_supp.symm)
    rw [← restrict_inter_innerSum_eq C D]
    exact innerSum_eq_zero_of_finite_isBinary_of_supp_eq _ N₂ hN₂fin.ground_finite hN₂bin O₂ hC₂ hD₂
      (hCK_supp.trans hDK_supp.symm) rfl

/-- **Binary Orthogonality Characterization**: a finitary oriented matroid `(M, O)` is binary if
and only if `C.innerSum D = 0` for every `C ∈ O.circuits` and `D ∈ O.cocircuits`. -/
theorem isBinary_iff_forall_innerSum_eq_zero [M.Finitary] (O : M.Orientation) :
    M.IsBinary ↔ ∀ ⦃C D : SignedSet α⦄, C ∈ O.circuits → D ∈ O.cocircuits → C.innerSum D = 0 := by
  refine ⟨fun hM _ _ hC hD ↦ O.innerSum_eq_zero_of_isBinary hM hC hD, fun hzero ↦ ?_⟩
  rw [isBinary_iff_forall_isCircuit_isCocircuit_even_of_finitary]
  intro C₀ D₀ hC₀ hD₀
  obtain ⟨C, hC, rfl⟩ := O.exists_mem_circuits hC₀
  obtain ⟨D, hD, rfl⟩ := O.isSignature_cocircuits.exists_mem_supp_eq hD₀
  exact SignedSet.even_ncard_inter_of_innerSum_eq_zero (hC₀.finite.subset inter_subset_left)
    (hzero hC hD)

end BinaryChar

end Orientation

/-! ### 3. Concrete Binary and Non-Binary Benchmarks (`unif 2 3` vs `unif 2 4`) -/

section Benchmarks

private def altFourCirc (m : Fin 4) : SignedSet (Fin 4) where
  pos := {x : Fin 4 | x ≠ m ∧ (if x < m then (x : ℕ) % 2 = 0 else (x : ℕ) % 2 = 1)}
  neg := {x : Fin 4 | x ≠ m ∧ (if x < m then (x : ℕ) % 2 = 1 else (x : ℕ) % 2 = 0)}
  disjoint := disjoint_left.mpr fun _ ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ by split_ifs at hx1 hx2 <;> omega

private def altFourCocirc (m : Fin 4) : SignedSet (Fin 4) where
  pos := {x : Fin 4 | x < m}
  neg := {x : Fin 4 | m < x}
  disjoint := disjoint_left.mpr fun _ (h1 : _ < m) (h2 : m < _) ↦ lt_asymm h1 h2

private lemma altFourCirc_supp (m : Fin 4) : (altFourCirc m).supp = ({m} : Set (Fin 4))ᶜ := by
  ext x; rw [SignedSet.mem_supp_iff, mem_compl_iff, mem_singleton_iff]
  simp only [altFourCirc, mem_ofPred_eq]
  refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
  by_cases hlt : x < m <;> simp [h, hlt] <;> omega

private lemma altFourCocirc_supp (m : Fin 4) : (altFourCocirc m).supp = ({m} : Set (Fin 4))ᶜ := by
  ext x; rw [SignedSet.mem_supp_iff, mem_compl_iff, mem_singleton_iff]
  simp only [altFourCocirc, mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩

private lemma compl_singleton_encard (m : Fin 4) : ({m}ᶜ : Set (Fin 4)).encard = 3 := by
  have hc : ({m} : Set (Fin 4))ᶜ = univ \ {m} := by ext; simp
  rw [hc, ← (finite_univ.sdiff).cast_ncard_eq,
    ncard_sdiff (singleton_subset_iff.mpr (mem_univ m)) (finite_singleton m),
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, ncard_singleton]
  norm_num

private lemma compl_singleton_of_encard_eq_three {C : Set (Fin 4)} (hC : C.encard = 3) :
    ∃ m : Fin 4, C = ({m} : Set (Fin 4))ᶜ := by
  have hsum := encard_sdiff_add_encard_of_subset (subset_univ C)
  rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, hC,
    ← (finite_univ.sdiff).cast_ncard_eq] at hsum
  have hnc : (univ \ C).ncard = 1 := by norm_cast at hsum; omega
  obtain ⟨m, hm⟩ := ncard_eq_one.mp hnc
  refine ⟨m, ?_⟩
  ext x
  have h1 : x ∈ univ \ C ↔ x ∈ ({m} : Set (Fin 4)) := by rw [hm]
  simp only [mem_sdiff, mem_univ, true_and, mem_singleton_iff] at h1
  simpa using not_congr h1

private lemma altFour_orthogonal (m n : Fin 4) : (altFourCirc m).Orthogonal (altFourCocirc n) := by
  rw [SignedSet.orthogonal_iff_exists_same_and_opp]; intro _
  have h1 : ∀ a b : Fin 4, ∃ e : Fin 4, e ≠ a ∧ e ≠ b ∧
      (if e < a then (if (e : ℕ) % 2 = 0 then (1 : ℤ) else -1)
        else (if (e : ℕ) % 2 = 1 then (1 : ℤ) else -1)) = (if e < b then 1 else -1) := by decide
  have h2 : ∀ a b : Fin 4, ∃ f : Fin 4, f ≠ a ∧ f ≠ b ∧
      (if f < a then (if (f : ℕ) % 2 = 0 then (1 : ℤ) else -1)
        else (if (f : ℕ) % 2 = 1 then (1 : ℤ) else -1)) = -(if f < b then 1 else -1) := by decide
  have evalC (a x : Fin 4) (hxa : x ≠ a) : (altFourCirc a) x =
      if x < a then (if (x : ℕ) % 2 = 0 then (1 : ℤ) else -1)
      else (if (x : ℕ) % 2 = 1 then (1 : ℤ) else -1) := by
    classical rw [SignedSet.apply_def]
    simp only [altFourCirc, mem_ofPred_eq, hxa, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> simp_all
  have evalD (b x : Fin 4) (hxb : x ≠ b) :
      (altFourCocirc b) x = if x < b then (1 : ℤ) else -1 := by
    classical rw [SignedSet.apply_def]
    simp only [altFourCocirc, mem_ofPred_eq]
    by_cases hlt : x < b
    · simp [hlt]
    · have hgt : b < x := lt_of_le_of_ne (le_of_not_gt hlt) hxb.symm
      simp [hlt, hgt]
  obtain ⟨e, hem, hen, heeq⟩ := h1 m n
  obtain ⟨f, hfm, hfn, hfeq⟩ := h2 m n
  refine ⟨⟨e, ⟨by simp [altFourCirc_supp, hem], by simp [altFourCocirc_supp, hen]⟩, ?_⟩,
    ⟨f, ⟨by simp [altFourCirc_supp, hfm], by simp [altFourCocirc_supp, hfn]⟩, ?_⟩⟩
  · rw [evalC m e hem, evalD n e hen]; exact heeq
  · rw [evalC m f hfm, evalD n f hfn]; exact hfeq

private lemma altFour_inj {m₁ m₂ : Fin 4}
    (h : ({m₁} : Set (Fin 4))ᶜ = ({m₂} : Set (Fin 4))ᶜ) : m₁ = m₂ := by
  by_contra hne
  have hmem : m₁ ∈ ({m₂} : Set (Fin 4))ᶜ := by simpa using hne
  rw [← h] at hmem; exact hmem rfl

end Benchmarks

end Matroid

end

public section

open Set

namespace Matroid

section BenchmarksPublic

/-- Explicit alternating orientation of the four-point line `unif 2 4` ($U_{2,4}$). -/
def unifTwoFourOrientation : (unif 2 4).Orientation :=
  Orientation.ofOrthogonalSignatures
    (𝒪 := range altFourCirc ∪ range (fun m ↦ -altFourCirc m))
    (𝒟 := range altFourCocirc ∪ range (fun m ↦ -altFourCocirc m))
    (by
      refine ⟨?_, ?_, ?_⟩
      · rintro X (⟨m, rfl⟩ | ⟨m, rfl⟩)
        · exact ⟨unif_isCircuit_iff.mpr
              (by rw [altFourCirc_supp, compl_singleton_encard]; norm_num),
            Or.inr ⟨m, rfl⟩⟩
        · exact ⟨unif_isCircuit_iff.mpr
            (by rw [SignedSet.supp_neg, altFourCirc_supp, compl_singleton_encard]; norm_num),
            Or.inl ⟨m, (neg_neg _).symm⟩⟩
      · intro C hC
        obtain ⟨m, rfl⟩ := compl_singleton_of_encard_eq_three (unif_isCircuit_iff.mp hC)
        exact ⟨⟨m + 1, by simp⟩, altFourCirc m, Or.inl ⟨m, rfl⟩, altFourCirc_supp m⟩
      · rintro X (⟨m₁, rfl⟩ | ⟨m₁, rfl⟩) Y (⟨m₂, rfl⟩ | ⟨m₂, rfl⟩) hsupp <;>
          simp only [SignedSet.supp_neg, altFourCirc_supp] at hsupp <;>
          obtain rfl := altFour_inj hsupp
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr (neg_neg _).symm
        · exact Or.inl rfl)
    (by
      refine ⟨?_, ?_, ?_⟩
      · rintro X (⟨m, rfl⟩ | ⟨m, rfl⟩)
        · refine ⟨?_, Or.inr ⟨m, rfl⟩⟩
          change (unif 2 4).IsCocircuit _
          rw [isCocircuit_def, unif_dual_eq (by omega), unif_isCircuit_iff, altFourCocirc_supp,
            compl_singleton_encard]; norm_num
        · refine ⟨?_, Or.inl ⟨m, (neg_neg _).symm⟩⟩
          change (unif 2 4).IsCocircuit _
          rw [isCocircuit_def, unif_dual_eq (by omega), unif_isCircuit_iff,
            SignedSet.supp_neg, altFourCocirc_supp, compl_singleton_encard]; norm_num
      · intro K hK
        change (unif 2 4).IsCocircuit K at hK
        rw [isCocircuit_def, unif_dual_eq (by omega), unif_isCircuit_iff] at hK
        obtain ⟨m, rfl⟩ := compl_singleton_of_encard_eq_three hK
        exact ⟨⟨m + 1, by simp⟩, altFourCocirc m, Or.inl ⟨m, rfl⟩, altFourCocirc_supp m⟩
      · rintro X (⟨m₁, rfl⟩ | ⟨m₁, rfl⟩) Y (⟨m₂, rfl⟩ | ⟨m₂, rfl⟩) hsupp <;>
          simp only [SignedSet.supp_neg, altFourCocirc_supp] at hsupp <;>
          obtain rfl := altFour_inj hsupp
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr (neg_neg _).symm
        · exact Or.inl rfl)
    (by
      rintro C (⟨m, rfl⟩ | ⟨m, rfl⟩) D (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact altFour_orthogonal m n
      · exact (altFour_orthogonal m n).neg_right
      · exact (altFour_orthogonal m n).neg_left
      · exact ((altFour_orthogonal m n).neg_left).neg_right)

/-- Combined positive and negative benchmark for binary oriented matroids:
1. On `unif 2 3` ($U_{2,3}$), `unifTwoThreeOrientation` satisfies `C.innerSum D = 0` for every
   `C ∈ circuits` and `D ∈ cocircuits`;
2. On `unif 2 4` ($U_{2,4}$), `unifTwoFourOrientation` exhibits a signed circuit `C` and signed
   cocircuit `D` that are `Orthogonal` yet have `C.innerSum D ≠ 0`. -/
theorem Orientation.exists_benchmark_isBinary_and_not_isBinary_innerSum :
    (∀ ⦃C D : SignedSet (Fin 3)⦄, C ∈ unifTwoThreeOrientation.circuits →
        D ∈ unifTwoThreeOrientation.cocircuits → C.innerSum D = 0) ∧
      ∃ C ∈ unifTwoFourOrientation.circuits, ∃ D ∈ unifTwoFourOrientation.cocircuits,
        C.Orthogonal D ∧ C.innerSum D ≠ 0 := by
  refine ⟨fun _ _ hC hD ↦
    unifTwoThreeOrientation.innerSum_eq_zero_of_isBinary isBinary_unif_two_three hC hD, ?_⟩
  have hno : ¬ ∀ ⦃C D : SignedSet (Fin 4)⦄, C ∈ unifTwoFourOrientation.circuits →
      D ∈ unifTwoFourOrientation.cocircuits → C.innerSum D = 0 := fun hzero ↦
    not_isBinary_unif_two_four
      ((unifTwoFourOrientation.isBinary_iff_forall_innerSum_eq_zero).mpr hzero)
  push Not at hno
  obtain ⟨C, D, hC, hD, hne⟩ := hno
  exact ⟨C, hC, D, hD, unifTwoFourOrientation.orthogonal_of_mem hC hD, hne⟩

end BenchmarksPublic

end Matroid
