/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.SignedBlock
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid

/-!
# Binary Cycle-Space Duality

This module proves that for any finite binary matroid `M`, the binary cycle space of the dual
matroid `M✶` is the orthogonal complement over `ZMod 2` of `M.binaryCycleSpace`
(`Matroid.mem_dual_binaryCycleSpace_iff`). As immediate corollaries we obtain explicit row-space
characterizations of the dual binary cycle space for finite `ZMod 2` vector matroids
(`Matroid.mem_vectorMatroid_dual_binaryCycleSpace_iff`), the dual Fano matroid
(`Matroid.mem_fanoDual_binaryCycleSpace_iff`), and the bond matroid of a finite graph
(`Matroid.mem_cycleMatroid_dual_binaryCycleSpace_iff`).
-/

@[expose] public section

open Set Function
open scoped Graph Matroid

namespace Matroid

variable {α : Type*}

private def orthSubmodule {ι : Type*} [Fintype ι] (Z : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {w | ∀ z ∈ Z, ∑ i : ι, w i * z i = 0}
  add_mem' {w₁ w₂} hw₁ hw₂ z hz := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hw₁ z hz, hw₂ z hz, add_zero]
  zero_mem' z _ := by simp
  smul_mem' c {w} hw z hz := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hw z hz, mul_zero]

private lemma orthSubmodule_finrank {ι : Type*} [Fintype ι]
    (Z : Submodule (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) (orthSubmodule Z) + Module.finrank (ZMod 2) Z = Fintype.card ι := by
  classical
  let Φ : (ι → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) Z :=
    { toFun := fun w ↦
        { toFun := fun z ↦ ∑ i : ι, w i * z.val i
          map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r x ↦ by
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun w₁ w₂ ↦ by
        ext z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          Pi.smul_apply, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker Φ = orthSubmodule Z := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h z hz ↦ h ⟨z, hz⟩, fun h ⟨z, hz⟩ ↦ h z hz⟩
  have hsurj : Function.Surjective Φ := by
    intro f
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl Z
    let fext : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp (Submodule.projectionOnto Z W hW)
    refine ⟨fun i ↦ fext (Pi.single i 1), ?_⟩
    ext ⟨z, hz⟩
    change ∑ i : ι, fext (Pi.single i 1) * z i = f ⟨z, hz⟩
    have hproj : fext z = f ⟨z, hz⟩ := by
      change f (Z.projectionOnto W hW ↑(⟨z, hz⟩ : Z)) = f ⟨z, hz⟩
      rw [Submodule.projectionOnto_apply_left hW ⟨z, hz⟩]
    rw [← hproj]
    have hdecomp : z = ∑ i : ι, z i • Pi.single (M := fun _ : ι ↦ ZMod 2) i (1 : ZMod 2) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
        (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
      simp
    conv_rhs => rw [hdecomp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fintype_fun_eq_card,
    Subspace.dual_finrank_eq] at hrn
  omega

private lemma ofBinaryCycleSpace_orth {E : Set α} [Fintype E]
    (Z : Submodule (ZMod 2) (E → ZMod 2)) :
    ofBinaryCycleSpace E (orthSubmodule Z) = (ofBinaryCycleSpace E Z)✶ := by
  classical
  have hEfin : E.Finite := Set.toFinite E
  set M := ofBinaryCycleSpace E Z
  set M' := ofBinaryCycleSpace E (orthSubmodule Z)
  have hMfin : M.Finite := ⟨by rw [ofBinaryCycleSpace_ground]; exact hEfin⟩
  have hM'E : M'.E = M✶.E := by
    rw [dual_ground, ofBinaryCycleSpace_ground, ofBinaryCycleSpace_ground]
  have hrk_dual : ∀ I : Set α, I ⊆ E →
      (M.rk (E \ I) = M.rank ↔ ∀ w ∈ orthSubmodule Z, (∀ e : E, w e ≠ 0 → e.val ∈ I) → w = 0) := by
    intro I hIE
    let res : (E → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
      { toFun := fun z e ↦ if e.val ∈ I then z e else 0
        map_add' := fun x y ↦ by ext e; by_cases h : e.val ∈ I <;> simp [h]
        map_smul' := fun r x ↦ by ext e; by_cases h : e.val ∈ I <;> simp [h] }
    let Z_I : Submodule (ZMod 2) (E → ZMod 2) :=
      { carrier := {w | ∀ e : E, w e ≠ 0 → e.val ∈ I}
        add_mem' := fun {x y} hx hy e hne ↦ by
          by_contra hnot
          have hx0 : x e = 0 := by_contra fun h ↦ hnot (hx e h)
          have hy0 : y e = 0 := by_contra fun h ↦ hnot (hy e h)
          exact hne (by simp [hx0, hy0])
        zero_mem' := fun _ h ↦ (h rfl).elim
        smul_mem' := fun c {x} hx e hne ↦ hx e fun h ↦ hne (by simp [h]) }
    let Z_c : Submodule (ZMod 2) (E → ZMod 2) :=
      { carrier := {z | z ∈ Z ∧ ∀ e : E, z e ≠ 0 → e.val ∉ I}
        add_mem' := fun {x y} hx hy ↦ ⟨Z.add_mem hx.1 hy.1, fun e hne hI ↦ by
          have hx0 : x e = 0 := by_contra fun h ↦ hx.2 e h hI
          have hy0 : y e = 0 := by_contra fun h ↦ hy.2 e h hI
          exact hne (by simp [hx0, hy0])⟩
        zero_mem' := ⟨Z.zero_mem, fun _ h ↦ (h rfl).elim⟩
        smul_mem' := fun c {x} hx ↦ ⟨Z.smul_mem c hx.1, fun e hne ↦ hx.2 e fun h ↦
          hne (by simp [h])⟩ }
    have hZc_card : Module.finrank (ZMod 2) Z_c + M.rk (E \ I) = (E \ I).ncard := by
      let _ : Fintype (E \ I : Set α) := (hEfin.subset sdiff_subset).fintype
      let resC : Z_c →ₗ[ZMod 2] ((E \ I : Set α) → ZMod 2) :=
        { toFun := fun z x ↦ z.val ⟨x.val, x.property.1⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hresC_inj : Function.Injective resC := fun x y hxy ↦ by
        apply Subtype.ext; ext e
        by_cases he : e.val ∈ I
        · have hx0 : x.val e = 0 := by_contra fun h ↦ x.property.2 e h he
          have hy0 : y.val e = 0 := by_contra fun h ↦ y.property.2 e h he
          exact hx0.trans hy0.symm
        · exact congr_fun hxy ⟨e.val, e.property, he⟩
      let Z_EI : Submodule (ZMod 2) ((E \ I : Set α) → ZMod 2) := LinearMap.range resC
      have hfr_eq : Module.finrank (ZMod 2) Z_c = Module.finrank (ZMod 2) Z_EI :=
        (LinearEquiv.ofInjective resC hresC_inj).finrank_eq
      have hres_eq : ofBinaryCycleSpace (E \ I) Z_EI = M ↾ (E \ I) := by
        refine ext_indep (by rw [ofBinaryCycleSpace_ground, restrict_ground_eq]) fun J hJE ↦ ?_
        rw [ofBinaryCycleSpace_ground] at hJE
        rw [ofBinaryCycleSpace_indep_iff, restrict_indep_iff, ofBinaryCycleSpace_indep_iff,
          and_iff_right hJE, and_iff_left hJE, and_iff_right (hJE.trans sdiff_subset)]
        constructor
        · intro hJ z hz hsupp
          have hz_c : z ∈ Z_c := ⟨hz, fun e hne hI ↦ (hJE (hsupp e hne)).2 hI⟩
          have hw0 := hJ (resC ⟨z, hz_c⟩) ⟨⟨z, hz_c⟩, rfl⟩ fun x hx ↦ hsupp ⟨x.val, x.property.1⟩ hx
          exact congr_arg Subtype.val (hresC_inj (hw0.trans (map_zero resC).symm))
        · rintro hJ _ ⟨⟨z, hz⟩, rfl⟩ hsupp
          have hsupp' : ∀ e : E, z e ≠ 0 → e.val ∈ J := fun e hne ↦
            hsupp ⟨e.val, e.property, fun hI ↦ hz.2 e hne hI⟩ hne
          have hz0 := hJ z hz.1 hsupp'
          ext x; exact congr_fun hz0 ⟨x.val, x.property.1⟩
      have hdim := ofBinaryCycleSpace_rank_add_finrank (E := E \ I) Z_EI
      have hrr : (M ↾ (E \ I)).rank = M.rk (E \ I) := by
        obtain ⟨B, hB⟩ := M.exists_isBasis (E \ I)
          (by rw [ofBinaryCycleSpace_ground]; exact sdiff_subset)
        have hBbase : (M ↾ (E \ I)).IsBase B := isBase_restrict_iff'.mpr hB.isBasis'
        rw [← hBbase.ncard_eq_rank, hB.rk_eq_ncard]
      rw [hres_eq, ← hfr_eq, hrr] at hdim
      omega
    have hZ_sum : Module.finrank (ZMod 2) Z + M.rank = E.ncard :=
      Nat.add_comm _ _ ▸ ofBinaryCycleSpace_rank_add_finrank (E := E) Z
    have hI_card : I.ncard + (E \ I).ncard = E.ncard := by
      have h1 := ncard_inter_add_ncard_sdiff_eq_ncard (s := E) (t := I) hEfin
      rw [inter_eq_right.mpr hIE] at h1; exact h1
    have hker_res : LinearMap.ker (res.domRestrict Z) =
        Submodule.comap Z.subtype Z_c := by
      ext ⟨z, hz⟩
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
        Submodule.coe_subtype, Z_c, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, mem_ofPred_eq, hz, true_and, funext_iff, Pi.zero_apply, res,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h e hne hI ↦ hne (by simpa [hI] using h e),
        fun h e ↦ by
          by_cases hI : e.val ∈ I
          · simp only [hI, ↓reduceIte]; exact by_contra fun hn ↦ h e hn hI
          · simp only [hI, ↓reduceIte]⟩
    have hfr_ker : Module.finrank (ZMod 2) (LinearMap.ker (res.domRestrict Z)) =
        Module.finrank (ZMod 2) Z_c := by
      rw [hker_res]
      exact (LinearEquiv.ofBijective
        (Z.subtype.domRestrict
            (Submodule.comap Z.subtype Z_c) |>.codRestrict Z_c fun x ↦ x.property)
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congr_arg (fun t : Z_c ↦ t.val) h)),
          fun ⟨z, hz⟩ ↦ ⟨⟨⟨z, hz.1⟩, hz⟩, rfl⟩⟩).finrank_eq
    have hrn_res := LinearMap.finrank_range_add_finrank_ker (res.domRestrict Z)
    rw [hfr_ker] at hrn_res
    have hle_ZI : LinearMap.range (res.domRestrict Z) ≤ Z_I := by
      rintro _ ⟨⟨z, _⟩, rfl⟩ e hne
      by_contra hI; exact hne (by simp [res, hI])
    have hZI_finrank : Module.finrank (ZMod 2) Z_I = I.ncard := by
      let _ : Fintype I := (hEfin.subset hIE).fintype
      let emb : (I → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
        { toFun := fun f e ↦ if h : e.val ∈ I then f ⟨e.val, h⟩ else 0
          map_add' := fun x y ↦ by ext e; by_cases h : e.val ∈ I <;> simp [h]
          map_smul' := fun r x ↦ by ext e; by_cases h : e.val ∈ I <;> simp [h] }
      have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
        ext ⟨a, ha⟩; have := congr_fun hxy ⟨a, hIE ha⟩; simpa [emb, ha] using this
      have hemb_range : LinearMap.range emb = Z_I := by
        ext w; constructor
        · rintro ⟨f, rfl⟩ e hne; by_contra hI; exact hne (by simp [emb, hI])
        · intro hw; refine ⟨fun x ↦ w ⟨x.val, hIE x.property⟩, ?_⟩
          ext e; by_cases hI : e.val ∈ I
          · simp [emb, hI]
          · change (if h : e.val ∈ I then w ⟨e.val, hIE h⟩ else 0) = w e
            rw [dite_eq_right_iff.mpr fun h ↦ (hI h).elim]
            exact (by_contra fun hn ↦ hI (hw e hn)).symm
      rw [← hemb_range, (LinearEquiv.ofInjective emb hemb_inj).finrank_eq.symm,
        Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hsurj_iff : M.rk (E \ I) = M.rank ↔ LinearMap.range (res.domRestrict Z) = Z_I := by
      constructor
      · intro hrk; exact Submodule.eq_of_le_of_finrank_eq hle_ZI (by omega)
      · intro hEq
        have hfr : Module.finrank (ZMod 2) (LinearMap.range (res.domRestrict Z)) =
            Module.finrank (ZMod 2) Z_I := by rw [hEq]
        rw [hZI_finrank] at hfr; omega
    rw [hsurj_iff]
    constructor
    · intro hEq w hwZ hwI
      ext e
      by_contra hne
      have hwi : w e = 1 := zmod2_ne_zero_iff.mp hne
      have hsingle : Pi.single e (1 : ZMod 2) ∈ Z_I := fun e' he' ↦ by
        by_cases hEq' : e' = e
        · exact hEq' ▸ hwI e hne
        · exact (he' (Pi.single_eq_of_ne hEq' 1)).elim
      rw [← hEq] at hsingle
      obtain ⟨⟨z', hz'⟩, hrz'⟩ := hsingle
      have hdot' := hwZ z' hz'
      have hval : ∑ e' : E, w e' * z' e' = w e := by
        rw [Finset.sum_eq_single e (fun e' _ hne' ↦ ?_) (fun hm ↦ (hm (Finset.mem_univ e)).elim)]
        · have hz'e : z' e = 1 := by
            have := congr_fun hrz' e
            have heI := hwI e hne
            simpa [res, heI] using this
          rw [hz'e, mul_one]
        · by_cases he'I : e'.val ∈ I
          · have hz'0 : z' e' = 0 := by
              have := congr_fun hrz' e'
              simpa [res, he'I, Pi.single_eq_of_ne hne'] using this
            rw [hz'0, mul_zero]
          · have hw'0 : w e' = 0 := by_contra fun h ↦ he'I (hwI e' h)
            rw [hw'0, zero_mul]
      rw [hval, hwi] at hdot'
      exact (by decide : (1 : ZMod 2) ≠ 0) hdot'
    · intro horth
      by_contra hne
      have hlt : Module.finrank (ZMod 2) (LinearMap.range (res.domRestrict Z)) <
          Module.finrank (ZMod 2) Z_I :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle_ZI hne)
      have hdim_o := orthSubmodule_finrank (LinearMap.range (res.domRestrict Z))
      have hinf_pos : 0 < Module.finrank (ZMod 2)
          ((orthSubmodule (LinearMap.range (res.domRestrict Z))) ⊓ Z_I :
            Submodule (ZMod 2) (E → ZMod 2)) := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq
          (orthSubmodule (LinearMap.range (res.domRestrict Z))) Z_I
        have hle_top : Module.finrank (ZMod 2)
            ((orthSubmodule (LinearMap.range (res.domRestrict Z))) ⊔ Z_I :
              Submodule (ZMod 2) (E → ZMod 2)) ≤ Fintype.card E := by
          simpa [Module.finrank_fintype_fun_eq_card] using
            Submodule.finrank_le ((orthSubmodule (LinearMap.range (res.domRestrict Z))) ⊔ Z_I)
        omega
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := orthSubmodule (LinearMap.range (res.domRestrict Z)) ⊓ Z_I)
        (fun hbot ↦ by rw [hbot, finrank_bot] at hinf_pos; omega)
      have hw_orth : w ∈ orthSubmodule Z := fun z hz ↦ by
        have h1 := hw_mem.1 (res z) ⟨⟨z, hz⟩, rfl⟩
        rw [← h1]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hI : e.val ∈ I
        · simp [res, hI]
        · have hw0 : w e = 0 := by_contra fun h ↦ hI (hw_mem.2 e h)
          simp [res, hI, hw0]
      exact hw_ne (horth w hw_orth hw_mem.2)
  refine ext_indep hM'E fun I hIE ↦ ?_
  have hIE' : I ⊆ E := by rwa [ofBinaryCycleSpace_ground] at hIE
  rw [ofBinaryCycleSpace_indep_iff, and_iff_right hIE', dual_indep_iff_exists, ← hrk_dual I hIE']
  constructor
  · intro hrk_eq
    obtain ⟨B, hB⟩ := M.exists_isBasis (E \ I)
      (by rw [ofBinaryCycleSpace_ground]; exact sdiff_subset)
    have hB_card : B.ncard = M.rank := by rw [← hB.rk_eq_ncard, hrk_eq]
    obtain ⟨B', hB', hBB'⟩ := hB.indep.exists_isBase_superset
    have hB'_fin : B'.Finite := hEfin.subset
      (by rw [← ofBinaryCycleSpace_ground E Z]; exact hB'.subset_ground)
    have hB_eq : B = B' := eq_of_subset_of_ncard_le hBB'
      (by rw [hB'.ncard_eq_rank, hB_card]) hB'_fin
    exact ⟨B, hB_eq ▸ hB', disjoint_left.mpr fun x hxI hxB ↦ (hB.subset hxB).2 hxI⟩
  · rintro ⟨B, hB, hdisj⟩
    have hBsub : B ⊆ E \ I := subset_sdiff.mpr
      ⟨by rw [← ofBinaryCycleSpace_ground E Z]; exact hB.subset_ground, hdisj.symm⟩
    have hle1 : M.rank ≤ M.rk (E \ I) := by
      rw [rank_def, ← hB.eRk_eq_eRank, ← rk_def]; exact M.rk_mono hBsub
    exact le_antisymm (M.rk_le_rank _) hle1

/-- **Binary cycle-space duality**: for a finite binary matroid `M`, a vector lies in
`M✶.binaryCycleSpace` if and only if it is orthogonal (over `ZMod 2`) to every vector in
`M.binaryCycleSpace`. -/
theorem mem_dual_binaryCycleSpace_iff {M : Matroid α} [Fintype M.E] (hM : M.IsBinary)
    {w : M✶.E → ZMod 2} :
    w ∈ M✶.binaryCycleSpace ↔ ∀ z ∈ M.binaryCycleSpace, ∑ e : M.E, w e * z e = 0 := by
  have hMfin : M.Finite := ⟨Set.toFinite M.E⟩
  have hEq : ofBinaryCycleSpace M.E (orthSubmodule M.binaryCycleSpace) = M✶ := by
    rw [ofBinaryCycleSpace_orth, ofBinaryCycleSpace_binaryCycleSpace_eq hM]
  have hcs : M✶.binaryCycleSpace = orthSubmodule M.binaryCycleSpace :=
    binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq (M := M✶) hEq
  rw [hcs]; rfl

/-- Characterization of the binary cycle space of a finite `ZMod 2` vector matroid. -/
theorem mem_vectorMatroid_binaryCycleSpace_iff {α κ : Type*} {E : Set α}
    (v : α → κ → ZMod 2) [Fintype (vectorMatroid (ZMod 2) v E).E]
    {z : (vectorMatroid (ZMod 2) v E).E → ZMod 2} :
    z ∈ (vectorMatroid (ZMod 2) v E).binaryCycleSpace ↔
      ∀ j : κ, ∑ e : (vectorMatroid (ZMod 2) v E).E, z e * v e.val j = 0 := by
  classical
  let M := vectorMatroid (ZMod 2) v E
  have hMfin : M.Finite := ⟨Set.toFinite M.E⟩
  let Z : Submodule (ZMod 2) (M.E → ZMod 2) :=
    { carrier := {w | ∀ j : κ, ∑ e : M.E, w e * v e.val j = 0}
      add_mem' := fun {x y} hx hy j ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx j, hy j, add_zero]
      zero_mem' := fun j ↦ by simp
      smul_mem' := fun c {x} hx j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx j, mul_zero] }
  have hEq : ofBinaryCycleSpace M.E Z = M := by
    refine ext_indep (by rw [ofBinaryCycleSpace_ground]) fun I hIE ↦ ?_
    rw [ofBinaryCycleSpace_ground] at hIE
    have hIE' : I ⊆ E := hIE
    rw [ofBinaryCycleSpace_indep_iff, and_iff_right hIE, vectorMatroid_indep_iff,
      and_iff_right hIE']
    let _ : Fintype I := (Set.toFinite M.E |>.subset hIE).fintype
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro hZ g hsum x
      let w : M.E → ZMod 2 := fun e ↦ if h : e.val ∈ I then g ⟨e.val, h⟩ else 0
      have hwZ : w ∈ Z := fun j ↦ by
        have hj := congr_fun hsum j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : M.E ↦ e.val ∈ I)]
        have h0 : ∑ e ∈ Finset.univ.filter (fun e : M.E ↦ ¬ e.val ∈ I),
            w e * v e.val j = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            have hnot := (Finset.mem_filter.mp he).2
            simp only [w, hnot, ↓reduceDIte, zero_mul]
        rw [h0, add_zero, ← hj]
        exact Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y _ ↦ ⟨⟨y.val, hIE y.property⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, Subtype.ext rfl⟩)
          fun e he ↦ by
            have heI := (Finset.mem_filter.mp he).2
            simp only [w, heI, ↓reduceDIte]
      have hw0 := hZ w hwZ fun e he ↦ by
        by_contra hn; exact he (by simp only [w, hn, ↓reduceDIte])
      have hx0 := congr_fun hw0 ⟨x.val, hIE x.property⟩
      simpa only [w, x.property, ↓reduceDIte, Pi.zero_apply] using hx0
    · intro hli w hwZ hsupp
      let g : I → ZMod 2 := fun x ↦ w ⟨x.val, hIE x.property⟩
      have hsum : ∑ x : I, g x • v x.val = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hj := hwZ j
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : M.E ↦ e.val ∈ I)] at hj
        have h0 : ∑ e ∈ Finset.univ.filter (fun e : M.E ↦ ¬ e.val ∈ I),
            w e * v e.val j = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            have hw0 : w e = 0 := by_contra fun hn ↦ (Finset.mem_filter.mp he).2 (hsupp e hn)
            rw [hw0, zero_mul]
        rw [h0, add_zero] at hj; rw [← hj]; symm
        exact Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y _ ↦ ⟨⟨y.val, hIE y.property⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, Subtype.ext rfl⟩)
          fun _ _ ↦ rfl
      have hg0 := hli g hsum
      ext e
      by_cases heI : e.val ∈ I
      · exact hg0 ⟨e.val, heI⟩
      · exact by_contra fun hn ↦ heI (hsupp e hn)
  have hcs := binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq hEq
  rw [show (vectorMatroid (ZMod 2) v E).binaryCycleSpace = Z from hcs]; exact Iff.rfl

/-- The binary cycle space of the dual of a finite `ZMod 2` vector matroid is the row space of its
representation matrix. -/
theorem mem_vectorMatroid_dual_binaryCycleSpace_iff {α κ : Type*} {E : Set α}
    (v : α → κ → ZMod 2) [Finite E] [Fintype κ]
    {w : (vectorMatroid (ZMod 2) v E)✶.E → ZMod 2} :
    w ∈ (vectorMatroid (ZMod 2) v E)✶.binaryCycleSpace ↔
      ∃ c : κ → ZMod 2, ∀ e : (vectorMatroid (ZMod 2) v E)✶.E,
        w e = ∑ j : κ, c j * v e.val j := by
  classical
  let M := vectorMatroid (ZMod 2) v E
  have : Finite M.E := by change Finite E; infer_instance
  let _ : Fintype M.E := Fintype.ofFinite _
  have hMbin : M.IsBinary := vectorMatroid_isRepresentableOver (ZMod 2) v E
  let T : (κ → ZMod 2) →ₗ[ZMod 2] (M.E → ZMod 2) :=
    { toFun := fun c e ↦ ∑ j : κ, c j * v e.val j
      map_add' := fun x y ↦ by ext e; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by ext e; simp [mul_assoc, ← Finset.mul_sum] }
  have hswap : ∀ (c : κ → ZMod 2) (z : M.E → ZMod 2),
      (∑ e : M.E, (∑ j : κ, c j * v e.val j) * z e) =
        ∑ j : κ, c j * ∑ e : M.E, z e * v e.val j := fun c z ↦ by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have horth_range : orthSubmodule (LinearMap.range T) = M.binaryCycleSpace := by
    ext z
    rw [mem_vectorMatroid_binaryCycleSpace_iff]
    constructor
    · intro h j
      have h1 := h (T (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
      have hEq : ∑ e : M.E, z e * T (Pi.single j 1) e = ∑ e : M.E, z e * v e.val j :=
        Finset.sum_congr rfl fun e _ ↦ by
          have hT : T (Pi.single j 1) e = v e.val j := by
            change ∑ k : κ, Pi.single (M := fun _ : κ ↦ ZMod 2) j (1 : ZMod 2) k * v e.val k =
              v e.val j
            rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
              (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
            simp
          rw [hT]
      rwa [← hEq]
    · rintro hz _ ⟨c, rfl⟩
      have hcomm : (∑ e : M.E, z e * T c e) = ∑ e : M.E, (∑ j : κ, c j * v e.val j) * z e :=
        Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
      change (∑ e : M.E, z e * T c e) = 0
      rw [hcomm, hswap]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hz j, mul_zero]
  have hle : LinearMap.range T ≤ orthSubmodule M.binaryCycleSpace := by
    rintro _ ⟨c, rfl⟩ z hz
    rw [mem_vectorMatroid_binaryCycleSpace_iff] at hz
    change (∑ e : M.E, (∑ j : κ, c j * v e.val j) * z e) = 0
    rw [hswap]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hz j, mul_zero]
  have hfr1 := orthSubmodule_finrank (LinearMap.range T)
  have hfr2 := orthSubmodule_finrank M.binaryCycleSpace
  rw [horth_range] at hfr1
  have heq_sub : LinearMap.range T = orthSubmodule M.binaryCycleSpace :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  change w ∈ M✶.binaryCycleSpace ↔ _
  rw [mem_dual_binaryCycleSpace_iff hMbin]
  change w ∈ orthSubmodule M.binaryCycleSpace ↔ _
  rw [← heq_sub]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun e ↦ (congr_fun hc e).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun e ↦ (hc e).symm⟩⟩

/-- Dual binary cycle space of the Fano matroid: row space of `fanoVec`. -/
theorem mem_fanoDual_binaryCycleSpace_iff {w : fanoMatroid✶.E → ZMod 2} :
    w ∈ fanoMatroid✶.binaryCycleSpace ↔
      ∃ c : Fin 3 → ZMod 2, ∀ i : Fin 7,
        w ⟨i, mem_univ i⟩ = ∑ j : Fin 3, c j * fanoVec i j := by
  have h := mem_vectorMatroid_dual_binaryCycleSpace_iff (E := (Set.univ : Set (Fin 7)))
    fanoVec (w := w)
  exact h.trans ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun i ↦ hc ⟨i, mem_univ i⟩⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, fun ⟨i, _⟩ ↦ hc i⟩⟩

/-- Dual binary cycle space (cut space) of a finite graph's cycle matroid. -/
theorem mem_cycleMatroid_dual_binaryCycleSpace_iff {α β : Type*} [Fintype α]
    (G : Graph α β) [Finite E(G)] {w : G.cycleMatroid✶.E → ZMod 2} :
    w ∈ G.cycleMatroid✶.binaryCycleSpace ↔
      ∃ c : α → ZMod 2, ∀ e : G.cycleMatroid.E,
        w e = ∑ v : α, c v * graphIncVec G e.val v := by
  have hgen : ∀ (M : Matroid β) (hM : M = vectorMatroid (ZMod 2) (graphIncVec G) E(G))
      (w' : M✶.E → ZMod 2),
      w' ∈ M✶.binaryCycleSpace ↔
        ∃ c : α → ZMod 2, ∀ e : M.E, w' e = ∑ v : α, c v * graphIncVec G e.val v := by
    rintro _ rfl w'
    exact mem_vectorMatroid_dual_binaryCycleSpace_iff (graphIncVec G)
  exact hgen G.cycleMatroid (cycleMatroid_eq_vectorMatroid_zmod_two G) w

end Matroid
