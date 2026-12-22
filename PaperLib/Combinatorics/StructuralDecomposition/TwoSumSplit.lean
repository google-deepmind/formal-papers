/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum

/-!
# Binary 2-Separation Decomposition and Minimal Non-Graphic Matroids

This module proves:
1. Relabeling isomorphism `Matroid.isoMap` and binary cycle-space transport under `Matroid.map`.
2. **Binary `2`-separation decomposition** (`Matroid.exists_twoSum_of_isTutteSeparation_two`): any
   Tutte `2`-separation of a connected finite binary matroid `M` decomposes `M` as a valid binary
   `2`-sum of two matroids isomorphic to proper minors of `M`.
3. **Small connected matroids are graphic** (`Matroid.isGraphic_of_connected_of_ncard_le_three`):
   every connected finite matroid on at most `3` elements is graphic.
4. **Reduction to `3`-connectedness** (`Matroid.threeConnected_of_minimal_not_isGraphic`): every
   minor-minimal non-graphic finite binary matroid is Tutte `3`-connected with at least `4`
   elements.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph symmDiff

namespace Matroid

section TwoSumDecomposition

variable {α β : Type*}

/-- Canonical matroid isomorphism between `M` and `M.map f hf` induced by a function `f` injective
on `M.E`. -/
noncomputable def isoMap (M : Matroid α) {f : α → β} (hf : InjOn f M.E) :
    M.Iso (M.map f hf) where
  toEquiv := (Equiv.Set.imageOfInjOn f M.E hf).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [map_ground])
  mapEquiv_restrictSubtype' := by
    let e : M.E ≃ (M.map f hf).E :=
      (Equiv.Set.imageOfInjOn f M.E hf).trans
        (Equiv.subtypeEquivRight fun _ ↦ by rw [map_ground])
    have he_val : ∀ a : M.E, (e a).val = f a.val := fun _ ↦ rfl
    have he_symm_val : ∀ c : (M.map f hf).E, f (e.symm c).val = c.val := fun c ↦ by
      rw [← he_val, e.apply_symm_apply]
    refine ext_indep (by simp) fun I _ ↦ ?_
    change ((M.restrictSubtype M.E).mapEquiv e).Indep I ↔
      ((M.map f hf).restrictSubtype (M.map f hf).E).Indep I
    rw [mapEquiv_indep_iff, restrictSubtype_indep_iff, restrictSubtype_indep_iff, map_indep_iff]
    constructor
    · intro hI
      refine ⟨(↑) '' (e.symm '' I), hI, ?_⟩
      ext y
      simp only [mem_image, Subtype.exists]
      constructor
      · rintro ⟨b, hb, hbI, rfl⟩
        let c : (M.map f hf).E := ⟨b, hb⟩
        exact ⟨(e.symm c).val, ⟨(e.symm c).val,
            (e.symm c).property, ⟨b, hb, hbI, rfl⟩, rfl⟩, he_symm_val c⟩
      · rintro ⟨x, ⟨a, ha, ⟨c, hc, hcI, hca⟩, rfl⟩, rfl⟩
        have hfa : f a = c := by simpa only [hca] using he_symm_val ⟨c, hc⟩
        exact ⟨c, hc, hcI, hfa.symm⟩
    · rintro ⟨J, hJ, hJI⟩
      have hJeq : (↑) '' (e.symm '' I) = J := by
        ext a
        simp only [mem_image, Subtype.exists]
        constructor
        · rintro ⟨b, hb, ⟨c, hc, hcI, hcb⟩, rfl⟩
          have hfb : f b = c := by simpa only [hcb] using he_symm_val ⟨c, hc⟩
          have hfa : f b ∈ (↑) '' I := ⟨⟨c, hc⟩, hcI, hfb.symm⟩
          rw [hJI] at hfa
          obtain ⟨x, hxJ, hfx⟩ := hfa
          exact (hf (hJ.subset_ground hxJ) hb hfx) ▸ hxJ
        · intro haJ
          have hfa : f a ∈ (↑) '' I := hJI.symm ▸ mem_image_of_mem f haJ
          obtain ⟨c, hcI, hfc⟩ := hfa
          refine ⟨a, hJ.subset_ground haJ, ⟨c.val, c.property, hcI, ?_⟩, rfl⟩
          apply e.injective
          rw [e.apply_symm_apply]
          exact Subtype.ext (hfc.trans (he_val ⟨a, hJ.subset_ground haJ⟩).symm)
      rwa [hJeq]

/-- Coercion value of `isoMap` on elements of `M.E`. -/
theorem isoMap_toEquiv_coe (M : Matroid α) {f : α → β} (hf : InjOn f M.E) (a : M.E) :
    ((isoMap M hf).toEquiv a).val = f a.val := rfl

/-- Cycle space transport under `Matroid.map`: a vector on `(M.map f hf).E` belongs to the binary
cycle space of `M.map f hf` iff its pullback along `f` belongs to `M.binaryCycleSpace`. -/
theorem mem_map_binaryCycleSpace_iff {M : Matroid α} [M.Finite] (hbin : M.IsBinary)
    {f : α → β} (hf : InjOn f M.E) {z : (M.map f hf).E → ZMod 2} :
    z ∈ (M.map f hf).binaryCycleSpace ↔
      (fun e : M.E ↦ z ⟨f e.val, by rw [map_ground]; exact mem_image_of_mem f e.property⟩) ∈
        M.binaryCycleSpace := by
  classical
  have hfin_map : (M.map f hf).Finite :=
    ⟨by rw [map_ground]; exact M.ground_finite.image f⟩
  have : Finite M.E := M.ground_finite.to_subtype
  have : Finite (M.map f hf).E := hfin_map.ground_finite.to_subtype
  let pull : ((M.map f hf).E → ZMod 2) →ₗ[ZMod 2] (M.E → ZMod 2) :=
    { toFun := fun w e ↦ w ⟨f e.val, by rw [map_ground]; exact mem_image_of_mem f e.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Z' : Submodule (ZMod 2) ((M.map f hf).E → ZMod 2) := M.binaryCycleSpace.comap pull
  have hEq : ofBinaryCycleSpace (M.map f hf).E Z' = M.map f hf := by
    refine ext_indep (ofBinaryCycleSpace_ground _ _) fun I hI ↦ ?_
    rw [ofBinaryCycleSpace_ground] at hI
    rw [ofBinaryCycleSpace_indep_iff, and_iff_right hI, map_indep_iff]
    let J : Set α := {a ∈ M.E | f a ∈ I}
    have hJE : J ⊆ M.E := fun _ h ↦ h.1
    have hfJ : f '' J = I := by
      ext y; constructor
      · rintro ⟨a, ha, rfl⟩; exact ha.2
      · intro hyI
        have hyE : y ∈ f '' M.E := by rw [← map_ground]; exact hI hyI
        obtain ⟨a, haE, rfl⟩ := hyE
        exact ⟨a, ⟨haE, hyI⟩, rfl⟩
    have hM := congr_arg (fun N : Matroid α ↦ N.Indep J)
      (ofBinaryCycleSpace_binaryCycleSpace_eq hbin)
    have hiff : (∃ K, M.Indep K ∧ I = f '' K) ↔ M.Indep J := by
      refine ⟨fun ⟨K, hK, hKI⟩ ↦ ?_, fun hJ ↦ ⟨J, hJ, hfJ.symm⟩⟩
      have hKJ : K = J := by
        ext a; constructor
        · intro haK; exact ⟨hK.subset_ground haK, hKI.symm ▸ mem_image_of_mem f haK⟩
        · rintro ⟨haE, hfaI⟩
          rw [hKI] at hfaI
          obtain ⟨x, hxK, hfx⟩ := hfaI
          exact (hf (hK.subset_ground hxK) haE hfx) ▸ hxK
      rwa [← hKJ]
    rw [hiff, ← hM, ofBinaryCycleSpace_indep_iff, and_iff_right hJE]
    constructor
    · intro hZ' w hw hsupp
      let w' : (M.map f hf).E → ZMod 2 := fun y ↦
        w ((Equiv.Set.imageOfInjOn f M.E hf).symm y)
      have hpull : pull w' = w := by
        ext e
        change w ((Equiv.Set.imageOfInjOn f M.E hf).symm
          (Equiv.Set.imageOfInjOn f M.E hf e)) = w e
        rw [Equiv.symm_apply_apply]
      have hw'mem : w' ∈ Z' := by change pull w' ∈ M.binaryCycleSpace; rwa [hpull]
      have hw'0 := hZ' w' hw'mem fun y hy ↦ by
        let a : M.E := (Equiv.Set.imageOfInjOn f M.E hf).symm y
        have haJ : a.val ∈ J := hsupp a hy
        have hfa : f a.val = y.val := congr_arg Subtype.val
          ((Equiv.Set.imageOfInjOn f M.E hf).apply_symm_apply y)
        exact hfa ▸ haJ.2
      rw [← hpull, hw'0, map_zero]
    · intro hM' w hw hsupp
      have h0 := hM' (pull w) hw fun e he ↦ ⟨e.property, hsupp _ he⟩
      ext y
      let a : M.E := (Equiv.Set.imageOfInjOn f M.E hf).symm y
      have hfa : f a.val = y.val := congr_arg Subtype.val
        ((Equiv.Set.imageOfInjOn f M.E hf).apply_symm_apply y)
      have ha0 := congr_fun h0 a
      change w ⟨f a.val, _⟩ = 0 at ha0
      rwa [show (⟨f a.val, _⟩ : (M.map f hf).E) = y from Subtype.ext hfa] at ha0
  rw [binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq hEq]
  rfl

private lemma apply_eq_zero_of_isColoop_of_mem_binaryCycleSpace {M : Matroid α}
    {e : M.E} (hc : M.IsColoop e.val) {z : M.E → ZMod 2} (hz : z ∈ M.binaryCycleSpace) :
    z e = 0 := by
  classical
  refine Submodule.span_induction ?_ rfl
    (fun _ _ _ _ hx hy ↦ by simp only [Pi.add_apply, hx, hy, add_zero])
    (fun a _ _ hx ↦ by simp only [Pi.smul_apply, smul_eq_mul, hx, mul_zero]) hz
  rintro w ⟨C, hC, -, hw⟩
  have heC : e.val ∉ C := ((isColoop_iff_forall_notMem_isCircuit e.property).mp hc) hC
  simp only [hw e, heC, ↓reduceIte]

private lemma ofBinaryCycleSpace_eq_of_ground_eq {E₁ E₂ : Set α} [Finite E₁] [Finite E₂]
    {Z₁ : Submodule (ZMod 2) (E₁ → ZMod 2)} {Z₂ : Submodule (ZMod 2) (E₂ → ZMod 2)}
    (hE : E₁ = E₂)
    (hZ : ∀ z : E₂ → ZMod 2, (fun e : E₁ ↦ z ⟨e.val, hE ▸ e.property⟩) ∈ Z₁ ↔ z ∈ Z₂) :
    ofBinaryCycleSpace E₁ Z₁ = ofBinaryCycleSpace E₂ Z₂ := by
  refine ext_indep (by rw [ofBinaryCycleSpace_ground, ofBinaryCycleSpace_ground, hE]) fun I hI ↦ ?_
  rw [ofBinaryCycleSpace_ground] at hI
  rw [ofBinaryCycleSpace_indep_iff, ofBinaryCycleSpace_indep_iff, and_iff_right hI,
    and_iff_right (hE ▸ hI)]
  constructor
  · intro h1 z hz hsupp
    have h0 := h1 (fun e : E₁ ↦ z ⟨e.val, hE ▸ e.property⟩) ((hZ z).mpr hz)
      fun e he ↦ hsupp ⟨e.val, hE ▸ e.property⟩ he
    ext e; exact congr_fun h0 ⟨e.val, hE.symm ▸ e.property⟩
  · intro h2 z hz hsupp
    let z₂ : E₂ → ZMod 2 := fun e ↦ z ⟨e.val, hE.symm ▸ e.property⟩
    have hz₂ : z₂ ∈ Z₂ := (hZ z₂).mp (by convert hz)
    have h0 := h2 z₂ hz₂ fun e he ↦ hsupp ⟨e.val, hE.symm ▸ e.property⟩ he
    ext e; exact congr_fun h0 ⟨e.val, hE ▸ e.property⟩

private lemma delete_minor (M : Matroid α) (D : Set α) : M ＼ D ≤m M := ⟨∅, D, by simp⟩

private lemma contract_minor (M : Matroid α) (C : Set α) : M ／ C ≤m M := ⟨C, ∅, by simp⟩

/-- **Binary `2`-separation decomposition**: if a connected finite binary matroid `M` admits a
Tutte `2`-separation `(X, M.E \ X)`, then `M` is isomorphic to a valid binary `2`-sum of two
matroids `M₁, M₂` on `Option α` that are isomorphic to strictly smaller minors of `M`. -/
theorem exists_twoSum_of_isTutteSeparation_two {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) (hconn : M.Connected) {X : Set α} (hsep : M.IsTutteSeparation 2 X) :
    ∃ (M₁ M₂ : Matroid (Option α)),
      IsBinaryTwoSum M₁ M₂ none ∧
      (binarySum M₁ M₂).IsIso M ∧
      (∃ N₁, N₁ ≤m M ∧ N₁.E.ncard < M.E.ncard ∧ N₁.IsIso M₁) ∧
      (∃ N₂, N₂ ≤m M ∧ N₂.E.ncard < M.E.ncard ∧ N₂.IsIso M₂) := by
  classical
  have hXE : X ⊆ M.E := hsep.subset_ground
  let Y : Set α := M.E \ X
  have hYE : Y ⊆ M.E := sdiff_subset
  have hXY_disj : Disjoint X Y := disjoint_sdiff_self_right
  have hXY_union : X ∪ Y = M.E := union_sdiff_cancel hXE
  have hXfin : X.Finite := M.ground_finite.subset hXE
  have hYfin : Y.Finite := M.ground_finite.subset hYE
  have hX2 : 2 ≤ X.ncard := hsep.le_ncard
  have hY2 : 2 ≤ Y.ncard := hsep.le_ncard_compl
  have hcard_sum : X.ncard + Y.ncard = M.E.ncard := by
    rw [← ncard_union_eq hXY_disj hXfin hYfin, hXY_union]
  -- Step 1: `M.tutteConn X = 1`, hence `M.rk X + M.rk Y = M.rank + 1`.
  have htc_eq : M.tutteConn X = 1 := by
    have hle := hsep.tutteConn_le
    have hne0 : M.tutteConn X ≠ 0 := fun h0 ↦
      (connected_iff_forall_not_isTutteSeparation_one.mp hconn X)
        ⟨le_rfl, hXE, by omega, by change 1 ≤ Y.ncard; omega, by omega⟩
    omega
  have hrk_sum : M.rk X + M.rk Y = M.rank + 1 := by
    have h1 := M.tutteConn_add_rank X
    change M.tutteConn X + M.rank = M.rk X + M.rk Y at h1
    omega
  -- Step 2: Cycle-space codimension-1 calculation for `Z_X ⊔ Z_Y ≤ M.binaryCycleSpace`.
  have : Finite M.E := M.ground_finite.to_subtype
  let _ : Fintype M.E := Fintype.ofFinite M.E
  let Z : Submodule (ZMod 2) (M.E → ZMod 2) := M.binaryCycleSpace
  let Z_X : Submodule (ZMod 2) (M.E → ZMod 2) :=
    { carrier := {z | z ∈ Z ∧ ∀ e : M.E, z e ≠ 0 → e.val ∈ X}
      add_mem' := fun {u v} hu hv ↦ ⟨Z.add_mem hu.1 hv.1, fun e hne ↦ by
        by_cases h1 : u e = 0
        · simp only [Pi.add_apply, h1, zero_add] at hne; exact hv.2 e hne
        · exact hu.2 e h1⟩
      zero_mem' := ⟨Z.zero_mem, fun _ h ↦ (h rfl).elim⟩
      smul_mem' := fun c {u} hu ↦ ⟨Z.smul_mem c hu.1, fun e hne ↦
        hu.2 e (right_ne_zero_of_mul hne)⟩ }
  let Z_Y : Submodule (ZMod 2) (M.E → ZMod 2) :=
    { carrier := {z | z ∈ Z ∧ ∀ e : M.E, z e ≠ 0 → e.val ∈ Y}
      add_mem' := fun {u v} hu hv ↦ ⟨Z.add_mem hu.1 hv.1, fun e hne ↦ by
        by_cases h1 : u e = 0
        · simp only [Pi.add_apply, h1, zero_add] at hne; exact hv.2 e hne
        · exact hu.2 e h1⟩
      zero_mem' := ⟨Z.zero_mem, fun _ h ↦ (h rfl).elim⟩
      smul_mem' := fun c {u} hu ↦ ⟨Z.smul_mem c hu.1, fun e hne ↦
        hu.2 e (right_ne_zero_of_mul hne)⟩ }
  have hfinrank_sub : ∀ (A : Set α) (hAE : A ⊆ M.E)
      (ZA : Submodule (ZMod 2) (M.E → ZMod 2)),
      (∀ z, z ∈ ZA ↔ z ∈ Z ∧ ∀ e : M.E, z e ≠ 0 → e.val ∈ A) →
      Module.finrank (ZMod 2) ZA + M.rk A = A.ncard := by
    intro A hAE ZA hZA
    let D := M.E \ A
    have hDE : (M ＼ D).E = A := by rw [delete_ground, sdiff_sdiff_cancel_left hAE]
    have : Finite (M ＼ D).E := (M ＼ D).ground_finite.to_subtype
    let lin : (M ＼ D).binaryCycleSpace →ₗ[ZMod 2] ZA :=
      { toFun := fun w ↦
          ⟨fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then w.val ⟨e.val, h⟩ else 0,
            (hZA _).mpr ⟨(mem_delete_binaryCycleSpace_iff hbin D).mp w.property, fun e hne ↦ by
              by_cases h : e.val ∈ (M ＼ D).E
              · exact hDE ▸ h
              · simp only [h, ↓reduceDIte, ne_eq, not_true_eq_false] at hne⟩⟩
        map_add' := fun u v ↦ Subtype.ext <| funext fun e ↦ by
          by_cases h : e.val ∈ M.E \ D
          · simp only [delete_ground, h, ↓reduceDIte, Submodule.coe_add, Pi.add_apply]; rfl
          · simp only [delete_ground, h, ↓reduceDIte, Submodule.coe_add, Pi.add_apply, add_zero]
        map_smul' := fun c u ↦ Subtype.ext <| funext fun e ↦ by
          by_cases h : e.val ∈ M.E \ D
          · simp only [delete_ground, h, ↓reduceDIte, Submodule.coe_smul, Pi.smul_apply,
              RingHom.id_apply]; rfl
          · simp only [delete_ground, h, ↓reduceDIte, Submodule.coe_smul, Pi.smul_apply,
              RingHom.id_apply, smul_zero] }
    let f : (M ＼ D).binaryCycleSpace ≃ₗ[ZMod 2] ZA :=
      LinearEquiv.ofBijective lin
        ⟨fun u v huv ↦ Subtype.ext <| funext fun e ↦ by
          have h1 := congr_fun (congr_arg Subtype.val huv) ⟨e.val, hAE (hDE ▸ e.property)⟩
          simpa only [lin, LinearMap.coe_mk, AddHom.coe_mk, e.property, ↓reduceDIte] using h1,
         fun w ↦ by
          let u : (M ＼ D).E → ZMod 2 := fun e ↦ w.val ⟨e.val, hAE (hDE ▸ e.property)⟩
          have hu_ext : (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then u ⟨e.val, h⟩ else 0) =
              w.val := by
            ext e; by_cases h : e.val ∈ (M ＼ D).E
            · simp only [h, ↓reduceDIte, u]
            · simp only [h, ↓reduceDIte]
              exact (by_contra fun hne ↦ h (hDE.symm ▸ ((hZA w.val).mp w.property).2 e hne)).symm
          have hu_mem : u ∈ (M ＼ D).binaryCycleSpace := by
            rw [mem_delete_binaryCycleSpace_iff hbin D, hu_ext]
            exact ((hZA w.val).mp w.property).1
          exact ⟨⟨u, hu_mem⟩, Subtype.ext hu_ext⟩⟩
    have hdim := ofBinaryCycleSpace_rank_add_finrank (E := (M ＼ D).E) (M ＼ D).binaryCycleSpace
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq (hbin.minor (delete_minor M D))] at hdim
    have hrkD : (M ＼ D).rank = M.rk A := by
      rw [← rk_ground, delete_rk_eq, hDE]
      congr 1; ext a; simp only [mem_sdiff, D, not_and, not_not]
      exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun _ ↦ ha⟩⟩
    have hcardDE : (M ＼ D).E.ncard = A.ncard := congr_arg Set.ncard hDE
    rw [hrkD, hcardDE] at hdim
    rw [← f.finrank_eq, add_comm]; exact hdim
  have hdim_ZX : Module.finrank (ZMod 2) Z_X + M.rk X = X.ncard :=
    hfinrank_sub X hXE Z_X fun _ ↦ Iff.rfl
  have hdim_ZY : Module.finrank (ZMod 2) Z_Y + M.rk Y = Y.ncard :=
    hfinrank_sub Y hYE Z_Y fun _ ↦ Iff.rfl
  have hdim_Z : Module.finrank (ZMod 2) Z + M.rank = M.E.ncard := by
    have h1 := ofBinaryCycleSpace_rank_add_finrank (E := M.E) M.binaryCycleSpace
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin] at h1
    change Module.finrank (ZMod 2) M.binaryCycleSpace + M.rank = M.E.ncard
    omega
  have hdisj_Z : Z_X ⊓ Z_Y = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzX, hzY⟩
    ext e
    exact by_contra fun hne ↦ disjoint_left.mp hXY_disj (hzX.2 e hne) (hzY.2 e hne)
  have hdim_sup : Module.finrank (ZMod 2) (Z_X ⊔ Z_Y : Submodule (ZMod 2) (M.E → ZMod 2)) + 1 =
      Module.finrank (ZMod 2) Z := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Z_X Z_Y
    rw [hdisj_Z, finrank_bot, add_zero] at hadd
    omega
  have hsup_le : Z_X ⊔ Z_Y ≤ Z := sup_le (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hcodim1 : ∀ c₀ ∈ Z, c₀ ∉ Z_X ⊔ Z_Y →
      ∀ z ∈ Z, z ∈ Z_X ⊔ Z_Y ∨ z + c₀ ∈ Z_X ⊔ Z_Y := by
    intro c₀ hc₀ hc₀_not z hz
    have hlt : Z_X ⊔ Z_Y < (Z_X ⊔ Z_Y) ⊔ Submodule.span (ZMod 2) {c₀} :=
      lt_of_le_of_ne le_sup_left fun hEq ↦
        hc₀_not (hEq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hleZ : (Z_X ⊔ Z_Y) ⊔ Submodule.span (ZMod 2) {c₀} ≤ Z :=
      sup_le hsup_le (Submodule.span_le.mpr (singleton_subset_iff.mpr hc₀))
    have hlt_dim : Module.finrank (ZMod 2) (Z_X ⊔ Z_Y : Submodule (ZMod 2) (M.E → ZMod 2)) <
        Module.finrank (ZMod 2)
          ((Z_X ⊔ Z_Y) ⊔ Submodule.span (ZMod 2) {c₀} : Submodule (ZMod 2) (M.E → ZMod 2)) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hle_dim : Module.finrank (ZMod 2)
        ((Z_X ⊔ Z_Y) ⊔ Submodule.span (ZMod 2) {c₀} : Submodule (ZMod 2) (M.E → ZMod 2)) ≤
        Module.finrank (ZMod 2) Z := Submodule.finrank_mono hleZ
    have hEqZ : (Z_X ⊔ Z_Y) ⊔ Submodule.span (ZMod 2) {c₀} = Z :=
      Submodule.eq_of_le_of_finrank_eq hleZ (by omega)
    have hz_mem : z ∈ (Z_X ⊔ Z_Y) ⊔ Submodule.span (ZMod 2) {c₀} := hEqZ ▸ hz
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hz_mem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hchar2 : ∀ x : M.E → ZMod 2, x + x = 0 := fun x ↦ funext fun e ↦ by
      have : ∀ t : ZMod 2, t + t = 0 := by decide
      exact this (x e)
    have htwo2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases htwo2 a with rfl | rfl
    · left; simpa only [zero_smul, add_zero] using hw
    · right
      have h1 : w + (1 : ZMod 2) • c₀ + c₀ = w := by
        rw [one_smul, add_assoc, hchar2 c₀, add_zero]
      rwa [h1]
  -- Step 3: Find `c₀ ∈ Z \ (Z_X ⊔ Z_Y)` supported in `B_X ∪ B_Y`.
  obtain ⟨c_init, hc_init, hc_init_not⟩ : ∃ c ∈ Z, c ∉ Z_X ⊔ Z_Y := by
    by_contra! hall
    have hEq := Submodule.eq_of_le_of_finrank_eq hsup_le (by
      have := Submodule.finrank_mono (show Z ≤ Z_X ⊔ Z_Y from hall); omega)
    have := congr_arg
      (fun S : Submodule (ZMod 2) (M.E → ZMod 2) ↦ Module.finrank (ZMod 2) S) hEq
    omega
  obtain ⟨B_X, hBX⟩ := M.exists_isBasis X hXE
  obtain ⟨B_Y, hBY⟩ := M.exists_isBasis Y hYE
  let D_X := X \ B_X
  let D_Y := Y \ B_Y
  have hcancel : ∀ k : ℕ, ∀ c ∈ Z, c ∉ Z_X ⊔ Z_Y →
      (Finset.univ.filter fun e : M.E ↦ (e.val ∈ D_X ∨ e.val ∈ D_Y) ∧ c e ≠ 0).card = k →
      ∃ c₀ ∈ Z, c₀ ∉ Z_X ⊔ Z_Y ∧ ∀ e : M.E, c₀ e ≠ 0 → e.val ∈ B_X ∪ B_Y := by
    intro k
    induction k with
    | zero =>
      intro c hc hc_not hcard
      refine ⟨c, hc, hc_not, fun e hne ↦ ?_⟩
      have he_not : ¬ (e.val ∈ D_X ∨ e.val ∈ D_Y) := fun hor ↦ by
        have hpos : 0 < (Finset.univ.filter fun e : M.E ↦
            (e.val ∈ D_X ∨ e.val ∈ D_Y) ∧ c e ≠ 0).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hor, hne⟩⟩
        omega
      by_cases heX : e.val ∈ X
      · left; exact by_contra fun hn ↦ he_not (Or.inl ⟨heX, hn⟩)
      · right; exact by_contra fun hn ↦ he_not (Or.inr ⟨⟨e.property, heX⟩, hn⟩)
    | succ k ih =>
      intro c hc hc_not hcard
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter fun e : M.E ↦ (e.val ∈ D_X ∨ e.val ∈ D_Y) ∧ c e ≠ 0).card)
      obtain ⟨-, he₀D, hce₀⟩ := Finset.mem_filter.mp he₀
      -- Build a fundamental circuit `K` killing `e₀` inside `Z_X` or `Z_Y`.
      have hexK : ∃ zK ∈ Z_X ⊔ Z_Y, zK e₀ = 1 ∧
          ∀ e : M.E, zK e ≠ 0 → e = e₀ ∨ e.val ∈ B_X ∪ B_Y := by
        rcases he₀D with ⟨he₀X, he₀BX⟩ | ⟨he₀Y, he₀BY⟩
        · have hdep : M.Dep (insert e₀.val B_X) :=
            ⟨fun hind ↦ he₀BX (hBX.eq_of_subset_indep hind (subset_insert _ _)
              (insert_subset he₀X hBX.subset) ▸ mem_insert _ _),
             insert_subset e₀.property hBX.indep.subset_ground⟩
          obtain ⟨K, hKsub, hK⟩ := hdep.exists_isCircuit_subset
          have he₀K : e₀.val ∈ K := by_contra fun hn ↦
            hK.not_indep (hBX.indep.subset fun a ha ↦
              (hKsub ha).elim (fun h ↦ (hn (h ▸ ha)).elim) id)
          let zK : M.E → ZMod 2 := fun e ↦ if e.val ∈ K then 1 else 0
          have hzK_Z : zK ∈ Z := Submodule.subset_span
            ⟨K, hK, M.ground_finite.subset hK.subset_ground, fun _ ↦ rfl⟩
          have hzK_ZX : zK ∈ Z_X := ⟨hzK_Z, fun e hne ↦ by
            have heK : e.val ∈ K := by_contra fun hn ↦ hne (by simp [zK, hn])
            exact (hKsub heK).elim (· ▸ he₀X) (fun hb ↦ hBX.subset hb)⟩
          refine ⟨zK, Submodule.mem_sup_left hzK_ZX, by simp [zK, he₀K], fun e hne ↦ ?_⟩
          have heK : e.val ∈ K := by_contra fun hn ↦ hne (by simp [zK, hn])
          exact (hKsub heK).elim (fun h ↦ Or.inl (Subtype.ext h)) (fun hb ↦ Or.inr (Or.inl hb))
        · have hdep : M.Dep (insert e₀.val B_Y) :=
            ⟨fun hind ↦ he₀BY (hBY.eq_of_subset_indep hind (subset_insert _ _)
              (insert_subset he₀Y hBY.subset) ▸ mem_insert _ _),
             insert_subset e₀.property hBY.indep.subset_ground⟩
          obtain ⟨K, hKsub, hK⟩ := hdep.exists_isCircuit_subset
          have he₀K : e₀.val ∈ K := by_contra fun hn ↦
            hK.not_indep (hBY.indep.subset fun a ha ↦
              (hKsub ha).elim (fun h ↦ (hn (h ▸ ha)).elim) id)
          let zK : M.E → ZMod 2 := fun e ↦ if e.val ∈ K then 1 else 0
          have hzK_Z : zK ∈ Z := Submodule.subset_span
            ⟨K, hK, M.ground_finite.subset hK.subset_ground, fun _ ↦ rfl⟩
          have hzK_ZY : zK ∈ Z_Y := ⟨hzK_Z, fun e hne ↦ by
            have heK : e.val ∈ K := by_contra fun hn ↦ hne (by simp [zK, hn])
            exact (hKsub heK).elim (· ▸ he₀Y) (fun hb ↦ hBY.subset hb)⟩
          refine ⟨zK, Submodule.mem_sup_right hzK_ZY, by simp [zK, he₀K], fun e hne ↦ ?_⟩
          have heK : e.val ∈ K := by_contra fun hn ↦ hne (by simp [zK, hn])
          exact (hKsub heK).elim (fun h ↦ Or.inl (Subtype.ext h)) (fun hb ↦ Or.inr (Or.inr hb))
      obtain ⟨zK, hzK_sup, hzKe₀, hzK_supp⟩ := hexK
      have hc'_Z : c + zK ∈ Z := Z.add_mem hc (hsup_le hzK_sup)
      have hc'_not : c + zK ∉ Z_X ⊔ Z_Y := fun hmem ↦ by
        have hchar2 : zK + zK = 0 := funext fun e ↦ by
          have : ∀ t : ZMod 2, t + t = 0 := by decide
          exact this (zK e)
        have : c = (c + zK) + zK := by rw [add_assoc, hchar2, add_zero]
        exact hc_not (this ▸ (Z_X ⊔ Z_Y).add_mem hmem hzK_sup)
      have hsub_eq : (Finset.univ.filter fun e : M.E ↦
            (e.val ∈ D_X ∨ e.val ∈ D_Y) ∧ (c + zK) e ≠ 0) =
          (Finset.univ.filter fun e : M.E ↦ (e.val ∈ D_X ∨ e.val ∈ D_Y) ∧ c e ≠ 0).erase e₀ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Pi.add_apply]
        have hnz : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
        have hzK0_of : e ≠ e₀ → (e.val ∈ D_X ∨ e.val ∈ D_Y) → zK e = 0 := fun hne0 heD ↦
          by_contra fun hzk ↦ (hzK_supp e hzk).elim hne0 fun hB ↦
            heD.elim
              (fun hdx ↦ hB.elim hdx.2 (fun hby ↦ disjoint_left.mp hXY_disj hdx.1 (hBY.subset hby)))
              (fun hdy ↦ hB.elim (fun hbx ↦ disjoint_left.mp hXY_disj (hBX.subset hbx) hdy.1) hdy.2)
        constructor
        · rintro ⟨heD, hne⟩
          have hne0 : e ≠ e₀ := fun h ↦ by
            rw [h, hnz _ hce₀, hzKe₀] at hne; exact hne (by decide)
          rw [hzK0_of hne0 heD, add_zero] at hne
          exact ⟨hne0, heD, hne⟩
        · rintro ⟨hne0, heD, hce⟩
          rw [hzK0_of hne0 heD, add_zero]
          exact ⟨heD, hce⟩
      refine ih (c + zK) hc'_Z hc'_not ?_
      rw [hsub_eq, Finset.card_erase_of_mem he₀, hcard]; rfl
  obtain ⟨c₀, hc₀, hc₀_not, hc₀_supp⟩ := hcancel _ c_init hc_init hc_init_not rfl
  obtain ⟨eX, heX_mem, hc₀_eX⟩ : ∃ e : M.E, e.val ∈ B_X ∧ c₀ e ≠ 0 := by
    by_contra! hnone
    refine hc₀_not (Submodule.mem_sup_right ⟨hc₀, fun e hne ↦ ?_⟩)
    rcases hc₀_supp e hne with hbx | hby
    · exact (hne (hnone e hbx)).elim
    · exact hBY.subset hby
  obtain ⟨eY, heY_mem, hc₀_eY⟩ : ∃ e : M.E, e.val ∈ B_Y ∧ c₀ e ≠ 0 := by
    by_contra! hnone
    refine hc₀_not (Submodule.mem_sup_left ⟨hc₀, fun e hne ↦ ?_⟩)
    rcases hc₀_supp e hne with hbx | hby
    · exact hBX.subset hbx
    · exact (hne (hnone e hby)).elim
  have hnz2 : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have hc₀_eX1 : c₀ eX = 1 := hnz2 _ hc₀_eX
  have hc₀_eY1 : c₀ eY = 1 := hnz2 _ hc₀_eY
  -- Step 4: Define the two proper minors `N₁, N₂` and characterize their binary cycle spaces.
  let C_Y := B_Y \ {eY.val}
  let C_X := B_X \ {eX.val}
  let N₁ : Matroid α := (M ＼ D_Y) ／ C_Y
  let N₂ : Matroid α := (M ＼ D_X) ／ C_X
  have hN₁_minor : N₁ ≤m M := (contract_minor _ _).trans (delete_minor _ _)
  have hN₂_minor : N₂ ≤m M := (contract_minor _ _).trans (delete_minor _ _)
  have hN₁_E : N₁.E = insert eY.val X := by
    ext a
    simp only [N₁, contract_ground, delete_ground, mem_sdiff, mem_insert_iff, D_Y, C_Y,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨haE, haDY⟩, haCY⟩
      by_cases haX : a ∈ X
      · exact Or.inr haX
      · left
        have haBY : a ∈ B_Y := by_contra fun hn ↦ haDY ⟨⟨haE, haX⟩, hn⟩
        exact by_contra fun hne ↦ haCY ⟨haBY, hne⟩
    · rintro (rfl | haX)
      · exact ⟨⟨eY.property, fun h ↦ h.2 heY_mem⟩, fun h ↦ h.2 rfl⟩
      · exact ⟨⟨hXE haX, fun h ↦ disjoint_left.mp hXY_disj haX h.1⟩,
          fun h ↦ disjoint_left.mp hXY_disj haX (hBY.subset h.1)⟩
  have hN₂_E : N₂.E = insert eX.val Y := by
    ext a
    simp only [N₂, contract_ground, delete_ground, mem_sdiff, mem_insert_iff, D_X, C_X,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨haE, haDX⟩, haCX⟩
      by_cases haY : a ∈ Y
      · exact Or.inr haY
      · left
        have haX : a ∈ X := by_contra fun hn ↦ haY ⟨haE, hn⟩
        have haBX : a ∈ B_X := by_contra fun hn ↦ haDX ⟨haX, hn⟩
        exact by_contra fun hne ↦ haCX ⟨haBX, hne⟩
    · rintro (rfl | haY)
      · exact ⟨⟨eX.property, fun h ↦ h.2 heX_mem⟩, fun h ↦ h.2 rfl⟩
      · exact ⟨⟨hYE haY, fun h ↦ disjoint_left.mp hXY_disj h.1 haY⟩,
          fun h ↦ disjoint_left.mp hXY_disj (hBX.subset h.1) haY⟩
  have heY_notX : eY.val ∉ X := fun h ↦ disjoint_left.mp hXY_disj h (hBY.subset heY_mem)
  have heX_notY : eX.val ∉ Y := fun h ↦ disjoint_left.mp hXY_disj (hBX.subset heX_mem) h
  have hN₁_card : N₁.E.ncard = X.ncard + 1 := by
    rw [hN₁_E, ncard_insert_of_notMem heY_notX hXfin]
  have hN₂_card : N₂.E.ncard = Y.ncard + 1 := by
    rw [hN₂_E, ncard_insert_of_notMem heX_notY hYfin]
  have hN₁_sub : N₁.E ⊆ M.E := hN₁_minor.subset
  have hN₂_sub : N₂.E ⊆ M.E := hN₂_minor.subset
  have hN₁_bin : N₁.IsBinary := hbin.minor hN₁_minor
  have hN₂_bin : N₂.IsBinary := hbin.minor hN₂_minor
  have hN₁_fin : N₁.Finite := ⟨M.ground_finite.subset hN₁_sub⟩
  have hN₂_fin : N₂.Finite := ⟨M.ground_finite.subset hN₂_sub⟩
  have heY_N₁ : eY.val ∈ N₁.E := hN₁_E ▸ mem_insert _ _
  have heX_N₂ : eX.val ∈ N₂.E := hN₂_E ▸ mem_insert _ _
  -- Symmetric cycle-space characterization for `N = (M ＼ D_B) ／ C_B`.
  have hN_cyc : ∀ (A B B_A B_B : Set α) (ZA ZB : Submodule (ZMod 2) (M.E → ZMod 2))
      (eB : M.E) (hAB : Disjoint A B) (hBA_sub : B_A ⊆ A) (hBB_sub : B_B ⊆ B)
      (hBB_ind : M.Indep B_B) (heB : eB.val ∈ B_B) (hc₀_eB1 : c₀ eB = 1)
      (hZA : ∀ w ∈ ZA, w ∈ Z ∧ ∀ e : M.E, w e ≠ 0 → e.val ∈ A)
      (hZB : ∀ w ∈ ZB, w ∈ Z ∧ ∀ e : M.E, w e ≠ 0 → e.val ∈ B)
      (hsup_eq : ZA ⊔ ZB = Z_X ⊔ Z_Y)
      (hc₀_AB : ∀ e : M.E, c₀ e ≠ 0 → e.val ∈ B_A ∨ e.val ∈ B_B)
      (N : Matroid α) (hN_def : N = (M ＼ (B \ B_B)) ／ (B_B \ {eB.val}))
      (hN_sub : N.E ⊆ M.E) (heB_N : eB.val ∈ N.E) (hN_fin : N.Finite),
      ∀ x : N.E → ZMod 2,
        x ∈ N.binaryCycleSpace ↔
          ∃ wA ∈ ZA, ∀ e : N.E, (wA + x ⟨eB.val, heB_N⟩ • c₀) ⟨e.val, hN_sub e.property⟩ = x e := by
    intro A B B_A B_B ZA ZB eB hAB hBA_sub hBB_sub hBB_ind heB hc₀_eB1 hZA hZB hsup_eq hc₀_AB
      N hN_def hN_sub heB_N hN_fin x
    subst hN_def
    let DB := B \ B_B
    let CB := B_B \ {eB.val}
    have hbinD : (M ＼ DB).IsBinary := hbin.minor (delete_minor M DB)
    rw [mem_contract_binaryCycleSpace_iff hbinD CB]
    constructor
    · rintro ⟨w', hw', hwx⟩
      have hwZ := (mem_delete_binaryCycleSpace_iff hbin DB).mp hw'
      let w : M.E → ZMod 2 := fun e ↦ if h : e.val ∈ (M ＼ DB).E then w' ⟨e.val, h⟩ else 0
      have hw_DB : ∀ e : M.E, e.val ∈ DB → w e = 0 := fun e he ↦ by
        have hnot : e.val ∉ (M ＼ DB).E := by rw [delete_ground]; exact fun h ↦ h.2 he
        simp only [w, hnot, ↓reduceDIte]
      have hw_N : ∀ e : ((M ＼ DB) ／ CB).E, w ⟨e.val, hN_sub e.property⟩ = x e := fun e ↦ by
        have he2 : e.val ∈ (M ＼ DB).E \ CB := (contract_ground (M ＼ DB) CB) ▸ e.property
        simp only [w, he2.1, ↓reduceDIte]
        exact hwx e
      have hdecomp : ∃ wA ∈ ZA, ∃ wB ∈ ZB, ∃ a : ZMod 2, w = wA + wB + a • c₀ := by
        rcases hcodim1 c₀ hc₀ hc₀_not w hwZ with hsup | hsup
        · rw [← hsup_eq] at hsup
          obtain ⟨wA, hwA, wB, hwB, hEq⟩ := Submodule.mem_sup.mp hsup
          exact ⟨wA, hwA, wB, hwB, 0, by simp [hEq]⟩
        · rw [← hsup_eq] at hsup
          obtain ⟨wA, hwA, wB, hwB, hEq⟩ := Submodule.mem_sup.mp hsup
          have hchar2 : c₀ + c₀ = 0 := funext fun e ↦ by
            have : ∀ t : ZMod 2, t + t = 0 := by decide
            exact this (c₀ e)
          exact ⟨wA, hwA, wB, hwB, 1, by
            rw [one_smul, hEq, add_assoc, hchar2, add_zero]⟩
      obtain ⟨wA, hwA, wB, hwB, a, hw_eq⟩ := hdecomp
      have hwB_zero : wB = 0 := by
        have hM_BB := congr_arg (fun K : Matroid α ↦ K.Indep B_B)
          (ofBinaryCycleSpace_binaryCycleSpace_eq hbin)
        have hBB_ind' : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep B_B :=
          hM_BB.symm ▸ hBB_ind
        refine (ofBinaryCycleSpace_indep_iff.mp hBB_ind').2 wB (hZB wB hwB).1 fun e hne ↦ ?_
        have heB' : e.val ∈ B := (hZB wB hwB).2 e hne
        refine by_contra fun heBB ↦ hne ?_
        have hwe0 : w e = 0 := hw_DB e ⟨heB', heBB⟩
        have hwAe0 : wA e = 0 := by_contra fun h ↦ disjoint_left.mp hAB ((hZA wA hwA).2 e h) heB'
        have hc₀e0 : c₀ e = 0 := by_contra fun h ↦ (hc₀_AB e h).elim
          (fun hba ↦ disjoint_left.mp hAB (hBA_sub hba) heB') heBB
        have hval := congr_fun hw_eq e
        simp only [hwe0, Pi.add_apply, hwAe0, zero_add, Pi.smul_apply, hc₀e0, smul_zero,
          add_zero] at hval
        exact hval.symm
      rw [hwB_zero, add_zero] at hw_eq
      have ha_eq : a = x ⟨eB.val, heB_N⟩ := by
        have h1 := hw_N ⟨eB.val, heB_N⟩
        have hwAeB : wA eB = 0 :=
          by_contra fun h ↦ disjoint_left.mp hAB ((hZA wA hwA).2 eB h) (hBB_sub heB)
        have h2 := congr_fun hw_eq eB
        simp only [Pi.add_apply, hwAeB, zero_add, Pi.smul_apply, smul_eq_mul, hc₀_eB1,
          mul_one] at h2
        exact h2.symm.trans h1
      refine ⟨wA, hwA, fun e ↦ ?_⟩
      rw [← ha_eq, ← hw_eq]
      exact hw_N e
    · rintro ⟨wA, hwA, hx⟩
      let a := x ⟨eB.val, heB_N⟩
      let w : M.E → ZMod 2 := wA + a • c₀
      have hwZ : w ∈ Z := Z.add_mem (hZA wA hwA).1 (Z.smul_mem a hc₀)
      let w' : (M ＼ DB).E → ZMod 2 := fun e ↦ w ⟨e.val, e.property.1⟩
      have hw'_ext : (fun e : M.E ↦ if h : e.val ∈ (M ＼ DB).E then w' ⟨e.val, h⟩ else 0) = w := by
        ext e; by_cases h : e.val ∈ (M ＼ DB).E
        · simp only [h, ↓reduceDIte, w']
        · simp only [h, ↓reduceDIte]
          have heDB : e.val ∈ DB := by
            rw [delete_ground] at h; exact by_contra fun hn ↦ h ⟨e.property, hn⟩
          have hwA0 : wA e = 0 :=
            by_contra fun hn ↦ disjoint_left.mp hAB ((hZA wA hwA).2 e hn) heDB.1
          have hc₀0 : c₀ e = 0 := by_contra fun hn ↦ (hc₀_AB e hn).elim
            (fun hba ↦ disjoint_left.mp hAB (hBA_sub hba) heDB.1) heDB.2
          simp only [w, Pi.add_apply, hwA0, Pi.smul_apply, hc₀0, smul_zero, add_zero]
      refine ⟨w', (mem_delete_binaryCycleSpace_iff hbin DB).mpr (hw'_ext.symm ▸ hwZ), fun e ↦ ?_⟩
      exact hx e
  have hN₁_cyc : ∀ x₁ : N₁.E → ZMod 2,
      x₁ ∈ N₁.binaryCycleSpace ↔
        ∃ wX ∈ Z_X, ∀ e : N₁.E, (wX + x₁ ⟨eY.val, heY_N₁⟩ • c₀) ⟨e.val, hN₁_sub e.property⟩ =
            x₁ e :=
    hN_cyc X Y B_X B_Y Z_X Z_Y eY hXY_disj hBX.subset hBY.subset hBY.indep heY_mem hc₀_eY1
      (fun _ h ↦ h) (fun _ h ↦ h) rfl hc₀_supp N₁ rfl hN₁_sub heY_N₁ hN₁_fin
  have hN₂_cyc : ∀ x₂ : N₂.E → ZMod 2,
      x₂ ∈ N₂.binaryCycleSpace ↔
        ∃ wY ∈ Z_Y, ∀ e : N₂.E, (wY + x₂ ⟨eX.val, heX_N₂⟩ • c₀) ⟨e.val, hN₂_sub e.property⟩ =
            x₂ e :=
    hN_cyc Y X B_Y B_X Z_Y Z_X eX hXY_disj.symm hBY.subset hBX.subset hBX.indep heX_mem hc₀_eX1
      (fun _ h ↦ h) (fun _ h ↦ h) (sup_comm Z_Y Z_X) (fun e h ↦ (hc₀_supp e h).symm) N₂ rfl
      hN₂_sub heX_N₂ hN₂_fin
  -- Step 5: Neither `eY` in `N₁` nor `eX` in `N₂` is a loop or coloop.
  have heY_notLoop : ¬ N₁.IsLoop eY.val := fun hl ↦ by
    have hC : N₁.IsCircuit {eY.val} := hl.isCircuit
    let δ : N₁.E → ZMod 2 := fun e ↦ if e.val ∈ ({eY.val} : Set α) then 1 else 0
    have hδ : δ ∈ N₁.binaryCycleSpace :=
      Submodule.subset_span ⟨{eY.val}, hC, finite_singleton _, fun _ ↦ rfl⟩
    obtain ⟨wX, hwX, hEq⟩ := (hN₁_cyc δ).mp hδ
    have hδ1 : δ ⟨eY.val, heY_N₁⟩ = 1 := by simp [δ]
    have hwc_Y : wX + c₀ ∈ Z_Y := ⟨Z.add_mem hwX.1 hc₀, fun e hne ↦ by
      refine by_contra fun heY_not ↦ hne ?_
      have heX : e.val ∈ X := by_contra fun hn ↦ heY_not ⟨e.property, hn⟩
      have heN₁ : e.val ∈ N₁.E := hN₁_E ▸ Or.inr heX
      have h0 := hEq ⟨e.val, heN₁⟩
      have hne_ey : e.val ≠ eY.val := fun h ↦ heY_notX (h ▸ heX)
      simpa [δ, hδ1, hne_ey] using h0⟩
    have hchar2 : wX + wX = 0 := funext fun e ↦ by
      have : ∀ t : ZMod 2, t + t = 0 := by decide
      exact this (wX e)
    have : c₀ = wX + (wX + c₀) := by rw [← add_assoc, hchar2, zero_add]
    exact hc₀_not (this ▸ (Z_X ⊔ Z_Y).add_mem (Submodule.mem_sup_left hwX)
      (Submodule.mem_sup_right hwc_Y))
  have heY_notColoop : ¬ N₁.IsColoop eY.val := fun hc ↦ by
    let x : N₁.E → ZMod 2 := fun e ↦ c₀ ⟨e.val, hN₁_sub e.property⟩
    have hx_mem : x ∈ N₁.binaryCycleSpace := (hN₁_cyc x).mpr
      ⟨0, Z_X.zero_mem, fun e ↦ by simp [x, hc₀_eY1]⟩
    have h0 := apply_eq_zero_of_isColoop_of_mem_binaryCycleSpace (e := ⟨eY.val, heY_N₁⟩) hc hx_mem
    exact hc₀_eY h0
  have heX_notLoop : ¬ N₂.IsLoop eX.val := fun hl ↦ by
    have hC : N₂.IsCircuit {eX.val} := hl.isCircuit
    let δ : N₂.E → ZMod 2 := fun e ↦ if e.val ∈ ({eX.val} : Set α) then 1 else 0
    have hδ : δ ∈ N₂.binaryCycleSpace :=
      Submodule.subset_span ⟨{eX.val}, hC, finite_singleton _, fun _ ↦ rfl⟩
    obtain ⟨wY, hwY, hEq⟩ := (hN₂_cyc δ).mp hδ
    have hδ1 : δ ⟨eX.val, heX_N₂⟩ = 1 := by simp [δ]
    have hwc_X : wY + c₀ ∈ Z_X := ⟨Z.add_mem hwY.1 hc₀, fun e hne ↦ by
      refine by_contra fun heX_not ↦ hne ?_
      have heY : e.val ∈ Y := ⟨e.property, heX_not⟩
      have heN₂ : e.val ∈ N₂.E := hN₂_E ▸ Or.inr heY
      have h0 := hEq ⟨e.val, heN₂⟩
      have hne_ex : e.val ≠ eX.val := fun h ↦ heX_notY (h ▸ heY)
      simpa [δ, hδ1, hne_ex] using h0⟩
    have hchar2 : wY + wY = 0 := funext fun e ↦ by
      have : ∀ t : ZMod 2, t + t = 0 := by decide
      exact this (wY e)
    have : c₀ = (wY + c₀) + wY := by rw [add_comm wY c₀, add_assoc, hchar2, add_zero]
    exact hc₀_not (this ▸ (Z_X ⊔ Z_Y).add_mem (Submodule.mem_sup_left hwc_X)
      (Submodule.mem_sup_right hwY))
  have heX_notColoop : ¬ N₂.IsColoop eX.val := fun hc ↦ by
    let x : N₂.E → ZMod 2 := fun e ↦ c₀ ⟨e.val, hN₂_sub e.property⟩
    have hx_mem : x ∈ N₂.binaryCycleSpace := (hN₂_cyc x).mpr
      ⟨0, Z_Y.zero_mem, fun e ↦ by simp [x, hc₀_eX1]⟩
    have h0 := apply_eq_zero_of_isColoop_of_mem_binaryCycleSpace (e := ⟨eX.val, heX_N₂⟩) hc hx_mem
    exact hc₀_eX h0
  -- Step 6: Relabel `N₁, N₂` onto `Option α` identifying `eY ↦ none` and `eX ↦ none`.
  let f₁ : α → Option α := fun a ↦ if a = eY.val then none else some a
  let f₂ : α → Option α := fun a ↦ if a = eX.val then none else some a
  have hf₁ : InjOn f₁ N₁.E := fun a _ b _ h ↦ by
    dsimp only [f₁] at h
    by_cases ha : a = eY.val <;> by_cases hb : b = eY.val
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceIte] at h; cases h
    · simp only [ha, hb, ↓reduceIte] at h; cases h
    · simp only [ha, hb, ↓reduceIte] at h; exact Option.some.inj h
  have hf₂ : InjOn f₂ N₂.E := fun a _ b _ h ↦ by
    dsimp only [f₂] at h
    by_cases ha : a = eX.val <;> by_cases hb : b = eX.val
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceIte] at h; cases h
    · simp only [ha, hb, ↓reduceIte] at h; cases h
    · simp only [ha, hb, ↓reduceIte] at h; exact Option.some.inj h
  let M₁ : Matroid (Option α) := N₁.map f₁ hf₁
  let M₂ : Matroid (Option α) := N₂.map f₂ hf₂
  let iso₁ : N₁.Iso M₁ := isoMap N₁ hf₁
  let iso₂ : N₂.Iso M₂ := isoMap N₂ hf₂
  have hM₁_E : M₁.E = insert none (some '' X) := by
    rw [map_ground, hN₁_E]
    ext y; simp only [mem_image, mem_insert_iff]
    constructor
    · rintro ⟨a, rfl | haX, rfl⟩
      · left; simp [f₁]
      · right; exact ⟨a, haX, by simp [f₁, show a ≠ eY.val from fun h ↦ heY_notX (h ▸ haX)]⟩
    · rintro (rfl | ⟨a, haX, rfl⟩)
      · exact ⟨eY.val, Or.inl rfl, by simp [f₁]⟩
      · exact ⟨a, Or.inr haX, by simp [f₁, show a ≠ eY.val from fun h ↦ heY_notX (h ▸ haX)]⟩
  have hM₂_E : M₂.E = insert none (some '' Y) := by
    rw [map_ground, hN₂_E]
    ext y; simp only [mem_image, mem_insert_iff]
    constructor
    · rintro ⟨a, rfl | haY, rfl⟩
      · left; simp [f₂]
      · right; exact ⟨a, haY, by simp [f₂, show a ≠ eX.val from fun h ↦ heX_notY (h ▸ haY)]⟩
    · rintro (rfl | ⟨a, haY, rfl⟩)
      · exact ⟨eX.val, Or.inl rfl, by simp [f₂]⟩
      · exact ⟨a, Or.inr haY, by simp [f₂, show a ≠ eX.val from fun h ↦ heX_notY (h ▸ haY)]⟩
  have hM₁_fin : M₁.Finite := ⟨by rw [hM₁_E]; exact (hXfin.image some).insert none⟩
  have hM₂_fin : M₂.Finite := ⟨by rw [hM₂_E]; exact (hYfin.image some).insert none⟩
  have hM₁_bin : M₁.IsBinary := iso₁.isBinary_iff.mp hN₁_bin
  have hM₂_bin : M₂.IsBinary := iso₂.isBinary_iff.mp hN₂_bin
  have hM₁_inter_M₂ : M₁.E ∩ M₂.E = {none} := by
    rw [hM₁_E, hM₂_E]; ext y; simp only [mem_inter_iff, mem_insert_iff, mem_image,
      mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨a, haX, rfl⟩, h2⟩
      · rfl
      · rcases h2 with h2 | ⟨b, hbY, hEq⟩
        · cases h2
        · exact (disjoint_left.mp hXY_disj haX ((Option.some.inj hEq) ▸ hbY)).elim
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hM₁_card : 3 ≤ M₁.E.ncard := by
    have hEq := iso₁.ncard_image (X := N₁.E) Subset.rfl
    rw [iso₁.image_ground] at hEq
    omega
  have hM₂_card : 3 ≤ M₂.E.ncard := by
    have hEq := iso₂.ncard_image (X := N₂.E) Subset.rfl
    rw [iso₂.image_ground] at hEq
    omega
  have himg₁ : iso₁.image {eY.val} = {none} := by
    ext y
    simp only [Iso.image_def, mem_image, Subtype.exists, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, ⟨a, ha, rfl, hEq⟩, rfl⟩
      have hv := congr_arg Subtype.val hEq
      change ((isoMap N₁ hf₁).toEquiv ⟨eY.val, ha⟩).val = w at hv
      rw [isoMap_toEquiv_coe] at hv
      simpa only [f₁, ↓reduceIte] using hv.symm
    · rintro rfl
      refine ⟨none, hM₁_E ▸ mem_insert _ _, ⟨eY.val, heY_N₁, rfl, Subtype.ext ?_⟩, rfl⟩
      change ((isoMap N₁ hf₁).toEquiv ⟨eY.val, heY_N₁⟩).val = none
      rw [isoMap_toEquiv_coe]; simp [f₁]
  have himg₂ : iso₂.image {eX.val} = {none} := by
    ext y
    simp only [Iso.image_def, mem_image, Subtype.exists, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, ⟨a, ha, rfl, hEq⟩, rfl⟩
      have hv := congr_arg Subtype.val hEq
      change ((isoMap N₂ hf₂).toEquiv ⟨eX.val, ha⟩).val = w at hv
      rw [isoMap_toEquiv_coe] at hv
      simpa only [f₂, ↓reduceIte] using hv.symm
    · rintro rfl
      refine ⟨none, hM₂_E ▸ mem_insert _ _, ⟨eX.val, heX_N₂, rfl, Subtype.ext ?_⟩, rfl⟩
      change ((isoMap N₂ hf₂).toEquiv ⟨eX.val, heX_N₂⟩).val = none
      rw [isoMap_toEquiv_coe]; simp [f₂]
  have hM₁_nl : ¬ M₁.IsLoop none := fun hl ↦ heY_notLoop <| by
    rw [← singleton_dep, ← iso₁.dep_image_iff (singleton_subset_iff.mpr heY_N₁), himg₁]
    exact hl.dep
  have hM₁_nc : ¬ M₁.IsColoop none := fun hc ↦ heY_notColoop <| by
    rw [← dual_isLoop_iff_isColoop, ← singleton_dep,
      ← iso₁.dual.dep_image_iff (singleton_subset_iff.mpr heY_N₁), Iso.dual_image, himg₁]
    exact hc.dual_isLoop.dep
  have hM₂_nl : ¬ M₂.IsLoop none := fun hl ↦ heX_notLoop <| by
    rw [← singleton_dep, ← iso₂.dep_image_iff (singleton_subset_iff.mpr heX_N₂), himg₂]
    exact hl.dep
  have hM₂_nc : ¬ M₂.IsColoop none := fun hc ↦ heX_notColoop <| by
    rw [← dual_isLoop_iff_isColoop, ← singleton_dep,
      ← iso₂.dual.dep_image_iff (singleton_subset_iff.mpr heX_N₂), Iso.dual_image, himg₂]
    exact hc.dual_isLoop.dep
  have htwo : IsBinaryTwoSum M₁ M₂ none :=
    ⟨hM₁_fin, hM₂_fin, hM₁_bin, hM₂_bin, hM₁_inter_M₂, hM₁_card, hM₂_card,
      hM₁_nl, hM₁_nc, hM₂_nl, hM₂_nc⟩
  -- Step 7: Show `binarySum M₁ M₂ = M.map some some_injective.injOn`, hence `≂ M`!
  let M' : Matroid (Option α) := M.map some (Option.some_injective α).injOn
  have hM'_E : M₁.E ∆ M₂.E = M'.E := by
    have hgr := htwo.ground_eq_union
    rw [binarySum_ground] at hgr
    rw [hgr, hM₁_E, hM₂_E, map_ground, ← hXY_union, image_union]
    have h1 : insert (none : Option α) (some '' X) \ {none} = some '' X := by
      rw [insert_sdiff_self_of_notMem]; rintro ⟨_, _, h⟩; cases h
    have h2 : insert (none : Option α) (some '' Y) \ {none} = some '' Y := by
      rw [insert_sdiff_self_of_notMem]; rintro ⟨_, _, h⟩; cases h
    rw [h1, h2]
  have hM'_fin : M'.Finite := ⟨by rw [map_ground]; exact M.ground_finite.image some⟩
  have hM'_bin : M'.IsBinary := (isoMap M (Option.some_injective α).injOn).isBinary_iff.mp hbin
  have : Finite ↑(M₁.E ∆ M₂.E) := (hM'_E ▸ hM'_fin.ground_finite).to_subtype
  have : Finite M'.E := hM'_fin.ground_finite.to_subtype
  have hsum_eq : binarySum M₁ M₂ = M' := by
    rw [← ofBinaryCycleSpace_binaryCycleSpace_eq hM'_bin]
    refine ofBinaryCycleSpace_eq_of_ground_eq hM'_E fun z ↦ ?_
    rw [mem_binarySumCycleSpace, mem_map_binaryCycleSpace_iff hbin]
    let zM : M.E → ZMod 2 :=
        fun e ↦ z ⟨some e.val, by rw [map_ground]; exact mem_image_of_mem _ e.property⟩
    change (∃ x₁ ∈ M₁.binaryCycleSpace, ∃ x₂ ∈ M₂.binaryCycleSpace,
        zeroExt x₁ + zeroExt x₂ =
            zeroExt (fun e : ↑(M₁.E ∆ M₂.E) ↦ z ⟨e.val, hM'_E ▸ e.property⟩)) ↔
      zM ∈ Z
    have hz_ext : zeroExt (fun e : ↑(M₁.E ∆ M₂.E) ↦ z ⟨e.val, hM'_E ▸ e.property⟩) = zeroExt z := by
      ext y; by_cases hy : y ∈ M₁.E ∆ M₂.E
      · simp [zeroExt_of_mem _ hy, zeroExt_of_mem _ (hM'_E ▸ hy)]
      · have hy' : y ∉ M'.E := by rwa [← hM'_E]
        simp [zeroExt_of_notMem _ hy, zeroExt_of_notMem _ hy']
    rw [hz_ext]
    have hnone_M₁ : (none : Option α) ∈ M₁.E := hM₁_E ▸ mem_insert _ _
    have hnone_M₂ : (none : Option α) ∈ M₂.E := hM₂_E ▸ mem_insert _ _
    have hnone_notM' : (none : Option α) ∉ M'.E := by
      rw [map_ground]; rintro ⟨_, _, h⟩; cases h
    have hneg2 : ∀ t : ZMod 2, -t = t := by decide
    have hchar2 : ∀ t : ZMod 2, t + t = 0 := by decide
    constructor
    · rintro ⟨x₁, hx₁, x₂, hx₂, hxz⟩
      have hx₁' := (mem_map_binaryCycleSpace_iff hN₁_bin hf₁).mp hx₁
      have hx₂' := (mem_map_binaryCycleSpace_iff hN₂_bin hf₂).mp hx₂
      obtain ⟨wX, hwX, hwX_eq⟩ := (hN₁_cyc _).mp hx₁'
      obtain ⟨wY, hwY, hwY_eq⟩ := (hN₂_cyc _).mp hx₂'
      have hxp : x₁ ⟨none, hnone_M₁⟩ = x₂ ⟨none, hnone_M₂⟩ := by
        have hv := congr_fun hxz none
        simp only [Pi.add_apply, zeroExt_of_mem _ hnone_M₁, zeroExt_of_mem _ hnone_M₂,
          zeroExt_of_notMem _ hnone_notM'] at hv
        have := eq_neg_of_add_eq_zero_left hv
        rwa [hneg2] at this
      let a := x₁ ⟨none, hnone_M₁⟩
      have ha1 : x₁ ⟨f₁ eY.val, by rw [map_ground]; exact mem_image_of_mem f₁ heY_N₁⟩ = a := by
        congr 1; exact Subtype.ext (by simp [f₁])
      have ha2 : x₂ ⟨f₂ eX.val, by rw [map_ground]; exact mem_image_of_mem f₂ heX_N₂⟩ = a := by
        have hsub : (⟨f₂ eX.val, by rw [map_ground]; exact mem_image_of_mem f₂ heX_N₂⟩ : M₂.E) =
            ⟨none, hnone_M₂⟩ := Subtype.ext (by simp [f₂])
        rw [hsub, ← hxp]
      have hzM_eq : zM = wX + wY + a • c₀ := by
        ext e
        by_cases heX : e.val ∈ X
        · have he_neY : e.val ≠ eY.val := fun h ↦ heY_notX (h ▸ heX)
          have hwY0 : wY e = 0 := by_contra fun hn ↦ disjoint_left.mp hXY_disj heX (hwY.2 e hn)
          have h1 := hwX_eq ⟨e.val, hN₁_E ▸ Or.inr heX⟩
          rw [ha1] at h1
          have hnotM₂ : some e.val ∉ M₂.E := by
            rw [hM₂_E]; rintro (h | ⟨b, hbY, hEq⟩)
            · cases h
            · exact disjoint_left.mp hXY_disj heX ((Option.some.inj hEq) ▸ hbY)
          have hmemM₁ : some e.val ∈ M₁.E := hM₁_E ▸ Or.inr (mem_image_of_mem some heX)
          have hmemM' : some e.val ∈ M'.E := by
              rw [map_ground]; exact mem_image_of_mem some e.property
          have hv := congr_fun hxz (some e.val)
          simp only [Pi.add_apply, zeroExt_of_mem _ hmemM₁, zeroExt_of_notMem _ hnotM₂,
            add_zero, zeroExt_of_mem _ hmemM'] at hv
          have hf1e : f₁ e.val = some e.val := by simp [f₁, he_neY]
          have hmemf1 : f₁ e.val ∈ M₁.E := by
            rw [map_ground]; exact mem_image_of_mem f₁ (hN₁_E ▸ Or.inr heX)
          have hsub1 : (⟨f₁ e.val, hmemf1⟩ : M₁.E) = ⟨some e.val, hmemM₁⟩ := Subtype.ext hf1e
          have h1' : (wX + a • c₀) e = x₁ ⟨some e.val, hmemM₁⟩ := by
            rw [← hsub1]; exact h1
          simp only [Pi.add_apply, hwY0, add_zero]
          exact hv.symm.trans h1'.symm
        · have heY : e.val ∈ Y := ⟨e.property, heX⟩
          have he_neX : e.val ≠ eX.val := fun h ↦ heX_notY (h ▸ heY)
          have hwX0 : wX e = 0 := by_contra fun hn ↦ disjoint_left.mp hXY_disj (hwX.2 e hn) heY
          have h2 := hwY_eq ⟨e.val, hN₂_E ▸ Or.inr heY⟩
          rw [ha2] at h2
          have hnotM₁ : some e.val ∉ M₁.E := by
            rw [hM₁_E]; rintro (h | ⟨b, hbX, hEq⟩)
            · cases h
            · exact disjoint_left.mp hXY_disj ((Option.some.inj hEq) ▸ hbX) heY
          have hmemM₂ : some e.val ∈ M₂.E := hM₂_E ▸ Or.inr (mem_image_of_mem some heY)
          have hmemM' : some e.val ∈ M'.E := by
              rw [map_ground]; exact mem_image_of_mem some e.property
          have hv := congr_fun hxz (some e.val)
          simp only [Pi.add_apply, zeroExt_of_notMem _ hnotM₁, zeroExt_of_mem _ hmemM₂,
            zero_add, zeroExt_of_mem _ hmemM'] at hv
          have hf2e : f₂ e.val = some e.val := by simp [f₂, he_neX]
          have hmemf2 : f₂ e.val ∈ M₂.E := by
            rw [map_ground]; exact mem_image_of_mem f₂ (hN₂_E ▸ Or.inr heY)
          have hsub2 : (⟨f₂ e.val, hmemf2⟩ : M₂.E) = ⟨some e.val, hmemM₂⟩ := Subtype.ext hf2e
          have h2' : (wY + a • c₀) e = x₂ ⟨some e.val, hmemM₂⟩ := by
            rw [← hsub2]; exact h2
          simp only [Pi.add_apply, hwX0, zero_add]
          exact hv.symm.trans h2'.symm
      rw [hzM_eq]
      exact Z.add_mem (Z.add_mem hwX.1 hwY.1) (Z.smul_mem a hc₀)
    · intro hzM
      have hdecomp : ∃ wX ∈ Z_X, ∃ wY ∈ Z_Y, ∃ a : ZMod 2, zM = wX + wY + a • c₀ := by
        rcases hcodim1 c₀ hc₀ hc₀_not zM hzM with hsup | hsup
        · obtain ⟨wX, hwX, wY, hwY, hEq⟩ := Submodule.mem_sup.mp hsup
          exact ⟨wX, hwX, wY, hwY, 0, by simp [hEq]⟩
        · obtain ⟨wX, hwX, wY, hwY, hEq⟩ := Submodule.mem_sup.mp hsup
          have hcc : c₀ + c₀ = 0 := funext fun e ↦ hchar2 (c₀ e)
          exact ⟨wX, hwX, wY, hwY, 1, by rw [one_smul, hEq, add_assoc, hcc, add_zero]⟩
      obtain ⟨wX, hwX, wY, hwY, a, hzM_eq⟩ := hdecomp
      let x₁ : M₁.E → ZMod 2 := fun y ↦ match hy_eq : y.val with
        | none => a
        | some e => z ⟨some e, by
            rw [map_ground]
            have hy1 : y.val ∈ M₁.E := y.property
            rw [hy_eq, hM₁_E] at hy1
            rcases hy1 with h | ⟨b, hbX, hEq⟩
            · cases h
            · exact mem_image_of_mem some (hXE ((Option.some.inj hEq) ▸ hbX))⟩
      let x₂ : M₂.E → ZMod 2 := fun y ↦ match hy_eq : y.val with
        | none => a
        | some e => z ⟨some e, by
            rw [map_ground]
            have hy2 : y.val ∈ M₂.E := y.property
            rw [hy_eq, hM₂_E] at hy2
            rcases hy2 with h | ⟨b, hbY, hEq⟩
            · cases h
            · exact mem_image_of_mem some (hYE ((Option.some.inj hEq) ▸ hbY))⟩
      refine ⟨x₁, (mem_map_binaryCycleSpace_iff hN₁_bin hf₁).mpr ((hN₁_cyc _).mpr ⟨wX, hwX, ?_⟩),
        x₂, (mem_map_binaryCycleSpace_iff hN₂_bin hf₂).mpr ((hN₂_cyc _).mpr ⟨wY, hwY, ?_⟩), ?_⟩
      · intro e
        have ha1 : x₁ ⟨f₁ eY.val, by rw [map_ground]; exact mem_image_of_mem f₁ heY_N₁⟩ = a := by
          simp [x₁, f₁]
        rw [ha1]
        have he1 : e.val ∈ insert eY.val X := hN₁_E ▸ e.property
        rcases he1 with h | heX
        · have hwXeY : wX eY = 0 :=
            by_contra fun hn ↦ disjoint_left.mp hXY_disj (hwX.2 eY hn) (hBY.subset heY_mem)
          simp only [Pi.add_apply, h, hwXeY, zero_add, Pi.smul_apply, smul_eq_mul, hc₀_eY1,
            mul_one, x₁, f₁, ↓reduceIte]
        · have hne : e.val ≠ eY.val := fun h ↦ heY_notX (h ▸ heX)
          have hwY0 : wY ⟨e.val, hN₁_sub e.property⟩ = 0 :=
            by_contra fun hn ↦ disjoint_left.mp hXY_disj heX (hwY.2 _ hn)
          have hzval := congr_fun hzM_eq ⟨e.val, hN₁_sub e.property⟩
          simp only [Pi.add_apply, hwY0, add_zero] at hzval
          simpa only [Pi.add_apply, x₁, f₁, hne, ↓reduceIte, zM] using hzval.symm
      · intro e
        have ha2 : x₂ ⟨f₂ eX.val, by rw [map_ground]; exact mem_image_of_mem f₂ heX_N₂⟩ = a := by
          simp [x₂, f₂]
        rw [ha2]
        have he2 : e.val ∈ insert eX.val Y := hN₂_E ▸ e.property
        rcases he2 with h | heY
        · have hwYeX : wY eX = 0 :=
            by_contra fun hn ↦ disjoint_left.mp hXY_disj (hBX.subset heX_mem) (hwY.2 eX hn)
          simp only [Pi.add_apply, h, hwYeX, zero_add, Pi.smul_apply, smul_eq_mul, hc₀_eX1,
            mul_one, x₂, f₂, ↓reduceIte]
        · have hne : e.val ≠ eX.val := fun h ↦ heX_notY (h ▸ heY)
          have hwX0 : wX ⟨e.val, hN₂_sub e.property⟩ = 0 :=
            by_contra fun hn ↦ disjoint_left.mp hXY_disj (hwX.2 _ hn) heY
          have hzval := congr_fun hzM_eq ⟨e.val, hN₂_sub e.property⟩
          simp only [Pi.add_apply, hwX0, zero_add] at hzval
          simpa only [Pi.add_apply, x₂, f₂, hne, ↓reduceIte, zM] using hzval.symm
      · ext y
        simp only [Pi.add_apply]
        cases y with
        | none =>
          simp only [zeroExt_of_mem _ hnone_M₁, zeroExt_of_mem _ hnone_M₂,
            zeroExt_of_notMem _ hnone_notM', x₁, x₂, hchar2]
        | some e =>
          by_cases heX : e ∈ X
          · have h1 : some e ∈ M₁.E := hM₁_E ▸ Or.inr (mem_image_of_mem some heX)
            have h2 : some e ∉ M₂.E := by
              rw [hM₂_E]; rintro (h | ⟨b, hbY, hEq⟩)
              · cases h
              · exact disjoint_left.mp hXY_disj heX ((Option.some.inj hEq) ▸ hbY)
            have hM' : some e ∈ M'.E := by rw [map_ground]; exact mem_image_of_mem some (hXE heX)
            simp only [zeroExt_of_mem _ h1, zeroExt_of_notMem _ h2, add_zero,
              zeroExt_of_mem _ hM', x₁]
          · by_cases heY : e ∈ Y
            · have h1 : some e ∉ M₁.E := by
                rw [hM₁_E]; rintro (h | ⟨b, hbX, hEq⟩)
                · cases h
                · exact disjoint_left.mp hXY_disj ((Option.some.inj hEq) ▸ hbX) heY
              have h2 : some e ∈ M₂.E := hM₂_E ▸ Or.inr (mem_image_of_mem some heY)
              have hM' : some e ∈ M'.E := by rw [map_ground]; exact mem_image_of_mem some (hYE heY)
              simp only [zeroExt_of_notMem _ h1, zeroExt_of_mem _ h2, zero_add,
                zeroExt_of_mem _ hM', x₂]
            · have h1 : some e ∉ M₁.E := by
                rw [hM₁_E]; rintro (h | ⟨b, hbX, hEq⟩)
                · cases h
                · exact heX ((Option.some.inj hEq) ▸ hbX)
              have h2 : some e ∉ M₂.E := by
                rw [hM₂_E]; rintro (h | ⟨b, hbY, hEq⟩)
                · cases h
                · exact heY ((Option.some.inj hEq) ▸ hbY)
              have hM' : some e ∉ M'.E := by
                rw [map_ground]; rintro ⟨b, hbE, hEq⟩
                have heE : e ∈ M.E := (Option.some.inj hEq) ▸ hbE
                exact heY ⟨heE, heX⟩
              simp only [zeroExt_of_notMem _ h1, zeroExt_of_notMem _ h2, add_zero,
                zeroExt_of_notMem _ hM']
  refine ⟨M₁, M₂, htwo, ⟨hsum_eq ▸ (isoMap M (Option.some_injective α).injOn).symm⟩,
    ⟨N₁, hN₁_minor, by omega, ⟨iso₁⟩⟩, ⟨N₂, hN₂_minor, by omega, ⟨iso₂⟩⟩⟩

/-- Every connected finite matroid on at most `3` elements is graphic. -/
theorem isGraphic_of_connected_of_ncard_le_three {M : Matroid α} [M.Finite]
    (hconn : M.Connected) (hcard : M.E.ncard ≤ 3) : M.IsGraphic := by
  classical
  -- Helper: parallel edges between `false` and `true` on `Bool` realize uniform rank `1`.
  have hpar_graphic : ∀ (S : Set α), (∀ I, M.Indep I ↔ I ⊆ S ∧ I.ncard ≤ 1) →
      M.E = S → M.IsGraphic := by
    intro S hI hE
    let G : Graph Bool α :=
      { vertexSet := Set.univ
        edgeSet := S
        IsLink := fun e x y ↦ e ∈ S ∧ ((x = false ∧ y = true) ∨ (x = true ∧ y = false))
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦
          ⟨h.1, h.2.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦ by
          rcases h1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp
        edge_mem_iff_exists_isLink := fun e ↦
          ⟨fun he ↦ ⟨false, true, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h⟩ ↦ h.1⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
    have hEfin : E(G).Finite := by change S.Finite; rw [← hE]; exact M.ground_finite
    have : Finite E(G) := hEfin.to_subtype
    suffices hEq : M = G.cycleMatroid from hEq ▸ IsGraphic.of_cycleMatroid G
    rw [cycleMatroid_eq_vectorMatroid_zmod_two G]
    refine ext_indep hE fun I hIS ↦ ?_
    have hI_S : I ⊆ S := hE ▸ hIS
    have hI_EG : I ⊆ E(G) := hI_S
    rw [hI, vectorMatroid_indep_iff, and_iff_right hI_S, and_iff_right hI_EG]
    have hv : ∀ e ∈ S, graphIncVec G e = fun _ ↦ 1 := fun e he ↦ funext fun b ↦ by
      have hl : G.IsLink e false true := ⟨he, Or.inl ⟨rfl, rfl⟩⟩
      rw [graphIncVec_of_isLink hl b]; cases b <;> simp
    constructor
    · intro hle
      refine linearIndependent_iff'.mpr fun s c hsum x hxs ↦ ?_
      have hs_sub : s = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxs, fun y _ ↦ by
        have h1 : ({x.val, y.val} : Set α).ncard ≤ 1 :=
          (ncard_le_ncard (pair_subset x.property y.property) (hEfin.subset hI_EG)).trans hle
        by_contra hne
        have h2 := ncard_pair (show x.val ≠ y.val from fun h ↦ hne (Subtype.ext h.symm))
        omega⟩
      subst hs_sub
      have h0 := congr_fun hsum false
      simp only [Finset.sum_singleton, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hv x.val (hI_S x.property), mul_one, Pi.zero_apply] at h0
      exact h0
    · intro hli
      by_contra hgt
      push Not at hgt
      obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (by omega : I.ncard ≠ 0)
      obtain ⟨b, hb, hba⟩ := nonempty_of_ncard_ne_zero (by
        have := ncard_sdiff_singleton_add_one ha (hEfin.subset hI_EG)
        omega : (I \ {a}).ncard ≠ 0)
      have hab : a ≠ b := Ne.symm hba
      have hsum : ∑ x ∈ ({⟨a, ha⟩, ⟨b, hb⟩} : Finset I),
          (1 : ZMod 2) • graphIncVec G x.val = 0 := by
        have hne : (⟨a, ha⟩ : I) ≠ ⟨b, hb⟩ := fun h ↦ hab (congr_arg Subtype.val h)
        rw [Finset.sum_pair hne]
        ext v; simp only [Pi.add_apply, one_smul, hv a (hI_S ha), hv b (hI_S hb), Pi.zero_apply]
        exact (by decide : (1 : ZMod 2) + 1 = 0)
      exact one_ne_zero (linearIndependent_iff'.mp hli {⟨a, ha⟩, ⟨b, hb⟩} (fun _ ↦ 1) hsum
        ⟨a, ha⟩ (Finset.mem_insert_self _ _))
  -- Split by `M.E.ncard ∈ {0, 1, 2, 3}`.
  rcases Nat.le_succ_iff.mp hcard with hle2 | h3
  · rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
    · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
      · have hE0 : M.E = ∅ := (ncard_eq_zero M.ground_finite).mp (Nat.eq_zero_of_le_zero h0)
        have hEq : M = freeOn ∅ := ext_indep (by simp [hE0]) fun I hI ↦ by
          rw [hE0, subset_empty_iff] at hI; subst hI; simp
        exact hEq ▸ isGraphic_freeOn ∅
      · obtain ⟨a, haE⟩ := ncard_eq_one.mp h1
        by_cases hl : M.IsLoop a
        · have hEq : M = loopyOn {a} := ext_indep (by simp [haE]) fun I hI ↦ by
            rw [haE, subset_singleton_iff_eq] at hI
            rcases hI with rfl | rfl
            · simp
            · simp [hl.dep.not_indep]
          have hg_loopy : (loopyOn ({a} : Set α)).IsGraphic := by
            have hc := isCographic_freeOn ({a} : Set α)
            rw [isCographic_def, freeOn_dual_eq] at hc
            exact hc
          exact hEq ▸ hg_loopy
        · have hEq : M = freeOn {a} := ext_indep (by simp [haE]) fun I hI ↦ by
            rw [haE, subset_singleton_iff_eq] at hI
            rcases hI with rfl | rfl
            · simp
            · have haM : a ∈ M.E := haE ▸ rfl
              have hia : M.Indep {a} := indep_singleton.mpr ((not_isLoop_iff haM).mp hl)
              simp [hia]
          exact hEq ▸ isGraphic_freeOn {a}
    · -- `M.E.ncard = 2`, connected ⇒ no loops and no coloops ⇒ uniform rank `1`.
      have hnl : ∀ e ∈ M.E, ¬ M.IsLoop e := fun e _ hl ↦
        (connected_iff_forall_not_isTutteSeparation_one.mp hconn {e})
          (isTutteSeparation_one_iff.mpr
            ⟨hl.isSeparator_singleton, (singleton_nonempty e).ne_empty,
             fun hEq ↦ by rw [← hEq, ncard_singleton] at h2; omega⟩)
      have hnc : ∀ e ∈ M.E, ¬ M.IsColoop e := fun e _ hc ↦
        (connected_iff_forall_not_isTutteSeparation_one.mp hconn {e})
          (isTutteSeparation_one_iff.mpr
            ⟨dual_isSeparator_iff.mp hc.dual_isLoop.isSeparator_singleton,
             (singleton_nonempty e).ne_empty,
             fun hEq ↦ by rw [← hEq, ncard_singleton] at h2; omega⟩)
      refine hpar_graphic M.E (fun I ↦ ⟨fun hI ↦ ⟨hI.subset_ground, ?_⟩, fun ⟨hIE, hle1⟩ ↦ ?_⟩) rfl
      · by_contra hgt
        push Not at hgt
        have hEq : I = M.E := eq_of_subset_of_ncard_le hI.subset_ground (by omega) M.ground_finite
        have hM_rk : M.rank = M.E.ncard := by
          have := hI.rk_eq_ncard
          rw [hEq, rk_ground] at this
          exact this
        obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
        exact hnc a ha (isColoop_iff_forall_mem_isBase.mpr fun B hB ↦
          (eq_of_subset_of_ncard_le hB.subset_ground
            (by rw [hB.ncard_eq_rank, hM_rk]) M.ground_finite) ▸ ha)
      · rcases Nat.eq_zero_or_pos I.ncard with h0 | hpos
        · rw [(ncard_eq_zero (M.ground_finite.subset hIE)).mp h0]; exact M.empty_indep
        · obtain ⟨a, rfl⟩ := ncard_eq_one.mp (by omega : I.ncard = 1)
          have ha : a ∈ M.E := hIE rfl
          exact indep_singleton.mpr ((not_isLoop_iff ha).mp (hnl a ha))
  · -- `M.E.ncard = 3`, connected ⇒ no loops and no coloops ⇒ rank `1` (3 parallel edges)
    -- or rank `2` (triangle `C_3` on `Fin 3`).
    have hnl : ∀ e ∈ M.E, ¬ M.IsLoop e := fun e _ hl ↦
      (connected_iff_forall_not_isTutteSeparation_one.mp hconn {e})
        (isTutteSeparation_one_iff.mpr
          ⟨hl.isSeparator_singleton, (singleton_nonempty e).ne_empty,
           fun hEq ↦ by rw [← hEq, ncard_singleton] at h3; omega⟩)
    have hnc : ∀ e ∈ M.E, ¬ M.IsColoop e := fun e _ hc ↦
      (connected_iff_forall_not_isTutteSeparation_one.mp hconn {e})
        (isTutteSeparation_one_iff.mpr
          ⟨dual_isSeparator_iff.mp hc.dual_isLoop.isSeparator_singleton,
           (singleton_nonempty e).ne_empty,
           fun hEq ↦ by rw [← hEq, ncard_singleton] at h3; omega⟩)
    have hrk_pos : 1 ≤ M.rank := by
      obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
      have hind : M.Indep {a} := indep_singleton.mpr ((not_isLoop_iff ha).mp (hnl a ha))
      have h1 : ({a} : Set α).ncard ≤ M.rank := hind.rk_eq_ncard ▸ M.rk_le_rank {a}
      rw [ncard_singleton] at h1
      exact h1
    have hrk_lt : M.rank < 3 := by
      by_contra hge
      push Not at hge
      obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
      exact hnc a ha (isColoop_iff_forall_mem_isBase.mpr fun B' hB' ↦
        (eq_of_subset_of_ncard_le hB'.subset_ground
          (by rw [hB'.ncard_eq_rank]; omega) M.ground_finite) ▸ ha)
    rcases (by omega : M.rank = 1 ∨ M.rank = 2) with hrk1 | hrk2
    · refine hpar_graphic M.E (fun I ↦ ⟨fun hI ↦ ⟨hI.subset_ground, by
        have h1 : I.ncard ≤ M.rank := hI.rk_eq_ncard ▸ M.rk_le_rank I
        omega⟩, fun ⟨hIE, hle1⟩ ↦ ?_⟩) rfl
      rcases Nat.eq_zero_or_pos I.ncard with h0 | hpos
      · rw [(ncard_eq_zero (M.ground_finite.subset hIE)).mp h0]; exact M.empty_indep
      · obtain ⟨a, rfl⟩ := ncard_eq_one.mp (by omega : I.ncard = 1)
        have ha : a ∈ M.E := hIE rfl
        exact indep_singleton.mpr ((not_isLoop_iff ha).mp (hnl a ha))
    · -- Rank `2` on `3` elements with no coloops: every `2`-subset is independent (`M ≂ M(C_3)`).
      have hind_iff : ∀ I, M.Indep I ↔ I ⊆ M.E ∧ I.ncard ≤ 2 := fun I ↦ by
        refine ⟨fun hI ↦ ⟨hI.subset_ground, by
          have h1 : I.ncard ≤ M.rank := hI.rk_eq_ncard ▸ M.rk_le_rank I; omega⟩,
          fun ⟨hIE, hle2⟩ ↦ ?_⟩
        by_contra hdep
        have hI2 : I.ncard = 2 := by
          rcases (by omega : I.ncard = 0 ∨ I.ncard = 1 ∨ I.ncard = 2) with h0 | h1 | h2
          · rw [(ncard_eq_zero (M.ground_finite.subset hIE)).mp h0] at hdep
            exact (hdep M.empty_indep).elim
          · obtain ⟨a, rfl⟩ := ncard_eq_one.mp h1
            have ha : a ∈ M.E := hIE rfl
            exact (hdep (indep_singleton.mpr ((not_isLoop_iff ha).mp (hnl a ha)))).elim
          · exact h2
        have hrkI : M.rk I ≤ 1 := by
          obtain ⟨J, hJ⟩ := M.exists_isBasis I hIE
          have hJlt : J.ncard < I.ncard := ncard_lt_ncard
            (ssubset_iff_subset_ne.mpr ⟨hJ.subset, fun hEq ↦ hdep (hEq ▸ hJ.indep)⟩)
            (M.ground_finite.subset hIE)
          rw [hJ.rk_eq_ncard]; omega
        obtain ⟨c, hc⟩ := nonempty_of_ncard_ne_zero (by
          have := ncard_sdiff_add_ncard_of_subset hIE M.ground_finite
          omega : (M.E \ I).ncard ≠ 0)
        have hE_eq : M.E \ {c} = I := by
          refine (eq_of_subset_of_ncard_le (subset_sdiff_singleton hIE hc.2) ?_
            (M.ground_finite.sdiff)).symm
          have h1 := ncard_sdiff_singleton_add_one hc.1 M.ground_finite
          omega
        refine hnc c hc.1 (isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by_contra fun hcB ↦ ?_)
        have hBI : B ⊆ I := hE_eq ▸ subset_sdiff_singleton hB.subset_ground hcB
        have hle : B.ncard ≤ M.rk I := hB.indep.rk_eq_ncard ▸ M.rk_mono hBI
        rw [hB.ncard_eq_rank] at hle; omega
      -- Realize `M` by the triangle `C_3` on `Fin 3`!
      obtain ⟨a, haE⟩ := nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
      obtain ⟨b, hbE, hba⟩ := nonempty_of_ncard_ne_zero (by
        have := ncard_sdiff_singleton_add_one haE M.ground_finite
        omega : (M.E \ {a}).ncard ≠ 0)
      obtain ⟨c, hcE, hc_not⟩ := nonempty_of_ncard_ne_zero (by
        have h1 := ncard_sdiff_add_ncard_of_subset (pair_subset haE hbE) M.ground_finite
        have h2 := ncard_pair (Ne.symm hba)
        omega : (M.E \ {a, b}).ncard ≠ 0)
      have hab : a ≠ b := Ne.symm hba
      have hac : a ≠ c := fun h ↦ hc_not (Or.inl h.symm)
      have hbc : b ≠ c := fun h ↦ hc_not (Or.inr h.symm)
      have hE_eq : M.E = {a, b, c} := by
        refine (eq_of_subset_of_ncard_le (by rintro x (rfl | rfl | rfl) <;> assumption) ?_
          M.ground_finite).symm
        have h1 : ({b, c} : Set α).ncard = 2 := ncard_pair hbc
        have h2 : a ∉ ({b, c} : Set α) := by simp [hab, hac]
        rw [ncard_insert_of_notMem h2 (finite_singleton c |>.insert b), h1]; omega
      let G : Graph (Fin 3) α :=
        { vertexSet := Set.univ
          edgeSet := M.E
          IsLink := fun e x y ↦
            (e = a ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
            (e = b ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))) ∨
            (e = c ∧ ((x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = 2)))
          isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2.elim (fun ⟨p, q⟩ ↦ Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ ↦ Or.inl ⟨q, p⟩)⟩
            · exact Or.inr (Or.inl ⟨h1,
                h2.elim (fun ⟨p, q⟩ ↦ Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ ↦ Or.inl ⟨q, p⟩)⟩)
            · exact Or.inr (Or.inr ⟨h1,
                h2.elim (fun ⟨p, q⟩ ↦ Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ ↦ Or.inl ⟨q, p⟩)⟩)⟩
          eq_or_eq_of_isLink_of_isLink := fun e _ _ _ _ h1 h2 ↦ by
            rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
            rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
            · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            · exact (hab h2).elim
            · exact (hac h2).elim
            · exact (hab h2.symm).elim
            · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            · exact (hbc h2).elim
            · exact (hac h2.symm).elim
            · exact (hbc h2.symm).elim
            · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          edge_mem_iff_exists_isLink := fun e ↦ by
            rw [hE_eq]; constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨0, 1, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
              · exact ⟨1, 2, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
              · exact ⟨2, 0, Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
            · rintro ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp
          left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
      have : Finite E(G) := M.ground_finite.to_subtype
      suffices hEq : M = G.cycleMatroid from hEq ▸ IsGraphic.of_cycleMatroid G
      rw [cycleMatroid_eq_vectorMatroid_zmod_two G]
      refine ext_indep rfl fun I hIE ↦ ?_
      rw [hind_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
      have hva : graphIncVec G a = fun v : Fin 3 ↦
          (if v = 0 then 1 else 0) + (if v = 1 then 1 else 0) :=
        funext fun v ↦ by
          rw [graphIncVec_of_isLink (show G.IsLink a 0 1 from Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) v]
          convert rfl
      have hvb : graphIncVec G b = fun v : Fin 3 ↦
          (if v = 1 then 1 else 0) + (if v = 2 then 1 else 0) :=
        funext fun v ↦ by
          rw [graphIncVec_of_isLink
            (show G.IsLink b 1 2 from Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)) v]
          convert rfl
      have hvc : graphIncVec G c = fun v : Fin 3 ↦
          (if v = 2 then 1 else 0) + (if v = 0 then 1 else 0) :=
        funext fun v ↦ by
          rw [graphIncVec_of_isLink
            (show G.IsLink c 2 0 from Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)) v]
          convert rfl
      constructor
      · intro hle2
        refine linearIndependent_iff'.mpr fun s g hsum x hxs ↦ ?_
        have hnot_all : ¬ (a ∈ I ∧ b ∈ I ∧ c ∈ I) := fun ⟨haI, hbI, hcI⟩ ↦ by
          have hsub : M.E ⊆ I := by rw [hE_eq]; rintro t (rfl | rfl | rfl) <;> assumption
          have := ncard_le_ncard hsub (M.ground_finite.subset hIE); omega
        have hsum_v : ∀ v : Fin 3, ∑ y ∈ s, g y * graphIncVec G y.val v = 0 := fun v ↦ by
          have := congr_fun hsum v
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
        -- Every element of `s` is one of `a, b, c`; evaluate at vertices `0, 1, 2`.
        let ga : ZMod 2 := if h : ∃ y ∈ s, y.val = a then g h.choose else 0
        let gb : ZMod 2 := if h : ∃ y ∈ s, y.val = b then g h.choose else 0
        let gc : ZMod 2 := if h : ∃ y ∈ s, y.val = c then g h.choose else 0
        have hval : ∀ y ∈ s,
            (y.val = a → g y = ga) ∧ (y.val = b → g y = gb) ∧ (y.val = c → g y = gc) :=
                fun y hys ↦ by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
          · have hex : ∃ z ∈ s, z.val = a := ⟨y, hys, h⟩
            simp only [ga, hex, ↓reduceDIte]
            congr 1; exact Subtype.ext (h.trans hex.choose_spec.2.symm)
          · have hex : ∃ z ∈ s, z.val = b := ⟨y, hys, h⟩
            simp only [gb, hex, ↓reduceDIte]
            congr 1; exact Subtype.ext (h.trans hex.choose_spec.2.symm)
          · have hex : ∃ z ∈ s, z.val = c := ⟨y, hys, h⟩
            simp only [gc, hex, ↓reduceDIte]
            congr 1; exact Subtype.ext (h.trans hex.choose_spec.2.symm)
        have hzero_missing : ga = 0 ∨ gb = 0 ∨ gc = 0 := by
          by_contra! hall
          refine hnot_all ⟨?_, ?_, ?_⟩
          · have hex : ∃ z ∈ s, z.val = a := by_contra fun hn ↦ hall.1 (by simp [ga, hn])
            exact hex.choose_spec.2 ▸ hex.choose.property
          · have hex : ∃ z ∈ s, z.val = b := by_contra fun hn ↦ hall.2.1 (by simp [gb, hn])
            exact hex.choose_spec.2 ▸ hex.choose.property
          · have hex : ∃ z ∈ s, z.val = c := by_contra fun hn ↦ hall.2.2 (by simp [gc, hn])
            exact hex.choose_spec.2 ▸ hex.choose.property
        have hsum_eq : ∀ v : Fin 3, ∑ y ∈ s, g y * graphIncVec G y.val v =
            ga * graphIncVec G a v + gb * graphIncVec G b v + gc * graphIncVec G c v := fun v ↦ by
          have hterm : ∀ (e : α) (ge : ZMod 2),
              (ge = if h : ∃ y ∈ s, y.val = e then g h.choose else 0) →
              ∑ y ∈ s.filter (fun y : I ↦ y.val = e), g y * graphIncVec G y.val v =
                ge * graphIncVec G e v := fun e ge hge ↦ by
            by_cases hex : ∃ y ∈ s, y.val = e
            · obtain ⟨y₀, hy₀s, hy₀e⟩ := hex
              have hfilt : s.filter (fun y : I ↦ y.val = e) = {y₀} :=
                Finset.eq_singleton_iff_unique_mem.mpr
                  ⟨Finset.mem_filter.mpr ⟨hy₀s, hy₀e⟩,
                   fun y hy ↦ Subtype.ext ((Finset.mem_filter.mp hy).2.trans hy₀e.symm)⟩
              rw [hfilt, Finset.sum_singleton, hy₀e, hge]
              have hex' : ∃ y ∈ s, y.val = e := ⟨y₀, hy₀s, hy₀e⟩
              simp only [hex', ↓reduceDIte]
              congr 2; exact Subtype.ext (hy₀e.trans hex'.choose_spec.2.symm)
            · have hfilt : s.filter (fun y : I ↦ y.val = e) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun y hys hye ↦ hex ⟨y, hys, hye⟩
              rw [hfilt, Finset.sum_empty, hge]; simp [hex]
          have hunion : s = (s.filter fun y : I ↦ y.val = a) ∪
              ((s.filter fun y : I ↦ y.val = b) ∪ (s.filter fun y : I ↦ y.val = c)) := by
            ext y; simp only [Finset.mem_union, Finset.mem_filter]
            refine ⟨fun hy ↦ ?_, fun h ↦ by rcases h with h | h | h <;> exact h.1⟩
            have hyE : y.val ∈ M.E := hIE y.property
            rw [hE_eq] at hyE
            rcases hyE with h | h | h
            · exact Or.inl ⟨hy, h⟩
            · exact Or.inr (Or.inl ⟨hy, h⟩)
            · exact Or.inr (Or.inr ⟨hy, h⟩)
          have hd1 : Disjoint (s.filter fun y : I ↦ y.val = a)
              ((s.filter fun y : I ↦ y.val = b) ∪ (s.filter fun y : I ↦ y.val = c)) :=
            Finset.disjoint_left.mpr fun y h1 h2 ↦ by
              rw [Finset.mem_filter] at h1
              rcases Finset.mem_union.mp h2 with h2 | h2
              · exact hab (h1.2.symm.trans (Finset.mem_filter.mp h2).2)
              · exact hac (h1.2.symm.trans (Finset.mem_filter.mp h2).2)
          have hd2 : Disjoint (s.filter fun y : I ↦ y.val = b) (s.filter fun y : I ↦ y.val = c) :=
            Finset.disjoint_left.mpr fun y h1 h2 ↦
              hbc ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          conv_lhs => rw [hunion]
          rw [Finset.sum_union hd1, Finset.sum_union hd2, hterm a ga rfl, hterm b gb rfl,
            hterm c gc rfl, add_assoc]
        have he0 := hsum_v 0; rw [hsum_eq 0, hva, hvb, hvc] at he0
        have he1 := hsum_v 1; rw [hsum_eq 1, hva, hvb, hvc] at he1
        have he2 := hsum_v 2; rw [hsum_eq 2, hva, hvb, hvc] at he2
        simp only [Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_one, mul_zero] at he0 he1 he2
        have hsolve : ∀ x y z : ZMod 2,
            x + z = 0 → x + y = 0 → y + z = 0 → (x = 0 ∨ y = 0 ∨ z = 0) →
            x = 0 ∧ y = 0 ∧ z = 0 := by decide
        have hall0 := hsolve ga gb gc he0 he1 he2 hzero_missing
        have hxE : x.val ∈ M.E := hIE x.property
        rw [hE_eq] at hxE
        rcases hxE with h | h | h
        · rw [(hval x hxs).1 h]; exact hall0.1
        · rw [(hval x hxs).2.1 h]; exact hall0.2.1
        · rw [(hval x hxs).2.2 h]; exact hall0.2.2
      · intro hli
        by_contra hgt
        push Not at hgt
        have hIE_eq : I = M.E := eq_of_subset_of_ncard_le hIE (by omega) M.ground_finite
        have haI : a ∈ I := hIE_eq ▸ haE
        have hbI : b ∈ I := hIE_eq ▸ hbE
        have hcI : c ∈ I := hIE_eq ▸ hcE
        let xa : I := ⟨a, haI⟩; let xb : I := ⟨b, hbI⟩; let xc : I := ⟨c, hcI⟩
        have h1 : xa ≠ xb := fun h ↦ hab (congr_arg Subtype.val h)
        have h2 : xa ≠ xc := fun h ↦ hac (congr_arg Subtype.val h)
        have h3 : xb ≠ xc := fun h ↦ hbc (congr_arg Subtype.val h)
        have hsum : ∑ y ∈ ({xa, xb, xc} : Finset I), (1 : ZMod 2) • graphIncVec G y.val = 0 := by
          rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3]
          ext v; simp only [Pi.add_apply, one_smul, xa, xb, xc, hva, hvb, hvc, Pi.zero_apply]
          fin_cases v <;> decide
        exact one_ne_zero (linearIndependent_iff'.mp hli {xa, xb, xc} (fun _ ↦ 1) hsum xa
          (Finset.mem_insert_self _ _))

/-- **Reduction to `3`-connectedness**: a minor-minimal non-graphic finite binary matroid `M` is
Tutte `3`-connected and has at least `4` elements. -/
theorem threeConnected_of_minimal_not_isGraphic {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) (hng : ¬ M.IsGraphic)
    (hmin : ∀ N : Matroid α, N ≤m M → N.E.ncard < M.E.ncard → N.IsGraphic) :
    M.ThreeConnected ∧ 4 ≤ M.E.ncard := by
  have hconn : M.Connected := by
    rw [connected_iff_forall_not_isTutteSeparation_one]
    intro X h1
    obtain ⟨hsep, -, -⟩ := isTutteSeparation_one_iff.mp h1
    have hXE : X ⊆ M.E := hsep.subset_ground
    have hEq := hsep.eq_disjointSum
    have hM1_minor : M ↾ X ≤m M := by
      rw [← delete_compl hXE]; exact delete_minor M (M.E \ X)
    have hM2_minor : M ↾ (M.E \ X) ≤m M := by
      rw [← delete_compl sdiff_subset, sdiff_sdiff_cancel_left hXE]; exact delete_minor M X
    have hcard_sum : X.ncard + (M.E \ X).ncard = M.E.ncard := by
      rw [add_comm]; exact ncard_sdiff_add_ncard_of_subset hXE M.ground_finite
    have hXpos : 1 ≤ X.ncard := h1.le_ncard
    have hYpos : 1 ≤ (M.E \ X).ncard := h1.le_ncard_compl
    have hg1 : (M ↾ X).IsGraphic := hmin (M ↾ X) hM1_minor (by rw [restrict_ground_eq]; omega)
    have hg2 : (M ↾ (M.E \ X)).IsGraphic :=
      hmin (M ↾ (M.E \ X)) hM2_minor (by rw [restrict_ground_eq]; omega)
    have hdisj : Disjoint (M ↾ X).E (M ↾ (M.E \ X)).E := by
      rw [restrict_ground_eq, restrict_ground_eq]; exact disjoint_sdiff_self_right
    exact hng (hEq ▸ IsGraphic.disjointSum hdisj hg1 hg2)
  refine ⟨fun X ↦ ⟨connected_iff_forall_not_isTutteSeparation_one.mp hconn X, fun h2 ↦ ?_⟩, ?_⟩
  · obtain ⟨M₁, M₂, htwo, hiso, ⟨N₁, hN₁m, hN₁c, hiso₁⟩, ⟨N₂, hN₂m, hN₂c, hiso₂⟩⟩ :=
      exists_twoSum_of_isTutteSeparation_two hbin hconn h2
    have hg₁ : M₁.IsGraphic := hiso₁.isGraphic_iff.mp (hmin N₁ hN₁m hN₁c)
    have hg₂ : M₂.IsGraphic := hiso₂.isGraphic_iff.mp (hmin N₂ hN₂m hN₂c)
    exact hng (hiso.isGraphic_iff.mp (IsGraphic.binarySum_of_isBinaryTwoSum htwo hg₁ hg₂))
  · by_contra hlt
    exact hng (isGraphic_of_connected_of_ncard_le_three hconn (by omega))

end TwoSumDecomposition

end Matroid
