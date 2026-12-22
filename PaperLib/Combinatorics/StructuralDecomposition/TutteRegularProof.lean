/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import PaperLib.Combinatorics.StructuralDecomposition.GerardsReduction
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid

/-!
# Proof of Tutte's Excluded-Minor Characterization of Regular Matroids

This module bridges Gerards's matrix-level theorem (`Matrix.isRegularBinary_or_fanoBlock_minor`)
to finite binary matroids, establishing `Matroid.exists_isTotallyUnimodular_of_isBinary_not_fano`:
every finite binary matroid avoiding $F_7$ and $F_7^*$ as isomorphic minors is represented over
`ℚ` by a totally unimodular integer matrix with finitely many rows.

## Main results

- `Matroid.exists_isTotallyUnimodular_of_isBinary_not_fano`: every finite binary matroid with no
  isomorphic $F_7$-minor or $F_7^*$-minor admits a totally unimodular integer matrix
  representation over `ℚ`.
-/

open Matrix Function Set Submodule

namespace Matroid

universe u v

/-! ### 1. Local Isomorphic-Minor Helpers -/

section IsoMinorHelpers

private def HasIsoMinor' {α : Type u} {β : Type v} (M : Matroid α) (N : Matroid β) : Prop :=
  ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso N

private lemma HasIsoMinor'.of_isIso {α : Type u} {β : Type v} {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) : HasIsoMinor' M N :=
  ⟨M, .refl, h⟩

private lemma Iso.exists_isMinor_isIso' {α : Type u} {β : Type v} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {M' : Matroid α} (hM' : M' ≤m M) :
    ∃ N' : Matroid β, N' ≤m N ∧ M'.IsIso N' := by
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hM'.exists_eq_contract_delete_disjoint
  let eC := e.contract hC
  have hD' : D ⊆ (M ／ C).E := by rw [contract_ground]; exact subset_sdiff.mpr ⟨hD, hCD.symm⟩
  exact ⟨N ／ e.image C ＼ eC.image D, contract_delete_isMinor _ _ _, ⟨eC.delete hD'⟩⟩

private lemma HasIsoMinor'.trans {α : Type u} {β : Type v} {γ : Type*}
    {M : Matroid α} {N : Matroid β} {P : Matroid γ}
    (hMN : HasIsoMinor' M N) (hNP : HasIsoMinor' N P) : HasIsoMinor' M P := by
  obtain ⟨M₁, hM₁, ⟨e₁⟩⟩ := hMN
  obtain ⟨N₁, hN₁, hIso⟩ := hNP
  obtain ⟨M₂, hM₂, hM₂N₁⟩ := e₁.symm.exists_isMinor_isIso' hN₁
  exact ⟨M₂, hM₂.trans hM₁, hM₂N₁.symm.trans hIso⟩

private lemma IsMinor.dual_minor {α : Type u} {M' M : Matroid α} (h : M' ≤m M) : M'✶ ≤m M✶ := by
  obtain ⟨C, D, -, -, hCD, rfl⟩ := h.exists_eq_contract_delete_disjoint
  rw [dual_contract_delete, ← contract_delete_comm _ hCD.symm]
  exact contract_delete_isMinor _ _ _

private lemma HasIsoMinor'.dual {α : Type u} {β : Type v} {M : Matroid α} {N : Matroid β}
    (h : HasIsoMinor' M N) : HasIsoMinor' M✶ N✶ :=
  let ⟨M', hM', ⟨e⟩⟩ := h; ⟨M'✶, hM'.dual_minor, ⟨e.dual⟩⟩

private lemma IsIso.dual' {α : Type u} {β : Type v} {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) : M✶.IsIso N✶ :=
  let ⟨e⟩ := h; ⟨e.dual⟩

end IsoMinorHelpers

/-! ### 2. Standard Binary Matroids `[I_m | A]` and Standard Form -/

section StandardBinary

/-- The column vectors of `[I_m | A]` over `ZMod 2`, indexed by `Fin m ⊕ Fin n`. -/
private def standardBinaryVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Fin m ⊕ Fin n → (Fin m → ZMod 2) :=
  Sum.elim (fun i ↦ Pi.single i 1) (fun j i ↦ A i j)

/-- The standard binary vector matroid represented by `[I_m | A]` on `Fin m ⊕ Fin n`. -/
private noncomputable def standardBinaryMatroid {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matroid (Fin m ⊕ Fin n) :=
  vectorMatroid (ZMod 2) (standardBinaryVec A) Set.univ

private lemma standardBinaryMatroid_ground {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (standardBinaryMatroid A).E = Set.univ := rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private noncomputable def vectorMatroid_iso_of_equiv_linearMap {K : Type*} [DivisionRing K]
    {α : Type u} {β : Type v} {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {v : α → V} {w : β → W} {E : Set α} {F : Set β}
    (e : E ≃ F) (T : V →ₗ[K] W) (hT : Injective T)
    (hcomp : ∀ x : E, w (e x).val = T (v x.val)) :
    (vectorMatroid K v E).Iso (vectorMatroid K w F) := by
  let e' : (vectorMatroid K v E).E ≃ (vectorMatroid K w F).E := e
  refine Iso.ofForallIndep e' fun I ↦ ?_
  have hIE : ((↑) '' I : Set α) ⊆ E := by rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
  have hJF : ((↑) '' (e' '' I) : Set β) ⊆ F := by rintro b ⟨⟨b, hb⟩, _, rfl⟩; exact hb
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hJF]
  let g : ↑((↑) '' I : Set α) ≃ ↑((↑) '' (e' '' I) : Set β) :=
    { toFun := fun x ↦ ⟨(e' ⟨x.val, hIE x.property⟩).val, by
        obtain ⟨a, haI, ha_eq⟩ := x.property
        exact ⟨e' ⟨x.val, hIE x.property⟩, ⟨⟨x.val, hIE x.property⟩, (Subtype.ext ha_eq : a =
            ⟨x.val, hIE x.property⟩) ▸ haI,
          rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨(e'.symm ⟨y.val, hJF y.property⟩).val, by
        obtain ⟨b, ⟨a, haI, hab⟩, hb_eq⟩ := y.property
        have hb' : b = ⟨y.val, hJF y.property⟩ := Subtype.ext hb_eq
        have ha' : a = e'.symm ⟨y.val, hJF y.property⟩ := by
            rw [← hb', ← hab, Equiv.symm_apply_apply]
        exact ⟨e'.symm ⟨y.val, hJF y.property⟩, ha' ▸ haI, rfl⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; simpa using congrArg Subtype.val
            (e'.symm_apply_apply ⟨x.val, hIE x.property⟩)
      right_inv := fun y ↦ by
        apply Subtype.ext; simpa using congrArg Subtype.val
            (e'.apply_symm_apply ⟨y.val, hJF y.property⟩) }
  have hfn : (fun y : ↑((↑) '' (e' '' I) : Set β) ↦ w y.val) ∘ g =
      T ∘ (fun x : ↑((↑) '' I : Set α) ↦ v x.val) := by
    ext x; exact hcomp ⟨x.val, hIE x.property⟩
  change LinearIndependent K (fun x : ↑((↑) '' I : Set α) ↦ v x.val) ↔
    LinearIndependent K (fun y : ↑((↑) '' (e' '' I) : Set β) ↦ w y.val)
  rw [← linearIndependent_equiv g, hfn,
    LinearMap.linearIndependent_iff T (LinearMap.ker_eq_bot.mpr hT)]

/-- Every finite binary matroid is isomorphic to `standardBinaryMatroid A` for some `m × n`
binary matrix `A`. -/
private lemma exists_isIso_standardBinaryMatroid {α : Type u} {M : Matroid α} [M.Finite]
    (hb : M.IsBinary) :
    ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)), M.IsIso (standardBinaryMatroid A) := by
  classical
  obtain ⟨v, hv⟩ := hb
  have hEfin : M.E.Finite := M.ground_finite
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBE : B ⊆ M.E := hB.subset_ground
  have hBfin : B.Finite := hEfin.subset hBE
  have hCfin : (M.E \ B).Finite := hEfin.sdiff
  let _ : Fintype B := hBfin.fintype
  let _ : Fintype ↑(M.E \ B) := hCfin.fintype
  have hliB : LinearIndepOn (ZMod 2) v B := by
    have hI := hB.indep
    rw [hv, vectorMatroid_indep_iff] at hI
    exact hI.2
  have hspan_mem : ∀ x ∈ M.E, v x ∈ Submodule.span (ZMod 2) (v '' B) := by
    intro x hxE
    by_cases hxB : x ∈ B
    · exact Submodule.subset_span (Set.mem_image_of_mem v hxB)
    · by_contra hnot
      have hli_ins : LinearIndepOn (ZMod 2) v (insert x B) :=
        (linearIndepOn_insert hxB).mpr ⟨hliB, hnot⟩
      have hind_ins : M.Indep (insert x B) := by
        rw [hv, vectorMatroid_indep_iff]
        exact ⟨Set.insert_subset hxE hBE, hli_ins⟩
      have heq := hB.eq_of_subset_indep hind_ins (Set.subset_insert x B)
      exact hxB (heq ▸ Set.mem_insert x B)
  let m := Fintype.card B
  let n := Fintype.card ↑(M.E \ B)
  let eB : Fin m ≃ B := (Fintype.equivFin B).symm
  let eC : Fin n ≃ ↑(M.E \ B) := (Fintype.equivFin ↑(M.E \ B)).symm
  let S : Submodule (ZMod 2) (M.E →₀ ZMod 2) := Submodule.span (ZMod 2) (v '' B)
  let bvec : Fin m → S := fun i ↦
    ⟨v (eB i).val, Submodule.subset_span (Set.mem_image_of_mem v (eB i).property)⟩
  have hbvec_li : LinearIndependent (ZMod 2) bvec := by
    have h1 : LinearIndependent (ZMod 2) (fun i : Fin m ↦ v (eB i).val) :=
      hliB.comp (fun i ↦ eB i) eB.injective
    exact LinearIndependent.of_comp S.subtype h1
  have hbvec_span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range bvec) := by
    rintro ⟨u, hu⟩ _
    have hmap : Submodule.map S.subtype (Submodule.span (ZMod 2) (Set.range bvec)) = S := by
      rw [LinearMap.map_span, ← Set.image_univ, ← Set.image_comp]
      congr 1; ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply,
        Submodule.coe_subtype, bvec]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨(eB i).val, (eB i).property, hi⟩,
        fun ⟨a, ha, hza⟩ ↦ ⟨eB.symm ⟨a, ha⟩, by simp [hza]⟩⟩
    have hu' : u ∈ Submodule.map S.subtype (Submodule.span (ZMod 2) (Set.range bvec)) :=
      hmap.symm ▸ hu
    obtain ⟨w, hw, hw_eq⟩ := hu'
    exact (Subtype.ext hw_eq : w = ⟨u, hu⟩) ▸ hw
  let bS : Module.Basis (Fin m) (ZMod 2) S := Module.Basis.mk hbvec_li hbvec_span
  let φ : S ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    bS.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin m))
  have hφ_bvec : ∀ i : Fin m, φ (bvec i) = Pi.single i 1 := by
    intro i; ext k
    simp only [φ, LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
      show bvec i = bS i from (Module.Basis.mk_apply hbvec_li hbvec_span i).symm,
      Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
  let A : Matrix (Fin m) (Fin n) (ZMod 2) :=
    fun i j ↦ φ ⟨v (eC j).val, hspan_mem (eC j).val (eC j).property.1⟩ i
  refine ⟨m, n, A, ?_⟩
  let e : M.E ≃ (Set.univ : Set (Fin m ⊕ Fin n)) :=
    { toFun := fun x ↦
        ⟨if hxB : x.val ∈ B then .inl (eB.symm ⟨x.val, hxB⟩)
          else .inr (eC.symm ⟨x.val, x.property, hxB⟩), Set.mem_univ _⟩
      invFun := fun y ↦
        match y.val with
        | .inl i => ⟨(eB i).val, hBE (eB i).property⟩
        | .inr j => ⟨(eC j).val, (eC j).property.1⟩
      left_inv := fun x ↦ by
        by_cases hxB : x.val ∈ B <;> simp [hxB]
      right_inv := fun y ↦ by
        rcases y with ⟨i | j, hy⟩
        · simp [(eB i).property]
        · apply Subtype.ext
          simp only [(eC j).property.2, ↓reduceDIte]
          exact congrArg Sum.inr (eC.symm_apply_apply j) }
  let vS : α → S := fun x ↦ if hx : x ∈ M.E then ⟨v x, hspan_mem x hx⟩ else 0
  have hM_vS : M = vectorMatroid (ZMod 2) vS M.E := by
    have hvE : vectorMatroid (ZMod 2) v M.E = vectorMatroid (ZMod 2) vS M.E := by
      refine ext_indep rfl fun I hIE ↦ ?_
      rw [vectorMatroid_ground] at hIE
      rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
      have hcomp : (fun x : I ↦ v x.val) = S.subtype ∘ (fun x : I ↦ vS x.val) := by
        ext x; simp [vS, hIE x.property]
      change LinearIndependent (ZMod 2) (fun x : I ↦ v x.val) ↔
        LinearIndependent (ZMod 2) (fun x : I ↦ vS x.val)
      rw [hcomp, LinearMap.linearIndependent_iff S.subtype S.ker_subtype]
    exact hv.trans hvE
  suffices h : (vectorMatroid (ZMod 2) vS M.E).IsIso (standardBinaryMatroid A) by
    rwa [← hM_vS] at h
  refine ⟨vectorMatroid_iso_of_equiv_linearMap e φ.toLinearMap φ.injective fun x ↦ ?_⟩
  by_cases hxB : x.val ∈ B
  · have h1 : (e x).val = .inl (eB.symm ⟨x.val, hxB⟩) := by simp [e, hxB]
    rw [h1]
    have hx_eq : vS x.val = bvec (eB.symm ⟨x.val, hxB⟩) := by
      apply Subtype.ext; simp [vS, x.property, bvec]
    rw [hx_eq]
    simpa [standardBinaryVec] using (hφ_bvec (eB.symm ⟨x.val, hxB⟩)).symm
  · have h1 : (e x).val = .inr (eC.symm ⟨x.val, x.property, hxB⟩) := by simp [e, hxB]
    rw [h1]
    ext i
    simp [standardBinaryVec, A, vS, x.property]

end StandardBinary

/-! ### 3. Matrix Equivalences and Minors Preserve `standardBinaryMatroid` -/

section MatrixOperations

/-- Reindexing rows and columns of `A` produces an isomorphic standard binary matroid. -/
private lemma standardBinaryMatroid_iso_reindex {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) (ZMod 2))
    (e₁ : Fin m₂ ≃ Fin m₁) (e₂ : Fin n₂ ≃ Fin n₁) :
    (standardBinaryMatroid (A.submatrix e₁ e₂)).IsIso (standardBinaryMatroid A) := by
  let e : (Set.univ : Set (Fin m₂ ⊕ Fin n₂)) ≃ (Set.univ : Set (Fin m₁ ⊕ Fin n₁)) :=
    (Equiv.Set.univ _).trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.univ _).symm)
  let T : (Fin m₂ → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2) :=
    { toFun := fun x i ↦ x (e₁.symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT_inj : Injective T := fun x y hxy ↦ by
    ext i
    have h := congrFun hxy (e₁ i)
    simpa [T] using h
  refine ⟨vectorMatroid_iso_of_equiv_linearMap e T hT_inj fun x ↦ ?_⟩
  rcases x with ⟨i | j, _⟩
  · ext k
    simp only [e, Equiv.trans_apply, Equiv.Set.univ_apply, Equiv.Set.univ_symm_apply,
      Equiv.sumCongr_apply, Sum.map_inl, standardBinaryVec, Sum.elim_inl, T, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.single_apply, e₁.symm_apply_eq]
  · ext k
    simp only [e, Equiv.trans_apply, Equiv.Set.univ_apply, Equiv.Set.univ_symm_apply,
      Equiv.sumCongr_apply, Sum.map_inr, standardBinaryVec, Sum.elim_inr, T, LinearMap.coe_mk,
      AddHom.coe_mk, submatrix_apply, e₁.apply_symm_apply]

/-- Pivoting `A` on an entry `A p q = 1` produces an isomorphic standard binary matroid. -/
private lemma standardBinaryMatroid_iso_pivot {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (p : Fin m) (q : Fin n) (hpq : A p q = 1) :
    (standardBinaryMatroid (A.binPivot p q)).IsIso (standardBinaryMatroid A) := by
  let sw : Fin m ⊕ Fin n ≃ Fin m ⊕ Fin n := Equiv.swap (.inl p) (.inr q)
  let e : (Set.univ : Set (Fin m ⊕ Fin n)) ≃ (Set.univ : Set (Fin m ⊕ Fin n)) :=
    (Equiv.Set.univ _).trans (sw.trans (Equiv.Set.univ _).symm)
  let T : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun x i ↦ if i = p then x p else x i + A i q * x p
      map_add' := fun x y ↦ by ext i; by_cases hi : i = p <;> simp [hi]; ring
      map_smul' := fun c x ↦ by ext i; by_cases hi : i = p <;> simp [hi]; ring }
  have hT_invol : ∀ x, T (T x) = x := fun x ↦ by
    ext i
    by_cases hi : i = p
    · simp [T, hi]
    · simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceIte]
      rw [add_assoc, zmod2_add_self, add_zero]
  have hT_inj : Injective T := fun x y hxy ↦ by
    rw [← hT_invol x, ← hT_invol y, hxy]
  refine ⟨vectorMatroid_iso_of_equiv_linearMap e T hT_inj fun x ↦ ?_⟩
  rcases x with ⟨k | j, _⟩
  · by_cases hkp : k = p
    · subst hkp
      ext i
      have hsw : (e ⟨.inl k, Set.mem_univ _⟩).val = .inr q := by simp [e, sw]
      rw [hsw]
      by_cases hik : i = k
      · subst hik; simp [standardBinaryVec, T, hpq]
      · simp [standardBinaryVec, T, hik]
    · ext i
      have hsw : (e ⟨.inl k, Set.mem_univ _⟩).val = .inl k := by
        simp [e, sw, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hkp (Sum.inl.inj h)) Sum.inl_ne_inr]
      rw [hsw]
      by_cases hik : i = p
      · subst hik; simp [standardBinaryVec, T, Ne.symm hkp]
      · simp [standardBinaryVec, T, hik, Ne.symm hkp]
  · by_cases hjq : j = q
    · subst hjq
      ext i
      have hsw : (e ⟨.inr j, Set.mem_univ _⟩).val = .inl p := by simp [e, sw]
      rw [hsw]
      by_cases hip : i = p
      · subst hip; simp [standardBinaryVec, T, binPivot_apply_self, hpq]
      · simp only [standardBinaryVec, Sum.elim_inl, Sum.elim_inr, T, LinearMap.coe_mk,
          AddHom.coe_mk, hip, ↓reduceIte, binPivot_apply_self, binPivot_apply_col A p j i,
          Pi.single_eq_of_ne hip, hpq, mul_one]
        exact (zmod2_add_self (A i j)).symm
    · ext i
      have hsw : (e ⟨.inr j, Set.mem_univ _⟩).val = .inr j := by
        simp [e, sw, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h ↦ hjq (Sum.inr.inj h))]
      rw [hsw]
      by_cases hip : i = p
      · subst hip; simp [standardBinaryVec, T, binPivot_apply_row A i q j]
      · simp only [standardBinaryVec, Sum.elim_inr, T, LinearMap.coe_mk, AddHom.coe_mk,
          hip, ↓reduceIte, binPivot_apply_row A p q j, binPivot_apply_ne A hip hjq]
        rw [add_assoc, zmod2_add_self, add_zero]

/-- Auxiliary orthogonal complement step for duality of `standardBinaryMatroid`: if `B` is a basis
of `standardBinaryMatroid A`, then `Bᶜ` is a basis of `vectorMatroid (ZMod 2) u Set.univ` where
`u = [Aᵀ | I_n]`. -/
private lemma dual_standard_base_imp {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {B : Set (Fin m ⊕ Fin n)} (hB : (standardBinaryMatroid A).IsBase B) :
    (vectorMatroid (ZMod 2) (Sum.elim (fun i j ↦ A i j) (fun j ↦ Pi.single j 1))
      Set.univ).IsBase Bᶜ := by
  classical
  let v := standardBinaryVec A
  let u : Fin m ⊕ Fin n → (Fin n → ZMod 2) :=
    Sum.elim (fun i j ↦ A i j) (fun j ↦ Pi.single j 1)
  have hMv_base_inl : (standardBinaryMatroid A).IsBase (Set.range Sum.inl) := by
    have hli : LinearIndepOn (ZMod 2) v (Set.range Sum.inl) := by
      have h1 : LinearIndependent (ZMod 2) (fun i : Fin m ↦ Pi.single i (1 : ZMod 2)) :=
        Pi.linearIndependent_single_one (Fin m) (ZMod 2)
      let eI : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)) ≃ Fin m :=
        (Equiv.ofInjective Sum.inl Sum.inl_injective).symm
      rw [LinearIndepOn, ← linearIndependent_equiv eI.symm]
      exact h1
    have hind : (standardBinaryMatroid A).Indep (Set.range Sum.inl) :=
      vectorMatroid_indep_iff.mpr ⟨Set.subset_univ _, hli⟩
    refine hind.isBase_of_forall_insert fun e he ↦ ?_
    rw [standardBinaryMatroid, vectorMatroid_indep_iff]
    rintro ⟨_, hli'⟩
    have hmem : v e ∈ Submodule.span (ZMod 2) (v '' Set.range Sum.inl) := by
      have htop : Submodule.span (ZMod 2) (v '' Set.range Sum.inl) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ZMod 2) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hx]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨.inl i, ⟨i, rfl⟩, rfl⟩
      rw [htop]; trivial
    exact ((linearIndepOn_insert he.2).mp hli').2 hmem
  have hB_card : B.ncard = m := by
    have h1 := hB.encard_eq_encard_of_isBase hMv_base_inl
    have h2 : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).encard = m := by
      rw [← Set.image_univ, Sum.inl_injective.injOn.encard_image, Set.encard_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rw [h2] at h1
    simpa [Set.ncard] using congrArg ENat.toNat h1
  have hBc_card : Fintype.card (↑Bᶜ : Type) = n := by
    have hsum : B.ncard + Bᶜ.ncard = Fintype.card (Fin m ⊕ Fin n) := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
        Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [hB_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hsum
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    omega
  have hliB : LinearIndepOn (ZMod 2) v B := (vectorMatroid_indep_iff.mp hB.indep).2
  let T : (Fin n → ZMod 2) →ₗ[ZMod 2] (↑Bᶜ → ZMod 2) :=
    { toFun := fun y e ↦ dotProduct (u e.val) y
      map_add' := fun y₁ y₂ ↦ by ext e; simp [dotProduct_add]
      map_smul' := fun c y ↦ by ext e; simp [dotProduct_smul] }
  have hT_inj : Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hzero_Bc : ∀ e ∈ Bᶜ, dotProduct (u e) y = 0 := fun e he ↦
      congrFun (LinearMap.mem_ker.mp hy) ⟨e, he⟩
    have hsum_all : ∑ e : Fin m ⊕ Fin n, dotProduct (u e) y • v e = 0 := by
      ext i
      rw [Finset.sum_apply, Fintype.sum_sum_type]
      have hL : ∑ k : Fin m, (dotProduct (u (.inl k)) y • v (.inl k)) i =
          ∑ j : Fin n, A i j * y j := by
        simp only [Pi.smul_apply, smul_eq_mul, v, standardBinaryVec, Sum.elim_inl,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, u, dotProduct]
      have hR : ∑ j : Fin n, (dotProduct (u (.inr j)) y • v (.inr j)) i =
          ∑ j : Fin n, A i j * y j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdot_j : dotProduct (u (.inr j)) y = y j := by
          simp [u, dotProduct, Pi.single_apply]
        simp only [Pi.smul_apply, smul_eq_mul, hdot_j, v, standardBinaryVec, Sum.elim_inr,
          mul_comm]
      rw [hL, hR, zmod2_add_self]; rfl
    have hsum_B : ∑ e : B, dotProduct (u e.val) y • v e.val = 0 := by
      rw [← hsum_all]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ B))) (fun e _ he ↦ by
        have heBc : e ∈ Bᶜ := by simpa using he
        rw [hzero_Bc e heBc, zero_smul])]
      exact Finset.sum_bij (fun (x : B) _ ↦ x.val) (fun x _ ↦ by simp [x.property])
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, by simpa using hz⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hzero_B : ∀ e : B, dotProduct (u e.val) y = 0 := fun e ↦
      (Fintype.linearIndependent_iff.mp hliB) (fun x : B ↦ dotProduct (u x.val) y) hsum_B e
    ext j
    have hdot_j : dotProduct (u (.inr j)) y = y j := by
      simp [u, dotProduct, Pi.single_apply]
    rw [← hdot_j]
    by_cases hj : (Sum.inr j : Fin m ⊕ Fin n) ∈ B
    · exact hzero_B ⟨.inr j, hj⟩
    · exact hzero_Bc (.inr j) hj
  have hfinrank : Module.finrank (ZMod 2) (Fin n → ZMod 2) =
      Module.finrank (ZMod 2) (↑Bᶜ → ZMod 2) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, hBc_card]
  have hT_surj : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hT_inj
  have hliBc : LinearIndepOn (ZMod 2) u Bᶜ := by
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    intro c hc e₀
    obtain ⟨y, hy⟩ := hT_surj (Pi.single e₀ 1)
    have hcalc : ∑ e : ↑Bᶜ, c e * dotProduct (u e.val) y = 0 := by
      have hdot0 : dotProduct (∑ e : ↑Bᶜ, c e • u e.val) y = 0 := by rw [hc, zero_dotProduct]
      rw [← hdot0, sum_dotProduct]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
    have heval : ∀ e : ↑Bᶜ, dotProduct (u e.val) y =
        (Pi.single e₀ (1 : ZMod 2) : ↑Bᶜ → ZMod 2) e := fun e ↦ by
      simpa [T] using congrFun hy e
    simp only [heval, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcalc
    exact hcalc
  have hindBc : (vectorMatroid (ZMod 2) u Set.univ).Indep Bᶜ :=
    vectorMatroid_indep_iff.mpr ⟨Set.subset_univ _, hliBc⟩
  refine hindBc.isBase_of_forall_insert fun e he ↦ ?_
  rw [vectorMatroid_indep_iff]
  rintro ⟨_, hli'⟩
  have hcard_le := hli'.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at hcard_le
  have hcard_ins : Fintype.card ↑(insert e Bᶜ) = n + 1 := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card',
      Set.ncard_insert_of_notMem he.2 (Set.toFinite _), Set.ncard_eq_toFinset_card',
      Set.toFinset_card, hBc_card]
  omega

/-- Transposing `A` produces a standard binary matroid isomorphic to the dual of
`standardBinaryMatroid A`. -/
private lemma standardBinaryMatroid_iso_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (standardBinaryMatroid Aᵀ).IsIso (standardBinaryMatroid A)✶ := by
  let u : Fin m ⊕ Fin n → (Fin n → ZMod 2) :=
    Sum.elim (fun i j ↦ A i j) (fun j ↦ Pi.single j 1)
  have hdual_eq : (standardBinaryMatroid A)✶ = vectorMatroid (ZMod 2) u Set.univ := by
    refine ext_isBase rfl fun B hBE ↦ ?_
    rw [dual_isBase_iff (M := standardBinaryMatroid A) hBE, standardBinaryMatroid_ground,
      ← Set.compl_eq_univ_sdiff]
    constructor
    · intro hBc
      have h1 := dual_standard_base_imp A hBc
      simpa only [compl_compl] using h1
    · intro hB
      let sw : Fin n ⊕ Fin m ≃ Fin m ⊕ Fin n := Equiv.sumComm (Fin n) (Fin m)
      let hsw_iso : (standardBinaryMatroid Aᵀ).Iso (vectorMatroid (ZMod 2) u Set.univ) :=
        vectorMatroid_iso_of_equiv_linearMap
          ((Equiv.Set.univ _).trans (sw.trans (Equiv.Set.univ _).symm))
          LinearMap.id injective_id fun x ↦ by
            rcases x with ⟨j | i, _⟩ <;> ext k <;> simp [sw, u, standardBinaryVec]
      have hB_t : (standardBinaryMatroid Aᵀ).IsBase (hsw_iso.symm.image B) :=
        (hsw_iso.symm.isBase_image_iff (Set.subset_univ _)).mpr hB
      have hBc_t := dual_standard_base_imp Aᵀ hB_t
      let u' : Fin n ⊕ Fin m → (Fin m → ZMod 2) :=
        Sum.elim (fun j i ↦ Aᵀ j i) (fun i ↦ Pi.single i 1)
      let hsw_iso2 : (vectorMatroid (ZMod 2) u' Set.univ).Iso (standardBinaryMatroid A) :=
        vectorMatroid_iso_of_equiv_linearMap
          ((Equiv.Set.univ _).trans (sw.trans (Equiv.Set.univ _).symm))
          LinearMap.id injective_id fun x ↦ by
            rcases x with ⟨j | i, _⟩ <;> ext k <;> simp [sw, u', standardBinaryVec]
      have h1 : ∀ z, (hsw_iso.toEquiv z).val = sw z.val := fun _ ↦ rfl
      have h2 : ∀ z, (hsw_iso2.toEquiv z).val = sw z.val := fun _ ↦ rfl
      have himg_eq : hsw_iso2.image (hsw_iso.symm.image B)ᶜ = Bᶜ := by
        ext x
        constructor
        · rintro ⟨⟨a, _⟩, ⟨⟨a', ha'⟩, ha'_mem, ha'_eq⟩, rfl⟩ hxB
          have hax : sw a' = a := (h2 ⟨a', ha'⟩).symm.trans (congrArg Subtype.val ha'_eq)
          apply ha'_mem
          refine ⟨⟨a', Set.mem_univ _⟩, ⟨⟨a, Set.mem_univ _⟩, hxB, ?_⟩, rfl⟩
          apply hsw_iso.toEquiv.injective
          rw [Iso.symm_toEquiv, Equiv.apply_symm_apply]
          exact Subtype.ext (hax.symm.trans (h1 ⟨a', Set.mem_univ _⟩).symm)
        · intro hx
          refine ⟨⟨x, Set.mem_univ _⟩, ⟨⟨sw.symm x, Set.mem_univ _⟩, ?_, ?_⟩, rfl⟩
          · rintro ⟨⟨y, _⟩, ⟨⟨b, _⟩, hbB, hby⟩, hy_eq⟩
            have hbx : b = x := by
              have hval := congrArg (fun t ↦ (hsw_iso.toEquiv t).val) hby
              simp only [Iso.symm_toEquiv, Equiv.apply_symm_apply, h1] at hval
              have hy' : y = sw.symm x := hy_eq
              rw [hval, hy', Equiv.apply_symm_apply]
            exact hx (hbx ▸ hbB)
          · exact Subtype.ext ((h2 ⟨sw.symm x, Set.mem_univ _⟩).trans
              (Equiv.apply_symm_apply sw x))
      have h2 := (hsw_iso2.isBase_image_iff (Set.subset_univ _)).mpr hBc_t
      rwa [himg_eq] at h2
  rw [hdual_eq]
  let sw : Fin n ⊕ Fin m ≃ Fin m ⊕ Fin n := Equiv.sumComm (Fin n) (Fin m)
  refine ⟨vectorMatroid_iso_of_equiv_linearMap
    ((Equiv.Set.univ _).trans (sw.trans (Equiv.Set.univ _).symm))
    LinearMap.id injective_id fun x ↦ ?_⟩
  rcases x with ⟨j | i, _⟩ <;> ext k <;> simp [sw, u, standardBinaryVec]

/-- Taking an injective submatrix of `A` corresponds to an isomorphic minor of
`standardBinaryMatroid A` (contracting omitted rows and deleting omitted columns). -/
private lemma standardBinaryMatroid_hasIsoMinor_submatrix {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₂) (Fin n₂) (ZMod 2))
    (f : Fin m₁ → Fin m₂) (g : Fin n₁ → Fin n₂) (hf : Injective f) (hg : Injective g) :
    HasIsoMinor' (standardBinaryMatroid A) (standardBinaryMatroid (A.submatrix f g)) := by
  classical
  let C : Set (Fin m₂ ⊕ Fin n₂) := {x | ∃ i : Fin m₂, x = .inl i ∧ i ∉ Set.range f}
  let D : Set (Fin m₂ ⊕ Fin n₂) := {x | ∃ j : Fin n₂, x = .inr j ∧ j ∉ Set.range g}
  refine ⟨(standardBinaryMatroid A) ／ C ＼ D, contract_delete_isMinor _ C D, ?_⟩
  rw [standardBinaryMatroid, vectorMatroid_contract, vectorMatroid_delete, Set.inter_univ]
  let W : Submodule (ZMod 2) (Fin m₂ → ZMod 2) :=
    Submodule.span (ZMod 2) (standardBinaryVec A '' C)
  let π : (Fin m₂ → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2) :=
    { toFun := fun v a ↦ v (f a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : W = LinearMap.ker π := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl, hi⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext a
      have hne : f a ≠ i := fun h ↦ hi ⟨a, h⟩
      simp [π, standardBinaryVec, Pi.single_eq_of_ne hne]
    · intro v hv
      have hvf : ∀ a, v (f a) = 0 := fun a ↦ congrFun (LinearMap.mem_ker.mp hv) a
      have hv_sum : v = ∑ i : Fin m₂, v i • Pi.single i (1 : ZMod 2) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : i ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hi
        rw [hvf a, zero_smul]; exact W.zero_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, ⟨i, rfl, hi⟩, rfl⟩)
  let T : ((Fin m₂ → ZMod 2) ⧸ W) →ₗ[ZMod 2] (Fin m₁ → ZMod 2) :=
    Submodule.liftQ W π hker.le
  have hT_inj : Injective T :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' W π hker)
  let e : ((Set.univ \ C) \ D : Set (Fin m₂ ⊕ Fin n₂)) ≃ (Set.univ : Set (Fin m₁ ⊕ Fin n₁)) :=
    { toFun := fun x ↦
        match hx : x.val with
        | .inl i =>
          have hi : i ∈ Set.range f := by
            by_contra hni; exact x.property.1.2 ⟨i, hx, hni⟩
          ⟨.inl hi.choose, Set.mem_univ _⟩
        | .inr j =>
          have hj : j ∈ Set.range g := by
            by_contra hnj; exact x.property.2 ⟨j, hx, hnj⟩
          ⟨.inr hj.choose, Set.mem_univ _⟩
      invFun := fun y ↦
        match y.val with
        | .inl a => ⟨.inl (f a), ⟨Set.mem_univ _, fun ⟨i, h, hni⟩ ↦
            hni ⟨a, Sum.inl.inj h⟩⟩, fun ⟨_, h, _⟩ ↦ Sum.inl_ne_inr h⟩
        | .inr b => ⟨.inr (g b), ⟨Set.mem_univ _, fun ⟨_, h, _⟩ ↦ Sum.inr_ne_inl h⟩,
            fun ⟨j, h, hnj⟩ ↦ hnj ⟨b, Sum.inr.inj h⟩⟩
      left_inv := fun x ↦ by
        rcases x with ⟨i | j, hx⟩
        · apply Subtype.ext
          dsimp only
          have hi : i ∈ Set.range f := by
            by_contra hni; exact hx.1.2 ⟨i, rfl, hni⟩
          exact congrArg Sum.inl hi.choose_spec
        · apply Subtype.ext
          dsimp only
          have hj : j ∈ Set.range g := by
            by_contra hnj; exact hx.2 ⟨j, rfl, hnj⟩
          exact congrArg Sum.inr hj.choose_spec
      right_inv := fun y ↦ by
        rcases y with ⟨a | b, hy⟩
        · apply Subtype.ext
          dsimp only
          have hi : f a ∈ Set.range f := ⟨a, rfl⟩
          exact congrArg Sum.inl (hf hi.choose_spec)
        · apply Subtype.ext
          dsimp only
          have hj : g b ∈ Set.range g := ⟨b, rfl⟩
          exact congrArg Sum.inr (hg hj.choose_spec) }
  refine ⟨vectorMatroid_iso_of_equiv_linearMap e T hT_inj fun x ↦ ?_⟩
  rcases x with ⟨i | j, hx⟩
  · have hi : i ∈ Set.range f := by
      by_contra hni; exact hx.1.2 ⟨i, rfl, hni⟩
    have heq : (e ⟨.inl i, hx⟩).val = .inl hi.choose := rfl
    rw [heq]
    ext a
    change (Pi.single hi.choose (1 : ZMod 2) : Fin m₁ → ZMod 2) a =
      T (W.mkQ (standardBinaryVec A (.inl i))) a
    rw [show T (W.mkQ (standardBinaryVec A (.inl i))) = π (standardBinaryVec A (.inl i)) from
      Submodule.liftQ_apply W π (standardBinaryVec A (.inl i))]
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, standardBinaryVec, Sum.elim_inl,
      Pi.single_apply]
    by_cases ha : a = hi.choose
    · subst ha; simp [hi.choose_spec]
    · have hne : f a ≠ i := fun h ↦ ha (hf (h.trans hi.choose_spec.symm))
      simp [ha, hne]
  · have hj : j ∈ Set.range g := by
      by_contra hnj; exact hx.2 ⟨j, rfl, hnj⟩
    have heq : (e ⟨.inr j, hx⟩).val = .inr hj.choose := rfl
    rw [heq]
    ext a
    change (A.submatrix f g) a hj.choose =
      T (W.mkQ (standardBinaryVec A (.inr j))) a
    rw [show T (W.mkQ (standardBinaryVec A (.inr j))) = π (standardBinaryVec A (.inr j)) from
      Submodule.liftQ_apply W π (standardBinaryVec A (.inr j))]
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, standardBinaryVec, Sum.elim_inr,
      submatrix_apply, hj.choose_spec]

/-- Equivalent binary matrices represent isomorphic or dual-isomorphic standard binary matroids. -/
private lemma standardBinaryMatroid_iso_of_equiv {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    (h : IsBinaryMatrixEquiv A B) :
    (standardBinaryMatroid B).IsIso (standardBinaryMatroid A) ∨
      (standardBinaryMatroid B).IsIso (standardBinaryMatroid A)✶ := by
  induction h with
  | refl A => exact Or.inl (isIso_refl _)
  | reindex A e₁ e₂ => exact Or.inl (standardBinaryMatroid_iso_reindex A e₁ e₂)
  | pivot A p q hpq => exact Or.inl (standardBinaryMatroid_iso_pivot A p q hpq)
  | transpose A => exact Or.inr (standardBinaryMatroid_iso_transpose A)
  | trans _ _ ih₁ ih₂ =>
    rcases ih₂ with h₂ | h₂ <;> rcases ih₁ with h₁ | h₁
    · exact Or.inl (h₂.trans h₁)
    · exact Or.inr (h₂.trans h₁)
    · exact Or.inr (h₂.trans h₁.dual')
    · exact Or.inl (h₂.trans (by simpa only [dual_dual] using h₁.dual'))

/-- A binary matrix minor `B` of `A` yields an isomorphic minor `standardBinaryMatroid B` or its
dual inside `standardBinaryMatroid A`. -/
private lemma standardBinaryMatroid_hasIsoMinor_of_minor {m₁ n₁ m₂ n₂ : ℕ}
    {B : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} {A : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    (h : IsBinaryMatrixMinor B A) :
    HasIsoMinor' (standardBinaryMatroid A) (standardBinaryMatroid B) ∨
      HasIsoMinor' (standardBinaryMatroid A) (standardBinaryMatroid B)✶ := by
  induction h with
  | submatrix A f g hf hg =>
    exact Or.inl (standardBinaryMatroid_hasIsoMinor_submatrix A f g hf hg)
  | equiv heq =>
    rcases standardBinaryMatroid_iso_of_equiv heq with hiso | hiso
    · exact Or.inl (.of_isIso hiso.symm)
    · exact Or.inr (.of_isIso (by simpa only [dual_dual] using hiso.symm.dual'))
  | trans _ _ ih₁ ih₂ =>
    rcases ih₂ with h₂ | h₂ <;> rcases ih₁ with h₁ | h₁
    · exact Or.inl (h₂.trans h₁)
    · exact Or.inr (h₂.trans h₁)
    · exact Or.inr (h₂.trans h₁.dual)
    · exact Or.inl (h₂.trans (by simpa only [dual_dual] using h₁.dual))

end MatrixOperations

/-! ### 4. Fano Block Identification and Main Theorem -/

section MainTheorem

/-- The `3 × 4` Fano block represents a matroid isomorphic to `fanoMatroid`. -/
private lemma standardBinaryMatroid_fanoBlock_isIso :
    (standardBinaryMatroid fanoBlock).IsIso fanoMatroid := by
  let e0 : Fin 3 ⊕ Fin 4 ≃ Fin 7 :=
    { toFun := fun x ↦ match x with
        | .inl 0 => 0
        | .inl 1 => 1
        | .inl 2 => 2
        | .inr 0 => 4
        | .inr 1 => 3
        | .inr 2 => 5
        | .inr 3 => 6
      invFun := fun k ↦ match k with
        | 0 => .inl 0
        | 1 => .inl 1
        | 2 => .inl 2
        | 3 => .inr 1
        | 4 => .inr 0
        | 5 => .inr 2
        | 6 => .inr 3
      left_inv := by decide
      right_inv := by decide }
  let e : (Set.univ : Set (Fin 3 ⊕ Fin 4)) ≃ (Set.univ : Set (Fin 7)) :=
    (Equiv.Set.univ _).trans (e0.trans (Equiv.Set.univ _).symm)
  refine ⟨vectorMatroid_iso_of_equiv_linearMap e LinearMap.id injective_id fun x ↦ ?_⟩
  rcases x with ⟨a | b, -⟩
  · ext i
    change fanoVec (e0 (.inl a)) i = standardBinaryVec fanoBlock (.inl a) i
    fin_cases a <;> fin_cases i <;> decide
  · ext i
    change fanoVec (e0 (.inr b)) i = standardBinaryVec fanoBlock (.inr b) i
    fin_cases b <;> fin_cases i <;> decide

/-- **Regular Representation Theorem for Finite Binary Matroids Avoiding $F_7$ and $F_7^*$**:
every finite binary matroid with no isomorphic $F_7$-minor or $F_7^*$-minor is represented over
`ℚ` by a totally unimodular integer matrix with finitely many rows. -/
public theorem exists_isTotallyUnimodular_of_isBinary_not_fano {α : Type u} {M : Matroid α}
    [M.Finite] (hb : M.IsBinary)
    (hf : ¬ ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso fanoMatroid)
    (hfd : ¬ ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso fanoMatroid✶) :
    ∃ (m : ℕ) (A : Matrix (Fin m) α ℤ),
      A.IsTotallyUnimodular ∧ M = vectorMatroid ℚ (fun e i ↦ (A i e : ℚ)) M.E := by
  classical
  obtain ⟨m, n, A, ⟨e⟩⟩ := exists_isIso_standardBinaryMatroid hb
  have hno_fano : ¬ IsBinaryMatrixMinor fanoBlock A := by
    intro hmin
    have hM_to_std : HasIsoMinor' M (standardBinaryMatroid A) := .of_isIso ⟨e⟩
    rcases standardBinaryMatroid_hasIsoMinor_of_minor hmin with hm | hm
    · exact hf ((hM_to_std.trans hm).trans (.of_isIso standardBinaryMatroid_fanoBlock_isIso))
    · exact hfd ((hM_to_std.trans hm).trans
        (.of_isIso standardBinaryMatroid_fanoBlock_isIso.dual'))
  have hreg : A.IsRegularBinary :=
    (isRegularBinary_or_fanoBlock_minor A).resolve_right hno_fano
  obtain ⟨B, hBTU, hBSign⟩ := hreg
  let C : Matrix (Fin m) (Fin m ⊕ Fin n) ℤ := Matrix.fromCols 1 B
  have hCTU : C.IsTotallyUnimodular := hBTU.one_fromCols
  let C0 : Matrix (Fin m) ((Fin m ⊕ Fin n) ⊕ Unit) ℤ :=
    Matrix.fromCols C (Matrix.replicateCol Unit 0)
  have hC0_TU : C0.IsTotallyUnimodular :=
    (Matrix.fromCols_replicateCol0_isTotallyUnimodular_iff C).mpr hCTU
  let colMap : α → (Fin m ⊕ Fin n) ⊕ Unit := fun x ↦
    if hx : x ∈ M.E then .inl (e.toEquiv ⟨x, hx⟩).val else .inr ()
  let A_Z : Matrix (Fin m) α ℤ := C0.submatrix id colMap
  have hAZ_TU : A_Z.IsTotallyUnimodular := hC0_TU.submatrix id colMap
  have hcast : ∀ (x : α) (hx : x ∈ M.E),
      (fun i ↦ (A_Z i x : ZMod 2)) = standardBinaryVec A (e.toEquiv ⟨x, hx⟩).val := by
    intro x hx
    ext i
    simp only [A_Z, submatrix_apply, id_eq, colMap, hx, ↓reduceDIte, C0, Matrix.fromCols_apply_inl,
      C]
    cases h : (e.toEquiv ⟨x, hx⟩).val with
    | inl k =>
      simp only [Matrix.fromCols_apply_inl, Matrix.one_apply, standardBinaryVec, Sum.elim_inl,
        Pi.single_apply]
      by_cases hik : i = k
      · simp [hik]
      · simp [hik]
    | inr j =>
      simp only [Matrix.fromCols_apply_inr, standardBinaryVec, Sum.elim_inr]
      exact hBSign.2 i j
  have hM_mod2 : M = vectorMatroid (ZMod 2) (fun x i ↦ (A_Z i x : ZMod 2)) M.E := by
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [vectorMatroid_indep_iff, and_iff_right hIE, ← e.indep_image_iff hIE]
    change (vectorMatroid (ZMod 2) (standardBinaryVec A) Set.univ).Indep (e.image I) ↔ _
    rw [vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _)]
    let g : I ≃ ↑(e.image I) :=
      { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.val, hIE x.property⟩).val, by
          rw [Iso.image_def]
          exact ⟨e.toEquiv ⟨x.val, hIE x.property⟩, ⟨⟨x.val, hIE x.property⟩, x.property, rfl⟩,
              rfl⟩⟩
        invFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.val, Set.mem_univ _⟩).val, by
          obtain ⟨_, ⟨⟨a, haM⟩, haI, rfl⟩, hval⟩ := y.property
          have hsub : (⟨y.val, Set.mem_univ _⟩ : (standardBinaryMatroid A).E) =
              e.toEquiv ⟨a, haM⟩ := Subtype.ext hval.symm
          have ha_eq : (e.toEquiv.symm ⟨y.val, Set.mem_univ _⟩).val = a := by
            rw [hsub, Equiv.symm_apply_apply]
          exact ha_eq ▸ haI⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          dsimp only
          have h : (⟨(e.toEquiv ⟨x.val, hIE x.property⟩).val, Set.mem_univ _⟩ :
              (standardBinaryMatroid A).E) = e.toEquiv ⟨x.val, hIE x.property⟩ := rfl
          rw [h, Equiv.symm_apply_apply]
        right_inv := fun y ↦ by apply Subtype.ext; simp }
    have hfn : (fun x : I ↦ (fun i ↦ (A_Z i x.val : ZMod 2))) =
        (fun y : ↑(e.image I) ↦ standardBinaryVec A y.val) ∘ g := by
      ext x i
      exact congrFun (hcast x.val (hIE x.property)) i
    change LinearIndependent (ZMod 2) (fun y : ↑(e.image I) ↦ standardBinaryVec A y.val) ↔
      LinearIndependent (ZMod 2) (fun x : I ↦ (fun i ↦ (A_Z i x.val : ZMod 2)))
    rw [hfn, linearIndependent_equiv g]
  refine ⟨m, A_Z, hAZ_TU, ?_⟩
  exact hM_mod2.trans (vectorMatroid_int_eq_of_isTotallyUnimodular hAZ_TU M.E (ZMod 2)).symm

end MainTheorem

end Matroid
