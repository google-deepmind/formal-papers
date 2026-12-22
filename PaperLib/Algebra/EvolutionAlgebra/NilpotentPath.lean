module

public import PaperLib.Algebra.EvolutionAlgebra.NilpotentComplete

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Completeness of Nilpotent Path Evolution Algebras and Zero Extensions

Proof that every nilpotent path evolution algebra `OfMatrix (nilpotentPathMatrix s K)` over a
field `K` is complete, and that taking a direct product with a zero-matrix evolution algebra
preserves completeness:

1. **Nilpotent path algebras (`EvolutionAlgebra.isComplete_nilpotentPath`)**:
   Every finite-dimensional nilpotent path evolution algebra `OfMatrix (nilpotentPathMatrix s K)`
   over a field `K` is complete.
2. **Zero-algebra extensions (`EvolutionAlgebra.isComplete_prod_zero`)**:
   If `B` is a finite-dimensional complete evolution `K`-algebra and `ι` is a finite index type,
   then `B × OfMatrix (0 : Matrix ι ι K)` is complete.

## Main declarations

- `EvolutionAlgebra.isComplete_nilpotentPath`
- `EvolutionAlgebra.isComplete_prod_zero`

## Source correspondence

- Camacho, L. M., Khudoyberdiyev, A. Kh., and Omirov, B. A., *On the property of subalgebras
  of evolution algebras*, Algebr. Represent. Theory 22 (2019), no. 2, 281–296 (Theorem 4.2).
- García-Martínez, X. and Pérez-Rodríguez, A., *A note on complete evolution algebras* (2025).
- Extends `PaperLib.Algebra.EvolutionAlgebra.NilpotentComplete`.
-/

@[expose] public section

universe u v

namespace EvolutionAlgebra

section NilpotentPath

private lemma plenaryPow_nilpotentPath_spec {K : Type u} [Field K] {s : ℕ}
    (x : OfMatrix (nilpotentPathMatrix s K)) {r : ℕ}
    (hmin : ∀ j : Fin s, j.val < r → x j = 0) (hr : r < s) (_hrx : x ⟨r, hr⟩ ≠ 0) :
    ∀ m : ℕ, (hrm : r + m < s) →
      (∀ j : Fin s, j.val < r + m → NonAssocAlgebra.plenaryPow x (m + 1) j = 0) ∧
      NonAssocAlgebra.plenaryPow x (m + 1) ⟨r + m, hrm⟩ = x ⟨r, hr⟩ ^ (2 ^ m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.add_zero, pow_zero, pow_one]
    exact ⟨hmin, rfl⟩
  | succ m ih =>
    intro hrm
    obtain ⟨ih_lt, ih_eq⟩ := ih (by omega)
    rw [NonAssocAlgebra.plenaryPow_succ x (by omega)]
    set z := NonAssocAlgebra.plenaryPow x (m + 1)
    constructor
    · intro j hj
      rw [ofMatrix_mul_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [nilpotentPathMatrix_apply]
      split_ifs with hij
      · have hil : i.val < r + m := by omega
        rw [ih_lt i hil, zero_mul, mul_zero]
      · rw [zero_mul]
    · rw [ofMatrix_mul_apply, Finset.sum_eq_single ⟨r + m, by omega⟩]
      · rw [nilpotentPathMatrix_apply]
        have hidx_eq : r + (m + 1) = (⟨r + m, by omega⟩ : Fin s).val + 1 := by simp; omega
        simp only [hidx_eq, ↓reduceIte, one_mul, ih_eq, pow_succ, mul_two, pow_add]
      · intro i _ hne
        rw [nilpotentPathMatrix_apply]
        split_ifs with hij
        · exfalso
          have h1 : r + (m + 1) = i.val + 1 := hij
          exact hne (Fin.ext (by simp; omega))
        · rw [zero_mul]
      · intro hni; exact (hni (Finset.mem_univ _)).elim

/-- Every nilpotent path evolution algebra `OfMatrix (nilpotentPathMatrix s K)` over a field `K`
is complete. -/
theorem isComplete_nilpotentPath {K : Type u} [Field K] (s : ℕ) :
    IsComplete K (OfMatrix (nilpotentPathMatrix s K)) := by
  classical
  let A := OfMatrix (nilpotentPathMatrix s K)
  let b := stdBasis (nilpotentPathMatrix s K)
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis (nilpotentPathMatrix s K)
  refine ⟨isEvolutionAlgebra_ofMatrix _, fun S ↦ ?_⟩
  by_cases hex : ∃ i : Fin s, ∃ x ∈ S, x i ≠ 0
  · let P : Fin s → Prop := fun i ↦ ∃ x ∈ S, x i ≠ 0
    let filt := Finset.univ.filter P
    obtain ⟨i₀, hi₀⟩ := hex
    have hfilt_ne : filt.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let r : Fin s := filt.min' hfilt_ne
    have hr_prop : P r := (Finset.mem_filter.mp (filt.min'_mem hfilt_ne)).2
    obtain ⟨x, hxS, hxr⟩ := hr_prop
    have hmin : ∀ j : Fin s, j.val < r.val → ∀ y ∈ S, y j = 0 := by
      intro j hj y hyS
      by_contra hj0
      have hj_mem : j ∈ filt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨y, hyS, hj0⟩⟩
      exact Nat.not_lt_of_ge (Fin.le_def.mp (filt.min'_le j hj_mem)) hj
    have hb_mem : ∀ d : ℕ, ∀ k : ℕ, s - k = d → (hk : k < s) → r.val ≤ k → b ⟨k, hk⟩ ∈ S := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro k hdk hk hrk
        have hpl_mem : ∀ m : ℕ, NonAssocAlgebra.plenaryPow x (m + 1) ∈ S := by
          intro m
          induction m with
          | zero => simpa using hxS
          | succ m ihm =>
            rw [NonAssocAlgebra.plenaryPow_succ x (by omega)]
            exact S.mul_mem ihm ihm
        let m := k - r.val
        have hrm : r.val + m = k := by omega
        obtain ⟨hz_lt, hz_eq⟩ := plenaryPow_nilpotentPath_spec x (fun j hj ↦ hmin j hj x hxS)
          r.isLt hxr m (by omega)
        set z := NonAssocAlgebra.plenaryPow x (m + 1)
        have htail_mem : (∑ k' ∈ Finset.Ico (k + 1) s,
            if hk' : k' < s then z ⟨k', hk'⟩ • b ⟨k', hk'⟩ else 0) ∈ S := by
          refine S.sum_mem fun k' hk' ↦ ?_
          have hk'_gt : k < k' := (Finset.mem_Ico.mp hk').1
          have hk'_lt : k' < s := (Finset.mem_Ico.mp hk').2
          simp only [hk'_lt, ↓reduceDIte]
          exact S.smul_mem (z ⟨k', hk'_lt⟩) (ih (s - k') (by omega) k' rfl hk'_lt (by omega))
        have hdiff_eq : z - (∑ k' ∈ Finset.Ico (k + 1) s,
            if hk' : k' < s then z ⟨k', hk'⟩ • b ⟨k', hk'⟩ else 0) =
            z ⟨k, hk⟩ • b ⟨k, hk⟩ := by
          funext j
          rw [ofMatrix_sub_apply, ofMatrix_sum_apply, ofMatrix_smul_apply, stdBasis_apply]
          rcases Nat.lt_trichotomy j.val k with hlt | heq | hgt
          · have hzj : z j = 0 := hz_lt j (by omega)
            have hsum0 : (∑ k' ∈ Finset.Ico (k + 1) s,
                (if hk' : k' < s then z ⟨k', hk'⟩ • b ⟨k', hk'⟩ else 0) j) =
                0 := Finset.sum_eq_zero fun k' hk' ↦ by
              have hk'_gt : k < k' := (Finset.mem_Ico.mp hk').1
              have hk'_lt : k' < s := (Finset.mem_Ico.mp hk').2
              have hne : j ≠ ⟨k', hk'_lt⟩ := fun h ↦ by
                have := Fin.mk.inj h
                omega
              simp [b, hk'_lt, ofMatrix_smul_apply, stdBasis_apply, hne]
            have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by have := Fin.mk.inj h; omega
            simp [b, hzj, hsum0, hne]
          · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
            subst hj_eq
            have hsum0 : (∑ k' ∈ Finset.Ico (k + 1) s,
                (if hk' : k' < s then z ⟨k', hk'⟩ • b ⟨k', hk'⟩ else 0)
                  ⟨k, hk⟩) = 0 := Finset.sum_eq_zero fun k' hk' ↦ by
              have hk'_gt : k < k' := (Finset.mem_Ico.mp hk').1
              have hk'_lt : k' < s := (Finset.mem_Ico.mp hk').2
              have hne : (⟨k, hk⟩ : Fin s) ≠ ⟨k', hk'_lt⟩ := fun h ↦ by
                have := Fin.mk.inj h
                omega
              simp [b, hk'_lt, ofMatrix_smul_apply, stdBasis_apply, hne]
            simp [hsum0]
          · have hj_mem : j.val ∈ Finset.Ico (k + 1) s := Finset.mem_Ico.mpr ⟨hgt, j.isLt⟩
            rw [Finset.sum_eq_single j.val]
            · have hj_mk : (⟨j.val, j.isLt⟩ : Fin s) = j := Fin.ext rfl
              have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by have := Fin.mk.inj h; omega
              simp [b, j.isLt, ofMatrix_smul_apply, stdBasis_apply, hj_mk, hne]
            · intro k' hk' hk'j
              have hk'_lt : k' < s := (Finset.mem_Ico.mp hk').2
              have hne : j ≠ ⟨k', hk'_lt⟩ := fun h ↦
                hk'j (Fin.mk.inj h).symm
              simp [b, hk'_lt, ofMatrix_smul_apply, stdBasis_apply, hne]
            · intro hni; exact (hni hj_mem).elim
        have hscaled : z ⟨k, hk⟩ • b ⟨k, hk⟩ ∈ S := hdiff_eq ▸ S.sub_mem (hpl_mem m) htail_mem
        have hzk_ne : z ⟨k, hk⟩ ≠ 0 := by
          have hidx_eq : (⟨r.val + m, by omega⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext hrm
          rw [← hidx_eq, hz_eq]
          exact pow_ne_zero _ hxr
        have hinv := S.smul_mem (z ⟨k, hk⟩)⁻¹ hscaled
        rwa [smul_smul, inv_mul_cancel₀ hzk_ne, one_smul] at hinv
    let U : Set S := {v : S | ∃ k : Fin s, r.val ≤ k.val ∧ (v : A) = b k}
    let idxOf : U → Fin s := fun v ↦ Classical.choose v.property
    have hidxOf_spec : ∀ v : U, r.val ≤ (idxOf v).val ∧ (v.val : A) = b (idxOf v) :=
      fun v ↦ Classical.choose_spec v.property
    have hidxOf_inj : Function.Injective idxOf := fun v₁ v₂ h ↦ by
      apply Subtype.ext
      apply Subtype.ext
      rw [(hidxOf_spec v₁).2, (hidxOf_spec v₂).2, h]
    have hU_li : LinearIndependent K (fun v : U ↦ v.val) := by
      refine LinearIndependent.of_comp S.toSubmodule.subtype ?_
      have hcomp_eq : (S.toSubmodule.subtype ∘ fun v : U ↦ v.val) = b ∘ idxOf :=
        funext fun v ↦ (hidxOf_spec v).2
      rw [hcomp_eq]
      exact b.linearIndependent.comp idxOf hidxOf_inj
    have hU_span : ⊤ ≤ Submodule.span K (Set.range fun v : U ↦ v.val) := by
      rintro ⟨y, hyS⟩ _
      have hy_sum : y = ∑ k : Fin s, y k • b k := by
        funext j
        rw [ofMatrix_sum_apply]
        rw [Finset.sum_eq_single j]
        · simp [b, ofMatrix_smul_apply, stdBasis_apply]
        · intro k _ hkj
          simp [b, ofMatrix_smul_apply, stdBasis_apply, hkj.symm]
        · intro hni; exact (hni (Finset.mem_univ j)).elim
      have hy_eq_S : (⟨y, hyS⟩ : S) = ∑ k : Fin s,
          if hk : r.val ≤ k.val then
            y k • (⟨b k, hb_mem (s - k.val) k.val rfl k.isLt hk⟩ : S)
          else 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum S.toSubmodule]
        have hy_val : ((⟨y, hyS⟩ : S) : A) = y := rfl
        conv_lhs => rw [hy_val, hy_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rfl
        · have hyk0 : y k = 0 := hmin k (by omega) y hyS
          simp [hyk0]
      rw [hy_eq_S]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      split_ifs with hk
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨⟨b k, hb_mem (s - k.val) k.val rfl k.isLt hk⟩, ⟨k, hk, rfl⟩⟩, rfl⟩
      · exact Submodule.zero_mem _
    let bS : Module.Basis U K S := Module.Basis.mk hU_li hU_span
    have hbS : IsNaturalBasis bS := fun v₁ v₂ hv ↦ by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS, Module.Basis.coe_mk]
      rw [(hidxOf_spec v₁).2, (hidxOf_spec v₂).2]
      exact hb _ _ (fun h ↦ hv (hidxOf_inj h))
    let eqU : U ≃ Set.range bS := Equiv.ofInjective bS bS.injective
    let eqT : Fin s ≃ Set.range b := Equiv.ofInjective b b.injective
    let bS' : Module.Basis (Set.range bS) K S := bS.reindex eqU
    let b' : Module.Basis (Set.range b) K A := b.reindex eqT
    let f : Set.range bS → Set.range b := fun v ↦ eqT (idxOf (eqU.symm v))
    refine ⟨Set.range bS, bS', fun v₁ v₂ hv ↦ ?_, Set.range b, b', f, fun t₁ t₂ ht ↦ ?_,
      eqT.injective.comp (hidxOf_inj.comp eqU.symm.injective), fun v ↦ ?_⟩
    · simp only [bS', Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff bS).mp hbS _ _ (eqU.symm.injective.ne hv)
    · simp only [b', Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff b).mp hb _ _ (eqT.symm.injective.ne ht)
    · simp only [bS', b', f, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
        bS, Module.Basis.coe_mk]
      exact (hidxOf_spec (eqU.symm v)).2
  · push Not at hex
    have hbot : S = ⊥ := by
      rw [eq_bot_iff]
      intro x hxS
      rw [NonUnitalAlgebra.mem_bot]
      funext j
      exact hex j x hxS
    subst hbot
    let bS : Module.Basis (∅ : Set (⊥ : NonUnitalSubalgebra K A)) K
        (⊥ : NonUnitalSubalgebra K A) :=
      Module.Basis.mk
        (v := fun x : (∅ : Set (⊥ : NonUnitalSubalgebra K A)) ↦ x.val)
        (linearIndependent_iff.mpr fun _ _ ↦ Finsupp.ext fun x ↦
            (Set.notMem_empty x.val x.property).elim)
        (fun x _ ↦ by
          have hx0 : x = 0 := Subtype.ext (NonUnitalAlgebra.mem_bot.mp x.property)
          rw [hx0]
          exact Submodule.zero_mem _)
    let eqT : Fin s ≃ Set.range b := Equiv.ofInjective b b.injective
    let b' : Module.Basis (Set.range b) K A := b.reindex eqT
    refine ⟨(∅ : Set (⊥ : NonUnitalSubalgebra K A)), bS,
      fun x _ _ ↦ (Set.notMem_empty x.val x.property).elim,
      Set.range b, b', fun x ↦ (Set.notMem_empty x.val x.property).elim,
      fun t₁ t₂ ht ↦ ?_, fun x ↦ (Set.notMem_empty x.val x.property).elim,
      fun x ↦ (Set.notMem_empty x.val x.property).elim⟩
    simp only [b', Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff b).mp hb _ _ (eqT.symm.injective.ne ht)

/-- Direct product with a zero-matrix evolution algebra preserves completeness. -/
theorem isComplete_prod_zero {K : Type u} {B : Type v} {ι : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B]
    [FiniteDimensional K B] [Fintype ι] (hcomp : IsComplete K B) :
    IsComplete K (B × OfMatrix (0 : Matrix ι ι K)) := by
  classical
  let C := OfMatrix (0 : Matrix ι ι K)
  have : FiniteDimensional K C := Module.Finite.of_basis (stdBasis (0 : Matrix ι ι K))
  obtain ⟨U₀, b₀, hb₀⟩ := hcomp.isEvolutionAlgebra
  let bC₀ := stdBasis (0 : Matrix ι ι K)
  have hbC₀ := isNaturalBasis_stdBasis (0 : Matrix ι ι K)
  have hprod_evo : IsEvolutionAlgebra K (B × C) := by
    let bProd : Module.Basis (U₀ ⊕ ι) K (B × C) := b₀.prod bC₀
    refine IsEvolutionAlgebra.of_basis bProd ?_
    rintro (u₁ | i₁) (u₂ | i₂) hne
    · simp only [bProd, Module.Basis.prod_apply, Sum.elim_inl, LinearMap.coe_inl,
        Function.comp_apply, Prod.mk_mul_mk]
      have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg Sum.inl h)
      exact Prod.ext ((isNaturalBasis_iff b₀).mp hb₀ u₁ u₂ hu) (mul_zero 0)
    · simp only [bProd, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_inl,
        LinearMap.coe_inr, Function.comp_apply, Prod.mk_mul_mk]
      exact Prod.ext (mul_zero _) (zero_mul _)
    · simp only [bProd, Module.Basis.prod_apply, Sum.elim_inr, Sum.elim_inl, LinearMap.coe_inr,
        LinearMap.coe_inl, Function.comp_apply, Prod.mk_mul_mk]
      exact Prod.ext (zero_mul _) (mul_zero _)
    · simp only [bProd, Module.Basis.prod_apply, Sum.elim_inr, Sum.elim_inr, LinearMap.coe_inr,
        Function.comp_apply, Prod.mk_mul_mk]
      exact Prod.ext (mul_zero 0) (mul_eq_zero_ofMatrix_zero _ _)
  refine ⟨hprod_evo, fun S ↦ ?_⟩
  let fstHom : B × C →ₙₐ[K] B :=
    { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_zero' := rfl }
  let S_B : NonUnitalSubalgebra K B := S.map fstHom
  have hfinSB : Module.Finite K S_B := Module.Finite.of_injective S_B.toSubmodule.subtype
    Subtype.val_injective
  obtain ⟨U₁, bS₁, hbS₁, T₁, c₁, f₁, hc₁, hf₁, hcompat₁⟩ := hcomp.exists_naturalBasis_extension S_B
  have hfinU₁ : Finite U₁ := Module.Finite.finite_basis bS₁
  have hfinT₁ : Finite T₁ := Module.Finite.finite_basis c₁
  let _ : Fintype U₁ := Fintype.ofFinite U₁
  let _ : Fintype T₁ := Fintype.ofFinite T₁
  have hlift : ∀ u : U₁, ∃ y : C, ((bS₁ u : B), y) ∈ S := by
    intro u
    obtain ⟨⟨b, y⟩, hby, hb_eq⟩ := (bS₁ u).property
    dsimp [fstHom] at hb_eq
    exact ⟨y, hb_eq ▸ hby⟩
  choose liftC hliftC using hlift
  let S₀ : Submodule K C :=
    { carrier := {y : C | ((0 : B), y) ∈ S}
      add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        change ((0 : B), y₁ + y₂) ∈ S
        have hadd : ((0 : B), y₁ + y₂) = ((0 : B), y₁) + ((0 : B), y₂) :=
          Prod.ext (add_zero 0).symm rfl
        rw [hadd]
        exact S.add_mem hy₁ hy₂
      zero_mem' := S.zero_mem
      smul_mem' := fun r {y} hy ↦ by
        change ((0 : B), r • y) ∈ S
        have hsmul : ((0 : B), r • y) = r • ((0 : B), y) :=
          Prod.ext (smul_zero r).symm rfl
        rw [hsmul]
        exact S.smul_mem r hy }
  obtain ⟨Q, hcompl⟩ := Submodule.exists_isCompl S₀
  let U₂ := Fin (Module.finrank K S₀)
  let bS₀ : Module.Basis U₂ K S₀ := Module.finBasis K S₀
  let bQ : Module.Basis (Fin (Module.finrank K Q)) K Q := Module.finBasis K Q
  let T₂ := U₂ ⊕ Fin (Module.finrank K Q)
  let c₂ : Module.Basis T₂ K C := (bS₀.prod bQ).map (Submodule.prodEquivOfIsCompl S₀ Q hcompl)
  have hc₂_inl : ∀ u : U₂, c₂ (Sum.inl u) = (bS₀ u : C) := fun u ↦ by
    have hcop := DFunLike.congr_fun (Submodule.coe_prodEquivOfIsCompl S₀ Q hcompl) (bS₀ u, 0)
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.coprod_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_zero, add_zero] at hcop
    rw [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply]
    exact hcop
  let vS : U₁ ⊕ U₂ → S := Sum.elim
    (fun u ↦ ⟨((bS₁ u : B), liftC u), hliftC u⟩)
    (fun u ↦ ⟨((0 : B), (bS₀ u : C)), (bS₀ u).property⟩)
  have hvS_li : LinearIndependent K vS := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : ((∑ i : U₁ ⊕ U₂, g i • vS i : S) : B × C) = 0 := congrArg Subtype.val hg
    rw [Submodule.coe_sum S.toSubmodule] at hval
    simp only [SetLike.val_smul, Fintype.sum_sum_type, vS, Sum.elim_inl, Sum.elim_inr] at hval
    have hg1 : (∑ u : U₁, g (Sum.inl u) • bS₁ u) = 0 := by
      apply Subtype.ext
      change ((∑ u : U₁, g (Sum.inl u) • bS₁ u : S_B) : B) = 0
      have hfst := congrArg Prod.fst hval
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero, Prod.fst_zero] at hfst
      rw [Submodule.coe_sum S_B.toSubmodule]
      simpa only [SetLike.val_smul] using hfst
    have hg_inl : ∀ u : U₁, g (Sum.inl u) = 0 :=
      (Fintype.linearIndependent_iff.mp bS₁.linearIndependent) (fun u ↦ g (Sum.inl u)) hg1
    have hg2 : (∑ u : U₂, g (Sum.inr u) • bS₀ u) = 0 := by
      apply Subtype.ext
      have hsnd := congrArg Prod.snd hval
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] at hsnd
      have h0 : (∑ u : U₁, g (Sum.inl u) • liftC u) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by rw [hg_inl u, zero_smul]
      rw [h0, zero_add] at hsnd
      rw [Submodule.coe_sum S₀]
      simpa only [SetLike.val_smul, ZeroMemClass.coe_zero] using hsnd
    have hg_inr : ∀ u : U₂, g (Sum.inr u) = 0 :=
      (Fintype.linearIndependent_iff.mp bS₀.linearIndependent) (fun u ↦ g (Sum.inr u)) hg2
    rintro (u | u)
    · exact hg_inl u
    · exact hg_inr u
  have hvS_span : ⊤ ≤ Submodule.span K (Set.range vS) := by
    rintro ⟨⟨b, y⟩, hby⟩ _
    have hbS : b ∈ S_B := ⟨⟨b, y⟩, hby, rfl⟩
    let bEl : S_B := ⟨b, hbS⟩
    have hb_sum : bEl = ∑ u : U₁, bS₁.repr bEl u • bS₁ u :=
      (Module.Basis.sum_repr bS₁ bEl).symm
    have hb_val : b = ∑ u : U₁, bS₁.repr bEl u • (bS₁ u : B) := by
      have h := congrArg Subtype.val hb_sum
      rw [Submodule.coe_sum S_B.toSubmodule] at h
      simpa only [bEl, SetLike.val_smul] using h
    let y₀ : C := y - ∑ u : U₁, bS₁.repr bEl u • liftC u
    have hy₀_mem : y₀ ∈ S₀ := by
      change ((0 : B), y - ∑ u : U₁, bS₁.repr bEl u • liftC u) ∈ S
      let sumLift : S := ∑ u : U₁, bS₁.repr bEl u • (⟨((bS₁ u : B), liftC u), hliftC u⟩ : S)
      have hsumLift_val :
          (sumLift : B × C) = ∑ u : U₁, bS₁.repr bEl u • ((bS₁ u : B), liftC u) := by
        dsimp only [sumLift]
        rw [Submodule.coe_sum S.toSubmodule]
        simp only [SetLike.val_smul]
      have hfst_sum : (∑ u : U₁, bS₁.repr bEl u • ((bS₁ u : B), liftC u)).1 = b := by
        rw [Prod.fst_sum]
        simp only [Prod.smul_fst]
        exact hb_val.symm
      have hsnd_sum : (∑ u : U₁, bS₁.repr bEl u • ((bS₁ u : B), liftC u)).2 =
          ∑ u : U₁, bS₁.repr bEl u • liftC u := by
        rw [Prod.snd_sum]
        simp only [Prod.smul_snd]
      have hsub_eq : ((0 : B), y - ∑ u : U₁, bS₁.repr bEl u • liftC u) =
          ⟨b, y⟩ - (sumLift : B × C) := by
        rw [hsumLift_val]
        apply Prod.ext
        · rw [Prod.fst_sub, hfst_sum, sub_self]
        · rw [Prod.snd_sub, hsnd_sum]
      rw [hsub_eq]
      exact S.sub_mem hby sumLift.property
    let y₀El : S₀ := ⟨y₀, hy₀_mem⟩
    have hy₀_sum : y₀El = ∑ u : U₂, bS₀.repr y₀El u • bS₀ u :=
      (Module.Basis.sum_repr bS₀ y₀El).symm
    have hy₀_val : y₀ = ∑ u : U₂, bS₀.repr y₀El u • (bS₀ u : C) := by
      have h := congrArg Subtype.val hy₀_sum
      rw [Submodule.coe_sum S₀] at h
      simpa only [y₀El, SetLike.val_smul] using h
    have hfull_eq : (⟨⟨b, y⟩, hby⟩ : S) =
        (∑ u : U₁, bS₁.repr bEl u • vS (Sum.inl u)) +
        ∑ u : U₂, bS₀.repr y₀El u • vS (Sum.inr u) := by
      apply Subtype.ext
      change (b, y) = ((∑ u : U₁, bS₁.repr bEl u • vS (Sum.inl u) : S) : B × C) +
        ((∑ u : U₂, bS₀.repr y₀El u • vS (Sum.inr u) : S) : B × C)
      rw [Submodule.coe_sum S.toSubmodule, Submodule.coe_sum S.toSubmodule]
      simp only [SetLike.val_smul, vS, Sum.elim_inl, Sum.elim_inr]
      have h1_fst : (∑ u : U₁, bS₁.repr bEl u • ((bS₁ u : B), liftC u)).1 = b := by
        rw [Prod.fst_sum]
        simp only [Prod.smul_fst]
        exact hb_val.symm
      have h1_snd : (∑ u : U₁, bS₁.repr bEl u • ((bS₁ u : B), liftC u)).2 =
          ∑ u : U₁, bS₁.repr bEl u • liftC u := by
        rw [Prod.snd_sum]
        simp only [Prod.smul_snd]
      have h2_fst : (∑ u : U₂, bS₀.repr y₀El u • ((0 : B), (bS₀ u : C))).1 = 0 := by
        rw [Prod.fst_sum]
        simp only [Prod.smul_fst, smul_zero, Finset.sum_const_zero]
      have h2_snd : (∑ u : U₂, bS₀.repr y₀El u • ((0 : B), (bS₀ u : C))).2 = y₀ := by
        rw [Prod.snd_sum]
        simp only [Prod.smul_snd]
        exact hy₀_val.symm
      apply Prod.ext
      · rw [Prod.fst_add, h1_fst, h2_fst, add_zero]
      · rw [Prod.snd_add, h1_snd, h2_snd]
        calc y = y₀ + ∑ u : U₁, bS₁.repr bEl u • liftC u := (sub_add_cancel y _).symm
          _ = (∑ u : U₁, bS₁.repr bEl u • liftC u) + y₀ := add_comm _ _
    rw [hfull_eq]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun u _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl u, rfl⟩))
      (Submodule.sum_mem _ fun u _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr u, rfl⟩))
  let bS : Module.Basis (U₁ ⊕ U₂) K S := Module.Basis.mk hvS_li hvS_span
  have hbS : IsNaturalBasis bS := by
    rintro (u₁ | u₁) (u₂ | u₂) hne
    · apply Subtype.ext
      simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS, Module.Basis.coe_mk, vS,
        Sum.elim_inl]
      have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg Sum.inl h)
      have hmulB : (bS₁ u₁ : B) * (bS₁ u₂ : B) = 0 := by
        simpa using congrArg Subtype.val ((isNaturalBasis_iff bS₁).mp hbS₁ u₁ u₂ hu)
      exact Prod.ext hmulB (mul_eq_zero_ofMatrix_zero _ _)
    · apply Subtype.ext
      simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS, Module.Basis.coe_mk, vS,
        Sum.elim_inl, Sum.elim_inr]
      exact Prod.ext (mul_zero _) (mul_eq_zero_ofMatrix_zero _ _)
    · apply Subtype.ext
      simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS, Module.Basis.coe_mk, vS,
        Sum.elim_inr, Sum.elim_inl]
      exact Prod.ext (zero_mul _) (mul_eq_zero_ofMatrix_zero _ _)
    · apply Subtype.ext
      simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS, Module.Basis.coe_mk, vS,
        Sum.elim_inr]
      exact Prod.ext (mul_zero 0) (mul_eq_zero_ofMatrix_zero _ _)
  let vAll : T₁ ⊕ T₂ → B × C := Sum.elim
    (fun t ↦ if h : ∃ u : U₁, f₁ u = t then (c₁ t, liftC h.choose) else (c₁ t, 0))
    (fun t ↦ (0, c₂ t))
  have hvAll_li : LinearIndependent K vAll := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fintype.sum_sum_type, vAll, Sum.elim_inl, Sum.elim_inr] at hg
    have hg1 : (∑ t : T₁, g (Sum.inl t) • c₁ t) = 0 := by
      have hfst := congrArg Prod.fst hg
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero, Prod.fst_zero] at hfst
      have hfst' : (∑ t : T₁, g (Sum.inl t) • c₁ t) =
          ∑ t : T₁, (g (Sum.inl t) • (if h : ∃ u : U₁, f₁ u = t then (c₁ t, liftC h.choose)
            else (c₁ t, 0))).1 :=
        Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
      exact hfst'.trans hfst
    have hg_inl : ∀ t : T₁, g (Sum.inl t) = 0 :=
      (Fintype.linearIndependent_iff.mp c₁.linearIndependent) (fun t ↦ g (Sum.inl t)) hg1
    have hg2 : (∑ t : T₂, g (Sum.inr t) • c₂ t) = 0 := by
      have hsnd := congrArg Prod.snd hg
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] at hsnd
      have h0 : (∑ t : T₁, g (Sum.inl t) •
          (if h : ∃ u : U₁, f₁ u = t then (c₁ t, liftC h.choose) else (c₁ t, 0)).2) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by rw [hg_inl t, zero_smul]
      rwa [h0, zero_add] at hsnd
    have hg_inr : ∀ t : T₂, g (Sum.inr t) = 0 :=
      (Fintype.linearIndependent_iff.mp c₂.linearIndependent) (fun t ↦ g (Sum.inr t)) hg2
    rintro (t | t)
    · exact hg_inl t
    · exact hg_inr t
  have hvAll_span : ⊤ ≤ Submodule.span K (Set.range vAll) := by
    rintro ⟨b, y⟩ _
    have hb_sum : b = ∑ t : T₁, c₁.repr b t • c₁ t := (Module.Basis.sum_repr c₁ b).symm
    let y₀ : C := y - ∑ t : T₁, c₁.repr b t • (vAll (Sum.inl t)).2
    have hy₀_sum : y₀ = ∑ t : T₂, c₂.repr y₀ t • c₂ t := (Module.Basis.sum_repr c₂ y₀).symm
    have hfull : (b, y) = (∑ t : T₁, c₁.repr b t • vAll (Sum.inl t)) +
        ∑ t : T₂, c₂.repr y₀ t • vAll (Sum.inr t) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, vAll, Sum.elim_inl, Sum.elim_inr,
          smul_zero, Finset.sum_const_zero, add_zero]
        conv_lhs => rw [hb_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> rfl
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd]
        have hsnd : (∑ t : T₂, c₂.repr y₀ t • (vAll (Sum.inr t)).2) = y₀ := by
          simp [vAll, ← hy₀_sum]
        rw [hsnd]
        simp [y₀]
    rw [hfull]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun t _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl t, rfl⟩))
      (Submodule.sum_mem _ fun t _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr t, rfl⟩))
  let bAll : Module.Basis (T₁ ⊕ T₂) K (B × C) := Module.Basis.mk hvAll_li hvAll_span
  have hbAll : IsNaturalBasis bAll := by
    rintro (t₁ | t₁) (t₂ | t₂) hne
    · simp only [bAll, Module.Basis.coe_mk, vAll, Sum.elim_inl]
      have ht : t₁ ≠ t₂ := fun h ↦ hne (congrArg Sum.inl h)
      have hmulB : c₁ t₁ * c₁ t₂ = 0 := (isNaturalBasis_iff c₁).mp hc₁ t₁ t₂ ht
      split_ifs <;> exact Prod.ext hmulB (mul_eq_zero_ofMatrix_zero _ _)
    · simp only [bAll, Module.Basis.coe_mk, vAll, Sum.elim_inl, Sum.elim_inr]
      split_ifs <;> exact Prod.ext (mul_zero _) (mul_eq_zero_ofMatrix_zero _ _)
    · simp only [bAll, Module.Basis.coe_mk, vAll, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> exact Prod.ext (zero_mul _) (mul_eq_zero_ofMatrix_zero _ _)
    · simp only [bAll, Module.Basis.coe_mk, vAll, Sum.elim_inr]
      exact Prod.ext (mul_zero 0) (mul_eq_zero_ofMatrix_zero _ _)
  let eqU : U₁ ⊕ U₂ ≃ Set.range bS := Equiv.ofInjective bS bS.injective
  let eqT : T₁ ⊕ T₂ ≃ Set.range bAll := Equiv.ofInjective bAll bAll.injective
  let bS' : Module.Basis (Set.range bS) K S := bS.reindex eqU
  let bAll' : Module.Basis (Set.range bAll) K (B × C) := bAll.reindex eqT
  let f : Set.range bS → Set.range bAll :=
    fun v ↦ eqT (Sum.map f₁ Sum.inl (eqU.symm v))
  have hf : Function.Injective f :=
    eqT.injective.comp ((hf₁.sumMap Sum.inl_injective).comp eqU.symm.injective)
  refine ⟨Set.range bS, bS', fun v₁ v₂ hv ↦ ?_, Set.range bAll, bAll', f, fun t₁ t₂ ht ↦ ?_,
    hf, fun v ↦ ?_⟩
  · simp only [bS', Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff bS).mp hbS _ _ (eqU.symm.injective.ne hv)
  · simp only [bAll', Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff bAll).mp hbAll _ _ (eqT.symm.injective.ne ht)
  · simp only [bS', bAll', f, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      bS, bAll, Module.Basis.coe_mk]
    rcases eqU.symm v with u | u
    · simp only [Sum.map_inl, vS, Sum.elim_inl, vAll]
      have hex : ∃ u' : U₁, f₁ u' = f₁ u := ⟨u, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hchoose : hex.choose = u := hf₁ hex.choose_spec
      rw [hchoose, hcompat₁ u]
    · simp only [Sum.map_inr, vS, Sum.elim_inr, vAll, hc₂_inl u]

end NilpotentPath

end EvolutionAlgebra
