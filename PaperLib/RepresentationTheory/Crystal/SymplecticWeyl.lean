module

public import PaperLib.RepresentationTheory.Crystal.StringConeSimilarity

import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length

/-!
# Type B/C Weyl-Group Identification and Longest-Element Extensions

Coxeter-theoretic bridge between simply connected root data of types `B_m` and `C_m`:

1. **Longest-element extension (`DemazureString.exists_longest_extension_of_isReduced`)**: every
   reduced word `ω` in a finite-index reduced root datum extends on the right to a reduced
   expression `ω ++ tail` for `PaperLib.LSPath.longestWeyl`.
2. **Canonical Bourbaki-marked Weyl-group equivalence (`DemazureString.typeBWeylEquivTypeC`)**:
   explicit isomorphism between the Weyl groups of types `B_m` and `C_m` matching simple
   reflections (`typeBWeylEquivTypeC_simple`), Coxeter length (`length_typeBWeylEquivTypeC`),
   longest elements (`typeBWeylEquivTypeC_longestWeyl`), and word reducedness
   (`isReduced_typeCWord_iff_isReduced_typeBWord`, `wordProd_typeCWord_eq_longestWeyl_iff`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `DemazureString.exists_longest_extension_of_isReduced`: right extension of any reduced word to a
  reduced longest-element expression.
* `DemazureString.typeBWord_eq_of_support_list`, `DemazureString.typeCWord_eq_of_support_list`:
  Bourbaki-index factorization of arbitrary simple-support words in types `B_m` and `C_m`.
* `DemazureString.typeBWeylEquivTypeC`, `DemazureString.typeBWeylEquivTypeC_simple`,
  `DemazureString.typeBWeylEquivTypeC_symm_simple`, `DemazureString.typeBWeylEquivTypeC_wordProd`,
  `DemazureString.length_typeBWeylEquivTypeC`, `DemazureString.typeBWeylEquivTypeC_longestWeyl`:
  canonical Weyl-group isomorphism between types `B_m` and `C_m`.
* `DemazureString.isReduced_typeCWord_iff_isReduced_typeBWord`,
  `DemazureString.wordProd_typeCWord_eq_longestWeyl_iff`: equivalence of reducedness and
  longest-word presentations between types `B_m` and `C_m`.

## References

* Ghislain Fourier, *Makhlin polytopes are Demazure string polytopes*, arXiv:2608.23431 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open RootPairing TauCeti TauCeti.DynkinType TauCeti.LSPath PaperLib.LSPath

namespace DemazureString

section CoxeterExtensionAndBC

/-- Every reduced word `ω` in a finite-index reduced root datum extends on the right to a reduced
expression `ω ++ tail` for `PaperLib.LSPath.longestWeyl P b`. -/
theorem exists_longest_extension_of_isReduced {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) [Finite ι] [P.IsReduced] (b : P.Base) {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) :
    ∃ tail : List b.support,
      (weylCoxeterSystem P b).IsReduced (ω ++ tail) ∧
      (weylCoxeterSystem P b).wordProd (ω ++ tail) = longestWeyl P b := by
  let cs := weylCoxeterSystem P b
  let w := cs.wordProd ω
  obtain ⟨tail, htail_red, htail_prod⟩ := cs.exists_isReduced (w⁻¹ * longestWeyl P b)
  refine ⟨tail, ?_, ?_⟩
  · have hprod : cs.wordProd (ω ++ tail) = longestWeyl P b := by
      rw [cs.wordProd_append, ← htail_prod, mul_inv_cancel_left]
    have hlen_long := (isLongest_longestWeyl P b).length_mul_add_length w⁻¹
    rw [cs.length_inv] at hlen_long
    rw [CoxeterSystem.IsReduced, hprod, List.length_append, ← hω.eq, ← htail_red.eq,
      ← htail_prod]
    exact hlen_long.symm.trans (add_comm _ _)
  · rw [cs.wordProd_append, ← htail_prod, mul_inv_cancel_left]

/-- Every word in `(typeBSimplyConnectedBase m).support` is of the form `typeBWord m ω`. -/
theorem typeBWord_eq_of_support_list (m : ℕ)
    (l : List (typeBSimplyConnectedBase m).support) :
    ∃ ω : List (Fin m), l = typeBWord m ω := by
  refine ⟨l.map (fun s ↦ ⟨s.val.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩), ?_⟩
  rw [typeBWord_def, List.map_map]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  apply Subtype.ext
  apply Fin.ext
  simp [coe_typeBSimpleSupport, typeBSimpleIndex_val]

/-- Every word in `(typeCSimplyConnectedBase m).support` is of the form `typeCWord m ω`. -/
theorem typeCWord_eq_of_support_list (m : ℕ)
    (l : List (typeCSimplyConnectedBase m).support) :
    ∃ ω : List (Fin m), l = typeCWord m ω := by
  refine ⟨l.map (fun s ↦ ⟨s.val.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩), ?_⟩
  rw [typeCWord_def, List.map_map]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  apply Subtype.ext
  apply Fin.ext
  simp [coe_typeCSimpleSupport, typeCSimpleIndex_val]

private lemma coxeterMatrixOfBase_typeB_eq (m : ℕ)
    (i j : (typeBSimplyConnectedBase m).support) :
    coxeterMatrixOfBase (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m) i j =
      CoxeterMatrix.B m
        ⟨i.val.val, mem_typeBSimplyConnectedBase_support.mp i.property⟩
        ⟨j.val.val, mem_typeBSimplyConnectedBase_support.mp j.property⟩ := by
  let eB : (typeBSimplyConnectedBase m).support ≃ Fin (DynkinType.B m).rank :=
    { toFun := fun s ↦ ⟨s.val.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩
      invFun := typeBSimpleSupport m
      left_inv := fun s ↦ Subtype.ext (Fin.ext
        ((congrArg Fin.val (coe_typeBSimpleSupport m
          ⟨s.val.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩)).trans
              (typeBSimpleIndex_val _)))
      right_inv := fun k ↦ Fin.ext
        ((congrArg Fin.val (coe_typeBSimpleSupport m k)).trans (typeBSimpleIndex_val k)) }
  have hcm := coxeterMatrixOfBase_eq_coxeterMatrix_reindex
    (P := typeBSimplyConnectedRootDatum m) (b := typeBSimplyConnectedBase m) (t := .B m) eB
    fun s t ↦ by
      have hp : (typeBSimplyConnectedBase m).cartanMatrix s t =
          (typeBSimplyConnectedRootDatum m).pairing s.val t.val := by
        simpa [RootPairing.Base.cartanMatrix] using
          (typeBSimplyConnectedBase m).algebraMap_cartanMatrixIn_apply ℤ s t
      let es : Fin m := ⟨(eB s).val, (eB s).isLt⟩
      let et : Fin m := ⟨(eB t).val, (eB t).isLt⟩
      have hs : (s : Fin (2 * m ^ 2)) = typeBSimpleIndex m es :=
        Fin.ext (typeBSimpleIndex_val es).symm
      have ht : (t : Fin (2 * m ^ 2)) = typeBSimpleIndex m et :=
        Fin.ext (typeBSimpleIndex_val et).symm
      rw [hp, hs, ht, pairing_typeBSimpleIndex, DynkinType.cartanMatrix_B]
      rfl
  rw [hcm, CoxeterMatrix.reindex_apply, Equiv.symm_symm, DynkinType.coxeterMatrix_B]
  rfl

private lemma coxeterMatrixOfBase_typeC_eq (m : ℕ)
    (i j : (typeCSimplyConnectedBase m).support) :
    coxeterMatrixOfBase (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m) i j =
      CoxeterMatrix.B m
        ⟨i.val.val, mem_support_typeCSimplyConnectedBase.mp i.property⟩
        ⟨j.val.val, mem_support_typeCSimplyConnectedBase.mp j.property⟩ := by
  let eC : (typeCSimplyConnectedBase m).support ≃ Fin (DynkinType.C m).rank :=
    { toFun := fun s ↦ ⟨s.val.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩
      invFun := typeCSimpleSupport m
      left_inv := fun s ↦ Subtype.ext (Fin.ext
        ((congrArg Fin.val (coe_typeCSimpleSupport m
          ⟨s.val.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩)).trans
              (typeCSimpleIndex_val _)))
      right_inv := fun k ↦ Fin.ext
        ((congrArg Fin.val (coe_typeCSimpleSupport m k)).trans (typeCSimpleIndex_val k)) }
  have hcm := coxeterMatrixOfBase_eq_coxeterMatrix_reindex
    (P := typeCSimplyConnectedRootDatum m) (b := typeCSimplyConnectedBase m) (t := .C m) eC
    fun s t ↦ by
      have hp : (typeCSimplyConnectedBase m).cartanMatrix s t =
          (typeCSimplyConnectedRootDatum m).pairing s.val t.val := by
        simpa [RootPairing.Base.cartanMatrix] using
          (typeCSimplyConnectedBase m).algebraMap_cartanMatrixIn_apply ℤ s t
      let es : Fin m := ⟨(eC s).val, (eC s).isLt⟩
      let et : Fin m := ⟨(eC t).val, (eC t).isLt⟩
      have hs : (s : Fin (2 * m ^ 2)) = typeCSimpleIndex m es :=
        Fin.ext (typeCSimpleIndex_val es).symm
      have ht : (t : Fin (2 * m ^ 2)) = typeCSimpleIndex m et :=
        Fin.ext (typeCSimpleIndex_val et).symm
      rw [hp, hs, ht, pairing_typeCSimpleIndex, DynkinType.cartanMatrix_C]
      rfl
  rw [hcm, CoxeterMatrix.reindex_apply, Equiv.symm_symm, DynkinType.coxeterMatrix_C]
  rfl

private noncomputable def typeBToCHom (m : ℕ) :
    (typeBSimplyConnectedRootDatum m).weylGroup →*
      (typeCSimplyConnectedRootDatum m).weylGroup :=
  (weylCoxeterSystem (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)).lift
    ⟨fun s ↦
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)).simple
        (typeCSimpleSupport m ⟨s.val.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩),
     fun s t ↦ by
      dsimp only
      have hM :
          (coxeterMatrixOfBase (typeBSimplyConnectedRootDatum m)
            (typeBSimplyConnectedBase m)).M s t =
          (coxeterMatrixOfBase (typeCSimplyConnectedRootDatum m)
            (typeCSimplyConnectedBase m)).M
              (typeCSimpleSupport m ⟨s.val.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩)
              (typeCSimpleSupport m ⟨t.val.val, mem_typeBSimplyConnectedBase_support.mp
                  t.property⟩) := by
        rw [coxeterMatrixOfBase_typeB_eq, coxeterMatrixOfBase_typeC_eq]
        have hs : (typeCSimpleSupport m ⟨s.val.val, mem_typeBSimplyConnectedBase_support.mp
            s.property⟩).val.val =
            s.val.val :=
          (congrArg Fin.val (coe_typeCSimpleSupport m _)).trans (typeCSimpleIndex_val _)
        have ht : (typeCSimpleSupport m ⟨t.val.val, mem_typeBSimplyConnectedBase_support.mp
            t.property⟩).val.val =
            t.val.val :=
          (congrArg Fin.val (coe_typeCSimpleSupport m _)).trans (typeCSimpleIndex_val _)
        congr 2
        · exact hs.symm
        · exact ht.symm
      rw [hM]
      exact (weylCoxeterSystem (typeCSimplyConnectedRootDatum m)
        (typeCSimplyConnectedBase m)).simple_mul_simple_pow _ _⟩

private noncomputable def typeCToBHom (m : ℕ) :
    (typeCSimplyConnectedRootDatum m).weylGroup →*
      (typeBSimplyConnectedRootDatum m).weylGroup :=
  (weylCoxeterSystem (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)).lift
    ⟨fun s ↦
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)).simple
        (typeBSimpleSupport m ⟨s.val.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩),
     fun s t ↦ by
      dsimp only
      have hM :
          (coxeterMatrixOfBase (typeCSimplyConnectedRootDatum m)
            (typeCSimplyConnectedBase m)).M s t =
          (coxeterMatrixOfBase (typeBSimplyConnectedRootDatum m)
            (typeBSimplyConnectedBase m)).M
              (typeBSimpleSupport m ⟨s.val.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩)
              (typeBSimpleSupport m ⟨t.val.val, mem_support_typeCSimplyConnectedBase.mp
                  t.property⟩) := by
        rw [coxeterMatrixOfBase_typeC_eq, coxeterMatrixOfBase_typeB_eq]
        have hs : (typeBSimpleSupport m ⟨s.val.val, mem_support_typeCSimplyConnectedBase.mp
            s.property⟩).val.val =
            s.val.val :=
          (congrArg Fin.val (coe_typeBSimpleSupport m _)).trans (typeBSimpleIndex_val _)
        have ht : (typeBSimpleSupport m ⟨t.val.val, mem_support_typeCSimplyConnectedBase.mp
            t.property⟩).val.val =
            t.val.val :=
          (congrArg Fin.val (coe_typeBSimpleSupport m _)).trans (typeBSimpleIndex_val _)
        congr 2
        · exact hs.symm
        · exact ht.symm
      rw [hM]
      exact (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).simple_mul_simple_pow _ _⟩

private lemma typeBToCHom_simple (m : ℕ) (i : Fin m) :
    typeBToCHom m
      ((weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).simple (typeBSimpleSupport m i)) =
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum m)
        (typeCSimplyConnectedBase m)).simple (typeCSimpleSupport m i) := by
  dsimp only [typeBToCHom]
  erw [CoxeterSystem.lift_apply_simple]
  have hfin : (⟨(typeBSimpleSupport m i).val.val,
      mem_typeBSimplyConnectedBase_support.mp (typeBSimpleSupport m i).property⟩ : Fin m) = i :=
    Fin.ext (by simp [coe_typeBSimpleSupport, typeBSimpleIndex_val])
  rw [hfin]

private lemma typeCToBHom_simple (m : ℕ) (i : Fin m) :
    typeCToBHom m
      ((weylCoxeterSystem (typeCSimplyConnectedRootDatum m)
        (typeCSimplyConnectedBase m)).simple (typeCSimpleSupport m i)) =
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).simple (typeBSimpleSupport m i) := by
  dsimp only [typeCToBHom]
  erw [CoxeterSystem.lift_apply_simple]
  have hfin : (⟨(typeCSimpleSupport m i).val.val,
      mem_support_typeCSimplyConnectedBase.mp (typeCSimpleSupport m i).property⟩ : Fin m) = i :=
    Fin.ext (by simp [coe_typeCSimpleSupport, typeCSimpleIndex_val])
  rw [hfin]

/-- Canonical Bourbaki-marked Weyl-group isomorphism between simply connected types `B_m` and
`C_m`. -/
noncomputable def typeBWeylEquivTypeC (m : ℕ) :
    (typeBSimplyConnectedRootDatum m).weylGroup ≃*
      (typeCSimplyConnectedRootDatum m).weylGroup where
  toFun := typeBToCHom m
  invFun := typeCToBHom m
  map_mul' := (typeBToCHom m).map_mul
  left_inv x := by
    have hcomp : (typeCToBHom m).comp (typeBToCHom m) = MonoidHom.id _ := by
      refine (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).ext_simple fun s ↦ ?_
      have hs : s = typeBSimpleSupport m ⟨s.val.val, mem_typeBSimplyConnectedBase_support.mp
          s.property⟩ :=
        Subtype.ext (Fin.ext (by simp [coe_typeBSimpleSupport, typeBSimpleIndex_val]))
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hs, typeBToCHom_simple, typeCToBHom_simple]
    exact DFunLike.congr_fun hcomp x
  right_inv y := by
    have hcomp : (typeBToCHom m).comp (typeCToBHom m) = MonoidHom.id _ := by
      refine (weylCoxeterSystem (typeCSimplyConnectedRootDatum m)
        (typeCSimplyConnectedBase m)).ext_simple fun s ↦ ?_
      have hs : s = typeCSimpleSupport m ⟨s.val.val, mem_support_typeCSimplyConnectedBase.mp
          s.property⟩ :=
        Subtype.ext (Fin.ext (by simp [coe_typeCSimpleSupport, typeCSimpleIndex_val]))
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hs, typeCToBHom_simple, typeBToCHom_simple]
    exact DFunLike.congr_fun hcomp y

@[grind =] theorem typeBWeylEquivTypeC_simple (m : ℕ) (i : Fin m) :
    typeBWeylEquivTypeC m
      ((weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).simple (typeBSimpleSupport m i)) =
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum m)
        (typeCSimplyConnectedBase m)).simple (typeCSimpleSupport m i) :=
  typeBToCHom_simple m i

@[grind =] theorem typeBWeylEquivTypeC_symm_simple (m : ℕ) (i : Fin m) :
    (typeBWeylEquivTypeC m).symm
      ((weylCoxeterSystem (typeCSimplyConnectedRootDatum m)
        (typeCSimplyConnectedBase m)).simple (typeCSimpleSupport m i)) =
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).simple (typeBSimpleSupport m i) :=
  typeCToBHom_simple m i

/-- `DemazureString.typeBWeylEquivTypeC` maps `typeBWord m ω` products to `typeCWord m ω`
products. -/
@[grind =] theorem typeBWeylEquivTypeC_wordProd (m : ℕ) (ω : List (Fin m)) :
    typeBWeylEquivTypeC m
      ((weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).wordProd (typeBWord m ω)) =
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum m)
        (typeCSimplyConnectedBase m)).wordProd (typeCWord m ω) := by
  induction ω with
  | nil => simp [typeBWord_def, typeCWord_def]
  | cons i ω ih =>
    rw [typeBWord_def, List.map_cons, CoxeterSystem.wordProd_cons, map_mul,
      typeBWeylEquivTypeC_simple, ← typeBWord_def, ih]
    conv_rhs => rw [typeCWord_def, List.map_cons, CoxeterSystem.wordProd_cons, ← typeCWord_def]

/-- `DemazureString.typeBWeylEquivTypeC` preserves Coxeter length. -/
theorem length_typeBWeylEquivTypeC (m : ℕ)
    (w : (typeBSimplyConnectedRootDatum m).weylGroup) :
    (weylCoxeterSystem (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)).length
        (typeBWeylEquivTypeC m w) =
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).length w := by
  let csB := weylCoxeterSystem (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
  let csC := weylCoxeterSystem (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
  refine Nat.le_antisymm ?_ ?_
  · obtain ⟨l, hl, rfl⟩ := csB.exists_isReduced w
    obtain ⟨ω, rfl⟩ := typeBWord_eq_of_support_list m l
    rw [typeBWeylEquivTypeC_wordProd, hl.eq, length_typeBWord]
    exact (csC.length_wordProd_le (typeCWord m ω)).trans_eq (length_typeCWord m ω)
  · obtain ⟨l, hl, hl_eq⟩ := csC.exists_isReduced (typeBWeylEquivTypeC m w)
    obtain ⟨ω, rfl⟩ := typeCWord_eq_of_support_list m l
    have hw : w = csB.wordProd (typeBWord m ω) := (typeBWeylEquivTypeC m).injective (by
      rw [typeBWeylEquivTypeC_wordProd, ← hl_eq])
    have hle : csB.length (csB.wordProd (typeBWord m ω)) ≤ (typeBWord m ω).length :=
      csB.length_wordProd_le (typeBWord m ω)
    change csB.length w ≤ csC.length (typeBWeylEquivTypeC m w)
    rw [hl_eq, hl.eq, length_typeCWord, hw]
    exact hle.trans_eq (length_typeBWord m ω)

/-- `DemazureString.typeBWeylEquivTypeC` carries `longestWeyl` of type `B_m` to `longestWeyl`
of type `C_m`. -/
@[simp, grind =] theorem typeBWeylEquivTypeC_longestWeyl (m : ℕ) :
    typeBWeylEquivTypeC m
        (longestWeyl (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)) =
      longestWeyl (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m) := by
  let csC := weylCoxeterSystem (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
  have hL : csC.IsLongest (typeBWeylEquivTypeC m
      (longestWeyl (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m))) := by
    rw [CoxeterSystem.isLongest_iff]
    intro u
    obtain ⟨u', rfl⟩ := (typeBWeylEquivTypeC m).surjective u
    rw [← map_mul, length_typeBWeylEquivTypeC, length_typeBWeylEquivTypeC,
      length_typeBWeylEquivTypeC]
    exact (isLongest_longestWeyl (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).length_mul_add_length u'
  exact hL.unique (isLongest_longestWeyl (typeCSimplyConnectedRootDatum m)
    (typeCSimplyConnectedBase m))

/-- A Bourbaki word `ω` is reduced in type `C_m` if and only if it is reduced in type `B_m`. -/
theorem isReduced_typeCWord_iff_isReduced_typeBWord (m : ℕ) (ω : List (Fin m)) :
    (weylCoxeterSystem (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)).IsReduced
        (typeCWord m ω) ↔
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)).IsReduced
        (typeBWord m ω) := by
  simp only [CoxeterSystem.IsReduced, ← typeBWeylEquivTypeC_wordProd, length_typeBWeylEquivTypeC,
    length_typeCWord, length_typeBWord]

/-- A Bourbaki word `ω` spells `longestWeyl` in type `C_m` if and only if it spells `longestWeyl`
in type `B_m`. -/
theorem wordProd_typeCWord_eq_longestWeyl_iff (m : ℕ) (ω : List (Fin m)) :
    (weylCoxeterSystem (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)).wordProd
        (typeCWord m ω) =
        longestWeyl (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m) ↔
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m)).wordProd (typeBWord m ω) =
        longestWeyl (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m) := by
  rw [← typeBWeylEquivTypeC_wordProd, ← typeBWeylEquivTypeC_longestWeyl]
  exact (typeBWeylEquivTypeC m).injective.eq_iff

end CoxeterExtensionAndBC

end DemazureString
