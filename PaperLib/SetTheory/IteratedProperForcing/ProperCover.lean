module

public import PaperLib.SetTheory.IteratedProperForcing.ModelProper

/-!
# Proper Countable Covering, $\omega_1$-Preservation, and Uniform Definability

This module proves two core properties of internal proper forcing (`IsModelProper`) over any
transitive $\mathrm{ZFC}$ model `M`:

1. **Countable covering and $\omega_1$-preservation**
   (`IsZFCModel.isModelProper_exists_countable_cover`,
   `IsZFCModel.isModelProper_preserves_omegaOne`): every function `f : A → B` in `M[G]` from an
   `M`-countable domain `A ∈ M` into `B ∈ M` is covered by an `M`-countable subset of `B`, whence
   proper forcing preserves `M.modelOmegaOne`.
2. **Uniform first-order definability and relativization** (`IsClassCountable`, `IsClassClub`,
   `IsClassProper`, `uDef_isClassCountable`, `uDef_isClassClub`, `uDef_isClassProper`,
   `IsZFCModel.isClassProper_iff_isModelProper`, `IsZFCModel.isClassProper_setClass_iff`,
   `IsZFCModel.isClassProper_rankSlice_iff`): properness is uniformly definable across transitive
   classes and absolute between `M` and any sufficiently closed transitive set `K ⊆ M` (in
   particular `rankSlice M θ`).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFClass

/-! ### 1. Proper Covering Lemma and Preservation of $\omega_1$ -/

section OmegaOnePreservation

/-- Proper covering lemma: in any generic extension `M[G]` by an internally proper forcing
`(pSet, leSet, one)` in `M`, every function `f : A → B` in `M[G]` from an `M`-countable domain
`A ∈ M` into `B ∈ M` is covered by an `M`-countable subset `S ⊆ B` in `M`. -/
theorem IsZFCModel.isModelProper_exists_countable_cover {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hProp : M.IsModelProper pSet leSet one)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {A B f : ZFSet.{u}} (hAM : A ∈ M) (hAcnt : M.IsModelCountable A) (hBM : B ∈ M)
    (hfMG : f ∈ M.genericExtension G) (hfFunc : ZFSet.IsFunc A B f) :
    ∃ S ∈ M, S ⊆ B ∧ M.IsModelCountable S ∧
      ∀ a ∈ A, ∀ b ∈ B, ZFSet.pair a b ∈ f → b ∈ S := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hP, hpM, hleM, honeM, hBase⟩ := (hM.isModelProper_iff_isModelProperOn_base).mp hProp
  obtain ⟨τ, hτM, rfl⟩ := hfMG
  obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hzf.exists_checkName_func honeM (hrud.prod_mem hAM hBM)
  have hFmem : ModelDef M 2 fun xs ↦ ForcesMem pSet leSet (xs 0).val (xs 1).val τ :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      ((((uDef_forcesMem.toModelDef hzf).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
        ![1, 2, 0]).fix ⟨τ, hτM⟩
  let FPair : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun q a b ↦
    ∃ w, w = ZFSet.pair a b ∧ ∃ c, ZFSet.pair w c ∈ cf ∧ ForcesMem pSet leSet q c τ
  have hFPairDef : ModelDef M 3 fun xs ↦ FPair (xs 0).val (xs 1).val (xs 2).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [FPair, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨w, hw, c, hwc, hf⟩
        exact ⟨⟨w, hw ▸ hrud.pair_mem (xs 1).property (xs 2).property⟩, hw,
          ⟨c, pfa_pairR_mem htr (htr.mem_of_mem hcfM hwc)⟩, hwc, hf⟩
      · rintro ⟨w, hw, c, hwc, hf⟩
        exact ⟨w.val, hw, c.val, hwc, hf⟩) <|
      ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![2, 3, 0]).and <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨cf, hcfM⟩ 1 0).and (hFmem.relabel ![2, 0])
  have hFPair_iff : ∀ a ∈ A, ∀ b ∈ B, ∀ q,
      FPair q a b ↔ ForcesMem pSet leSet q (ZFSet.checkName one (ZFSet.pair a b)) τ :=
    fun a ha b hb q ↦ by
      have hab : ZFSet.pair a b ∈ A.prod B := ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
      constructor
      · rintro ⟨w, rfl, c, hwc, hf⟩
        exact (hcfpf.2 _ c _ hwc (hcfval _ hab)) ▸ hf
      · intro hf
        exact ⟨ZFSet.pair a b, rfl, ZFSet.checkName one (ZFSet.pair a b), hcfval _ hab, hf⟩
  let Bad : ZFSet.{u} → Prop := fun s ↦
    ∃ a ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ FPair s a b₁ ∧ FPair s a b₂
  have hBadDef : ModelDef M 1 fun xs ↦ Bad (xs 0).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Bad, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Subtype.ext_iff]
      constructor
      · rintro ⟨a, ha, b₁, hb₁, b₂, hb₂, hne, h1, h2⟩
        exact ⟨⟨a, htr.mem_of_mem hAM ha⟩, ha, ⟨b₁, htr.mem_of_mem hBM hb₁⟩, hb₁,
          ⟨b₂, htr.mem_of_mem hBM hb₂⟩, hb₂, hne, h1, h2⟩
      · rintro ⟨a, ha, b₁, hb₁, b₂, hb₂, hne, h1, h2⟩
        exact ⟨a.val, ha, b₁.val, hb₁, b₂.val, hb₂, hne, h1, h2⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨B, hBM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨B, hBM⟩).and <|
      (ModelDef.of_eq 1 0).not.and <|
      (hFPairDef.relabel ![3, 2, 1]).and (hFPairDef.relabel ![3, 2, 0])
  let U := pSet.sep fun p ↦
    Bad p ∨ ∀ s ∈ pSet, ZFSet.pair s p ∈ leSet → ¬ Bad s
  have hUM : U ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact or_congr_right
        ⟨fun h s hs hsp ↦ h s.val hs hsp,
         fun h s hs hsp ↦ h ⟨s, htr.mem_of_mem hpM hs⟩ hs hsp⟩) <|
      hBadDef.or <| ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).imp
        ((mDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1).imp (hBadDef.relabel ![0]).not))).sep_mem
      htr hzf.satisfiesComprehension hpM
  have hUDense : IsModelDenseSubset pSet leSet U :=
    ⟨ZFSet.sep_subset, fun p hp ↦ by
      by_cases h : ∃ s ∈ pSet, ZFSet.pair s p ∈ leSet ∧ Bad s
      · obtain ⟨s, hs, hsp, hsBad⟩ := h
        exact ⟨s, ZFSet.mem_sep.mpr ⟨hs, .inl hsBad⟩, hsp⟩
      · refine ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inr fun s hs hsp hsBad ↦ h ⟨s, hs, hsp, hsBad⟩⟩,
          hP.2.2.1 p hp⟩⟩
  obtain ⟨p₀, hp₀G, hp₀U⟩ := hG.2.2.2.2 U hUM hUDense.1 hUDense.2
  have hp₀ : p₀ ∈ pSet := hG.1 p₀ hp₀G
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hpM hp₀
  have hp₀Good : ∀ s ∈ pSet, ZFSet.pair s p₀ ∈ leSet → ¬ Bad s := by
    rcases (ZFSet.mem_sep.mp hp₀U).2 with hBadp₀ | hGood
    · exfalso
      obtain ⟨a, ha, b₁, hb₁, b₂, hb₂, hne, h1, h2⟩ := hBadp₀
      have hf1 := (hFPair_iff a ha b₁ hb₁ p₀).mp h1
      have hf2 := (hFPair_iff a ha b₂ hb₂ p₀).mp h2
      have hmem1 : ZFSet.pair a b₁ ∈ ZFSet.nameVal G τ := by
        rw [← ZFSet.nameVal_checkName hG.2.1 (ZFSet.pair a b₁)]
        exact (pfaMem_truth_iff hzf hP hpM hleM hG
          (hzf.pfa_check_mem honeM (hrud.pair_mem (htr.mem_of_mem hAM ha) (htr.mem_of_mem hBM hb₁)))
          hτM).mpr ⟨p₀, hp₀G, hf1⟩
      have hmem2 : ZFSet.pair a b₂ ∈ ZFSet.nameVal G τ := by
        rw [← ZFSet.nameVal_checkName hG.2.1 (ZFSet.pair a b₂)]
        exact (pfaMem_truth_iff hzf hP hpM hleM hG
          (hzf.pfa_check_mem honeM (hrud.pair_mem (htr.mem_of_mem hAM ha) (htr.mem_of_mem hBM hb₂)))
          hτM).mpr ⟨p₀, hp₀G, hf2⟩
      exact hne (hfFunc.isZFPartialFunc.2 a b₁ b₂ hmem1 hmem2)
    · exact hGood
  let HasVal : ZFSet.{u} → ZFSet.{u} → Prop := fun a d ↦
    ZFSet.pair d p₀ ∈ leSet ∧ ∃ b ∈ B, FPair d a b
  have hHasValDef : ModelDef M 2 fun xs ↦ HasVal (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [HasVal, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨b, hb, hf⟩ ↦ ⟨⟨b, htr.mem_of_mem hBM hb⟩, hb, hf⟩,
         fun ⟨b, hb, hf⟩ ↦ ⟨b.val, hb, hf⟩⟩) <|
      (((mDef_pairMem_const htr ⟨leSet, hleM⟩ 1 0).fix ⟨p₀, hp₀M⟩).relabel ![1]).and <|
        ModelDef.ex ((ModelDef.of_mem_const 0 ⟨B, hBM⟩).and (hFPairDef.relabel ![2, 1, 0]))
  let DPred : ZFSet.{u} → ZFSet.{u} → Prop := fun a d ↦
    HasVal a d ∨ ∀ r ∈ pSet, ZFSet.pair r d ∈ leSet → ¬ HasVal a r
  have hDPredDef : ModelDef M 2 fun xs ↦ DPred (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [DPred, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact or_congr_right
        ⟨fun h r hr hrd ↦ h r.val hr hrd,
         fun h r hr hrd ↦ h ⟨r, htr.mem_of_mem hpM hr⟩ hr hrd⟩) <|
      hHasValDef.or <| ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).imp
        ((mDef_pairMem_const htr ⟨leSet, hleM⟩ 0 2).imp (hHasValDef.relabel ![1, 0]).not))
  let DOf : ZFSet.{u} → ZFSet.{u} := fun a ↦ pSet.sep (DPred a)
  have hDOfM : ∀ a ∈ M, DOf a ∈ M := fun a haM ↦
    (hDPredDef.fix ⟨a, haM⟩).sep_mem htr hzf.satisfiesComprehension hpM
  have hDOfDense : ∀ a, IsModelDenseSubset pSet leSet (DOf a) := fun a ↦
    ⟨ZFSet.sep_subset, fun p hp ↦ by
      by_cases h : ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ HasVal a r
      · obtain ⟨r, hr, hrp, hhv⟩ := h
        exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inl hhv⟩, hrp⟩
      · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inr fun r hr hrp hhv ↦ h ⟨r, hr, hrp, hhv⟩⟩,
          hP.2.2.1 p hp⟩⟩
  let Pp := M.powersetM pSet
  have hPpM : Pp ∈ M := hzf.powersetM_mem hpM
  let DMap := (A.prod Pp).sep fun w ↦
    ∃ a ∈ A, ∃ D ∈ Pp, w = ZFSet.pair a D ∧ ∀ d ∈ pSet, d ∈ D ↔ DPred a d
  have hDMapM : DMap ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, ha, D, hD, hw, hiff⟩
        exact ⟨⟨a, htr.mem_of_mem hAM ha⟩, ha, ⟨D, htr.mem_of_mem hPpM hD⟩, hD, hw,
          fun d hd ↦ hiff d.val hd⟩
      · rintro ⟨a, ha, D, hD, hw, hiff⟩
        exact ⟨a.val, ha, D.val, hD, hw, fun d hd ↦ hiff ⟨d, htr.mem_of_mem hpM hd⟩ hd⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Pp, hPpM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).imp
        ((ModelDef.of_mem 0 1).iff (hDPredDef.relabel ![2, 0])))).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hAM hPpM)
  have hDMapPair : ∀ a D, ZFSet.pair a D ∈ DMap ↔ a ∈ A ∧ D = DOf a := fun a D ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨ha, hDPp⟩, a', _, D', _, hEq, hiff⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hDp : D ⊆ pSet := (mem_powersetM_iff.mp hDPp).1
      refine ⟨ha, ZFSet.ext fun d ↦ ?_⟩
      rw [ZFSet.mem_sep]
      exact ⟨fun hd ↦ ⟨hDp hd, (hiff d (hDp hd)).mp hd⟩, fun ⟨hdp, hp⟩ ↦ (hiff d hdp).mpr hp⟩
    · rintro ⟨ha, rfl⟩
      have hDPp : DOf a ∈ Pp :=
        mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hDOfM a (htr.mem_of_mem hAM ha)⟩
      exact ⟨⟨ha, hDPp⟩, a, ha, DOf a, hDPp, rfl, fun d hdp ↦ by
        rw [ZFSet.mem_sep]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdp, h⟩⟩⟩
  have hDMapFunc : ZFSet.IsFunc A Pp DMap :=
    ⟨ZFSet.sep_subset, fun a ha ↦
      ⟨DOf a, (hDMapPair _ _).mpr ⟨ha, rfl⟩, fun D hD ↦ ((hDMapPair _ _).mp hD).2⟩⟩
  let DSet := ZFSet.pfaRn DMap
  have hDSetM : DSet ∈ M := hzf.zfRan_mem hDMapM
  have hDSetCnt : M.IsModelCountable DSet :=
    hM.isModelCountable_zfRan_of_isFunc hAcnt hDMapM hDMapFunc
  have hDSetSub : DSet ⊆ properBase M pSet := fun D hD ↦ by
    obtain ⟨a, haD⟩ := ZFSet.pfa_mem_ran_i.mp hD
    exact powersetM_subset_properBase M pSet (ZFSet.pair_mem_prod.mp (hDMapFunc.1 haD)).2
  obtain ⟨C, hCM, hC, hgen⟩ := hBase
  let E := pSet.sep fun q ↦ ∃ X ∈ C, DSet ⊆ X ∧ IsModelGenericCond pSet leSet X q
  have hEM : E ∈ M := by
    have hGenDef : ModelDef M 2 fun xs ↦ IsModelGenericCond pSet leSet (xs 0).val (xs 1).val :=
      ModelDef.congr (fun xs ↦ by
        simp only [isModelGenericCond_iff, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro h D hDX hD r hr hrq
          obtain ⟨d, hdD, hdX, s, hsP, hsr, hsd⟩ := h D.val hDX hD r.val hr hrq
          exact ⟨⟨d, htr.mem_of_mem (xs 0).property hdX⟩, hdD, hdX,
            ⟨s, htr.mem_of_mem hpM hsP⟩, hsP, hsr, hsd⟩
        · intro h D hDX hD r hr hrq
          obtain ⟨d, hdD, hdX, s, hsP, hsr, hsd⟩ :=
            h ⟨D, htr.mem_of_mem (xs 0).property hDX⟩ hDX hD ⟨r, htr.mem_of_mem hpM hr⟩ hr hrq
          exact ⟨d.val, hdD, hdX, s.val, hsP, hsr, hsd⟩) <|
        ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
          (((((uDef_isDense.toModelDef htr).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel ![0]).imp <|
            ModelDef.all <| (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).imp <|
              ((mDef_pairMem_const htr ⟨leSet, hleM⟩ 0 3).imp <|
                ModelDef.ex <| (ModelDef.of_mem 0 2).and <| (ModelDef.of_mem 0 3).and <|
                  ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
                    (mDef_pairMem_const htr ⟨leSet, hleM⟩ 0 2).and
                      (mDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1)))
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨X, hXC, hsub, hgx⟩ ↦ ⟨⟨X, htr.mem_of_mem hCM hXC⟩, hXC, hsub, hgx⟩,
        fun ⟨X, hXC, hsub, hgx⟩ ↦ ⟨X.val, hXC, hsub, hgx⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨C, hCM⟩).and <|
        (((uDef_sub.toModelDef htr).fix ⟨DSet, hDSetM⟩).relabel ![0]).and
          (hGenDef.relabel ![0, 1])).sep_mem htr hzf.satisfiesComprehension hpM
  have hEDense : IsModelDenseSubset pSet leSet E :=
    ⟨ZFSet.sep_subset, fun p hp ↦ by
      let Y := insert p DSet
      have hYM : Y ∈ M := hrud.insert_mem (htr.mem_of_mem hpM hp) hDSetM
      have hYsub : Y ⊆ properBase M pSet := fun z hz ↦ by
        rcases ZFSet.mem_insert_iff.mp hz with rfl | hzD
        · exact subset_properBase M pSet hp
        · exact hDSetSub hzD
      have hpCnt : M.IsModelCountable ({p} : ZFSet.{u}) := by
        have hsM : ({p} : ZFSet.{u}) ∈ M := hrud.singleton_mem (htr.mem_of_mem hpM hp)
        rw [hM.isModelCountable_iff_modelCard_le_omega0 hsM]
        have h1lt : (1 : Ordinal.{u}) < Ordinal.omega0 := by
          exact_mod_cast Ordinal.natCast_lt_omega0 1
        have h0lt : (0 : Ordinal.{u}) < Ordinal.omega0 := by
          exact_mod_cast Ordinal.natCast_lt_omega0 0
        have hle1 : M.modelCard ({p} : ZFSet.{u}) ≤ (1 : Ordinal.{u}) := by
          have h1M : (1 : Ordinal.{u}).toZFSet ∈ M :=
            hzf.ord_mem_of_lt h1lt hzf.pfa_omega0_mem
          have h01 : (0 : Ordinal.{u}).toZFSet ∈ (1 : Ordinal.{u}).toZFSet :=
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (by simp)
          have hInj : ZFSet.IsZFInjection ({p} : ZFSet.{u}) (1 : Ordinal.{u}).toZFSet
              {ZFSet.pair p (0 : Ordinal.{u}).toZFSet} := by
            refine ⟨⟨fun w hw ↦ by
              rw [ZFSet.mem_singleton.mp hw]
              exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, h01⟩,
              fun x hx ↦ ⟨(0 : Ordinal.{u}).toZFSet, by
                rw [ZFSet.mem_singleton.mp hx]; exact ZFSet.mem_singleton.mpr rfl,
                fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩,
              fun x₁ hx₁ x₂ hx₂ _ _ _ ↦
                (ZFSet.mem_singleton.mp hx₁).trans (ZFSet.mem_singleton.mp hx₂).symm⟩
          have hfM : ({ZFSet.pair p (0 : Ordinal.{u}).toZFSet} : ZFSet.{u}) ∈ M :=
            hrud.singleton_mem (hrud.pair_mem (htr.mem_of_mem hpM hp)
              (hzf.ord_mem_of_lt h0lt hzf.pfa_omega0_mem))
          exact ((hM.modelCard_le_iff_exists_injection hsM h1M).mpr ⟨_, hfM, hInj⟩).trans
            (hM.modelCard_toZFSet_le h1M)
        exact hle1.trans h1lt.le
      have hYeq : Y = ({p} : ZFSet.{u}) ∪ DSet := by
        ext z; simp [Y, ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
      have hYcnt : M.IsModelCountable Y := hYeq ▸ hM.pfa_countable_union hpCnt hDSetCnt
      obtain ⟨X, hXC, hYX⟩ := hC.2.1 Y hYM hYsub hYcnt
      obtain ⟨q, hqP, hqp, hqGen⟩ :=
        hgen X hXC p (hYX (ZFSet.mem_insert_iff.mpr (.inl rfl))) hp
      exact ⟨q, ZFSet.mem_sep.mpr ⟨hqP, X, hXC,
        fun z hz ↦ hYX (ZFSet.mem_insert_iff.mpr (.inr hz)), hqGen⟩, hqp⟩⟩
  obtain ⟨q, hqG, hqE⟩ := hG.2.2.2.2 E hEM hEDense.1 hEDense.2
  obtain ⟨_, X, hXC, hDSetX, hqGen⟩ := ZFSet.mem_sep.mp hqE
  have hXcnt : M.IsModelCountable X := (hC.1 X hXC).2
  have hXM : X ∈ M := hXcnt.1
  let XP := X ∩ pSet
  have hXPM : XP ∈ M := hrud.inter_mem hXM hpM
  have hXPcnt : M.IsModelCountable XP :=
    hM.isModelCountable_subset hXPM hXcnt (fun _ h ↦ (ZFSet.mem_inter.mp h).1)
  let S := B.sep fun b ↦
    ∃ a ∈ A, ∃ d ∈ XP, ZFSet.pair d p₀ ∈ leSet ∧ FPair d a b
  have hSM : S ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, ha, d, hd, hdp₀, hfp⟩
        exact ⟨⟨a, htr.mem_of_mem hAM ha⟩, ha, ⟨d, htr.mem_of_mem hXPM hd⟩, hd, hdp₀, hfp⟩
      · rintro ⟨a, ha, d, hd, hdp₀, hfp⟩
        exact ⟨a.val, ha, d.val, hd, hdp₀, hfp⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨XP, hXPM⟩).and <|
      (((mDef_pairMem_const htr ⟨leSet, hleM⟩ 1 0).fix ⟨p₀, hp₀M⟩).relabel ![0]).and
        (hFPairDef.relabel ![0, 1, 2])).sep_mem htr hzf.satisfiesComprehension hBM
  let Dom := (A.prod XP).sep fun w ↦
    ∃ a ∈ A, ∃ d ∈ XP, w = ZFSet.pair a d ∧ HasVal a d
  have hDomM : Dom ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, ha, d, hd, hw, hhv⟩
        exact ⟨⟨a, htr.mem_of_mem hAM ha⟩, ha, ⟨d, htr.mem_of_mem hXPM hd⟩, hd, hw, hhv⟩
      · rintro ⟨a, ha, d, hd, hw, hhv⟩
        exact ⟨a.val, ha, d.val, hd, hw, hhv⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨XP, hXPM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
        (hHasValDef.relabel ![1, 0])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hAM hXPM)
  have hDomCnt : M.IsModelCountable Dom := by
    have hProdCnt : M.IsModelCountable (A.prod XP) := by
      rw [hM.isModelCountable_iff_modelCard_le_omega0 (hrud.prod_mem hAM hXPM)]
      exact hM.modelCard_prod_le hAM hXPM le_rfl hM.isInnerModelCardinal_omega0
        ((hM.isModelCountable_iff_modelCard_le_omega0 hAM).mp hAcnt)
        ((hM.isModelCountable_iff_modelCard_le_omega0 hXPM).mp hXPcnt)
    exact hM.isModelCountable_subset hDomM hProdCnt ZFSet.sep_subset
  let evalF := (Dom.prod S).sep fun w ↦
    ∃ a ∈ A, ∃ d ∈ XP, ∃ b ∈ S, w = ZFSet.pair (ZFSet.pair a d) b ∧ FPair d a b
  have hevalFM : evalF ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, ha, d, hd, b, hb, hw, hfp⟩
        exact ⟨⟨a, htr.mem_of_mem hAM ha⟩, ha, ⟨d, htr.mem_of_mem hXPM hd⟩, hd,
          ⟨b, htr.mem_of_mem hSM hb⟩, hb,
          ⟨ZFSet.pair a d, hrud.pair_mem (htr.mem_of_mem hAM ha) (htr.mem_of_mem hXPM hd)⟩,
          rfl, hw, hfp⟩
      · rintro ⟨a, ha, d, hd, b, hb, ad, had, hw, hfp⟩
        exact ⟨a.val, ha, d.val, hd, b.val, hb, had ▸ hw, hfp⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨XP, hXPM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨S, hSM⟩).and <|
      ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![3, 2, 0]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![0, 1, 4]).and
          (hFPairDef.relabel ![2, 3, 1])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hDomM hSM)
  have hevalFunc : ZFSet.IsFunc Dom S evalF := by
    refine ⟨ZFSet.sep_subset, fun ad had ↦ ?_⟩
    obtain ⟨_, a, ha, d, hd, rfl, hdp₀, b, hb, hfp⟩ := ZFSet.mem_sep.mp had
    have hbS : b ∈ S := ZFSet.mem_sep.mpr ⟨hb, a, ha, d, hd, hdp₀, hfp⟩
    refine ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨had, hbS⟩,
      a, ha, d, hd, b, hbS, rfl, hfp⟩, fun b' hb' ↦ ?_⟩
    obtain ⟨_, a', _, d', _, b'', hb''S, hEq, hfp'⟩ := ZFSet.mem_sep.mp hb'
    obtain ⟨hadEq, hbEq⟩ := ZFSet.pair_injective hEq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hadEq
    rw [hbEq]
    by_contra hne
    exact hp₀Good d (ZFSet.mem_inter.mp hd).2 hdp₀
      ⟨a, ha, b'', (ZFSet.mem_sep.mp hb''S).1, b, hb, hne, hfp', hfp⟩
  have hSRan : ZFSet.pfaRn evalF = S := by
    ext b; rw [ZFSet.pfa_mem_ran_i]
    constructor
    · rintro ⟨ad, had⟩
      exact (ZFSet.pair_mem_prod.mp (hevalFunc.1 had)).2
    · intro hbS
      obtain ⟨hb, a, ha, d, hd, hdp₀, hfp⟩ := ZFSet.mem_sep.mp hbS
      have hadDom : ZFSet.pair a d ∈ Dom :=
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hd⟩, a, ha, d, hd, rfl, hdp₀, b, hb, hfp⟩
      exact ⟨ZFSet.pair a d, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hadDom, hbS⟩, a, ha, d, hd, b, hbS, rfl, hfp⟩⟩
  have hScnt : M.IsModelCountable S :=
    hSRan ▸ hM.isModelCountable_zfRan_of_isFunc hDomCnt hevalFM hevalFunc
  refine ⟨S, hSM, ZFSet.sep_subset, hScnt, fun a ha b hb hab ↦ ?_⟩
  have hval : ZFSet.nameVal G (ZFSet.checkName one (ZFSet.pair a b)) ∈ ZFSet.nameVal G τ := by
    rw [ZFSet.nameVal_checkName hG.2.1]; exact hab
  obtain ⟨p₁, hp₁G, hp₁for⟩ := (pfaMem_truth_iff hzf hP hpM hleM hG
    (hzf.pfa_check_mem honeM (hrud.pair_mem (htr.mem_of_mem hAM ha) (htr.mem_of_mem hBM hb)))
    hτM).mp hval
  obtain ⟨r₀, hr₀G, hr₀p₀, hr₀q⟩ := hG.2.2.2.1 p₀ hp₀G q hqG
  obtain ⟨r, hrG, hrr₀, hrp₁⟩ := hG.2.2.2.1 r₀ hr₀G p₁ hp₁G
  have hrP : r ∈ pSet := hG.1 r hrG
  have hrp₀ : ZFSet.pair r p₀ ∈ leSet := hP.2.2.2.1 r hrP r₀ (hG.1 r₀ hr₀G) p₀ hp₀ hrr₀ hr₀p₀
  have hrq : ZFSet.pair r q ∈ leSet := hP.2.2.2.1 r hrP r₀ (hG.1 r₀ hr₀G) q (hG.1 q hqG) hrr₀ hr₀q
  have hDaX : DOf a ∈ X := hDSetX (ZFSet.pfa_mem_ran_i.mpr ⟨a, (hDMapPair _ _).mpr ⟨ha, rfl⟩⟩)
  obtain ⟨d, hdDa, hdX, s, hsP, hsr, hsd⟩ := hqGen (DOf a) hDaX (hDOfDense a) r hrP hrq
  have hdP : d ∈ pSet := (ZFSet.mem_sep.mp hdDa).1
  have hsp₀ : ZFSet.pair s p₀ ∈ leSet := hP.2.2.2.1 s hsP r hrP p₀ hp₀ hsr hrp₀
  have hsp₁ : ZFSet.pair s p₁ ∈ leSet := hP.2.2.2.1 s hsP r hrP p₁ (hG.1 p₁ hp₁G) hsr hrp₁
  have hsFor : ForcesMem pSet leSet s (ZFSet.checkName one (ZFSet.pair a b)) τ :=
    ForcesMem.mono hP hsP hsp₁ hp₁for
  rcases (ZFSet.mem_sep.mp hdDa).2 with ⟨hdp₀, b', hb', hdb'⟩ | hno
  · have hsb' : ForcesMem pSet leSet s (ZFSet.checkName one (ZFSet.pair a b')) τ :=
      ForcesMem.mono hP hsP hsd ((hFPair_iff a ha b' hb' d).mp hdb')
    have hbEq : b' = b := by
      by_contra hne
      exact hp₀Good s hsP hsp₀ ⟨a, ha, b', hb', b, hb, hne,
        (hFPair_iff a ha b' hb' s).mpr hsb', (hFPair_iff a ha b hb s).mpr hsFor⟩
    exact ZFSet.mem_sep.mpr ⟨hb, a, ha, d, ZFSet.mem_inter.mpr ⟨hdX, hdP⟩, hdp₀, hbEq ▸ hdb'⟩
  · exact (hno s hsP hsd ⟨hsp₀, b, hb, (hFPair_iff a ha b hb s).mpr hsFor⟩).elim

/-- Every internally proper forcing preserves `M.modelOmegaOne`. -/
theorem IsZFCModel.isModelProper_preserves_omegaOne {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hProp : M.IsModelProper pSet leSet one)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).modelOmegaOne = M.modelOmegaOne := by
  let hzf := hM.isZFModel
  have hP := hProp.1; have hpM := hProp.2.1; have hleM := hProp.2.2.1
  have honeM := hProp.2.2.2.1
  have hMGzf := genericExtension_isZFModel hzf hP hpM hleM hG
  have hω₁M := hzf.pfa_omegaOne_spec
  have hω₁MG := hMGzf.pfa_omegaOne_spec
  have hsub : M ⊆ M.genericExtension G := pfa_subset_genExt hzf honeM hG
  apply le_antisymm
  · refine hω₁MG.2.2 M.modelOmegaOne hω₁M.1 ⟨hsub hω₁M.2.1.1, fun β hβ ⟨f, hfMG, hfBij⟩ ↦ ?_⟩
    have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβ hω₁M.2.1.1
    have hβcnt : M.IsModelCountable β.toZFSet := by
      rw [hM.isModelCountable_iff_modelCard_le_omega0 hβM]
      by_contra hgt
      have hωlt : Ordinal.omega0 < M.modelCard β.toZFSet := lt_of_not_ge hgt
      have hge := hω₁M.2.2 (M.modelCard β.toZFSet) hωlt (hM.isInnerModelCardinal_modelCard hβM)
      exact not_lt_of_ge (hge.trans (hM.modelCard_toZFSet_le hβM)) hβ
    obtain ⟨S, _, hSsub, hScnt, hScov⟩ :=
      hM.isModelProper_exists_countable_cover hProp hG hβM hβcnt hω₁M.2.1.1 hfMG hfBij.1
    have hSeq : S = M.modelOmegaOne.toZFSet := by
      refine ZFSet.ext fun b ↦ ⟨fun hb ↦ hSsub hb, fun hb ↦ ?_⟩
      obtain ⟨a, ha, hab⟩ := hfBij.2.2 b hb
      exact hScov a ha b hb hab
    have hω₁cnt : M.IsModelCountable M.modelOmegaOne.toZFSet := hSeq ▸ hScnt
    have hle := (hM.isModelCountable_iff_modelCard_le_omega0 hω₁M.2.1.1).mp hω₁cnt
    rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hω₁M.2.1] at hle
    exact not_lt_of_ge hle hω₁M.1
  · refine hω₁M.2.2 (M.genericExtension G).modelOmegaOne hω₁MG.1 ?_
    have hmemM : (M.genericExtension G).modelOmegaOne.toZFSet ∈ M :=
      (pfa_ord_mem_genExt_iff hzf honeM hG _).mp hω₁MG.2.1.1
    exact ⟨hmemM, fun β hβ ⟨f, hfM, hfBij⟩ ↦ hω₁MG.2.1.2 β hβ ⟨f, hsub hfM, hfBij⟩⟩

end OmegaOnePreservation

/-! ### 2. First-Order Uniform Definability and Relativization of Properness -/

section UniformProper

/-- Transitive-class formulation of countability: `x ∈ C` admits an injection into `ω` in `C`. -/
def IsClassCountable (C : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  x ∈ C ∧ ∃ om ∈ C, om = Ordinal.omega0.toZFSet ∧ ∃ f ∈ C, ZFSet.IsZFInjection x om f

@[simp]
theorem isClassCountable_iff {C : ZFClass.{u}} {x : ZFSet.{u}} :
    IsClassCountable C x ↔
      x ∈ C ∧ ∃ om ∈ C, om = Ordinal.omega0.toZFSet ∧ ∃ f ∈ C, ZFSet.IsZFInjection x om f :=
  Iff.rfl

/-- `IsClassCountable` is uniformly first-order definable across all transitive classes. -/
theorem uDef_isClassCountable :
    UniformDef IsTransitiveClass.{u} 1 (fun C xs ↦ IsClassCountable C (xs 0).val) :=
  UniformDef.congr (fun _ _ xs ↦ by
    simp only [isClassCountable_iff, (xs 0).property, true_and, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨om, homC, hom, f, hfC, hf⟩ ↦ ⟨⟨om, homC⟩, hom, ⟨f, hfC⟩, hf⟩,
      fun ⟨om, hom, f, hf⟩ ↦ ⟨om.val, om.property, hom, f.val, f.property, hf⟩⟩) <|
    UniformDef.ex <| (uDef_isOmega.relabel ![0]).and <|
      UniformDef.ex (uDef_isInj.relabel ![2, 1, 0])

/-- Transitive-class formulation of an internal club `K ⊆ [H]^ω` in `C`. -/
def IsClassClub (C : ZFClass.{u}) (H K : ZFSet.{u}) : Prop :=
  (∀ X ∈ K, X ⊆ H ∧ IsClassCountable C X) ∧
  (∀ Y ∈ C, Y ⊆ H → IsClassCountable C Y → ∃ X ∈ K, Y ⊆ X) ∧
  (∀ om ∈ C, om = Ordinal.omega0.toZFSet → ∀ f ∈ C, ZFSet.IsFunc om K f →
    (∀ m ∈ om, ∀ n ∈ om, (m ∈ n ∨ m = n) → ∀ X Y,
      ZFSet.pair m X ∈ f → ZFSet.pair n Y ∈ f → X ⊆ Y) →
    ∃ U ∈ K, ∀ z, z ∈ U ↔ z ∈ H ∧ ∃ n ∈ om, ∃ X, ZFSet.pair n X ∈ f ∧ z ∈ X)

@[simp]
theorem isClassClub_iff {C : ZFClass.{u}} {H K : ZFSet.{u}} :
    IsClassClub C H K ↔
      (∀ X ∈ K, X ⊆ H ∧ IsClassCountable C X) ∧
      (∀ Y ∈ C, Y ⊆ H → IsClassCountable C Y → ∃ X ∈ K, Y ⊆ X) ∧
      (∀ om ∈ C, om = Ordinal.omega0.toZFSet → ∀ f ∈ C, ZFSet.IsFunc om K f →
        (∀ m ∈ om, ∀ n ∈ om, (m ∈ n ∨ m = n) → ∀ X Y,
          ZFSet.pair m X ∈ f → ZFSet.pair n Y ∈ f → X ⊆ Y) →
        ∃ U ∈ K, ∀ z, z ∈ U ↔ z ∈ H ∧ ∃ n ∈ om, ∃ X, ZFSet.pair n X ∈ f ∧ z ∈ X) :=
  Iff.rfl

/-- `IsClassClub` is uniformly first-order definable across all transitive classes. -/
theorem uDef_isClassClub :
    UniformDef IsTransitiveClass.{u} 2 (fun C xs ↦ IsClassClub C (xs 0).val (xs 1).val) := by
  have h1 : UniformDef IsTransitiveClass.{u} 2
      (fun C xs ↦ ∀ X ∈ (xs 1).val, X ⊆ (xs 0).val ∧ IsClassCountable C X) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h X hXK ↦ h X.val hXK,
        fun h X hXK ↦ h ⟨X, htr.mem_of_mem (xs 1).property hXK⟩ hXK⟩) <|
      UniformDef.all ((UniformDef.of_mem 0 2).imp
        ((uDef_sub.relabel ![0, 1]).and (uDef_isClassCountable.relabel ![0])))
  have h2 : UniformDef IsTransitiveClass.{u} 2
      (fun C xs ↦ ∀ Y ∈ C, Y ⊆ (xs 0).val → IsClassCountable C Y → ∃ X ∈ (xs 1).val, Y ⊆ X) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h Y hYH hYcnt ↦ let ⟨X, hXK, hYX⟩ := h Y.val Y.property hYH hYcnt
          ⟨⟨X, htr.mem_of_mem (xs 1).property hXK⟩, hXK, hYX⟩,
        fun h Y hYC hYH hYcnt ↦ let ⟨X, hXK, hYX⟩ := h ⟨Y, hYC⟩ hYH hYcnt
          ⟨X.val, hXK, hYX⟩⟩) <|
      UniformDef.all ((uDef_sub.relabel ![0, 1]).imp
        ((uDef_isClassCountable.relabel ![0]).imp
          (UniformDef.ex ((UniformDef.of_mem 0 3).and (uDef_sub.relabel ![1, 0])))))
  have hMono : UniformDef IsTransitiveClass.{u} 2
      (fun _ xs ↦ ∀ m ∈ (xs 0).val, ∀ n ∈ (xs 0).val, (m ∈ n ∨ m = n) →
        ∀ X Y, ZFSet.pair m X ∈ (xs 1).val → ZFSet.pair n Y ∈ (xs 1).val → X ⊆ Y) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Subtype.ext_iff]
      constructor
      · intro h m hm n hn hmn X Y hmX hnY
        exact h m.val hm n.val hn hmn X.val Y.val hmX hnY
      · intro h m hm n hn hmn X Y hmX hnY
        exact h ⟨m, htr.mem_of_mem (xs 0).property hm⟩ hm ⟨n, htr.mem_of_mem
            (xs 0).property hn⟩ hn hmn
          ⟨X, pfa_pairR_mem htr (htr.mem_of_mem (xs 1).property hmX)⟩
          ⟨Y, pfa_pairR_mem htr (htr.mem_of_mem (xs 1).property hnY)⟩ hmX hnY) <|
      UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
      ((UniformDef.of_mem 1 0).or (UniformDef.of_eq 1 0)).imp <|
      UniformDef.all <| UniformDef.all <|
        (uDef_pairMem.relabel ![3, 1, 5]).imp <|
          (uDef_pairMem.relabel ![2, 0, 5]).imp (uDef_sub.relabel ![1, 0])
  have hUnion : UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦ ∀ z, z ∈ (xs 0).val ↔
        z ∈ (xs 1).val ∧ ∃ n ∈ (xs 2).val, ∃ X, ZFSet.pair n X ∈ (xs 3).val ∧ z ∈ X) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h z
        rw [h z.val]
        refine and_congr_right fun _ ↦
          ⟨fun ⟨n, hn, X, hnX, hzX⟩ ↦
            ⟨⟨n, htr.mem_of_mem (xs 2).property hn⟩, hn,
              ⟨X, pfa_pairR_mem htr (htr.mem_of_mem (xs 3).property hnX)⟩, hnX, hzX⟩,
           fun ⟨n, hn, X, hnX, hzX⟩ ↦ ⟨n.val, hn, X.val, hnX, hzX⟩⟩
      · intro h z
        constructor
        · intro hz
          obtain ⟨hz1, n, hn, X, hnX, hzX⟩ := (h ⟨z, htr.mem_of_mem (xs 0).property hz⟩).mp hz
          exact ⟨hz1, n.val, hn, X.val, hnX, hzX⟩
        · rintro ⟨hz1, n, hn, X, hnX, hzX⟩
          exact (h ⟨z, htr.mem_of_mem (xs 1).property hz1⟩).mpr
            ⟨hz1, ⟨n, htr.mem_of_mem (xs 2).property hn⟩, hn,
              ⟨X, pfa_pairR_mem htr (htr.mem_of_mem (xs 3).property hnX)⟩, hnX, hzX⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 1).iff <|
        (UniformDef.of_mem 0 2).and <|
          UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
            UniformDef.ex ((uDef_pairMem.relabel ![1, 0, 6]).and (UniformDef.of_mem 2 0))
  have h3 : UniformDef IsTransitiveClass.{u} 2
      (fun C xs ↦ ∀ om ∈ C, om = Ordinal.omega0.toZFSet → ∀ f ∈ C, ZFSet.IsFunc om (xs 1).val f →
        (∀ m ∈ om, ∀ n ∈ om, (m ∈ n ∨ m = n) → ∀ X Y,
          ZFSet.pair m X ∈ f → ZFSet.pair n Y ∈ f → X ⊆ Y) →
        ∃ U ∈ (xs 1).val, ∀ z, z ∈ U ↔
          z ∈ (xs 0).val ∧ ∃ n ∈ om, ∃ X, ZFSet.pair n X ∈ f ∧ z ∈ X) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h om hom f hfFunc hmon
        obtain ⟨U, hUK, hUiff⟩ := h om.val om.property hom f.val f.property hfFunc hmon
        exact ⟨⟨U, htr.mem_of_mem (xs 1).property hUK⟩, hUK, hUiff⟩
      · intro h om homC hom f hfC hfFunc hmon
        obtain ⟨U, hUK, hUiff⟩ := h ⟨om, homC⟩ hom ⟨f, hfC⟩ hfFunc hmon
        exact ⟨U.val, hUK, hUiff⟩) <|
      UniformDef.all <| (uDef_isOmega.relabel ![0]).imp <|
      UniformDef.all <| (uDef_isFunc.relabel ![1, 3, 0]).imp <|
        (hMono.relabel ![1, 0]).imp <|
          UniformDef.ex ((UniformDef.of_mem 0 4).and (hUnion.relabel ![0, 3, 2, 1]))
  exact h1.and (h2.and h3)

/-- Transitive-class first-order formulation of internal properness on `properBase`. -/
def IsClassProper (C : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) : Prop :=
  ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ C ∧ leSet ∈ C ∧ one ∈ C ∧
  ∃ H ∈ C, (∀ z ∈ C, z ∈ H ↔ z ∈ pSet ∨ z ⊆ pSet) ∧
    ∃ K ∈ C, IsClassClub C H K ∧
      ∀ X ∈ K, ∀ p ∈ X, p ∈ pSet →
        ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧ IsModelGenericCond pSet leSet X q

@[simp]
theorem isClassProper_iff {C : ZFClass.{u}} {pSet leSet one : ZFSet.{u}} :
    IsClassProper C pSet leSet one ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ C ∧ leSet ∈ C ∧ one ∈ C ∧
      ∃ H ∈ C, (∀ z ∈ C, z ∈ H ↔ z ∈ pSet ∨ z ⊆ pSet) ∧
        ∃ K ∈ C, IsClassClub C H K ∧
          ∀ X ∈ K, ∀ p ∈ X, p ∈ pSet →
            ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧ IsModelGenericCond pSet leSet X q :=
  Iff.rfl

/-- `IsClassProper` is uniformly first-order definable across all transitive classes. -/
theorem uDef_isClassProper :
    UniformDef IsTransitiveClass.{u} 3
      (fun C xs ↦ IsClassProper C (xs 0).val (xs 1).val (xs 2).val) := by
  have hGen : UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦ IsModelGenericCond (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [isModelGenericCond_iff, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h D hDX hD r hr hrq
        obtain ⟨d, hdD, hdX, s, hsP, hsr, hsd⟩ := h D.val hDX hD r.val hr hrq
        exact ⟨⟨d, htr.mem_of_mem (xs 2).property hdX⟩, hdD, hdX,
          ⟨s, htr.mem_of_mem (xs 0).property hsP⟩, hsP, hsr, hsd⟩
      · intro h D hDX hD r hr hrq
        obtain ⟨d, hdD, hdX, s, hsP, hsr, hsd⟩ :=
          h ⟨D, htr.mem_of_mem (xs 2).property hDX⟩ hDX hD ⟨r, htr.mem_of_mem
              (xs 0).property hr⟩ hr hrq
        exact ⟨d.val, hdD, hdX, s.val, hsP, hsr, hsd⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 3).imp <|
        (uDef_isDense.relabel ![1, 2, 0]).imp <|
          UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
            (uDef_pairMem.relabel ![0, 5, 3]).imp <|
              UniformDef.ex <| (UniformDef.of_mem 0 2).and <| (UniformDef.of_mem 0 5).and <|
                UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
                  (uDef_pairMem.relabel ![0, 2, 5]).and (uDef_pairMem.relabel ![0, 1, 5])
  have hGenAll : UniformDef IsTransitiveClass.{u} 3
      (fun _ xs ↦ ∀ X ∈ (xs 2).val, ∀ p ∈ X, p ∈ (xs 0).val →
        ∃ q ∈ (xs 0).val, ZFSet.pair q p ∈ (xs 1).val ∧
          IsModelGenericCond (xs 0).val (xs 1).val X q) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h X hXK p hpX hpP
        obtain ⟨q, hqP, hqp, hgx⟩ := h X.val hXK p.val hpX hpP
        exact ⟨⟨q, htr.mem_of_mem (xs 0).property hqP⟩, hqP, hqp, hgx⟩
      · intro h X hXK p hpX hpP
        have hXM : X ∈ _ := htr.mem_of_mem (xs 2).property hXK
        obtain ⟨q, hqP, hqp, hgx⟩ := h ⟨X, hXM⟩ hXK ⟨p, htr.mem_of_mem hXM hpX⟩ hpX hpP
        exact ⟨q.val, hqP, hqp, hgx⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 3).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
      (UniformDef.of_mem 0 2).imp <|
        UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
          (uDef_pairMem.relabel ![0, 1, 4]).and (hGen.relabel ![3, 4, 2, 0])
  have hBaseSpec : UniformDef IsTransitiveClass.{u} 2
      (fun C xs ↦ ∀ z ∈ C, z ∈ (xs 0).val ↔ z ∈ (xs 1).val ∨ z ⊆ (xs 1).val) :=
    UniformDef.congr (fun _ _ xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h z ↦ h z.val z.property, fun h z hzC ↦ h ⟨z, hzC⟩⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 1).iff
        ((UniformDef.of_mem 0 2).or (uDef_sub.relabel ![0, 2]))
  exact UniformDef.congr (fun _ _ xs ↦ by
    simp only [isClassProper_iff, (xs 0).property, (xs 1).property,
        (xs 2).property, true_and, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr_right fun _ ↦
      ⟨fun ⟨H, hHC, hHspec, K, hKC, hKclub, hKgen⟩ ↦
        ⟨⟨H, hHC⟩, hHspec, ⟨K, hKC⟩, hKclub, hKgen⟩,
       fun ⟨H, hHspec, K, hKclub, hKgen⟩ ↦
        ⟨H.val, H.property, hHspec, K.val, K.property, hKclub, hKgen⟩⟩) <|
    uDef_isForcingPoset.and <|
    UniformDef.ex <| (hBaseSpec.relabel ![0, 1]).and <|
      UniformDef.ex ((uDef_isClassClub.relabel ![1, 0]).and (hGenAll.relabel ![2, 3, 0]))

/-- Helper equivalence between `IsClassClub` and `IsModelClub` inside any `ZF`-model `M`. -/
private theorem IsZFModel.isClassClub_iff_isModelClub {M : ZFClass.{u}} (hM : M.IsZFModel)
    {H K : ZFSet.{u}} : IsClassClub M H K ↔ M.IsModelClub H K := by
  have hcnt : ∀ x, IsClassCountable M x ↔ M.IsModelCountable x := fun x ↦ by
    simp only [isClassCountable_iff, isModelCountable_iff]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨_, _, hom, f, hfM, hf⟩ ↦ ⟨f, hfM, hom ▸ hf⟩,
       fun ⟨f, hfM, hf⟩ ↦ ⟨_, hM.pfa_omega0_mem, rfl, f, hfM, hf⟩⟩
  simp only [isClassClub_iff, isModelClub_iff, hcnt]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h f hfM hfFunc hmon ↦ ?_,
    fun h om _ hom f hfM hfFunc hmon ↦ ?_⟩
  · have hmon' : ∀ m ∈ Ordinal.omega0.toZFSet, ∀ n ∈ Ordinal.omega0.toZFSet, (m ∈ n ∨ m = n) →
        ∀ X Y, ZFSet.pair m X ∈ f → ZFSet.pair n Y ∈ f → X ⊆ Y := by
      intro m hm n hn hmn X Y hmX hnY
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hm
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn
      obtain ⟨a, rfl⟩ := Ordinal.lt_omega0.mp hα
      obtain ⟨b, rfl⟩ := Ordinal.lt_omega0.mp hβ
      have hab : a ≤ b := by
        rcases hmn with hlt | heq
        · exact Nat.le_of_lt (Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt))
        · exact Nat.le_of_eq (Nat.cast_injective (Ordinal.toZFSet_injective heq))
      exact hmon a b hab X Y hmX hnY
    obtain ⟨U, hUK, hUiff⟩ := h _ hM.pfa_omega0_mem rfl f hfM hfFunc hmon'
    have hUeq : U = H.sep fun z ↦
        ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X := by
      ext z; rw [hUiff, ZFSet.mem_sep]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨n, hn, X, hnX, hzX⟩
        obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact ⟨k, X, hnX, hzX⟩
      · rintro ⟨k, X, hkX, hzX⟩
        exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k), X, hkX, hzX⟩
    exact hUeq ▸ hUK
  · subst hom
    have hmon' : ∀ m n : ℕ, m ≤ n → ∀ X Y,
        ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
        ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y := fun m n hmn X Y hmX hnY ↦ by
      have hm : (m : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m)
      have hn : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
      have hord : (m : Ordinal.{u}).toZFSet ∈ (n : Ordinal.{u}).toZFSet ∨
          (m : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet := by
        rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
        · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt))
        · exact .inr rfl
      exact hmon _ hm _ hn hord X Y hmX hnY
    refine ⟨H.sep (fun z ↦ ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X),
      h f hfM hfFunc hmon', fun z ↦ ?_⟩
    rw [ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨k, X, hkX, hzX⟩
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k), X, hkX, hzX⟩
    · rintro ⟨n, hn, X, hnX, hzX⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
      exact ⟨k, X, hnX, hzX⟩

/-- Inside any transitive `ZFC` model `M`, `IsClassProper M` agrees with `M.IsModelProper`. -/
theorem IsZFCModel.isClassProper_iff_isModelProper {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} :
    IsClassProper M pSet leSet one ↔ M.IsModelProper pSet leSet one := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  rw [isClassProper_iff, hM.isModelProper_iff_isModelProperOn_base]
  refine and_congr_right fun _ ↦ and_congr_right fun hpM ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hHM, hHspec, K, hKM, hKclub, hKgen⟩
    have hHeq : H = properBase M pSet := by
      ext z; rw [mem_properBase_iff]
      constructor
      · intro hzH
        have hzM : z ∈ M := htr.mem_of_mem hHM hzH
        rcases (hHspec z hzM).mp hzH with h1 | h2
        · exact .inl h1
        · exact .inr ⟨h2, hzM⟩
      · rintro (hzp | ⟨hzsub, hzM⟩)
        · exact (hHspec z (htr.mem_of_mem hpM hzp)).mpr (.inl hzp)
        · exact (hHspec z hzM).mpr (.inr hzsub)
    rw [hHeq, hzf.isClassClub_iff_isModelClub] at hKclub
    exact ⟨K, hKM, hKclub, hKgen⟩
  · rintro ⟨K, hKM, hKclub, hKgen⟩
    refine ⟨properBase M pSet, hzf.properBase_mem hpM, fun z hzM ↦ ?_,
      K, hKM, (hzf.isClassClub_iff_isModelClub).mpr hKclub, hKgen⟩
    rw [mem_properBase_iff]; tauto

/-- Absoluteness of `IsClassProper` between `M` and any sufficiently closed transitive
set `K ⊆ M`. -/
theorem IsZFCModel.isClassProper_setClass_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {K pSet leSet one : ZFSet.{u}}
    (hKtr : K.IsTransitive) (hKsub : ∀ z ∈ K, z ∈ M)
    (hpK : pSet ∈ K) (hleK : leSet ∈ K) (honeK : one ∈ K)
    (hωK : Ordinal.omega0.toZFSet ∈ K) (hH₀K : properBase M pSet ∈ K)
    (hSubK : ∀ Y ∈ M, Y ⊆ properBase M pSet → Y ∈ K)
    (hClubK : ∀ C ∈ M, C ⊆ M.powersetM (properBase M pSet) → C ∈ K)
    (hInjK : ∀ X ∈ M, X ⊆ properBase M pSet →
      ∀ f ∈ M, ZFSet.IsZFInjection X Ordinal.omega0.toZFSet f → f ∈ K)
    (hSeqK : ∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetM (properBase M pSet)) f →
      f ∈ K) :
    IsClassProper (setClass K) pSet leSet one ↔ M.IsModelProper pSet leSet one := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let H₀ := properBase M pSet
  have hpM : pSet ∈ M := hKsub pSet hpK
  have hleM : leSet ∈ M := hKsub leSet hleK
  have honeM : one ∈ M := hKsub one honeK
  have hH₀spec : ∀ z ∈ setClass K, z ∈ H₀ ↔ z ∈ pSet ∨ z ⊆ pSet := fun z hzK ↦ by
    rw [mem_properBase_iff]; have hzM := hKsub z hzK; tauto
  have hHuniq : ∀ H ∈ setClass K, (∀ z ∈ setClass K, z ∈ H ↔ z ∈ pSet ∨ z ⊆ pSet) → H = H₀ := by
    intro H hHK hHspec
    ext z; rw [mem_properBase_iff]
    constructor
    · intro hzH
      have hzK : z ∈ K := hKtr H hHK hzH
      have hzM : z ∈ M := hKsub z hzK
      rcases (hHspec z hzK).mp hzH with h1 | h2
      · exact .inl h1
      · exact .inr ⟨h2, hzM⟩
    · rintro (hzp | ⟨hzsub, hzM⟩)
      · exact (hHspec z (hKtr pSet hpK hzp)).mpr (.inl hzp)
      · have hzH₀ : z ∈ H₀ := mem_properBase_iff.mpr (.inr ⟨hzsub, hzM⟩)
        exact (hHspec z (hKtr H₀ hH₀K hzH₀)).mpr (.inr hzsub)
  have hCntIff : ∀ X, X ⊆ H₀ → (IsClassCountable (setClass K) X ↔ M.IsModelCountable X) := by
    intro X hXH₀
    simp only [isClassCountable_iff, isModelCountable_iff, mem_setClass_iff]
    constructor
    · rintro ⟨hXK, _, _, hom, f, hfK, hfInj⟩
      exact ⟨hKsub X hXK, f, hKsub f hfK, hom ▸ hfInj⟩
    · rintro ⟨hXM, f, hfM, hfInj⟩
      exact ⟨hSubK X hXM hXH₀, _, hωK, rfl, f, hInjK X hXM hXH₀ f hfM hfInj, hfInj⟩
  have hClubIff : ∀ C ∈ K, IsClassClub (setClass K) H₀ C ↔ IsClassClub M H₀ C := by
    intro C hCK
    simp only [isClassClub_iff, mem_setClass_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun X hXC ↦ let ⟨hsub, hcnt⟩ := h1 X hXC
          ⟨hsub, (hCntIff X hsub).mp hcnt |> fun h ↦
            ⟨h.1, _, hzf.pfa_omega0_mem, rfl, h.2⟩⟩,
        fun Y hYM hYH₀ hYcnt ↦ ?_,
        fun om _ hom f hfM hfFunc hmon ↦ ?_⟩
      · have hYMcnt : M.IsModelCountable Y := by
          obtain ⟨_, _, _, hom, f, hfM, hf⟩ := hYcnt
          exact ⟨hYM, f, hfM, hom ▸ hf⟩
        exact h2 Y (hSubK Y hYM hYH₀) hYH₀ ((hCntIff Y hYH₀).mpr hYMcnt)
      · subst hom
        have hfSub : ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetM H₀) f :=
          ⟨fun w hw ↦ by
            obtain ⟨n, hn, X, hXC, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hw)
            exact ZFSet.pair_mem_prod.mpr
              ⟨hn, mem_powersetM_iff.mpr ⟨(h1 X hXC).1, hKsub X (hKtr C hCK hXC)⟩⟩, hfFunc.2⟩
        exact h3 _ hωK rfl f (hSeqK f hfM hfSub) hfFunc hmon
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun X hXC ↦ let ⟨hsub, hcnt⟩ := h1 X hXC
          ⟨hsub, (hCntIff X hsub).mpr (by
            obtain ⟨hXM, _, _, hom, f, hfM, hf⟩ := hcnt
            exact ⟨hXM, f, hfM, hom ▸ hf⟩)⟩,
        fun Y hYK hYH₀ hYcnt ↦ ?_,
        fun om _ hom f hfK hfFunc hmon ↦ ?_⟩
      · have hYMcnt := (hCntIff Y hYH₀).mp hYcnt
        exact h2 Y (hKsub Y hYK) hYH₀ ⟨hYMcnt.1, _, hzf.pfa_omega0_mem, rfl, hYMcnt.2⟩
      · exact h3 om (hKsub om (hom ▸ hωK)) hom f (hKsub f hfK) hfFunc hmon
  rw [← hM.isClassProper_iff_isModelProper, isClassProper_iff, isClassProper_iff]
  simp only [mem_setClass_iff, hpK, hleK, honeK, hpM, hleM, honeM, true_and]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hHK, hHspec, C, hCK, hCclub, hCgen⟩
    have hHeq : H = H₀ := hHuniq H hHK hHspec
    subst hHeq
    exact ⟨H₀, hKsub H₀ hH₀K, fun z hzM ↦ by rw [mem_properBase_iff]; tauto,
      C, hKsub C hCK, (hClubIff C hCK).mp hCclub, hCgen⟩
  · rintro ⟨H, hHM, hHspec, C, hCM, hCclub, hCgen⟩
    have hHeq : H = H₀ := by
      ext z; rw [mem_properBase_iff]
      constructor
      · intro hzH
        have hzM := htr.mem_of_mem hHM hzH
        rcases (hHspec z hzM).mp hzH with h1 | h2
        · exact .inl h1
        · exact .inr ⟨h2, hzM⟩
      · rintro (hzp | ⟨hzsub, hzM⟩)
        · exact (hHspec z (htr.mem_of_mem hpM hzp)).mpr (.inl hzp)
        · exact (hHspec z hzM).mpr (.inr hzsub)
    subst hHeq
    have hCsub : C ⊆ M.powersetM H₀ := fun X hXC ↦
      mem_powersetM_iff.mpr ⟨(hCclub.1 X hXC).1, htr.mem_of_mem hCM hXC⟩
    have hCK : C ∈ K := hClubK C hCM hCsub
    exact ⟨H₀, hH₀K, hH₀spec, C, hCK, (hClubIff C hCK).mpr hCclub, hCgen⟩

/-- Rank-slice absoluteness of `IsClassProper`: for any ordinal `θ` with
`(properBase M pSet).rank + 4 ≤ θ` and `Ordinal.omega0 + 4 ≤ θ`, `IsClassProper` on
`setClass (rankSlice M θ)` is equivalent to `M.IsModelProper`. -/
theorem IsZFCModel.isClassProper_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} {pSet leSet one : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleR : leSet ∈ rankSlice M θ) (honeR : one ∈ rankSlice M θ)
    (hθBase : (properBase M pSet).rank + 4 ≤ θ)
    (hθω : Ordinal.omega0 + 4 ≤ θ) :
    IsClassProper (setClass (rankSlice M θ)) pSet leSet one ↔ M.IsModelProper pSet leSet one := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let α : Ordinal.{u} := max (properBase M pSet).rank Ordinal.omega0
  have hα4 : α + 4 ≤ θ := by
    rcases le_total (properBase M pSet).rank Ordinal.omega0 with h | h
    · simpa [α, h] using hθω
    · simpa [α, h] using hθBase
  have hH₀M : properBase M pSet ∈ M := hzf.properBase_mem hpM
  have hsubR : ∀ {x : ZFSet.{u}} {β : Ordinal.{u}}, x ∈ M → x.rank < β → β ≤ θ →
      x ∈ rankSlice M θ := fun hxM hxr hβθ ↦
    mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hxr.trans_le hβθ), hxM⟩
  have hrank_sub : ∀ {A B : ZFSet.{u}}, A ⊆ B → A.rank ≤ B.rank := fun hsub ↦
    ZFSet.subset_vonNeumann.mp fun z hz ↦ ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hsub hz))
  have hlt1 : α < α + 1 := Order.lt_succ α
  have hle1 : α + 1 ≤ θ :=
    (add_le_add_right (by exact_mod_cast (by decide : 1 ≤ 4) : (1 : Ordinal.{u}) ≤ 4) α).trans hα4
  have hle2 : α + 2 ≤ θ :=
    (add_le_add_right (by exact_mod_cast (by decide : 2 ≤ 4) : (2 : Ordinal.{u}) ≤ 4) α).trans hα4
  have hle3 : α + 3 ≤ θ :=
    (add_le_add_right (by exact_mod_cast (by decide : 3 ≤ 4) : (3 : Ordinal.{u}) ≤ 4) α).trans hα4
  have hH₀R : properBase M pSet ∈ rankSlice M θ :=
    hsubR hH₀M ((le_max_left _ _).trans_lt hlt1) hle1
  have hpR : pSet ∈ rankSlice M θ :=
    hsubR hpM ((hrank_sub (subset_properBase M pSet)).trans_lt
      ((le_max_left _ _).trans_lt hlt1)) hle1
  have hωR : Ordinal.omega0.toZFSet ∈ rankSlice M θ :=
    ord_mem_rankSlice hzf.pfa_omega0_mem (((le_max_right _ _).trans_lt hlt1).trans_le hle1)
  refine hM.isClassProper_setClass_iff (rankSlice_isTransitive htr θ)
    (fun z hz ↦ (mem_rankSlice_iff.mp hz).2) hpR hleR honeR hωR hH₀R
    (fun Y hYM hYH₀ ↦ hsubR hYM ((hrank_sub hYH₀).trans_lt ((le_max_left _ _).trans_lt hlt1)) hle1)
    (fun C hCM hCsub ↦ ?_) (fun X hXM hXH₀ f hfM hfInj ↦ ?_) (fun f hfM hfFunc ↦ ?_)
  · have hCrk : C.rank ≤ α + 1 := ZFSet.subset_vonNeumann.mp fun Y hYC ↦
      ZFSet.mem_vonNeumann.mpr
        ((hrank_sub (mem_powersetM_iff.mp (hCsub hYC)).1).trans_lt
          ((le_max_left _ _).trans_lt hlt1))
    exact hsubR hCM (hCrk.trans_lt (by
      rw [show α + 2 = (α + 1) + 1 by rw [add_assoc]; norm_num]; exact Order.lt_succ _)) hle2
  · have hfrk : f.rank ≤ α + 2 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
      obtain ⟨x, hx, n, hn, rfl⟩ := ZFSet.mem_prod.mp (hfInj.1.1 hw)
      have hxR : x ∈ rankSlice M α := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem (hXH₀ hx)).trans_le (le_max_left _ _)),
          htr.mem_of_mem hXM hx⟩
      have hnlt : n.rank < Ordinal.omega0 := by
        simpa [Ordinal.rank_toZFSet] using ZFSet.rank_lt_of_mem hn
      have hnR : n ∈ rankSlice M α := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (hnlt.trans_le (le_max_right _ _)),
          htr.mem_of_mem hzf.pfa_omega0_mem hn⟩
      exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hzf hxR hnR)).1
    exact hsubR hfM (hfrk.trans_lt (by
      rw [show α + 3 = (α + 2) + 1 by rw [add_assoc]; norm_num]; exact Order.lt_succ _)) hle3
  · have hfrk : f.rank ≤ α + 3 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
      obtain ⟨n, hn, X, hXP, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hw)
      have hnlt : n.rank < Ordinal.omega0 := by
        simpa [Ordinal.rank_toZFSet] using ZFSet.rank_lt_of_mem hn
      have hnR : n ∈ rankSlice M (α + 1) := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (hnlt.trans_le ((le_max_right _ _).trans hlt1.le)),
          htr.mem_of_mem hzf.pfa_omega0_mem hn⟩
      obtain ⟨hXH₀, hXM⟩ := mem_powersetM_iff.mp hXP
      have hXR : X ∈ rankSlice M (α + 1) := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr ((hrank_sub hXH₀).trans_lt ((le_max_left _ _).trans_lt hlt1)),
          hXM⟩
      have hpR' := pair_mem_rankSlice hzf hnR hXR
      rw [show (α + 1) + 2 = α + 3 by rw [add_assoc]; norm_num] at hpR'
      exact (mem_rankSlice_iff.mp hpR').1
    exact hsubR hfM (hfrk.trans_lt (by
      rw [show α + 4 = (α + 3) + 1 by rw [add_assoc]; norm_num]; exact Order.lt_succ _)) hα4

end UniformProper

end ZFClass
