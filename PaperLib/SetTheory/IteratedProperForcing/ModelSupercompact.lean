module

public import PaperLib.SetTheory.IteratedProperForcing.ModelCardArith

/-!
# Supercompact Inaccessibility in a Transitive Model `M`

Consequences (under standard Lean axioms) of `M.IsModelSupercompact κ` inside a transitive `ZFC`
model `M`:

- `ZFClass.IsZFModel.isModelSupercompact_trans_mem`: at `lam = κ`, the set
  `T = Psub.sep ZFSet.IsTransitive` lies in the normal fine `κ`-complete ultrafilter `U`.
- `ZFClass.IsZFModel.isInnerModelRegularCardinal_of_isModelSupercompact`: `κ` is regular in `M`.
- `ZFClass.IsZFCModel.modelCard_powersetM_lt_of_isModelSupercompact`: `κ` is strong limit in `M`.
- `ZFClass.IsZFCModel.modelOmegaOne_lt_of_isModelSupercompact`,
  `ZFClass.IsZFCModel.modelCard_funcSpaceM_lt_of_isModelSupercompact`,
  `ZFClass.IsZFCModel.modelCard_rankSlice_lt_of_isModelSupercompact`, and
  `ZFClass.IsZFCModel.mem_rankSlice_of_subset_of_modelCard_lt`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder

namespace ZFClass

/-! ### 2. Supercompact Cardinals Are Strongly Inaccessible in `M` -/

section SupercompactInacc

/-- Binary intersection closure of a `κ`-complete ultrafilter `U ∈ M` on `Psub ∈ M` for `κ > ω`. -/
private theorem supercompact_inter_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ : Ordinal.{u}} (hω : Ordinal.omega0 < κ) (hκM : κ.toZFSet ∈ M)
    {Psub U : ZFSet.{u}} (hUM : U ∈ M)
    (hcomp : ∀ α < κ, ∀ F ∈ M, ZFSet.IsFunc α.toZFSet U F →
      Psub.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) ∈ U)
    {A B : ZFSet.{u}} (hA : A ∈ U) (hB : B ∈ U) :
    Psub.sep (fun x ↦ x ∈ A ∧ x ∈ B) ∈ U := by
  let hrud := hM.isRudimentaryClosed; let htr := hM.isTransitiveClass
  have h2lt : (2 : Ordinal.{u}) < κ := (Ordinal.natCast_lt_omega0 2).trans hω
  have h0M : (0 : Ordinal.{u}).toZFSet ∈ M := hM.ord_mem_of_lt (Ordinal.omega0_pos.trans hω) hκM
  have h1M : (1 : Ordinal.{u}).toZFSet ∈ M :=
    hM.ord_mem_of_lt (by simpa using (Ordinal.natCast_lt_omega0 1).trans hω) hκM
  have h0ne1 : (0 : Ordinal.{u}).toZFSet ≠ (1 : Ordinal.{u}).toZFSet := fun h ↦ by
    have := Ordinal.toZFSet_injective h; norm_num at this
  let F : ZFSet.{u} := {ZFSet.pair (0 : Ordinal.{u}).toZFSet A,
    ZFSet.pair (1 : Ordinal.{u}).toZFSet B}
  have hFM : F ∈ M := hrud.insert_mem (hrud.pair_mem h0M (htr.mem_of_mem hUM hA))
    (hrud.singleton_mem (hrud.pair_mem h1M (htr.mem_of_mem hUM hB)))
  have hFunc : ZFSet.IsFunc (2 : Ordinal.{u}).toZFSet U F := by
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · rcases ZFSet.mem_insert_iff.mp hp with rfl | hp'
      · exact ZFSet.pair_mem_prod.mpr
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (by norm_num), hA⟩
      · rw [ZFSet.mem_singleton.mp hp']
        exact ZFSet.pair_mem_prod.mpr
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (by norm_num), hB⟩
    · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      have hξlt : ξ < (2 : ℕ) := by simpa using hξ
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (hξ.trans (Ordinal.natCast_lt_omega0 2))
      have hn : n < 2 := by exact_mod_cast hξlt
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with rfl | rfl
      · refine ⟨A, ZFSet.mem_insert_iff.mpr (.inl (by simp)), fun y hy ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hy with h1 | h2
        · exact (ZFSet.pair_injective h1).2
        · exact (h0ne1 (by simpa using (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).1)).elim
      · refine ⟨B, ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr (by simp))),
          fun y hy ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hy with h1 | h2
        · have h1' : (1 : Ordinal.{u}).toZFSet = (0 : Ordinal.{u}).toZFSet := by
            simpa using (ZFSet.pair_injective h1).1
          exact (h0ne1 h1'.symm).elim
        · exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2
  have hmem := hcomp 2 h2lt F hFM hFunc
  have hEq : Psub.sep (fun x ↦ ∀ ξ < (2 : Ordinal.{u}), ∀ C,
      ZFSet.pair ξ.toZFSet C ∈ F → x ∈ C) = Psub.sep (fun x ↦ x ∈ A ∧ x ∈ B) := by
    ext x
    simp only [ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ ⟨fun h ↦
      ⟨h 0 (by norm_num) A (ZFSet.mem_insert_iff.mpr (.inl rfl)),
       h 1 (by norm_num) B (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))⟩,
      fun ⟨hxA, hxB⟩ ξ _ C hC ↦ ?_⟩
    rcases ZFSet.mem_insert_iff.mp hC with h1 | h2
    · rw [(ZFSet.pair_injective h1).2]; exact hxA
    · rw [(ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2]; exact hxB
  rwa [← hEq]

/-- For a supercompact cardinal `κ` in `M`, at `lam = κ` the witness `Psub, U ∈ M` satisfies
`T := Psub.sep ZFSet.IsTransitive ∈ U`, and every `x ∈ T` equals `α.toZFSet` for some `α < κ`. -/
theorem IsZFModel.isModelSupercompact_trans_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    ∃ Psub ∈ M,
      (∀ x, x ∈ Psub ↔
        x ∈ M ∧ x ⊆ κ.toZFSet ∧ ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection x α.toZFSet f) ∧
      ∃ U ∈ M,
        (∀ A ∈ U, A ⊆ Psub) ∧
        Psub ∈ U ∧
        (∅ : ZFSet.{u}) ∉ U ∧
        (∀ A ∈ M, A ⊆ Psub → A ∈ U ∨ (Psub \ A) ∈ U) ∧
        (∀ A ∈ U, ∀ B ∈ M, A ⊆ B → B ⊆ Psub → B ∈ U) ∧
        (∀ α < κ, ∀ F ∈ M, ZFSet.IsFunc α.toZFSet U F →
          Psub.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) ∈ U) ∧
        (∀ β < κ, Psub.sep (fun x ↦ β.toZFSet ∈ x) ∈ U) ∧
        Psub.sep ZFSet.IsTransitive ∈ U ∧
        ∀ x ∈ Psub.sep ZFSet.IsTransitive, ∃ α < κ, x = α.toZFSet := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨hωκ, hκCard, hmeas⟩ := hκ
  obtain ⟨Psub, hPsubM, hPsub, U, hUM, hUsub, hPsubU, hnoEmp, hultra, hup, hcomp, hfine, hnorm⟩ :=
    hmeas κ le_rfl hκCard
  have hA_in_U : ∀ β < κ, Psub.sep (fun x ↦ β.toZFSet ⊆ x) ∈ U := fun β hβ ↦ by
    have hβM : β.toZFSet ∈ M := hM.ord_mem_of_lt hβ hκCard.1
    let F := (β.toZFSet.prod U).sep fun p ↦
      ∃ ξ A : M, p = ZFSet.pair ξ.val A.val ∧
        ∀ x : M, x.val ∈ A.val ↔ x.val ∈ Psub ∧ ξ.val ∈ x.val
    have hFM : F ∈ M := by
      have hbody : ModelDef M 3 (fun xs ↦
          (xs 2).val = ZFSet.pair (xs 1).val (xs 0).val ∧
          ∀ x : M, x.val ∈ (xs 0).val ↔ x.val ∈ Psub ∧ (xs 1).val ∈ x.val) :=
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
          (ModelDef.all ((ModelDef.of_mem 0 1).iff
            ((ModelDef.of_mem_const 0 ⟨Psub, hPsubM⟩).and (ModelDef.of_mem 2 0))))
      exact (ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
        ModelDef.ex (ModelDef.ex hbody)).sep_mem
        htr hM.satisfiesComprehension (hrud.prod_mem hβM hUM)
    have hFunc : ZFSet.IsFunc β.toZFSet U F := by
      refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      let A := Psub.sep (fun x ↦ ξ.toZFSet ∈ x)
      have hAU : A ∈ U := hfine ξ (hξ.trans hβ)
      have hAM : A ∈ M := htr.mem_of_mem hUM hAU
      refine ⟨A, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hAU⟩,
        ⟨ξ.toZFSet, htr.mem_of_mem hβM ha⟩, ⟨A, hAM⟩, rfl, fun x ↦ by simp [A]⟩, fun B hB ↦ ?_⟩
      obtain ⟨_, a', B', hp, hsp⟩ := ZFSet.mem_sep.mp hB
      obtain ⟨haEq, hBEq⟩ := ZFSet.pair_injective hp
      ext z
      rw [ZFSet.mem_sep]
      have hBM : B ∈ M := htr.mem_of_mem hUM (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hB).1).2
      rw [hBEq]
      constructor
      · intro hzB
        have hz := (hsp ⟨z, htr.mem_of_mem hBM (hBEq.symm ▸ hzB)⟩).mp hzB
        exact ⟨hz.1, haEq ▸ hz.2⟩
      · rintro ⟨hzP, hξz⟩
        exact (hsp ⟨z, htr.mem_of_mem hPsubM hzP⟩).mpr ⟨hzP, haEq.symm ▸ hξz⟩
    have hmem := hcomp β hβ F hFM hFunc
    have hEq : Psub.sep (fun x ↦ ∀ ξ < β, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) =
        Psub.sep (fun x ↦ β.toZFSet ⊆ x) := by
      ext x
      simp only [ZFSet.mem_sep]
      refine and_congr_right fun hxP ↦ ⟨fun h z hz ↦ ?_, fun hsub ξ hξ A hξA ↦ ?_⟩
      · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        let A := Psub.sep (fun y ↦ ξ.toZFSet ∈ y)
        have hAU : A ∈ U := hfine ξ (hξ.trans hβ)
        have hξA : ZFSet.pair ξ.toZFSet A ∈ F := ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hz, hAU⟩, ⟨ξ.toZFSet, htr.mem_of_mem hβM hz⟩,
           ⟨A, htr.mem_of_mem hUM hAU⟩, rfl, fun y ↦ by simp [A]⟩
        exact (ZFSet.mem_sep.mp (h ξ hξ A hξA)).2
      · obtain ⟨_, a', A', hp, hsp⟩ := ZFSet.mem_sep.mp hξA
        obtain ⟨haEq, hAEq⟩ := ZFSet.pair_injective hp
        rw [hAEq]
        exact (hsp ⟨x, htr.mem_of_mem hPsubM hxP⟩).mpr
          ⟨hxP, haEq.symm ▸ hsub (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)⟩
    rwa [← hEq]
  let G := (κ.toZFSet.prod U).sep fun p ↦
    ∃ β A : M, p = ZFSet.pair β.val A.val ∧
      ∀ x : M, x.val ∈ A.val ↔ x.val ∈ Psub ∧ β.val ⊆ x.val
  have hGM : G ∈ M := by
    have hbody : ModelDef M 3 (fun xs ↦
        (xs 2).val = ZFSet.pair (xs 1).val (xs 0).val ∧
        ∀ x : M, x.val ∈ (xs 0).val ↔ x.val ∈ Psub ∧ (xs 1).val ⊆ x.val) :=
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
        (ModelDef.all ((ModelDef.of_mem 0 1).iff
          ((ModelDef.of_mem_const 0 ⟨Psub, hPsubM⟩).and
            ((uDef_sub.toModelDef htr).relabel ![2, 0]))))
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
      ModelDef.ex (ModelDef.ex hbody)).sep_mem
      htr hM.satisfiesComprehension (hrud.prod_mem hκCard.1 hUM)
  have hGFunc : ZFSet.IsFunc κ.toZFSet U G := by
    refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    let A := Psub.sep (fun x ↦ β.toZFSet ⊆ x)
    have hAU : A ∈ U := hA_in_U β hβ
    have hAM : A ∈ M := htr.mem_of_mem hUM hAU
    refine ⟨A, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hAU⟩,
      ⟨β.toZFSet, htr.mem_of_mem hκCard.1 ha⟩, ⟨A, hAM⟩, rfl, fun x ↦ by simp [A]⟩, fun B hB ↦ ?_⟩
    obtain ⟨_, a', B', hp, hsp⟩ := ZFSet.mem_sep.mp hB
    obtain ⟨haEq, hBEq⟩ := ZFSet.pair_injective hp
    have hBM : B ∈ M := htr.mem_of_mem hUM (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hB).1).2
    ext z
    rw [ZFSet.mem_sep, hBEq]
    constructor
    · intro hzB
      have hz := (hsp ⟨z, htr.mem_of_mem hBM (hBEq.symm ▸ hzB)⟩).mp hzB
      exact ⟨hz.1, haEq ▸ hz.2⟩
    · rintro ⟨hzP, hsub⟩
      exact (hsp ⟨z, htr.mem_of_mem hPsubM hzP⟩).mpr ⟨hzP, haEq.symm ▸ hsub⟩
  have hdiag := hnorm G hGM hGFunc
  have hTU : Psub.sep ZFSet.IsTransitive ∈ U := by
    have hEq : Psub.sep (fun x ↦ ∀ β < κ, β.toZFSet ∈ x → ∀ A, ZFSet.pair β.toZFSet A ∈ G →
        x ∈ A) = Psub.sep ZFSet.IsTransitive := by
      ext x
      simp only [ZFSet.mem_sep]
      refine and_congr_right fun hxP ↦ ⟨fun h y hyx z hzy ↦ ?_, fun htrX β hβ hβx A hβA ↦ ?_⟩
      · have hyκ : y ∈ κ.toZFSet := ((hPsub x).mp hxP).2.1 hyx
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyκ
        let A := Psub.sep (fun w ↦ β.toZFSet ⊆ w)
        have hAU : A ∈ U := hA_in_U β hβ
        have hβA : ZFSet.pair β.toZFSet A ∈ G := ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hyκ, hAU⟩, ⟨β.toZFSet, htr.mem_of_mem hκCard.1 hyκ⟩,
           ⟨A, htr.mem_of_mem hUM hAU⟩, rfl, fun w ↦ by simp [A]⟩
        exact (ZFSet.mem_sep.mp (h β hβ hyx A hβA)).2 hzy
      · obtain ⟨_, b', A', hp, hsp⟩ := ZFSet.mem_sep.mp hβA
        obtain ⟨hbEq, hAEq⟩ := ZFSet.pair_injective hp
        rw [hAEq]
        exact (hsp ⟨x, htr.mem_of_mem hPsubM hxP⟩).mpr
          ⟨hxP, hbEq.symm ▸ fun z hz ↦ htrX.mem_trans hz hβx⟩
    rwa [← hEq]
  refine ⟨Psub, hPsubM, hPsub, U, hUM, hUsub, hPsubU, hnoEmp, hultra, hup, hcomp, hfine, hTU,
    fun x hxT ↦ ?_⟩
  obtain ⟨hxP, hxTr⟩ := ZFSet.mem_sep.mp hxT
  obtain ⟨_, hxSub, γ, hγκ, f, hfM, hfInj⟩ := (hPsub x).mp hxP
  have hxOrd : x.IsOrdinal := ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
    ⟨hxTr, fun z hz ↦ ((ZFSet.isOrdinal_toZFSet κ).mem (hxSub hz)).isTransitive⟩
  have hle : x.rank ≤ κ :=
    Ordinal.toZFSet_subset_toZFSet_iff.mp (hxOrd.toZFSet_rank_eq.symm ▸ hxSub)
  have hne : x.rank ≠ κ := fun hEq ↦ by
    have hxEq : x = κ.toZFSet := hxOrd.toZFSet_rank_eq.symm.trans (congrArg Ordinal.toZFSet hEq)
    exact hM.pfa_not_inj_of_card hκCard hγκ ⟨f, hfM, hxEq ▸ hfInj⟩
  exact ⟨x.rank, lt_of_le_of_ne hle hne, hxOrd.toZFSet_rank_eq.symm⟩

/-- Every supercompact cardinal in a `ZF`-model `M` is an `M`-regular cardinal. -/
theorem IsZFModel.isInnerModelRegularCardinal_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    M.IsInnerModelRegularCardinal κ := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨Psub, hPsubM, _, U, hUM, _, _, hnoEmp, _, _, hcomp, hfine, hTU, hTord⟩ :=
    hM.isModelSupercompact_trans_mem hκ
  refine ⟨hκ.1.le, hκ.2.1, fun γ hγκ ⟨f, hfM, hfFunc, hcof⟩ ↦ ?_⟩
  have hγM : γ.toZFSet ∈ M := hM.ord_mem_of_lt hγκ hκ.2.1.1
  let F := (γ.toZFSet.prod U).sep fun p ↦
    ∃ ξ c A : M, p = ZFSet.pair ξ.val A.val ∧ ZFSet.pair ξ.val c.val ∈ f ∧
      ∀ x : M, x.val ∈ A.val ↔ x.val ∈ Psub ∧ c.val ∈ x.val
  have hFM : F ∈ M := by
    have hbody : ModelDef M 4 (fun xs ↦
        (xs 3).val = ZFSet.pair (xs 2).val (xs 0).val ∧ ZFSet.pair (xs 2).val (xs 1).val ∈ f ∧
        ∀ x : M, x.val ∈ (xs 0).val ↔ x.val ∈ Psub ∧ (xs 1).val ∈ x.val) :=
      ((uDef_isPair.toModelDef htr).relabel ![2, 0, 3]).and <|
      (mDef_pairMem_const htr ⟨f, hfM⟩ 2 1).and
        (ModelDef.all ((ModelDef.of_mem 0 1).iff
          ((ModelDef.of_mem_const 0 ⟨Psub, hPsubM⟩).and (ModelDef.of_mem 2 0))))
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex hbody))).sep_mem
      htr hM.satisfiesComprehension (hrud.prod_mem hγM hUM)
  have hFunc : ZFSet.IsFunc γ.toZFSet U F := by
    refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
    obtain ⟨c, hac, hcu⟩ := hfFunc.2 a ha
    have hcκ : c ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hfFunc.1 hac)).2
    obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hcκ
    let A := Psub.sep (fun x ↦ δ.toZFSet ∈ x)
    have hAU : A ∈ U := hfine δ hδκ
    refine ⟨A, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hAU⟩,
      ⟨a, htr.mem_of_mem hγM ha⟩, ⟨δ.toZFSet, htr.mem_of_mem hκ.2.1.1 hcκ⟩,
      ⟨A, htr.mem_of_mem hUM hAU⟩, rfl, hac, fun x ↦ by simp [A]⟩, fun B hB ↦ ?_⟩
    obtain ⟨_, a', c', B', hp, hac', hsp⟩ := ZFSet.mem_sep.mp hB
    obtain ⟨haEq, hBEq⟩ := ZFSet.pair_injective hp
    have hcEq : c'.val = δ.toZFSet := hcu c'.val (haEq ▸ hac')
    have hBM : B ∈ M := htr.mem_of_mem hUM (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hB).1).2
    ext z; rw [ZFSet.mem_sep, hBEq]
    constructor
    · intro hzB
      have hz := (hsp ⟨z, htr.mem_of_mem hBM (hBEq.symm ▸ hzB)⟩).mp hzB
      exact ⟨hz.1, hcEq ▸ hz.2⟩
    · rintro ⟨hzP, hδz⟩
      exact (hsp ⟨z, htr.mem_of_mem hPsubM hzP⟩).mpr ⟨hzP, hcEq.symm ▸ hδz⟩
  let B := Psub.sep (fun x ↦ ∀ ξ < γ, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A)
  have hBU : B ∈ U := hcomp γ hγκ F hFM hFunc
  have hBT : Psub.sep (fun x ↦ x ∈ B ∧ x ∈ Psub.sep ZFSet.IsTransitive) ∈ U :=
    supercompact_inter_mem hM hκ.1 hκ.2.1.1 hUM hcomp hBU hTU
  have hne : ∃ x, x ∈ Psub.sep (fun x ↦ x ∈ B ∧ x ∈ Psub.sep ZFSet.IsTransitive) := by
    by_contra! hemp
    have hEq : Psub.sep (fun x ↦ x ∈ B ∧ x ∈ Psub.sep ZFSet.IsTransitive) = ∅ :=
      ZFSet.ext fun z ↦ ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    exact hnoEmp (hEq ▸ hBT)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, hxB, hxT⟩ := ZFSet.mem_sep.mp hx
  obtain ⟨α, hακ, rfl⟩ := hTord x hxT
  obtain ⟨a, haγ, c, hcκ, hac, hαc⟩ := hcof α.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ)
  obtain ⟨ξ, hξγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haγ
  obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hcκ
  let A := Psub.sep (fun y ↦ δ.toZFSet ∈ y)
  have hAU : A ∈ U := hfine δ hδκ
  have hξA : ZFSet.pair ξ.toZFSet A ∈ F := ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨haγ, hAU⟩, ⟨_, htr.mem_of_mem hγM haγ⟩,
     ⟨δ.toZFSet, htr.mem_of_mem hκ.2.1.1 hcκ⟩, ⟨A, htr.mem_of_mem hUM hAU⟩, rfl, hac,
     fun y ↦ by simp [A]⟩
  have hδα : δ < α := Ordinal.toZFSet_mem_toZFSet_iff.mp
    (ZFSet.mem_sep.mp ((ZFSet.mem_sep.mp hxB).2 ξ hξγ A hξA)).2
  rcases hαc with hEq | hlt
  · exact lt_irrefl α (Ordinal.toZFSet_injective hEq ▸ hδα)
  · exact lt_asymm hδα (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt)

/-- **Strong Limit Property**: every supercompact cardinal `κ` in `M.IsZFCModel` satisfies
`M.modelCard (powersetM M α.toZFSet) < κ` for every `α < κ`. -/
theorem IsZFCModel.modelCard_powersetM_lt_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {α : Ordinal.{u}} (hα : α < κ) :
    M.modelCard (powersetM M α.toZFSet) < κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hα hκ.2.1.1
  have hPM : powersetM M α.toZFSet ∈ M := hzf.powersetM_mem hαM
  by_contra! hge
  obtain ⟨g, hgM, hgInj⟩ := (hM.modelCard_le_iff_exists_injection hκ.2.1.1 hPM).mp
    (by rwa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ.2.1])
  obtain ⟨Psub, hPsubM, _, U, hUM, _, _, hnoEmp, hultra, _, hcomp, hfine, hTU, hTord⟩ :=
    hzf.isModelSupercompact_trans_mem hκ
  let T := Psub.sep ZFSet.IsTransitive
  have hTM : T ∈ M := htr.mem_of_mem hUM hTU
  let E1 : ZFSet.{u} → ZFSet.{u} := fun ξ ↦
    Psub.sep fun x ↦ x ∈ T ∧ ∃ S ∈ powersetM M α.toZFSet, ZFSet.pair x S ∈ g ∧ ξ ∈ S
  have hE1M : ∀ ξ ∈ α.toZFSet, E1 ξ ∈ M := fun ξ hξ ↦ by
    have hξM : ξ ∈ M := htr.mem_of_mem hαM hξ
    have hbody : ModelDef M 2 (fun xs ↦
        (xs 1).val ∈ T ∧ (xs 0).val ∈ powersetM M α.toZFSet ∧
        ZFSet.pair (xs 1).val (xs 0).val ∈ g ∧ ξ ∈ (xs 0).val) :=
      (ModelDef.of_mem_const 1 ⟨T, hTM⟩).and <|
      (ModelDef.of_mem_const 0 ⟨_, hPM⟩).and <|
      (mDef_pairMem_const htr ⟨g, hgM⟩ 1 0).and (ModelDef.of_const_mem ⟨ξ, hξM⟩ 0)
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ⟨hxT, S, hSP, hxg, hξS⟩
        exact ⟨⟨S, htr.mem_of_mem hPM hSP⟩, hxT, hSP, hxg, hξS⟩
      · rintro ⟨S, hxT, hSP, hxg, hξS⟩
        exact ⟨hxT, S.val, hSP, hxg, hξS⟩) <|
      ModelDef.ex hbody).sep_mem htr hzf.satisfiesComprehension hPsubM
  let F := (α.toZFSet.prod U).sep fun p ↦
    ∃ ξ A : M, p = ZFSet.pair ξ.val A.val ∧
      ((∀ x : M, x.val ∈ A.val ↔ x.val ∈ Psub ∧ x.val ∈ T ∧
          ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧ ZFSet.pair x.val S.val ∈ g ∧ ξ.val ∈ S.val) ∨
       (∀ x : M, x.val ∈ A.val ↔ x.val ∈ Psub ∧
          ¬ (x.val ∈ T ∧ ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧
            ZFSet.pair x.val S.val ∈ g ∧ ξ.val ∈ S.val)))
  have hFM : F ∈ M := by
    have hP : ModelDef M 4 (fun xs ↦
        (xs 0).val ∈ T ∧ ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧
          ZFSet.pair (xs 0).val S.val ∈ g ∧ (xs 2).val ∈ S.val) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
        (ModelDef.of_mem_const 0 ⟨T, hTM⟩).and <|
        ModelDef.ex ((ModelDef.of_mem_const 0 ⟨_, hPM⟩).and <|
          (mDef_pairMem_const htr ⟨g, hgM⟩ 1 0).and (ModelDef.of_mem 3 0))
    have hbody : ModelDef M 3 (fun xs ↦
        (xs 2).val = ZFSet.pair (xs 1).val (xs 0).val ∧
        ((∀ x : M, x.val ∈ (xs 0).val ↔ x.val ∈ Psub ∧
            (x.val ∈ T ∧ ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧
              ZFSet.pair x.val S.val ∈ g ∧ (xs 1).val ∈ S.val)) ∨
         (∀ x : M, x.val ∈ (xs 0).val ↔ x.val ∈ Psub ∧
            ¬ (x.val ∈ T ∧ ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧
              ZFSet.pair x.val S.val ∈ g ∧ (xs 1).val ∈ S.val)))) :=
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      (ModelDef.all ((ModelDef.of_mem 0 1).iff
        ((ModelDef.of_mem_const 0 ⟨Psub, hPsubM⟩).and hP))).or
      (ModelDef.all ((ModelDef.of_mem 0 1).iff
        ((ModelDef.of_mem_const 0 ⟨Psub, hPsubM⟩).and hP.not)))
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
      ModelDef.ex (ModelDef.ex hbody)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hαM hUM)
  have hFunc : ZFSet.IsFunc α.toZFSet U F := by
    refine ⟨ZFSet.sep_subset, fun ξ hξ ↦ ?_⟩
    have hE1_sub : E1 ξ ⊆ Psub := ZFSet.sep_subset
    have hE1_spec : ∀ x : M, x.val ∈ E1 ξ ↔ x.val ∈ Psub ∧ x.val ∈ T ∧
        ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧ ZFSet.pair x.val S.val ∈ g ∧ ξ ∈ S.val :=
            fun x ↦ by
      rw [ZFSet.mem_sep]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun ⟨S, hSP, h1, h2⟩ ↦ ⟨⟨S, htr.mem_of_mem hPM hSP⟩, hSP, h1, h2⟩,
         fun ⟨S, hSP, h1, h2⟩ ↦ ⟨S.val, hSP, h1, h2⟩⟩
    have hE0_spec : ∀ x : M, x.val ∈ Psub \ E1 ξ ↔ x.val ∈ Psub ∧
        ¬ (x.val ∈ T ∧ ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧
          ZFSet.pair x.val S.val ∈ g ∧ ξ ∈ S.val) := fun x ↦ by
      rw [ZFSet.mem_sdiff, ZFSet.mem_sep]
      constructor
      · rintro ⟨hxP, hnot⟩
        exact ⟨hxP, fun ⟨hxT, S, hSP, h1, h2⟩ ↦ hnot ⟨hxP, hxT, S.val, hSP, h1, h2⟩⟩
      · rintro ⟨hxP, hnot⟩
        exact ⟨hxP, fun ⟨_, hxT, S, hSP, h1, h2⟩ ↦
          hnot ⟨hxT, ⟨S, htr.mem_of_mem hPM hSP⟩, hSP, h1, h2⟩⟩
    have hdisj : ∀ A B, (∀ x : M, x.val ∈ A ↔ x.val ∈ Psub ∧ x.val ∈ T ∧
          ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧ ZFSet.pair x.val S.val ∈ g ∧ ξ ∈ S.val) →
        (∀ x : M, x.val ∈ B ↔ x.val ∈ Psub ∧
          ¬ (x.val ∈ T ∧ ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧
            ZFSet.pair x.val S.val ∈ g ∧ ξ ∈ S.val)) →
        A ∈ U → B ∈ U → False := fun A B hA hB hAU hBU ↦ by
      have hint := supercompact_inter_mem hzf hκ.1 hκ.2.1.1 hUM hcomp hAU hBU
      have hEq : Psub.sep (fun x ↦ x ∈ A ∧ x ∈ B) = ∅ := ZFSet.ext fun z ↦ by
        simp only [ZFSet.mem_sep, ZFSet.notMem_empty, iff_false, not_and]
        intro hzP hzA hzB
        have hzM : z ∈ M := htr.mem_of_mem hPsubM hzP
        exact ((hB ⟨z, hzM⟩).mp hzB).2 ((hA ⟨z, hzM⟩).mp hzA).2
      exact hnoEmp (hEq ▸ hint)
    rcases hultra (E1 ξ) (hE1M ξ hξ) hE1_sub with h1U | h0U
    · refine ⟨E1 ξ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξ, h1U⟩,
        ⟨ξ, htr.mem_of_mem hαM hξ⟩, ⟨_, hE1M ξ hξ⟩, rfl, .inl hE1_spec⟩, fun B hB ↦ ?_⟩
      obtain ⟨_, ξ', B', hp, hsp⟩ := ZFSet.mem_sep.mp hB
      obtain ⟨hξEq, hBEq⟩ := ZFSet.pair_injective hp
      have hBU : B ∈ U := (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hB).1).2
      have hBM : B ∈ M := htr.mem_of_mem hUM hBU
      rcases hsp with hB1 | hB0
      · ext z
        have hB1' : ∀ x : M, x.val ∈ B ↔ x.val ∈ Psub ∧ x.val ∈ T ∧
            ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧ ZFSet.pair x.val S.val ∈ g ∧ ξ ∈ S.val :=
                fun x ↦ by
          simpa [hξEq, hBEq] using hB1 x
        exact ⟨fun hz ↦
            (hE1_spec ⟨z, htr.mem_of_mem hBM hz⟩).mpr ((hB1' ⟨z, htr.mem_of_mem hBM hz⟩).mp hz),
          fun hz ↦ (hB1' ⟨z, htr.mem_of_mem (hE1M ξ hξ) hz⟩).mpr
            ((hE1_spec ⟨z, htr.mem_of_mem (hE1M ξ hξ) hz⟩).mp hz)⟩
      · exfalso
        exact hdisj (E1 ξ) B hE1_spec (fun x ↦ by simpa [hξEq, hBEq] using hB0 x) h1U hBU
    · refine ⟨Psub \ E1 ξ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξ, h0U⟩,
        ⟨ξ, htr.mem_of_mem hαM hξ⟩, ⟨_, hrud.sdiff_mem hPsubM (hE1M ξ hξ)⟩, rfl, .inr hE0_spec⟩,
        fun B hB ↦ ?_⟩
      obtain ⟨_, ξ', B', hp, hsp⟩ := ZFSet.mem_sep.mp hB
      obtain ⟨hξEq, hBEq⟩ := ZFSet.pair_injective hp
      have hBU : B ∈ U := (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hB).1).2
      have hBM : B ∈ M := htr.mem_of_mem hUM hBU
      rcases hsp with hB1 | hB0
      · exfalso
        exact hdisj B (Psub \ E1 ξ) (fun x ↦ by simpa [hξEq, hBEq] using hB1 x) hE0_spec hBU h0U
      · ext z
        have hB0' : ∀ x : M, x.val ∈ B ↔ x.val ∈ Psub ∧
            ¬ (x.val ∈ T ∧ ∃ S : M, S.val ∈ powersetM M α.toZFSet ∧
              ZFSet.pair x.val S.val ∈ g ∧ ξ ∈ S.val) := fun x ↦ by
          simpa [hξEq, hBEq] using hB0 x
        have h0M : Psub \ E1 ξ ∈ M := hrud.sdiff_mem hPsubM (hE1M ξ hξ)
        exact ⟨fun hz ↦
            (hE0_spec ⟨z, htr.mem_of_mem hBM hz⟩).mpr ((hB0' ⟨z, htr.mem_of_mem hBM hz⟩).mp hz),
          fun hz ↦ (hB0' ⟨z, htr.mem_of_mem h0M hz⟩).mpr
            ((hE0_spec ⟨z, htr.mem_of_mem h0M hz⟩).mp hz)⟩
  let E := Psub.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A)
  have hEU : E ∈ U := hcomp α hα F hFM hFunc
  have hET : Psub.sep (fun x ↦ x ∈ E ∧ x ∈ T) ∈ U :=
    supercompact_inter_mem hzf hκ.1 hκ.2.1.1 hUM hcomp hEU hTU
  have hETne : ∃ x₀, x₀ ∈ Psub.sep (fun x ↦ x ∈ E ∧ x ∈ T) := by
    by_contra! hemp
    exact hnoEmp ((ZFSet.ext fun z ↦
      ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩) ▸ hET)
  obtain ⟨x₀, hx₀⟩ := hETne
  obtain ⟨hx₀P, hx₀E, hx₀T⟩ := ZFSet.mem_sep.mp hx₀
  obtain ⟨β₀, hβ₀κ, rfl⟩ := hTord x₀ hx₀T
  have hβ1κ : β₀ + 1 < κ := (hzf.pfa_isSuccLim_card hκ.1.le hκ.2.1).succ_lt hβ₀κ
  have hfin1 : Psub.sep (fun x ↦ (β₀ + 1).toZFSet ∈ x) ∈ U := hfine (β₀ + 1) hβ1κ
  have hET2 : Psub.sep (fun x ↦ x ∈ Psub.sep (fun y ↦ y ∈ E ∧ y ∈ T) ∧
      x ∈ Psub.sep (fun y ↦ (β₀ + 1).toZFSet ∈ y)) ∈ U :=
    supercompact_inter_mem hzf hκ.1 hκ.2.1.1 hUM hcomp hET hfin1
  have hET2ne : ∃ x₁, x₁ ∈ Psub.sep (fun x ↦ x ∈ Psub.sep (fun y ↦ y ∈ E ∧ y ∈ T) ∧
      x ∈ Psub.sep (fun y ↦ (β₀ + 1).toZFSet ∈ y)) := by
    by_contra! hemp
    exact hnoEmp ((ZFSet.ext fun z ↦
      ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩) ▸ hET2)
  obtain ⟨x₁, hx₁⟩ := hET2ne
  obtain ⟨hx₁P, hx₁ET, hx₁fin⟩ := ZFSet.mem_sep.mp hx₁
  obtain ⟨_, hx₁E, hx₁T⟩ := ZFSet.mem_sep.mp hx₁ET
  obtain ⟨β₁, hβ₁κ, rfl⟩ := hTord x₁ hx₁T
  have hlt1 : β₀ + 1 < β₁ :=
    Ordinal.toZFSet_mem_toZFSet_iff.mp (ZFSet.mem_sep.mp hx₁fin).2
  have hne01 : β₀.toZFSet ≠ β₁.toZFSet := fun hEq ↦
    not_lt_of_ge (Order.lt_succ β₀).le (Ordinal.toZFSet_injective hEq ▸ hlt1)
  obtain ⟨S₀, h0S, _⟩ := hgInj.1.2 β₀.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₀κ)
  obtain ⟨S₁, h1S, _⟩ := hgInj.1.2 β₁.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₁κ)
  have hS0P : S₀ ∈ powersetM M α.toZFSet := (ZFSet.pair_mem_prod.mp (hgInj.1.1 h0S)).2
  have hS1P : S₁ ∈ powersetM M α.toZFSet := (ZFSet.pair_mem_prod.mp (hgInj.1.1 h1S)).2
  have hS0eqS1 : S₀ = S₁ := ZFSet.ext fun z ↦ by
    have hS0sub : S₀ ⊆ α.toZFSet := (mem_powersetM_iff.mp hS0P).1
    have hS1sub : S₁ ⊆ α.toZFSet := (mem_powersetM_iff.mp hS1P).1
    constructor
    · intro hz0
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hS0sub hz0)
      obtain ⟨A, hξA, _⟩ := hFunc.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
      have h0A : β₀.toZFSet ∈ A := (ZFSet.mem_sep.mp hx₀E).2 ξ hξ A hξA
      have h1A : β₁.toZFSet ∈ A := (ZFSet.mem_sep.mp hx₁E).2 ξ hξ A hξA
      obtain ⟨_, ξ', A', hp, hsp⟩ := ZFSet.mem_sep.mp hξA
      obtain ⟨hξEq, hAEq⟩ := ZFSet.pair_injective hp
      rcases hsp with hA1 | hA0
      · obtain ⟨_, _, S, _, h1S', hξS⟩ :=
          (hA1 ⟨β₁.toZFSet, htr.mem_of_mem hPsubM hx₁P⟩).mp (hAEq ▸ h1A)
        obtain ⟨_, _, huniq⟩ := hgInj.1.2 β₁.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₁κ)
        have hSEq : S.val = S₁ := (huniq S.val h1S').trans (huniq S₁ h1S).symm
        exact hSEq ▸ hξEq ▸ hξS
      · exfalso
        exact ((hA0 ⟨β₀.toZFSet, htr.mem_of_mem hPsubM hx₀P⟩).mp (hAEq ▸ h0A)).2
          ⟨hx₀T, ⟨S₀, htr.mem_of_mem hPM hS0P⟩, hS0P, h0S, hξEq.symm ▸ hz0⟩
    · intro hz1
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hS1sub hz1)
      obtain ⟨A, hξA, _⟩ := hFunc.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
      have h0A : β₀.toZFSet ∈ A := (ZFSet.mem_sep.mp hx₀E).2 ξ hξ A hξA
      have h1A : β₁.toZFSet ∈ A := (ZFSet.mem_sep.mp hx₁E).2 ξ hξ A hξA
      obtain ⟨_, ξ', A', hp, hsp⟩ := ZFSet.mem_sep.mp hξA
      obtain ⟨hξEq, hAEq⟩ := ZFSet.pair_injective hp
      rcases hsp with hA1 | hA0
      · obtain ⟨_, _, S, _, h0S', hξS⟩ :=
          (hA1 ⟨β₀.toZFSet, htr.mem_of_mem hPsubM hx₀P⟩).mp (hAEq ▸ h0A)
        obtain ⟨_, _, huniq⟩ := hgInj.1.2 β₀.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₀κ)
        have hSEq : S.val = S₀ := (huniq S.val h0S').trans (huniq S₀ h0S).symm
        exact hSEq ▸ hξEq ▸ hξS
      · exfalso
        exact ((hA0 ⟨β₁.toZFSet, htr.mem_of_mem hPsubM hx₁P⟩).mp (hAEq ▸ h1A)).2
          ⟨hx₁T, ⟨S₁, htr.mem_of_mem hPM hS1P⟩, hS1P, h1S, hξEq.symm ▸ hz1⟩
  exact hne01 (hgInj.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₀κ)
    _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₁κ) S₀ h0S (hS0eqS1 ▸ h1S))

/-- Every supercompact cardinal `κ` in `M.IsZFCModel` satisfies `M.modelOmegaOne < κ`. -/
theorem IsZFCModel.modelOmegaOne_lt_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    M.modelOmegaOne < κ := by
  have hP := hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hκ.1
  have hωlt := hM.cantor_modelCard_lt_powersetM hM.isZFModel.pfa_omega0_mem
  rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0] at hωlt
  have hle := (hM.isZFModel.pfa_omegaOne_spec).2.2 _ hωlt
    (hM.isInnerModelCardinal_modelCard (hM.isZFModel.powersetM_mem hM.isZFModel.pfa_omega0_mem))
  exact hle.trans_lt hP

/-- If `κ` is supercompact in `M.IsZFCModel` and `A, B ∈ M` have `M`-cardinalities `< κ`, then
`M.modelCard (funcSpaceM M A B) < κ`. -/
theorem IsZFCModel.modelCard_funcSpaceM_lt_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M)
    (hA : M.modelCard A < κ) (hB : M.modelCard B < κ) :
    M.modelCard (funcSpaceM M A B) < κ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  set θ := max Ordinal.omega0 (max (M.modelCard A) (M.modelCard B))
  have hθκ : θ < κ := max_lt hκ.1 (max_lt hA hB)
  have hθCard : M.IsInnerModelCardinal θ := by
    dsimp only [θ]
    rcases le_total Ordinal.omega0 (max (M.modelCard A) (M.modelCard B)) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (M.modelCard A) (M.modelCard B) with h2 | h2
      · rw [max_eq_right h2]; exact hM.isInnerModelCardinal_modelCard hBM
      · rw [max_eq_left h2]; exact hM.isInnerModelCardinal_modelCard hAM
    · rw [max_eq_left h1]; exact hM.isInnerModelCardinal_omega0
  have hprod : M.modelCard (A.prod B) ≤ M.modelCard θ.toZFSet := by
    rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hθCard]
    exact hM.modelCard_prod_le hAM hBM (le_max_left _ _) hθCard
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  exact (hM.modelCard_funcSpaceM_le_powersetM hAM hBM).trans_lt
    ((hM.modelCard_powersetM_le_of_le (hrud.prod_mem hAM hBM) hθCard.1 hprod).trans_lt
      (hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hθκ))

/-- For a supercompact cardinal `κ` in `M.IsZFCModel`, every rank slice `rankSlice M α` with
`α < κ` has `M.modelCard (rankSlice M α) < κ`. -/
theorem IsZFCModel.modelCard_rankSlice_lt_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {α : Ordinal.{u}} (hα : α < κ) :
    M.modelCard (rankSlice M α) < κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hreg := hzf.isInnerModelRegularCardinal_of_isModelSupercompact hκ
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hα hκ.2.1.1
    have hVαM : rankSlice M α ∈ M := hzf.pfa_rSlice_mem hαM
    rcases eq_zero_or_pos α with rfl | hαpos
    · have hEq : rankSlice M 0 = ∅ := ZFSet.ext fun z ↦ by simp
      rw [hEq, hM.modelCard_empty]
      exact Ordinal.omega0_pos.trans hκ.1
    · by_cases hsucc : ∃ β : Ordinal.{u}, α = β + 1
      · obtain ⟨β, rfl⟩ := hsucc
        have hβlt : β < κ := (Order.lt_succ β).trans hα
        have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβlt hκ.2.1.1
        have hVβM : rankSlice M β ∈ M := hzf.pfa_rSlice_mem hβM
        have hVβCard : M.modelCard (rankSlice M β) < κ := ih β (Order.lt_succ β) hβlt
        have hSub : rankSlice M (β + 1) ⊆ powersetM M (rankSlice M β) := fun z hz ↦ by
          obtain ⟨hzr, hzM⟩ := mem_rankSlice_iff.mp hz
          rw [ZFSet.mem_vonNeumann] at hzr
          refine mem_powersetM_iff.mpr ⟨fun w hwz ↦ mem_rankSlice_iff.mpr
            ⟨ZFSet.mem_vonNeumann.mpr
              ((ZFSet.rank_lt_of_mem hwz).trans_le (Order.lt_succ_iff.mp hzr)),
             htr.mem_of_mem hzM hwz⟩, hzM⟩
        have hle1 := hM.modelCard_le_of_subset hVαM (hzf.powersetM_mem hVβM) hSub
        set θ := M.modelCard (rankSlice M β)
        have hθCard : M.IsInnerModelCardinal θ := hM.isInnerModelCardinal_modelCard hVβM
        have hP_le := hM.modelCard_powersetM_le_of_le hVβM hθCard.1
          (by rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hθCard])
        exact (hle1.trans hP_le).trans_lt
          (hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hVβCard)
      · have hlim : ∀ β < α, β + 1 < α := fun β hβα ↦
          lt_of_le_of_ne (Order.succ_le_of_lt hβα) (fun hEq ↦ hsucc ⟨β, hEq.symm⟩)
        obtain ⟨F, hFM, hFpf, hFdom, hFval⟩ := hzf.exists_rankSlice_func hαM
        let Ran := ZFSet.pfaRn F
        have hRanM : Ran ∈ M := hzf.zfRan_mem hFM
        have hRdef : ModelDef M 2 (fun xs ↦
            ∃ V e : M, ZFSet.pair (xs 0).val V.val ∈ F ∧
                ZFSet.IsZFInjection V.val (xs 1).val e.val) :=
          ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
            ModelDef.ex (ModelDef.ex ((mDef_pairMem_const htr ⟨F, hFM⟩ 2 1).and
              ((uDef_isInj.toModelDef htr).relabel ![1, 3, 0])))
        have hRtot : ∀ a ∈ α.toZFSet, ∃ c ∈ κ.toZFSet,
            ∃ V e : M, ZFSet.pair a V.val ∈ F ∧ ZFSet.IsZFInjection V.val c e.val := fun a ha ↦ by
          obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          have hβlt : β < κ := hβα.trans hα
          have hVβM : rankSlice M β ∈ M := hzf.pfa_rSlice_mem (hzf.ord_mem_of_lt hβlt hκ.2.1.1)
          have hVβlt : M.modelCard (rankSlice M β) < κ := ih β hβα hβlt
          set μ := M.modelCard (rankSlice M β)
          have hμM : μ.toZFSet ∈ M := (hM.isInnerModelCardinal_modelCard hVβM).1
          obtain ⟨e, heM, heBij⟩ := hM.exists_bijection_modelCard hVβM
          let eInv := ZFSet.pfaIv (rankSlice M β) μ.toZFSet e
          have heInv := ZFSet.pfaIv_isZFBij heBij
          refine ⟨μ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hVβlt,
            ⟨rankSlice M β, hVβM⟩, ⟨eInv, hzf.pfaInv_mem hVβM hμM heM⟩,
            by dsimp only; rw [← hFval β hβα]; exact ZFSet.pair_zfApp_mem (hFdom.symm ▸ ha),
            ⟨heInv.1, heInv.2.1⟩⟩
        obtain ⟨g, hgM, hgFunc, hgR⟩ := hM.pfa_exists_choice hαM hκ.2.1.1 hRdef hRtot
        have hbound : ∃ δ₀ < κ, ∀ a ∈ α.toZFSet, ∀ c ∈ κ.toZFSet,
            ZFSet.pair a c ∈ g → c ∈ δ₀.toZFSet := by
          by_contra! h
          refine hreg.2.2 α hα ⟨g, hgM, hgFunc, fun x hx ↦ ?_⟩
          obtain ⟨δ₀, hδ₀κ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
          obtain ⟨a, ha, c, hc, hac, hnot⟩ := h δ₀ hδ₀κ
          obtain ⟨γ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc
          refine ⟨a, ha, γ.toZFSet, hc, hac, ?_⟩
          have hle : δ₀ ≤ γ := not_lt.mp fun hlt ↦ hnot (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
          · exact .inl rfl
        obtain ⟨δ₀, hδ₀κ, hδ₀⟩ := hbound
        set η := max Ordinal.omega0 (max α δ₀)
        have hηκ : η < κ := max_lt hκ.1 (max_lt hα hδ₀κ)
        have hηM : η.toZFSet ∈ M := hzf.ord_mem_of_lt hηκ hκ.2.1.1
        set θ := M.modelCard η.toZFSet
        have hθCard : M.IsInnerModelCardinal θ := hM.isInnerModelCardinal_modelCard hηM
        have hθκ : θ < κ := (hM.modelCard_toZFSet_le hηM).trans_lt hηκ
        have hωθ : Ordinal.omega0 ≤ θ := by
          rw [← hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0]
          exact hM.modelCard_le_of_subset hzf.pfa_omega0_mem hηM
            (Ordinal.toZFSet_subset_toZFSet_iff.mpr (le_max_left _ _))
        have hFfunc : ZFSet.IsFunc α.toZFSet Ran F := by
          refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
          · obtain ⟨a, b, rfl⟩ := hFpf.1 p hp
            exact ZFSet.pair_mem_prod.mpr
              ⟨hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hp⟩, ZFSet.pfa_mem_ran_i.mpr ⟨a, hp⟩⟩
          · obtain ⟨b, hab⟩ := ZFSet.pfa_mem_dom_i.mp (hFdom.symm ▸ ha)
            exact ⟨b, hab, fun b' hab' ↦ hFpf.2 a b' b hab' hab⟩
        have hFsurj : ∀ y ∈ Ran, ∃ a ∈ α.toZFSet, ZFSet.pair a y ∈ F := fun y hy ↦ by
          obtain ⟨a, hay⟩ := ZFSet.pfa_mem_ran_i.mp hy
          exact ⟨a, hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hay⟩, hay⟩
        have hRanCard : M.modelCard Ran ≤ θ :=
          (hM.modelCard_le_of_surjection hαM hRanM hFM hFfunc hFsurj).trans
            (hM.modelCard_le_of_subset hαM hηM
              (Ordinal.toZFSet_subset_toZFSet_iff.mpr ((le_max_left _ _).trans (le_max_right _ _))))
        have hmemCard : ∀ V ∈ Ran, M.modelCard V ≤ θ := fun V hVRan ↦ by
          obtain ⟨a, haV⟩ := ZFSet.pfa_mem_ran_i.mp hVRan
          have haα : a ∈ α.toZFSet := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨V, haV⟩
          obtain ⟨c, hac, _⟩ := hgFunc.2 a haα
          have hcκ : c ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hgFunc.1 hac)).2
          have hcδ : c ∈ δ₀.toZFSet := hδ₀ a haα c hcκ hac
          obtain ⟨V', e, haV', heInj⟩ := hgR a haα c hac
          have hVEq : V'.val = V := hFpf.2 a V'.val V haV' haV
          have hVM : V ∈ M := htr.mem_of_mem hRanM hVRan
          have hcM : c ∈ M := htr.mem_of_mem hκ.2.1.1 hcκ
          have hVle : M.modelCard V ≤ M.modelCard c :=
            (hM.modelCard_le_iff_exists_injection hVM hcM).mpr ⟨e.val, e.property, hVEq ▸ heInj⟩
          have hcsub : c ⊆ η.toZFSet := fun t htc ↦
            Ordinal.toZFSet_subset_toZFSet_iff.mpr ((le_max_right _ _).trans (le_max_right _ _))
              ((ZFSet.isOrdinal_toZFSet δ₀).isTransitive c hcδ htc)
          exact hVle.trans (hM.modelCard_le_of_subset hcM hηM hcsub)
        have hUle := hM.modelCard_sUnion_le hRanM hωθ hθCard hRanCard hmemCard
        have hsubU : rankSlice M α ⊆ ZFSet.sUnion Ran := fun z hz ↦ by
          obtain ⟨hzr, hzM⟩ := mem_rankSlice_iff.mp hz
          have hzlt : z.rank + 1 < α := hlim z.rank (ZFSet.mem_vonNeumann.mp hzr)
          refine ZFSet.mem_sUnion.mpr ⟨rankSlice M (z.rank + 1),
            ZFSet.pfa_mem_ran_i.mpr ⟨(z.rank + 1).toZFSet, ?_⟩,
            mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ z.rank), hzM⟩⟩
          rw [← hFval (z.rank + 1) hzlt]
          exact ZFSet.pair_zfApp_mem
            (hFdom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hzlt)
        exact ((hM.modelCard_le_of_subset hVαM (hrud.sUnion_mem hRanM) hsubU).trans hUle).trans_lt
          hθκ

/-- If `κ` is supercompact in `M.IsZFCModel` and `A ∈ M` is a subset of `rankSlice M κ` with
`M.modelCard A < κ`, then `A ∈ rankSlice M κ`. -/
theorem IsZFCModel.mem_rankSlice_of_subset_of_modelCard_lt {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {A : ZFSet.{u}} (hAM : A ∈ M) (hsub : A ⊆ rankSlice M κ) (hcard : M.modelCard A < κ) :
    A ∈ rankSlice M κ := by
  let hzf := hM.isZFModel
  have hreg := hzf.isInnerModelRegularCardinal_of_isModelSupercompact hκ
  set μ := M.modelCard A
  have hμM : μ.toZFSet ∈ M := (hM.isInnerModelCardinal_modelCard hAM).1
  obtain ⟨e, heM, heBij⟩ := hM.exists_bijection_modelCard hAM
  obtain ⟨r, hrM, hrpf, hrdom, hrval⟩ := hzf.exists_rank_func hAM
  have hrFunc : ZFSet.IsFunc A κ.toZFSet r := by
    refine ⟨fun p hp ↦ ?_,
      fun x hx ↦ ⟨x.rank.toZFSet, hrval x hx, fun y hy ↦ hrpf.2 x y _ hy (hrval x hx)⟩⟩
    obtain ⟨x, y, rfl⟩ := hrpf.1 p hp
    have hxA : x ∈ A := hrdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hp⟩
    have hyEq : y = x.rank.toZFSet := hrpf.2 x y _ hp (hrval x hxA)
    have hxrk : x.rank < κ := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp (hsub hxA)).1
    exact ZFSet.pair_mem_prod.mpr ⟨hxA, hyEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hxrk⟩
  let g := ZFSet.pfaCmp μ.toZFSet κ.toZFSet e r
  have hgM : g ∈ M := hzf.pfaComp_mem hμM hκ.2.1.1 heM hrM
  have hgFunc : ZFSet.IsFunc μ.toZFSet κ.toZFSet g := ZFSet.zfComp_isFunc heBij.1 hrFunc
  have hbound : ∃ δ < κ, ∀ a ∈ μ.toZFSet, ∀ c ∈ κ.toZFSet,
      ZFSet.pair a c ∈ g → c ∈ δ.toZFSet := by
    by_contra! h
    refine hreg.2.2 μ hcard ⟨g, hgM, hgFunc, fun y hy ↦ ?_⟩
    obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    obtain ⟨a, ha, c, hc, hac, hnot⟩ := h δ hδκ
    obtain ⟨γ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc
    refine ⟨a, ha, γ.toZFSet, hc, hac, ?_⟩
    have hle : δ ≤ γ := not_lt.mp fun hlt ↦ hnot (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
    · exact .inl rfl
  obtain ⟨δ, hδκ, hδ⟩ := hbound
  have hAsub : A ⊆ ZFSet.vonNeumann δ := fun x hxA ↦ by
    obtain ⟨a, haμ, hax⟩ := heBij.2.2 x hxA
    have hxrk : x.rank.toZFSet ∈ κ.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp (hsub hxA)).1)
    have hlt := hδ a haμ x.rank.toZFSet hxrk
      (ZFSet.pair_mem_zfComp_iff.mpr ⟨haμ, hxrk, x, hax, hrval x hxA⟩)
    exact ZFSet.mem_vonNeumann.mpr (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt)
  exact mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.subset_vonNeumann.mp hAsub).trans_lt hδκ), hAM⟩

end SupercompactInacc

end ZFClass
