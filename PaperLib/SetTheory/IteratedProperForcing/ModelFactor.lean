module

public import PaperLib.SetTheory.IteratedProperForcing.ModelEmbedding

/-!
# Supercompact Image Bounds, `j ↾ X ∈ N`, and Projected Factor Maps

This module builds on `ModelEmbedding.lean` to establish:

1. **`val_zfId`**: `uc.val (ZFSet.zfId Psub) = { uc.jApp α.toZFSet | α < lam }`.
2. **`lam_mem_jApp_kappa`**: for `θ ≥ lam + 4`, `lam.toZFSet ∈ uc.jApp κ.toZFSet`.
3. **`zfRestrict_j_mem_N`**: for any `X ∈ rankSlice M θ` with `X.rank + 3 < θ` and
   `M.modelCard (ZFSet.trcl {X}) ≤ lam`, the restricted embedding `ZFSet.zfRestrict uc.j X`
   belongs to `uc.N`.
4. **Projected factor map `k : ucW.N → ucU.N`** (`UltCollapse.factorMap`): elementary embedding
   with `k(j_W(a)) = j_U(a)`, `k(κ) = κ`, `k(zfApp (j_W(φ)) κ) = zfApp (j_U(φ)) κ`, and
   `k(x) = x` for every `x ∈ rankSlice M θ` with `M.modelCard (ZFSet.trcl {x}) ≤ lam`.
-/

@[expose] public section

open FirstOrder Language ZFClass

universe u

namespace PaperLib.SetTheory

section ImageAndRestriction

/-- `uc.val (ZFSet.zfId Psub)` equals the pointwise image `{ uc.jApp α.toZFSet | α < lam }`. -/
theorem UltCollapse.val_zfId {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hPsubV : Psub ⊆ V)
    (uc : UltCollapse M Psub U V) :
    ∀ z, z ∈ uc.val (ZFSet.zfId Psub) ↔ ∃ α < lam, z = uc.jApp α.toZFSet := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hidF : ZFSet.zfId Psub ∈ funcSpaceM M Psub V :=
    mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
      obtain ⟨s, hs, rfl⟩ := ZFSet.mem_zfId_iff.mp hp
      exact ZFSet.pair_mem_prod.mpr ⟨hs, hPsubV hs⟩,
      (ZFSet.zfId_isZFBijection Psub).1.2⟩, hzf.pfaId_mem hU.Psub_mem⟩
  have hlamSubV : lam.toZFSet ⊆ V := fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨s, hs⟩ := hU.nonempty_of_mem (hU.fine α hα)
    exact hVtr s (hPsubV (ZFSet.mem_sep.mp hs).1) (ZFSet.mem_sep.mp hs).2
  intro z
  constructor
  · intro hz
    have hzN : z ∈ uc.N := uc.hNtr _ (uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM hidF) hz
    obtain ⟨g, hgF, rfl⟩ := uc.exists_rep hzN
    obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgF
    have hmemU : ultMemSet Psub g (ZFSet.zfId Psub) ∈ U :=
      (uc.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU) hVM hgF hidF).mp hz
    let A := ultMemSet Psub g (ZFSet.zfId Psub)
    have hAM : A ∈ M := ultMemSet_mem hzf hU.Psub_mem hgM (hzf.pfaId_mem hU.Psub_mem)
    have h0lam : (∅ : ZFSet.{u}) ∈ lam.toZFSet := Ordinal.toZFSet_zero ▸
      Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Ordinal.omega0_pos.trans hU.omega0_lt).trans_le hU.le_lam)
    have hA_mem : ∀ s ∈ A, ∀ y, ZFSet.pair s y ∈ g → y ∈ s := fun s hsA y hsy ↦ by
      obtain ⟨hsP, y', u, hsy', hsu, hyu⟩ := mem_ultMemSet_iff.mp hsA
      obtain ⟨s', _, hEq⟩ := ZFSet.mem_zfId_iff.mp hsu
      obtain ⟨hsEq, huEq⟩ := ZFSet.pair_injective hEq
      have hyEq : y = y' := (hgFunc.2 s hsP).unique hsy hsy'
      exact hyEq ▸ (hsEq ▸ huEq ▸ hyu)
    let g' := patchFunc Psub lam.toZFSet A g ∅
    have hg'M : g' ∈ M := patchFunc_mem hzf hU.Psub_mem hU.lam_card.1 hAM hgM hrud.1
    have hg'Func : ZFSet.IsFunc Psub lam.toZFSet g' :=
      patchFunc_isFunc h0lam (fun s hsA hsP ↦ by
        obtain ⟨y, hsy, huniq⟩ := hgFunc.2 s hsP
        have hylam : y ∈ lam.toZFSet := ((hU.mem_Psub_iff s).mp hsP).2.1 (hA_mem s hsA y hsy)
        exact ⟨y, ⟨hsy, hylam⟩, fun y' ⟨hsy', _⟩ ↦ huniq y' hsy'⟩)
        (fun s hsA y₁ y₂ h1 h2 ↦ (hgFunc.2 s (mem_ultMemSet_iff.mp hsA).1).unique h1 h2)
    have hreg : Psub.sep (fun s ↦ ∃ y, ZFSet.pair s y ∈ g' ∧ y ∈ s) ∈ U := by
      have hregM : Psub.sep (fun s ↦ ∃ y, ZFSet.pair s y ∈ g' ∧ y ∈ s) ∈ M :=
        (ModelDef.congr (fun xs ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val]
          exact ⟨fun ⟨y, hy, hys⟩ ↦ ⟨⟨y, htr.mem_of_mem (xs 0).property hys⟩, hy, hys⟩,
            fun ⟨y, hy, hys⟩ ↦ ⟨y.val, hy, hys⟩⟩) <|
          ModelDef.ex <| (mDef_pairMem_const htr ⟨g', hg'M⟩ 1 0).and (ModelDef.of_mem 0 1)).sep_mem
          htr hzf.satisfiesComprehension hU.Psub_mem
      refine hU.upward A hmemU _ hregM (fun s hsA ↦ ?_) ZFSet.sep_subset
      have hsP : s ∈ Psub := (mem_ultMemSet_iff.mp hsA).1
      obtain ⟨y, hsy, _⟩ := hgFunc.2 s hsP
      have hys := hA_mem s hsA y hsy
      exact ZFSet.mem_sep.mpr ⟨hsP, y, mem_patchFunc_iff.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, ((hU.mem_Psub_iff s).mp hsP).2.1 hys⟩, s, y, rfl,
          .inl ⟨hsA, hsy⟩⟩, hys⟩
    obtain ⟨α, hαlam, hαU⟩ := hU.fodor hzf hg'M hg'Func hreg
    have hInt := hU.inter_mem hzf hmemU hαU
    have hαV : α.toZFSet ∈ V := hlamSubV (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlam)
    have hEqU : ultEqSet Psub g (Psub.prod {α.toZFSet}) ∈ U :=
      hU.upward _ hInt _ (ultEqSet_mem hzf hU.Psub_mem hgM
        (hrud.prod_mem hU.Psub_mem (hrud.singleton_mem (htr.mem_of_mem hVM hαV))))
        (fun s hs ↦ by
          obtain ⟨hsA, hsα⟩ := ZFSet.mem_inter.mp hs
          obtain ⟨hsP, hp⟩ := ZFSet.mem_sep.mp hsα
          obtain ⟨_, _, _, hEq, hdisj⟩ := mem_patchFunc_iff.mp hp
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          rcases hdisj with ⟨_, hsg⟩ | ⟨hn, _⟩
          · exact mem_ultEqSet_iff.mpr ⟨hsP, α.toZFSet, hsg,
              ZFSet.pair_mem_prod.mpr ⟨hsP, ZFSet.mem_singleton.mpr rfl⟩⟩
          · exact (hn hsA).elim) ZFSet.sep_subset
    refine ⟨α, hαlam, ?_⟩
    rw [uc.jApp_eq_val_const hαV]
    exact (uc.val_eq_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU) hVM hgF
      (constFunc_mem_funcSpaceM hzf hU.Psub_mem hVM hαV)).mpr hEqU
  · rintro ⟨α, hαlam, rfl⟩
    have hαV : α.toZFSet ∈ V := hlamSubV (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlam)
    rw [uc.jApp_eq_val_const hαV]
    refine (uc.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU) hVM
      (constFunc_mem_funcSpaceM hzf hU.Psub_mem hVM hαV) hidF).mpr ?_
    refine hU.upward _ (hU.fine α hαlam) _ (ultMemSet_mem hzf hU.Psub_mem
      (hrud.prod_mem hU.Psub_mem (hrud.singleton_mem (htr.mem_of_mem hVM hαV)))
      (hzf.pfaId_mem hU.Psub_mem)) (fun s hs ↦ ?_) ZFSet.sep_subset
    obtain ⟨hsP, hαs⟩ := ZFSet.mem_sep.mp hs
    exact mem_ultMemSet_iff.mpr ⟨hsP, α.toZFSet, s,
      ZFSet.pair_mem_prod.mpr ⟨hsP, ZFSet.mem_singleton.mpr rfl⟩,
      ZFSet.mem_zfId_iff.mpr ⟨s, hsP, rfl⟩, hαs⟩

/-- For any `M`-supercompact measure `U` on `P_κ(λ)^M` and `θ ≥ λ + 4`, we have `λ ∈ j(κ)`. -/
theorem UltCollapse.lam_mem_jApp_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) (hθM : θ.toZFSet ∈ M) (hlamθ : lam + 4 ≤ θ)
    (uc : UltCollapse M Psub U (rankSlice M θ)) :
    lam.toZFSet ∈ uc.jApp κ.toZFSet := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hlamlt4 : lam < lam + 4 := by
    conv_lhs => rw [← add_zero lam]
    exact (add_lt_add_iff_left lam).mpr (by norm_num)
  have hθpos : 0 < θ :=
    (((Ordinal.omega0_pos.trans hU.omega0_lt).trans_le hU.le_lam).trans hlamlt4).trans_le hlamθ
  have hVθM : rankSlice M θ ∈ M := hzf.pfa_rSlice_mem hθM
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ := empty_mem_rankSlice hzf hθpos
  have hκθ : κ < θ := (hU.le_lam.trans_lt hlamlt4).trans_le hlamθ
  have hκV : κ.toZFSet ∈ rankSlice M θ := ord_mem_rankSlice hU.κ_card.1 hκθ
  have hlam3θ : lam + 3 < θ := by
    have hlt : lam + 3 < lam + 4 :=
      (add_lt_add_iff_left lam).mpr
        (by simpa using (Nat.cast_lt (α := Ordinal.{u})).mpr (by decide : 3 < 4))
    exact hlt.trans_le hlamθ
  have hV3M : rankSlice M (lam + 3) ∈ M := hzf.pfa_rSlice_mem (hzf.ord_mem_of_lt hlam3θ hθM)
  have hPsubV : Psub ⊆ rankSlice M θ := fun s hs ↦ by
    obtain ⟨hsM, hssub, _⟩ := (hU.mem_Psub_iff s).mp hs
    have hsrk : s.rank ≤ lam := ZFSet.subset_vonNeumann.mp fun w hw ↦
      ZFSet.mem_vonNeumann.mpr (by
        obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hssub hw)
        simpa [Ordinal.rank_toZFSet] using hα)
    have hlt : lam + 1 < θ :=
      ((add_lt_add_iff_left lam).mpr (by norm_num : (1 : Ordinal.{u}) < 4)).trans_le hlamθ
    exact mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr ((Order.lt_succ_of_le hsrk).trans hlt), hsM⟩
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun s p ↦
    ∃ α f, p = ZFSet.pair α f ∧ α ∈ κ.toZFSet ∧ ZFSet.IsZFInjection s α f
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨α, f, hp, hα, hf⟩
        have hpair := hp ▸ (xs 1).property
        exact ⟨⟨α, pfa_pairL_mem htr hpair⟩, ⟨f, pfa_pairR_mem htr hpair⟩, hp, hα, hf⟩
      · rintro ⟨α, f, hp, hα, hf⟩; exact ⟨α.val, f.val, hp, hα, hf⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
        (ModelDef.of_mem_const 1 ⟨κ.toZFSet, hU.κ_card.1⟩).and
        ((uDef_isInj.toModelDef htr).relabel ![2, 1, 0])
  have htot : ∀ s ∈ Psub, ∃ p ∈ κ.toZFSet.prod (rankSlice M (lam + 3)), R s p := fun s hsP ↦ by
    obtain ⟨_, hssub, α, hακ, f, hfM, hfInj⟩ := (hU.mem_Psub_iff s).mp hsP
    have hfV3 : f ∈ rankSlice M (lam + 3) := by
      have hfrk : f.rank ≤ lam + 2 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hfInj.1.1 hw)
        have haV : a ∈ rankSlice M lam := by
          obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hssub ha)
          exact ord_mem_rankSlice (htr.mem_of_mem hU.lam_card.1 (hssub ha)) hξ
        have hbV : b ∈ rankSlice M lam := by
          obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
          exact ord_mem_rankSlice (htr.mem_of_mem hU.κ_card.1
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans hακ)))
            ((hξ.trans hακ).trans_le hU.le_lam)
        exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hzf haV hbV)).1
      have hlt23 : lam + 2 < lam + 3 :=
        (add_lt_add_iff_left lam).mpr
          (by simpa using (Nat.cast_lt (α := Ordinal.{u})).mpr (by decide : 2 < 3))
      exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hfrk.trans_lt hlt23), hfM⟩
    exact ⟨ZFSet.pair α.toZFSet f, ZFSet.pair_mem_prod.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ, hfV3⟩,
      α.toZFSet, f, rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ, hfInj⟩
  obtain ⟨ch, hchM, hchFunc, hchR⟩ :=
    hM.pfa_exists_choice hU.Psub_mem (hrud.prod_mem hU.κ_card.1 hV3M) hRdef htot
  have hproj : ∀ (fst : Bool),
      ∃ fn ∈ funcSpaceM M Psub (rankSlice M θ),
        ∀ s ∈ Psub, ∀ α f, ZFSet.pair s (ZFSet.pair α f) ∈ ch →
          ZFSet.zfApp fn s = if fst then α else f := fun fst ↦ by
    let target := if fst then κ.toZFSet else rankSlice M (lam + 3)
    have htM : target ∈ M := by cases fst <;> [exact hV3M; exact hU.κ_card.1]
    have htsub : target ⊆ rankSlice M θ := by
      cases fst
      · exact rankSlice_subset_of_le hlam3θ.le
      · exact fun _ h ↦ hVθtr _ hκV h
    let fn := (Psub.prod target).sep fun p ↦
      ∃ s y z, p = ZFSet.pair s y ∧
        ZFSet.pair s (if fst then ZFSet.pair y z else ZFSet.pair z y) ∈ ch
    have hfnM : fn ∈ M := by
      cases fst
      · exact (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          constructor
          · rintro ⟨s, y, z, hp, hch⟩
            have hpair := hp ▸ (xs 0).property
            have hzy := pfa_pairR_mem htr (htr.mem_of_mem hchM hch)
            exact ⟨⟨s, pfa_pairL_mem htr hpair⟩, ⟨y, pfa_pairR_mem htr hpair⟩,
              ⟨z, pfa_pairL_mem htr hzy⟩, hp, ⟨ZFSet.pair z y, hzy⟩, rfl, hch⟩
          · rintro ⟨s, y, z, hp, q, hq, hch⟩; exact ⟨s.val, y.val, z.val, hp, hq ▸ hch⟩) <|
          ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![2, 1, 3]).and <|
            ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 2, 0]).and
              (mDef_pairMem_const htr ⟨ch, hchM⟩ 3 0)).sep_mem
          htr hzf.satisfiesComprehension (hrud.prod_mem hU.Psub_mem htM)
      · exact (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          constructor
          · rintro ⟨s, y, z, hp, hch⟩
            have hpair := hp ▸ (xs 0).property
            have hyz := pfa_pairR_mem htr (htr.mem_of_mem hchM hch)
            exact ⟨⟨s, pfa_pairL_mem htr hpair⟩, ⟨y, pfa_pairR_mem htr hpair⟩,
              ⟨z, pfa_pairR_mem htr hyz⟩, hp, ⟨ZFSet.pair y z, hyz⟩, rfl, hch⟩
          · rintro ⟨s, y, z, hp, q, hq, hch⟩; exact ⟨s.val, y.val, z.val, hp, hq ▸ hch⟩) <|
          ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![2, 1, 3]).and <|
            ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![2, 1, 0]).and
              (mDef_pairMem_const htr ⟨ch, hchM⟩ 3 0)).sep_mem
          htr hzf.satisfiesComprehension (hrud.prod_mem hU.Psub_mem htM)
    have hfnFunc : ZFSet.IsFunc Psub target fn := by
      refine ⟨ZFSet.sep_subset, fun s hsP ↦ ?_⟩
      obtain ⟨q, hsq, huniq⟩ := hchFunc.2 s hsP
      obtain ⟨α, f, rfl, _, _⟩ := hchR s hsP q hsq
      obtain ⟨hακ, hf3⟩ := ZFSet.pair_mem_prod.mp (ZFSet.pair_mem_prod.mp (hchFunc.1 hsq)).2
      cases fst
      · refine ⟨f, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hf3⟩, s, f, α, rfl, hsq⟩,
          fun y hy ↦ ?_⟩
        obtain ⟨_, _, _, z, hEq, hch'⟩ := ZFSet.mem_sep.mp hy
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact (ZFSet.pair_injective (huniq _ hch')).2
      · refine ⟨α, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hακ⟩, s, α, f, rfl, hsq⟩,
          fun y hy ↦ ?_⟩
        obtain ⟨_, _, _, z, hEq, hch'⟩ := ZFSet.mem_sep.mp hy
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact (ZFSet.pair_injective (huniq _ hch')).1
    refine ⟨fn, mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
      obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfnFunc.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hs, htsub hy⟩, hfnFunc.2⟩, hfnM⟩, fun s hsP α f hch ↦ ?_⟩
    obtain ⟨hακ, hf3⟩ := ZFSet.pair_mem_prod.mp (ZFSet.pair_mem_prod.mp (hchFunc.1 hch)).2
    cases fst
    · exact ZFSet.zfApp_eq_of_pair_mem hfnFunc.isZFPartialFunc
        (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hf3⟩, s, f, α, rfl, hch⟩)
    · exact ZFSet.zfApp_eq_of_pair_mem hfnFunc.isZFPartialFunc
        (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hακ⟩, s, α, f, rfl, hch⟩)
  obtain ⟨αFn, hαFnF, hαFnApp⟩ := hproj true
  obtain ⟨fFn, hfFnF, hfFnApp⟩ := hproj false
  have hidF : ZFSet.zfId Psub ∈ funcSpaceM M Psub (rankSlice M θ) :=
    mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
      obtain ⟨s, hs, rfl⟩ := ZFSet.mem_zfId_iff.mp hp
      exact ZFSet.pair_mem_prod.mpr ⟨hs, hPsubV hs⟩,
      (ZFSet.zfId_isZFBijection Psub).1.2⟩, hzf.pfaId_mem hU.Psub_mem⟩
  have hA_mem : uc.val αFn ∈ uc.jApp κ.toZFSet := by
    rw [uc.jApp_eq_val_const hκV]
    refine (uc.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU) hVθM hαFnF
      (constFunc_mem_funcSpaceM hzf hU.Psub_mem hVθM hκV)).mpr ?_
    have hEq : ultMemSet Psub αFn (Psub.prod {κ.toZFSet}) = Psub := ZFSet.ext fun s ↦
      ⟨fun h ↦ (mem_ultMemSet_iff.mp h).1, fun hsP ↦ by
        obtain ⟨q, hsq, _⟩ := hchFunc.2 s hsP
        obtain ⟨α, f, rfl, hακ, _⟩ := hchR s hsP q hsq
        have happ := hαFnApp s hsP α f hsq
        simp only [↓reduceIte] at happ
        exact mem_ultMemSet_iff.mpr ⟨hsP, α, κ.toZFSet,
          happ ▸ pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hαFnF).1 hsP,
          ZFSet.pair_mem_prod.mpr ⟨hsP, ZFSet.mem_singleton.mpr rfl⟩, hακ⟩⟩
    rw [hEq]; exact hU.Psub_mem_U
  have hInjN : ZFSet.IsZFInjection (uc.val (ZFSet.zfId Psub)) (uc.val αFn) (uc.val fFn) := by
    refine (uc.los_uniformDef hM hU hVθM hVθtr hempθ uDef_isInj ![ZFSet.zfId Psub, αFn, fFn]
      (fun i ↦ by fin_cases i <;> assumption)).mpr ?_
    have hEq : Psub.sep (fun s ↦ ∃ _ : s ∈ Psub,
        ZFSet.IsZFInjection (ZFSet.zfApp (ZFSet.zfId Psub) s) (ZFSet.zfApp αFn s)
          (ZFSet.zfApp fFn s)) = Psub := ZFSet.ext fun s ↦
      ⟨fun h ↦ ZFSet.sep_subset h, fun hsP ↦ by
        obtain ⟨q, hsq, _⟩ := hchFunc.2 s hsP
        obtain ⟨α, f, rfl, _, hfInj⟩ := hchR s hsP q hsq
        have h1 : ZFSet.zfApp (ZFSet.zfId Psub) s = s :=
          ZFSet.zfApp_eq_of_pair_mem (ZFSet.zfId_isZFBijection Psub).1.isZFPartialFunc
            (ZFSet.mem_zfId_iff.mpr ⟨s, hsP, rfl⟩)
        have h2 := hαFnApp s hsP α f hsq
        have h3 := hfFnApp s hsP α f hsq
        exact ZFSet.mem_sep.mpr ⟨hsP, hsP, by simpa [h1, h2, h3] using hfInj⟩⟩
    change Psub.sep (fun s ↦ ∃ _ : s ∈ Psub,
      ZFSet.IsZFInjection (ZFSet.zfApp (ZFSet.zfId Psub) s) (ZFSet.zfApp αFn s)
        (ZFSet.zfApp fFn s)) ∈ U
    rw [hEq]; exact hU.Psub_mem_U
  have hjκOrd : (uc.jApp κ.toZFSet).IsOrdinal :=
    uc.jApp_isOrdinal hM hU hVθM hVθtr hempθ hκV (ZFSet.isOrdinal_toZFSet κ)
  let γ : Ordinal.{u} := (uc.val αFn).rank
  have hγEq : γ.toZFSet = uc.val αFn := (hjκOrd.mem hA_mem).toZFSet_rank_eq
  have hFM : uc.val fFn ∈ M :=
    htr.mem_of_mem uc.hNM (uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVθM hfFnF)
  have hAM : uc.val αFn ∈ M :=
    htr.mem_of_mem uc.hNM (uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVθM hαFnF)
  let jLam := ZFSet.zfRestrict uc.j lam.toZFSet
  have hjLamM : jLam ∈ M := hzf.zfRestrict_mem uc.hjM hU.lam_card.1
  have hlamSubV : lam.toZFSet ⊆ rankSlice M θ := fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ord_mem_rankSlice (htr.mem_of_mem hU.lam_card.1 hx)
      (hα.trans (hlamlt4.trans_le hlamθ))
  have hjLamInj : ZFSet.IsZFInjection lam.toZFSet (uc.val (ZFSet.zfId Psub)) jLam := by
    refine ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_⟩
    · obtain ⟨hpj, a, ha, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hp
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      have hbEq : b = uc.jApp α.toZFSet :=
        (ZFSet.zfApp_eq_of_pair_mem uc.hjFunc.isZFPartialFunc hpj).symm
      exact ZFSet.pair_mem_prod.mpr ⟨ha,
        (uc.val_zfId hM hU hVθM hVθtr hPsubV b).mpr ⟨α, hα, hbEq⟩⟩
    · obtain ⟨b, hab, huniq⟩ := uc.hjFunc.2 a (hlamSubV ha)
      exact ⟨b, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hab, ha⟩,
        fun b' hb' ↦ huniq b' (ZFSet.pair_mem_zfRestrict_iff.mp hb').1⟩
    · have e1 : b = uc.jApp a₁ := (ZFSet.zfApp_eq_of_pair_mem uc.hjFunc.isZFPartialFunc
        (ZFSet.pair_mem_zfRestrict_iff.mp h1).1).symm
      have e2 : b = uc.jApp a₂ := (ZFSet.zfApp_eq_of_pair_mem uc.hjFunc.isZFPartialFunc
        (ZFSet.pair_mem_zfRestrict_iff.mp h2).1).symm
      exact (uc.jApp_eq_iff hzf hU hVθM (hlamSubV ha₁) (hlamSubV ha₂)).mp (e1.symm.trans e2)
  let comp := ZFSet.pfaCmp lam.toZFSet (uc.val αFn) jLam (uc.val fFn)
  have hcompM : comp ∈ M := hzf.pfaComp_mem hU.lam_card.1 hAM hjLamM hFM
  have hcompInj : ZFSet.IsZFInjection lam.toZFSet γ.toZFSet comp :=
    hγEq.symm ▸ ZFSet.pfaCmp_isZFInj hjLamInj hInjN
  have hlamLeγ : lam ≤ γ := by
    have hγM : γ.toZFSet ∈ M := hγEq.symm ▸ hAM
    have hle : M.modelCard lam.toZFSet ≤ M.modelCard γ.toZFSet :=
      (hM.modelCard_le_iff_exists_injection hU.lam_card.1 hγM).mpr ⟨comp, hcompM, hcompInj⟩
    rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hU.lam_card] at hle
    exact hle.trans (hM.modelCard_toZFSet_le hγM)
  have hA_eq : uc.val αFn = γ.toZFSet := hγEq.symm
  rw [hA_eq] at hA_mem
  rcases lt_or_eq_of_le hlamLeγ with hlt | rfl
  · exact hjκOrd.isTransitive _ hA_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  · exact hA_mem

/-- For any `X ∈ rankSlice M θ` with `X.rank + 3 < θ` and `M.modelCard (trcl {X}) ≤ lam`,
the restricted embedding `ZFSet.zfRestrict uc.j X` belongs to `uc.N`. -/
theorem UltCollapse.zfRestrict_j_mem_N {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U X : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) (hθM : θ.toZFSet ∈ M) (hθpos : 0 < θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    (hXθ : X ∈ rankSlice M θ) (hXrk : X.rank + 3 < θ)
    (hXCard : M.modelCard (ZFSet.trcl {X}) ≤ lam) :
    ZFSet.zfRestrict uc.j X ∈ uc.N := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hVθM : rankSlice M θ ∈ M := hzf.pfa_rSlice_mem hθM
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ := empty_mem_rankSlice hzf hθpos
  have hXM : X ∈ M := (mem_rankSlice_iff.mp hXθ).2
  by_cases hne : ∃ y₀, y₀ ∈ X
  · have htrclM : ZFSet.trcl {X} ∈ M := hzf.trcl_mem (hrud.singleton_mem hXM)
    have hXSub : X ⊆ ZFSet.trcl {X} := fun y hy ↦
      (ZFSet.isTransitive_trcl {X}) X (ZFSet.subset_trcl {X} (ZFSet.mem_singleton.mpr rfl)) hy
    obtain ⟨e, heM, heFunc, heSurj⟩ :=
      exists_surjection_of_modelCard_le hM hXM hne hU.lam_card.1
        ((hM.modelCard_le_of_subset hXM htrclM hXSub).trans hXCard)
    have hVxM : rankSlice M X.rank ∈ M := hzf.pfa_rSlice_mem (hzf.pfa_rank_mem hXM)
    have hX2M : (X.rank + 2).toZFSet ∈ M := by
      rw [show X.rank + 2 = X.rank + 1 + 1 by rw [add_assoc]; norm_num]
      exact hzf.succ_ord_mem (hzf.succ_ord_mem (hzf.pfa_rank_mem hXM))
    have hVx2M : rankSlice M (X.rank + 2) ∈ M := hzf.pfa_rSlice_mem hX2M
    have hX2le : X.rank + 2 ≤ θ :=
      (((add_lt_add_iff_left X.rank).mpr
        (by simpa using (Nat.cast_lt (α := Ordinal.{u})).mpr (by decide : 2 < 3))).trans hXrk).le
    have hX3le : X.rank + 3 ≤ θ := hXrk.le
    have hX0le : X.rank ≤ θ := le_self_add.trans hX3le
    let Fx := funcSpaceM M Psub (rankSlice M X.rank)
    let Fx2 := funcSpaceM M Psub (rankSlice M (X.rank + 2))
    have hFxM : Fx ∈ M := hzf.funcSpaceM_mem hU.Psub_mem hVxM
    have hFx2M : Fx2 ∈ M := hzf.funcSpaceM_mem hU.Psub_mem hVx2M
    have hfunc_sub : ∀ {α : Ordinal.{u}}, α ≤ θ →
        funcSpaceM M Psub (rankSlice M α) ⊆ funcSpaceM M Psub (rankSlice M θ) := fun hle f hf ↦ by
      obtain ⟨hfF, hfM⟩ := mem_funcSpaceM_iff.mp hf
      exact mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
        obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfF.1 hp)
        exact ZFSet.pair_mem_prod.mpr ⟨hs, rankSlice_subset_of_le hle hy⟩, hfF.2⟩, hfM⟩
    have hRdef : ModelDef M 2 fun xs ↦ (xs 1).val ∈ funcSpaceM M Psub (rankSlice M θ) ∧
        uc.val (xs 1).val = (xs 0).val :=
      (mDef_uc_val hzf hU.Psub_mem hU.U_mem hVθM uc).relabel ![1, 0]
    have htot : ∀ y ∈ X, ∃ g ∈ Fx,
        g ∈ funcSpaceM M Psub (rankSlice M θ) ∧ uc.val g = y := fun y hyX ↦ by
      have hyθ : y ∈ rankSlice M θ := hVθtr X hXθ hyX
      have hySub : ZFSet.trcl {y} ⊆ ZFSet.trcl {X} :=
        ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl {X})
          (fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ hXSub hyX)
      have hyCard : M.modelCard (ZFSet.trcl {y}) ≤ lam :=
        (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem (htr.mem_of_mem hXM hyX)))
          htrclM hySub).trans hXCard
      obtain ⟨g, hgF, hgVal⟩ := uc.exists_rep_of_trcl_card_le hM hU hθM hθpos y hyθ hyCard
      have hy1le : y.rank + 1 ≤ X.rank := Order.succ_le_of_lt (ZFSet.rank_lt_of_mem hyX)
      have hgFx : g ∈ Fx := by
        obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgF
        exact mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
          obtain ⟨s, hs, w, hw, rfl⟩ := ZFSet.mem_prod.mp (hgFunc.1 hp)
          exact ZFSet.pair_mem_prod.mpr ⟨hs, rankSlice_subset_of_le hy1le hw⟩, hgFunc.2⟩, hgM⟩
      exact ⟨g, hgFx, hfunc_sub hX0le hgFx, hgVal⟩
    obtain ⟨rep, hrepM, hrepFunc, hrepVal⟩ := hM.pfa_exists_choice hXM hFxM hRdef htot
    let R2 : ZFSet.{u} → ZFSet.{u} → Prop := fun y h ↦
      ∃ g, ZFSet.pair y g ∈ rep ∧
        ∀ s ∈ Psub, ∀ a, ZFSet.pair s a ∈ g → ZFSet.pair s (ZFSet.pair a y) ∈ h
    have hR2def : ModelDef M 2 fun xs ↦ R2 (xs 0).val (xs 1).val :=
      ModelDef.congr (fun xs ↦ by
        simp only [R2, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        constructor
        · rintro ⟨g, hyg, hall⟩
          exact ⟨⟨g, pfa_pairR_mem htr (htr.mem_of_mem hrepM hyg)⟩, hyg, fun s hs a hsa ↦
            ⟨⟨ZFSet.pair a.val (xs 0).val, hrud.pair_mem a.property
                (xs 0).property⟩, rfl, hall s.val hs a.val hsa⟩⟩
        · rintro ⟨g, hyg, hall⟩
          refine ⟨g.val, hyg, fun s hs a hsa ↦ ?_⟩
          obtain ⟨q, hq, hsq⟩ := hall ⟨s, htr.mem_of_mem hU.Psub_mem hs⟩ hs
            ⟨a, pfa_pairR_mem htr (htr.mem_of_mem g.property hsa)⟩ hsa
          exact hq ▸ hsq) <|
        ModelDef.ex <| (mDef_pairMem_const htr ⟨rep, hrepM⟩ 1 0).and <|
          ModelDef.all <| (ModelDef.of_mem_const 0 ⟨Psub, hU.Psub_mem⟩).imp <|
          ModelDef.all <| ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).imp <|
          ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 4, 0]).and
            ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 5])
    have htot2 : ∀ y ∈ X, ∃ h ∈ Fx2, R2 y h := fun y hyX ↦ by
      obtain ⟨g, hyg, _⟩ := hrepFunc.2 y hyX
      have hgFx : g ∈ Fx := (ZFSet.pair_mem_prod.mp (hrepFunc.1 hyg)).2
      obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgFx
      have hyM : y ∈ M := htr.mem_of_mem hXM hyX
      have hyVx : y ∈ rankSlice M X.rank :=
        mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hyX), hyM⟩
      let h := (Psub.prod (rankSlice M (X.rank + 2))).sep fun p ↦
        ∃ s a, p = ZFSet.pair s (ZFSet.pair a y) ∧ ZFSet.pair s a ∈ g
      have hhM : h ∈ M :=
        (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          constructor
          · rintro ⟨s, a, hp, hsa⟩
            have hpair := hp ▸ (xs 0).property
            exact ⟨⟨s, pfa_pairL_mem htr hpair⟩, ⟨a, pfa_pairL_mem htr (pfa_pairR_mem htr hpair)⟩,
              ⟨ZFSet.pair a y, pfa_pairR_mem htr hpair⟩, rfl, hp, hsa⟩
          · rintro ⟨s, a, q, hq, hp, hsa⟩; exact ⟨s.val, a.val, hq ▸ hp, hsa⟩) <|
          ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
            ((((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).fix ⟨y, hyM⟩).relabel
              ![1, 0]).and <|
            ((uDef_isPair.toModelDef htr).relabel ![2, 0, 3]).and
            (mDef_pairMem_const htr ⟨g, hgM⟩ 2 1)).sep_mem
          htr hzf.satisfiesComprehension (hrud.prod_mem hU.Psub_mem hVx2M)
      have hhFunc : ZFSet.IsFunc Psub (rankSlice M (X.rank + 2)) h := by
        refine ⟨ZFSet.sep_subset, fun s hsP ↦ ?_⟩
        obtain ⟨a, hsa, huniq⟩ := hgFunc.2 s hsP
        have haVx : a ∈ rankSlice M X.rank := (ZFSet.pair_mem_prod.mp (hgFunc.1 hsa)).2
        have hp2 : ZFSet.pair a y ∈ rankSlice M (X.rank + 2) := pair_mem_rankSlice hzf haVx hyVx
        refine ⟨ZFSet.pair a y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hp2⟩,
          s, a, rfl, hsa⟩, fun q hq ↦ ?_⟩
        obtain ⟨_, s', a', hEq, hsa'⟩ := ZFSet.mem_sep.mp hq
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact congrArg (fun u ↦ ZFSet.pair u y) (huniq a' hsa')
      refine ⟨h, mem_funcSpaceM_iff.mpr ⟨hhFunc, hhM⟩, g, hyg, fun s hsP a hsa ↦ ?_⟩
      have haVx : a ∈ rankSlice M X.rank := (ZFSet.pair_mem_prod.mp (hgFunc.1 hsa)).2
      exact ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, pair_mem_rankSlice hzf haVx hyVx⟩, s, a, rfl, hsa⟩
    obtain ⟨rep2, hrep2M, hrep2Func, hrep2Val⟩ := hM.pfa_exists_choice hXM hFx2M hR2def htot2
    have hrep2_eval : ∀ y ∈ X, ∀ h, ZFSet.pair y h ∈ rep2 →
        uc.val h = ZFSet.pair y (uc.jApp y) := fun y hyX h hyh ↦ by
      obtain ⟨g, hyg, hall⟩ := hrep2Val y hyX h hyh
      have hhFx2 : h ∈ Fx2 := (ZFSet.pair_mem_prod.mp (hrep2Func.1 hyh)).2
      have hhFθ : h ∈ funcSpaceM M Psub (rankSlice M θ) := hfunc_sub hX2le hhFx2
      have hgFθ : g ∈ funcSpaceM M Psub (rankSlice M θ) := (hrepVal y hyX g hyg).1
      have hgVal : uc.val g = y := (hrepVal y hyX g hyg).2
      have hyθ : y ∈ rankSlice M θ := hVθtr X hXθ hyX
      have hcFθ := constFunc_mem_funcSpaceM hzf hU.Psub_mem hVθM hyθ
      have hval := uc.val_pair hM hU hVθM hVθtr hempθ hgFθ hcFθ hhFθ (fun s hsP ↦ by
        have hsa := pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hgFθ).1 hsP
        have hsh := hall s hsP _ hsa
        rw [zfApp_constFunc hzf hU.Psub_mem hVθM hyθ hsP]
        exact ZFSet.zfApp_eq_of_pair_mem (mem_funcSpaceM_iff.mp hhFθ).1.isZFPartialFunc hsh)
      rw [hgVal, ← uc.jApp_eq_val_const hyθ] at hval
      exact hval
    let E := ZFSet.pfaCmp lam.toZFSet Fx2 e rep2
    have hEM : E ∈ M := hzf.pfaComp_mem hU.lam_card.1 hFx2M heM hrep2M
    have hEFunc : ZFSet.IsFunc lam.toZFSet Fx2 E := ZFSet.zfComp_isFunc heFunc hrep2Func
    obtain ⟨f, hfM, hfFunc, hfSpec⟩ := exists_diag_func hzf hU.Psub_mem hVx2M hEM
      (fun s hs ↦ ((hU.mem_Psub_iff s).mp hs).2.1) hEFunc
    have hPsubV3 : powersetM M (rankSlice M (X.rank + 2)) ⊆ rankSlice M (X.rank + 3) :=
      fun Y hY ↦ by
        obtain ⟨hYsub, hYM⟩ := mem_powersetM_iff.mp hY
        have hYrk : Y.rank ≤ X.rank + 2 :=
          ZFSet.subset_vonNeumann.mp fun w hw ↦ (mem_rankSlice_iff.mp (hYsub hw)).1
        have hlt : X.rank + 2 < X.rank + 3 :=
          (add_lt_add_iff_left X.rank).mpr
            (by simpa using (Nat.cast_lt (α := Ordinal.{u})).mpr (by decide : 2 < 3))
        exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hYrk.trans_lt hlt), hYM⟩
    have hfFθ : f ∈ funcSpaceM M Psub (rankSlice M θ) :=
      mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
        obtain ⟨s, hs, Y, hY, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hp)
        exact ZFSet.pair_mem_prod.mpr ⟨hs, rankSlice_subset_of_le hX3le (hPsubV3 hY)⟩,
        hfFunc.2⟩, hfM⟩
    have hfEq : uc.val f = ZFSet.zfRestrict uc.j X := by
      refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzN : z ∈ uc.N :=
          uc.hNtr _ (uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVθM hfFθ) hz
        obtain ⟨g, hgF, rfl⟩ := uc.exists_rep hzN
        have hmemU : ultMemSet Psub g f ∈ U :=
          (uc.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU)
            hVθM hgF hfFθ).mp hz
        obtain ⟨β, hβlam, hEqU⟩ := exists_index_of_diag_mem hM hU hEM hfM
          (mem_funcSpaceM_iff.mp hgF).2 hEFunc hfFunc hfSpec hmemU
        have hβMem : β.toZFSet ∈ lam.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam
        have hEβFx2 : ZFSet.zfApp E β.toZFSet ∈ Fx2 := zfApp_mem_of_isFunc hEFunc hβMem
        have hvalEq : uc.val g = uc.val (ZFSet.zfApp E β.toZFSet) :=
          (uc.val_eq_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU) hVθM hgF
            (hfunc_sub hX2le hEβFx2)).mpr hEqU
        have hβE := pair_zfApp_mem_of_isFunc hEFunc hβMem
        obtain ⟨_, _, y, hβy, hyE⟩ := ZFSet.pair_mem_zfComp_iff.mp hβE
        have hyX : y ∈ X := (ZFSet.pair_mem_prod.mp (heFunc.1 hβy)).2
        rw [hvalEq, hrep2_eval y hyX _ hyE]
        exact ZFSet.pair_mem_zfRestrict_iff.mpr
          ⟨pair_zfApp_mem_of_isFunc uc.hjFunc (hVθtr X hXθ hyX), hyX⟩
      · obtain ⟨hzj, y, hyX, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hz
        have hbEq : b = uc.jApp y := (ZFSet.zfApp_eq_of_pair_mem uc.hjFunc.isZFPartialFunc hzj).symm
        obtain ⟨β, hβlam, hβy⟩ := heSurj y hyX
        have hβMem : β.toZFSet ∈ lam.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam
        obtain ⟨h, hyh, _⟩ := hrep2Func.2 y hyX
        have hβh : ZFSet.pair β.toZFSet h ∈ E :=
          ZFSet.pair_mem_zfComp_iff.mpr ⟨hβMem, (ZFSet.pair_mem_prod.mp (hrep2Func.1 hyh)).2,
            y, hβy, hyh⟩
        have hhEq : h = ZFSet.zfApp E β.toZFSet :=
          (ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hβh).symm
        have hhFθ : h ∈ funcSpaceM M Psub (rankSlice M θ) :=
          hfunc_sub hX2le (ZFSet.pair_mem_prod.mp (hrep2Func.1 hyh)).2
        rw [hbEq, ← hrep2_eval y hyX h hyh]
        refine (uc.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU)
          hVθM hhFθ hfFθ).mpr ?_
        refine hU.upward _ (hU.fine β hβlam) _
          (ultMemSet_mem hzf hU.Psub_mem (mem_funcSpaceM_iff.mp hhFθ).2 hfM)
          (fun s hs ↦ ?_) ZFSet.sep_subset
        obtain ⟨hsP, hβs⟩ := ZFSet.mem_sep.mp hs
        exact mem_ultMemSet_iff.mpr ⟨hsP, ZFSet.zfApp h s, ZFSet.zfApp f s,
          pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hhFθ).1 hsP,
          pair_zfApp_mem_of_isFunc hfFunc hsP,
          (hfSpec s hsP _).mpr ⟨β.toZFSet, hβs, hhEq ▸ rfl⟩⟩
    exact hfEq ▸ uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVθM hfFθ
  · have hEq : ZFSet.zfRestrict uc.j X = ∅ := ZFSet.ext fun z ↦
      ⟨fun hz ↦ let ⟨_, y, hy, _, _⟩ := ZFSet.mem_zfRestrict_iff.mp hz; (hne ⟨y, hy⟩).elim,
       fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    rw [hEq]
    exact uc.mem_N_of_trcl_card_le hM hU hθM hθpos hempθ
      ((modelCard_trcl_empty_lt hM hU.omega0_lt hU.κ_card.1).le.trans hU.le_lam)

end ImageAndRestriction

end PaperLib.SetTheory

section FactorMap

namespace ZFClass

open PaperLib.SetTheory

private theorem inter_lam_mem_Psub {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam μ : Ordinal.{u}}
    {Psub_μ U Psub_lam s : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hs : s ∈ Psub_μ) :
    s ∩ lam.toZFSet ∈ Psub_lam := by
  let hrud := hM.isRudimentaryClosed
  obtain ⟨hsM, _, α, hακ, f, hfM, hfInj⟩ := (hU.mem_Psub_iff s).mp hs
  have hintM : s ∩ lam.toZFSet ∈ M := hrud.inter_mem hsM hW.lam_card.1
  refine (hW.mem_Psub_iff _).mpr ⟨hintM, fun _ h ↦ (ZFSet.mem_inter.mp h).2, α, hακ,
    ZFSet.zfRestrict f (s ∩ lam.toZFSet), hM.zfRestrict_mem hfM hintM,
    ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_⟩⟩
  · obtain ⟨hpf, a, ha, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hp
    exact ZFSet.pair_mem_prod.mpr ⟨ha, (ZFSet.pair_mem_prod.mp (hfInj.1.1 hpf)).2⟩
  · obtain ⟨b, hab, huniq⟩ := hfInj.1.2 a (ZFSet.mem_inter.mp ha).1
    exact ⟨b, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hab, ha⟩,
      fun b' hb' ↦ huniq b' (ZFSet.pair_mem_zfRestrict_iff.mp hb').1⟩
  · exact hfInj.2 a₁ (ZFSet.mem_inter.mp ha₁).1 a₂ (ZFSet.mem_inter.mp ha₂).1 b
      (ZFSet.pair_mem_zfRestrict_iff.mp h1).1 (ZFSet.pair_mem_zfRestrict_iff.mp h2).1

/-- Lift a function `g : Psub_lam → V` to `Psub_μ → V` via `s ↦ g (s ∩ lam)`. -/
noncomputable def liftFunc (Psub_μ : ZFSet.{u}) (lam : Ordinal.{u}) (V g : ZFSet.{u}) :
    ZFSet.{u} :=
  (Psub_μ.prod V).sep fun p ↦ ∃ s y, p = ZFSet.pair s y ∧ ZFSet.pair (s ∩ lam.toZFSet) y ∈ g

@[simp]
theorem mem_liftFunc_iff {Psub_μ : ZFSet.{u}} {lam : Ordinal.{u}} {V g p : ZFSet.{u}} :
    p ∈ liftFunc Psub_μ lam V g ↔
      p ∈ Psub_μ.prod V ∧ ∃ s y, p = ZFSet.pair s y ∧ ZFSet.pair (s ∩ lam.toZFSet) y ∈ g :=
  ZFSet.mem_sep

theorem liftFunc_mem_funcSpaceM {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam μ : Ordinal.{u}}
    {Psub_μ U Psub_lam V g : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M) (hg : g ∈ funcSpaceM M Psub_lam V) :
    liftFunc Psub_μ lam V g ∈ funcSpaceM M Psub_μ V := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hg
  have hlamM : lam.toZFSet ∈ M := hW.lam_card.1
  have hdef : ModelDef M 1 fun xs ↦
      ∃ s y, (xs 0).val = ZFSet.pair s y ∧ ZFSet.pair (s ∩ lam.toZFSet) y ∈ g :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨s, y, hp, hsy⟩
        have hpair := hp ▸ (xs 0).property
        have hsM : s ∈ M := pfa_pairL_mem htr hpair
        exact ⟨⟨s, hsM⟩, ⟨y, pfa_pairR_mem htr hpair⟩, hp,
          ⟨s ∩ lam.toZFSet, hrud.inter_mem hsM hlamM⟩, rfl, hsy⟩
      · rintro ⟨s, y, hp, t, ht, hty⟩; exact ⟨s.val, y.val, hp, ht ▸ hty⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <|
          ((((uDef_isInter.toModelDef htr).relabel ![1, 0, 2]).fix ⟨lam.toZFSet, hlamM⟩).relabel
            ![2, 0]).and (mDef_pairMem_const htr ⟨g, hgM⟩ 0 1)
  have hmemM : liftFunc Psub_μ lam V g ∈ M :=
    hdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hU.Psub_mem hVM)
  refine mem_funcSpaceM_iff.mpr ⟨⟨ZFSet.sep_subset, fun s hsP ↦ ?_⟩, hmemM⟩
  obtain ⟨y, hty, huniq⟩ := hgFunc.2 (s ∩ lam.toZFSet) (inter_lam_mem_Psub hM hU hW hsP)
  have hyV : y ∈ V := (ZFSet.pair_mem_prod.mp (hgFunc.1 hty)).2
  refine ⟨y, mem_liftFunc_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hyV⟩, s, y, rfl, hty⟩,
    fun y' hy' ↦ ?_⟩
  obtain ⟨_, _, _, hEq, hty'⟩ := mem_liftFunc_iff.mp hy'
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
  exact huniq y' hty'

theorem liftFunc_zfApp {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam μ : Ordinal.{u}}
    {Psub_μ U Psub_lam V g s : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M) (hg : g ∈ funcSpaceM M Psub_lam V) (hs : s ∈ Psub_μ) :
    ZFSet.zfApp (liftFunc Psub_μ lam V g) s = ZFSet.zfApp g (s ∩ lam.toZFSet) := by
  have hlf := liftFunc_mem_funcSpaceM hM hU hW hVM hg
  have hts := inter_lam_mem_Psub hM hU hW hs
  have hgFunc := (mem_funcSpaceM_iff.mp hg).1
  have hty := pair_zfApp_mem_of_isFunc hgFunc hts
  have hyV : ZFSet.zfApp g (s ∩ lam.toZFSet) ∈ V := (ZFSet.pair_mem_prod.mp (hgFunc.1 hty)).2
  exact ZFSet.zfApp_eq_of_pair_mem (mem_funcSpaceM_iff.mp hlf).1.isZFPartialFunc
    (mem_liftFunc_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hs, hyV⟩, s, _, rfl, hty⟩)

end ZFClass

namespace PaperLib.SetTheory

/-- Canonical factor embedding `k : ucW.N → ucU.N` associated with projecting `U` on `P_κ(μ)^M`
down to `W = projectMeasure M lam Psub_μ U Psub_lam` on `P_κ(lam)^M`. -/
noncomputable def UltCollapse.factorMap {M : ZFClass.{u}} {lam : Ordinal.{u}}
    {Psub_μ U Psub_lam V : ZFSet.{u}}
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V) (x : ZFSet.{u}) : ZFSet.{u} :=
  @dite ZFSet.{u} (x ∈ ucW.N) (Classical.propDecidable _)
    (fun h ↦ ucU.val (liftFunc Psub_μ lam V (Classical.choose (ucW.exists_rep h))))
    (fun _ ↦ ∅)

theorem UltCollapse.factorMap_val {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam μ : Ordinal.{u}}
    {Psub_μ U Psub_lam V g : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V) (hg : g ∈ funcSpaceM M Psub_lam V) :
    ucW.factorMap ucU (ucW.val g) = ucU.val (liftFunc Psub_μ lam V g) := by
  have hxN : ucW.val g ∈ ucW.N := ucW.val_mem_N hM hW.Psub_mem hW.U_mem hVM hg
  simp only [UltCollapse.factorMap, hxN, ↓reduceDIte]
  let g₀ := Classical.choose (ucW.exists_rep hxN)
  have hg₀F : g₀ ∈ funcSpaceM M Psub_lam V := (Classical.choose_spec (ucW.exists_rep hxN)).1
  have hg₀Val : ucW.val g₀ = ucW.val g := (Classical.choose_spec (ucW.exists_rep hxN)).2
  have hEqW : ultEqSet Psub_lam g₀ g ∈ projectMeasure M lam Psub_μ U Psub_lam :=
    (ucW.val_eq_iff hM (isModelFilterOn_of_isSupercompactMeasure hM hW) hVM hg₀F hg).mp hg₀Val
  have hpreU := (mem_projectMeasure_iff.mp hEqW).2.2
  have hEqU : ultEqSet Psub_μ (liftFunc Psub_μ lam V g₀) (liftFunc Psub_μ lam V g) =
      Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ ultEqSet Psub_lam g₀ g) := ZFSet.ext fun s ↦ by
    rw [mem_ultEqSet_iff, ZFSet.mem_sep]
    refine and_congr_right fun hsP ↦ ⟨fun ⟨y, h1, h2⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · obtain ⟨_, _, _, e1, ht1⟩ := mem_liftFunc_iff.mp h1
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e1
      obtain ⟨_, _, _, e2, ht2⟩ := mem_liftFunc_iff.mp h2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e2
      exact mem_ultEqSet_iff.mpr
        ⟨(ZFSet.pair_mem_prod.mp ((mem_funcSpaceM_iff.mp hg₀F).1.1 ht1)).1, y, ht1, ht2⟩
    · obtain ⟨_, y, ht1, ht2⟩ := mem_ultEqSet_iff.mp hmem
      have hyV : y ∈ V := (ZFSet.pair_mem_prod.mp ((mem_funcSpaceM_iff.mp hg₀F).1.1 ht1)).2
      exact ⟨y, mem_liftFunc_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hyV⟩, s, y, rfl, ht1⟩,
        mem_liftFunc_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hyV⟩, s, y, rfl, ht2⟩⟩
  exact (ucU.val_eq_iff hM (isModelFilterOn_of_isSupercompactMeasure hM hU) hVM
    (liftFunc_mem_funcSpaceM hM hU hW hVM hg₀F)
    (liftFunc_mem_funcSpaceM hM hU hW hVM hg)).mpr (hEqU ▸ hpreU)

theorem UltCollapse.factorMap_mem_N {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam μ : Ordinal.{u}}
    {Psub_μ U Psub_lam V x : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V) (hx : x ∈ ucW.N) :
    ucW.factorMap ucU x ∈ ucU.N := by
  obtain ⟨g, hgF, rfl⟩ := ucW.exists_rep hx
  rw [ucW.factorMap_val hM hU hW hVM ucU hgF]
  exact ucU.val_mem_N hM hU.Psub_mem hU.U_mem hVM (liftFunc_mem_funcSpaceM hM hU hW hVM hgF)

/-- The factor map `k : setClass ucW.N → setClass ucU.N` is an elementary embedding. -/
theorem UltCollapse.factorMap_elementary {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam μ : Ordinal.{u}} {Psub_μ U Psub_lam V : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V)
    {k : ℕ} (φ : Language.set.Formula (Fin k)) (a : Fin k → setClass ucW.N) :
    φ.Realize (M := setClass ucW.N) a ↔
      φ.Realize (M := setClass ucU.N) (fun i ↦
        ⟨ucW.factorMap ucU (a i).val, ucW.factorMap_mem_N hM.isZFModel hU hW hVM ucU
            (a i).property⟩) := by
  let hzf := hM.isZFModel
  let gs : Fin k → ZFSet.{u} := fun i ↦ Classical.choose (ucW.exists_rep (a i).property)
  have hgs : ∀ i, gs i ∈ funcSpaceM M Psub_lam V := fun i ↦
    (Classical.choose_spec (ucW.exists_rep (a i).property)).1
  have hgsVal : ∀ i, ucW.val (gs i) = (a i).val := fun i ↦
    (Classical.choose_spec (ucW.exists_rep (a i).property)).2
  let lgs : Fin k → ZFSet.{u} := fun i ↦ liftFunc Psub_μ lam V (gs i)
  have hlgs : ∀ i, lgs i ∈ funcSpaceM M Psub_μ V := fun i ↦
    liftFunc_mem_funcSpaceM hzf hU hW hVM (hgs i)
  let gs0 : Fin 0 → ZFSet.{u} := fun j ↦ j.elim0
  have hgs0W : ∀ j : Fin 0, gs0 j ∈ funcSpaceM M Psub_lam V := fun j ↦ j.elim0
  have hgs0U : ∀ j : Fin 0, gs0 j ∈ funcSpaceM M Psub_μ V := fun j ↦ j.elim0
  have hLosW := ucW.los hM hW hVM hempV φ gs gs0 hgs hgs0W
  have hLosU := ucU.los hM hU hVM hempV φ lgs gs0 hlgs hgs0U
  have hAW : (fun i ↦ ⟨ucW.val (gs i), ucW.val_mem_N hzf hW.Psub_mem hW.U_mem hVM (hgs i)⟩ :
      Fin k → setClass ucW.N) = a := funext fun i ↦ Subtype.ext (hgsVal i)
  have hAU : (fun i ↦ ⟨ucU.val (lgs i), ucU.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hlgs i)⟩ :
      Fin k → setClass ucU.N) =
      fun i ↦ ⟨ucW.factorMap ucU (a i).val, ucW.factorMap_mem_N hzf hU hW hVM ucU (a i).property⟩ :=
    funext fun i ↦ Subtype.ext (by
      change ucU.val (liftFunc Psub_μ lam V (gs i)) = ucW.factorMap ucU (a i).val
      rw [← hgsVal i, ucW.factorMap_val hzf hU hW hVM ucU (hgs i)])
  rw [hAW, Subsingleton.elim (fun j : Fin 0 ↦ _) default] at hLosW
  rw [hAU, Subsingleton.elim (fun j : Fin 0 ↦ _) default] at hLosU
  rw [Formula.Realize, Formula.Realize, hLosW, hLosU, mem_projectMeasure_iff]
  have hEq : Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ Psub_lam.sep (fun t ↦ ∃ ht : t ∈ Psub_lam,
      BoundedFormula.Realize (M := setClass V) φ
        (fun i ↦ ⟨ZFSet.zfApp (gs i) t,
          zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs i)).1 ht⟩)
        (fun j ↦ ⟨ZFSet.zfApp (gs0 j) t,
          zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0W j)).1 ht⟩))) =
      Psub_μ.sep (fun s ↦ ∃ hs : s ∈ Psub_μ,
        BoundedFormula.Realize (M := setClass V) φ
          (fun i ↦ ⟨ZFSet.zfApp (lgs i) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hlgs i)).1 hs⟩)
          (fun j ↦ ⟨ZFSet.zfApp (gs0 j) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0U j)).1 hs⟩)) :=
    ZFSet.ext fun s ↦ by
      simp only [ZFSet.mem_sep]
      refine and_congr_right fun hsP ↦ ?_
      have hts := inter_lam_mem_Psub hzf hU hW hsP
      have hvec : (fun i ↦ ⟨ZFSet.zfApp (lgs i) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hlgs i)).1 hsP⟩ : Fin k → setClass V) =
          fun i ↦ ⟨ZFSet.zfApp (gs i) (s ∩ lam.toZFSet),
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs i)).1 hts⟩ :=
        funext fun i ↦ Subtype.ext (liftFunc_zfApp hzf hU hW hVM (hgs i) hsP)
      constructor
      · rintro ⟨_, _, hreal⟩
        exact ⟨hsP, (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) hvec.symm
          (Subsingleton.elim _ _))).mp hreal⟩
      · rintro ⟨_, hreal⟩
        exact ⟨hts, hts, (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) hvec
          (Subsingleton.elim _ _))).mp hreal⟩
  rw [hEq]
  have hMsep : Psub_lam.sep (fun t ↦ ∃ ht : t ∈ Psub_lam,
      BoundedFormula.Realize (M := setClass V) φ
        (fun i ↦ ⟨ZFSet.zfApp (gs i) t,
          zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs i)).1 ht⟩)
        (fun j ↦ ⟨ZFSet.zfApp (gs0 j) t,
          zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0W j)).1 ht⟩)) ∈ M := by
    by_cases hU' : Psub_lam.sep (fun t ↦ ∃ ht : t ∈ Psub_lam,
        BoundedFormula.Realize (M := setClass V) φ
          (fun i ↦ ⟨ZFSet.zfApp (gs i) t,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs i)).1 ht⟩)
          (fun j ↦ ⟨ZFSet.zfApp (gs0 j) t,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0W j)).1 ht⟩)) ∈
        projectMeasure M lam Psub_μ U Psub_lam
    · exact hzf.isTransitiveClass.mem_of_mem hW.U_mem hU'
    · have hnot : ¬ φ.Realize (M := setClass ucW.N) a := fun h ↦ hU' (hLosW.mp h)
      have hLosNeg := ucW.los hM hW hVM hempV φ.not gs gs0 hgs hgs0W
      rw [hAW, Subsingleton.elim (fun j : Fin 0 ↦ _) default] at hLosNeg
      have hnegW := hLosNeg.mp (by simpa [Formula.Realize] using hnot)
      have hcompl : Psub_lam \ Psub_lam.sep (fun t ↦ ∃ ht : t ∈ Psub_lam,
          BoundedFormula.Realize (M := setClass V) φ.not
            (fun i ↦ ⟨ZFSet.zfApp (gs i) t,
              zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs i)).1 ht⟩)
            (fun j ↦ ⟨ZFSet.zfApp (gs0 j) t,
              zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0W j)).1 ht⟩)) =
          Psub_lam.sep (fun t ↦ ∃ ht : t ∈ Psub_lam,
            BoundedFormula.Realize (M := setClass V) φ
              (fun i ↦ ⟨ZFSet.zfApp (gs i) t,
                zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs i)).1 ht⟩)
              (fun j ↦ ⟨ZFSet.zfApp (gs0 j) t,
                zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0W j)).1 ht⟩)) :=
        ZFSet.ext fun t ↦ by
          simp only [ZFSet.mem_sdiff, ZFSet.mem_sep, BoundedFormula.realize_not]
          refine ⟨fun ⟨ht, hnot⟩ ↦ ⟨ht, ht, by_contra fun hn ↦ hnot ⟨ht, ht, hn⟩⟩,
            fun ⟨ht, _, hreal⟩ ↦ ⟨ht, fun ⟨_, _, hn⟩ ↦ hn hreal⟩⟩
      exact hcompl ▸ hzf.isRudimentaryClosed.sdiff_mem hW.Psub_mem
        (hzf.isTransitiveClass.mem_of_mem hW.U_mem hnegW)
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ZFSet.sep_subset, hMsep, h⟩⟩

theorem UltCollapse.factorMap_elementary_uniformDef {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam μ : Ordinal.{u}} {Psub_μ U Psub_lam V : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V) {k : ℕ}
    {P : ∀ N : ZFClass.{u}, (Fin k → N) → Prop} (hP : UniformDef IsTransitiveClass k P)
    (a : Fin k → setClass ucW.N) :
    P (setClass ucW.N) a ↔
      P (setClass ucU.N) (fun i ↦
        ⟨ucW.factorMap ucU (a i).val, ucW.factorMap_mem_N hM.isZFModel hU hW hVM ucU
            (a i).property⟩) := by
  obtain ⟨φ, hφ⟩ := hP
  rw [hφ (setClass ucW.N) (setClass_isTransitiveClass ucW.hNtr),
    hφ (setClass ucU.N) (setClass_isTransitiveClass ucU.hNtr)]
  exact ucW.factorMap_elementary hM hU hW hVM hempV ucU φ a

theorem UltCollapse.factorMap_eq_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam μ : Ordinal.{u}} {Psub_μ U Psub_lam V x y : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V) (hx : x ∈ ucW.N) (hy : y ∈ ucW.N) :
    ucW.factorMap ucU x = ucW.factorMap ucU y ↔ x = y := by
  have h := ucW.factorMap_elementary_uniformDef hM hU hW hVM hempV ucU
    (UniformDef.of_eq (C := IsTransitiveClass) (n := 2) 0 1) ![⟨x, hx⟩, ⟨y, hy⟩]
  simpa only [Subtype.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    h.symm

theorem UltCollapse.factorMap_mem_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam μ : Ordinal.{u}} {Psub_μ U Psub_lam V x y : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V) (hx : x ∈ ucW.N) (hy : y ∈ ucW.N) :
    ucW.factorMap ucU x ∈ ucW.factorMap ucU y ↔ x ∈ y := by
  have h := ucW.factorMap_elementary_uniformDef hM hU hW hVM hempV ucU
    (UniformDef.of_mem (C := IsTransitiveClass) (n := 2) 0 1) ![⟨x, hx⟩, ⟨y, hy⟩]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h.symm

theorem UltCollapse.factorMap_jApp {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam μ : Ordinal.{u}} {Psub_μ U Psub_lam V a : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V) (ha : a ∈ V) :
    ucW.factorMap ucU (ucW.jApp a) = ucU.jApp a := by
  rw [ucW.jApp_eq_val_const ha, ucU.jApp_eq_val_const ha,
    ucW.factorMap_val hM hU hW hVM ucU (constFunc_mem_funcSpaceM hM hW.Psub_mem hVM ha)]
  have hEq : liftFunc Psub_μ lam V (Psub_lam.prod {a}) = Psub_μ.prod {a} := ZFSet.ext fun p ↦ by
    rw [mem_liftFunc_iff]
    constructor
    · rintro ⟨hpV, s, y, rfl, hsy⟩
      exact ZFSet.pair_mem_prod.mpr
        ⟨(ZFSet.pair_mem_prod.mp hpV).1, (ZFSet.pair_mem_prod.mp hsy).2⟩
    · intro hp
      obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp hp
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mp hy ▸ ha⟩,
        s, y, rfl, ZFSet.pair_mem_prod.mpr ⟨inter_lam_mem_Psub hM hU hW hs, hy⟩⟩
  rw [hEq]

theorem UltCollapse.factorMap_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam μ : Ordinal.{u}} {Psub_μ U Psub_lam V : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hκsub : κ.toZFSet ⊆ V)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V) :
    ucW.factorMap ucU κ.toZFSet = κ.toZFSet := by
  let hzf := hM.isZFModel
  have htkW := ucW.val_traceKappa hM hW hVM hVtr hκsub
  have htkU := ucU.val_traceKappa hM hU hVM hVtr hκsub
  have hinter : ∀ s : ZFSet.{u}, (s ∩ lam.toZFSet) ∩ κ.toZFSet = s ∩ κ.toZFSet := fun s ↦
    ZFSet.ext fun z ↦ by
      simp only [ZFSet.mem_inter]
      exact ⟨fun ⟨⟨hs, _⟩, hk⟩ ↦ ⟨hs, hk⟩,
        fun ⟨hs, hk⟩ ↦ ⟨⟨hs, Ordinal.toZFSet_subset_toZFSet_iff.mpr hW.le_lam hk⟩, hk⟩⟩
  have hEq : liftFunc Psub_μ lam V (traceKappa Psub_lam κ) = traceKappa Psub_μ κ :=
    ZFSet.ext fun p ↦ by
      rw [mem_liftFunc_iff, mem_traceKappa_iff]
      constructor
      · rintro ⟨hpV, s, y, rfl, ht⟩
        obtain ⟨hpP, _, _, hEq', hdisj⟩ := mem_traceKappa_iff.mp ht
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq'
        rw [hinter s] at hdisj
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_prod.mp hpV).1,
          (ZFSet.pair_mem_prod.mp hpP).2⟩, s, y, rfl, hdisj⟩
      · rintro ⟨hpK, s, y, rfl, hdisj⟩
        obtain ⟨hsP, hyK⟩ := ZFSet.pair_mem_prod.mp hpK
        rw [← hinter s] at hdisj
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hκsub hyK⟩, s, y, rfl,
          mem_traceKappa_iff.mpr ⟨ZFSet.pair_mem_prod.mpr
            ⟨inter_lam_mem_Psub hzf hU hW hsP, hyK⟩, _, y, rfl, hdisj⟩⟩
  calc ucW.factorMap ucU κ.toZFSet
      = ucW.factorMap ucU (ucW.val (traceKappa Psub_lam κ)) := by rw [htkW]
    _ = ucU.val (liftFunc Psub_μ lam V (traceKappa Psub_lam κ)) :=
        ucW.factorMap_val hzf hU hW hVM ucU (traceKappa_mem_funcSpaceM hzf hW hκsub)
    _ = ucU.val (traceKappa Psub_μ κ) := by rw [hEq]
    _ = κ.toZFSet := htkU

theorem UltCollapse.factorMap_zfApp_jApp_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam μ : Ordinal.{u}} {Psub_μ U Psub_lam V B φ : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) V)
    (ucU : UltCollapse M Psub_μ U V)
    (hκV : κ.toZFSet ∈ V) (hBV : B ∈ V) (hφV : φ ∈ V)
    (hφFunc : ZFSet.IsFunc κ.toZFSet B φ) :
    ucW.factorMap ucU (ZFSet.zfApp (ucW.jApp φ) κ.toZFSet) =
      ZFSet.zfApp (ucU.jApp φ) κ.toZFSet := by
  let hzf := hM.isZFModel
  have hκsub : κ.toZFSet ⊆ V := fun _ hz ↦ hVtr _ hκV hz
  have hjWFunc := ucW.jApp_isFunc hM hW hVM hVtr hempV hκV hBV hφV hφFunc
  have hjUFunc := ucU.jApp_isFunc hM hU hVM hVtr hempV hκV hBV hφV hφFunc
  have hκMemW : κ.toZFSet ∈ ucW.jApp κ.toZFSet := ucW.kappa_mem_jApp_kappa hM hW hVM hVtr hκV
  have hκNW : κ.toZFSet ∈ ucW.N := ucW.hNtr _ (ucW.jApp_mem_N hκV) hκMemW
  have hpW : ZFSet.pair κ.toZFSet (ZFSet.zfApp (ucW.jApp φ) κ.toZFSet) ∈ ucW.jApp φ :=
    pair_zfApp_mem_of_isFunc hjWFunc hκMemW
  have hyNW : ZFSet.zfApp (ucW.jApp φ) κ.toZFSet ∈ ucW.N :=
    pfa_pairR_mem (setClass_isTransitiveClass ucW.hNtr) (ucW.hNtr _ (ucW.jApp_mem_N hφV) hpW)
  have hpairU : ZFSet.pair (ucW.factorMap ucU κ.toZFSet)
      (ucW.factorMap ucU (ZFSet.zfApp (ucW.jApp φ) κ.toZFSet)) ∈
      ucW.factorMap ucU (ucW.jApp φ) :=
    (ucW.factorMap_elementary_uniformDef hM hU hW hVM hempV ucU uDef_pairMem
      ![⟨κ.toZFSet, hκNW⟩, ⟨ZFSet.zfApp (ucW.jApp φ) κ.toZFSet, hyNW⟩,
        ⟨ucW.jApp φ, ucW.jApp_mem_N hφV⟩]).mp hpW
  rw [ucW.factorMap_kappa hM hU hW hVM hVtr hκsub ucU,
    ucW.factorMap_jApp hzf hU hW hVM ucU hφV] at hpairU
  exact (ZFSet.zfApp_eq_of_pair_mem hjUFunc.isZFPartialFunc hpairU).symm

/-- Every `x ∈ rankSlice M θ` with `M.modelCard (ZFSet.trcl {x}) ≤ lam` is fixed by the factor
map `k : ucW.N → ucU.N`. -/
theorem UltCollapse.factorMap_eq_self_of_trcl_card_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam μ θ : Ordinal.{u}} {Psub_μ U Psub_lam : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hW : M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam))
    (hθM : θ.toZFSet ∈ M) (hθpos : 0 < θ)
    (ucW : UltCollapse M Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) (rankSlice M θ))
    (ucU : UltCollapse M Psub_μ U (rankSlice M θ)) :
    ∀ x ∈ rankSlice M θ, M.modelCard (ZFSet.trcl {x}) ≤ lam →
      ucW.factorMap ucU x = x := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hVθM : rankSlice M θ ∈ M := hzf.pfa_rSlice_mem hθM
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ := empty_mem_rankSlice hzf hθpos
  have hfunc_sub : ∀ {P : ZFSet.{u}} {α : Ordinal.{u}}, α ≤ θ →
      funcSpaceM M P (rankSlice M α) ⊆ funcSpaceM M P (rankSlice M θ) := fun hle f hf ↦ by
    obtain ⟨hfF, hfM⟩ := mem_funcSpaceM_iff.mp hf
    exact mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
      obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfF.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hs, rankSlice_subset_of_le hle hy⟩, hfF.2⟩, hfM⟩
  intro x
  induction x using wellFounded_mem.induction with
  | h x ih =>
    intro hxθ hxCard
    obtain ⟨hxr, hxM⟩ := mem_rankSlice_iff.mp hxθ
    have hxrθ : x.rank < θ := ZFSet.mem_vonNeumann.mp hxr
    have htrclM : ZFSet.trcl {x} ∈ M := hzf.trcl_mem (hrud.singleton_mem hxM)
    have hxSub : x ⊆ ZFSet.trcl {x} := fun y hy ↦
      (ZFSet.isTransitive_trcl {x}) x (ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)) hy
    have hylam : ∀ y ∈ x, M.modelCard (ZFSet.trcl {y}) ≤ lam := fun y hy ↦
      (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem (htr.mem_of_mem hxM hy)))
        htrclM (ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl {x})
          (fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ hxSub hy))).trans hxCard
    have hxNW : x ∈ ucW.N := ucW.mem_N_of_trcl_card_le hM hW hθM hθpos hxθ hxCard
    by_cases hne : ∃ y₀, y₀ ∈ x
    · obtain ⟨e, heM, heFunc, heSurj⟩ :=
        exists_surjection_of_modelCard_le hM hxM hne hW.lam_card.1
          ((hM.modelCard_le_of_subset hxM htrclM hxSub).trans hxCard)
      have hVxM : rankSlice M x.rank ∈ M := hzf.pfa_rSlice_mem (hzf.pfa_rank_mem hxM)
      let FxW := funcSpaceM M Psub_lam (rankSlice M x.rank)
      have hFxWM : FxW ∈ M := hzf.funcSpaceM_mem hW.Psub_mem hVxM
      have hRdef : ModelDef M 2 fun xs ↦ (xs 1).val ∈ funcSpaceM M Psub_lam (rankSlice M θ) ∧
          ucW.val (xs 1).val = (xs 0).val :=
        (mDef_uc_val hzf hW.Psub_mem hW.U_mem hVθM ucW).relabel ![1, 0]
      have htot : ∀ y ∈ x, ∃ g ∈ FxW,
          g ∈ funcSpaceM M Psub_lam (rankSlice M θ) ∧ ucW.val g = y := fun y hyx ↦ by
        obtain ⟨g, hgF, hgVal⟩ :=
          ucW.exists_rep_of_trcl_card_le hM hW hθM hθpos y (hVθtr x hxθ hyx) (hylam y hyx)
        have hgFx : g ∈ FxW := by
          obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgF
          exact mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
            obtain ⟨s, hs, w, hw, rfl⟩ := ZFSet.mem_prod.mp (hgFunc.1 hp)
            exact ZFSet.pair_mem_prod.mpr
              ⟨hs, rankSlice_subset_of_le (Order.succ_le_of_lt (ZFSet.rank_lt_of_mem hyx)) hw⟩,
            hgFunc.2⟩, hgM⟩
        exact ⟨g, hgFx, hfunc_sub hxrθ.le hgFx, hgVal⟩
      obtain ⟨rep, hrepM, hrepFunc, hrepVal⟩ := hM.pfa_exists_choice hxM hFxWM hRdef htot
      let E := ZFSet.pfaCmp lam.toZFSet FxW e rep
      have hEM : E ∈ M := hzf.pfaComp_mem hW.lam_card.1 hFxWM heM hrepM
      have hEFunc : ZFSet.IsFunc lam.toZFSet FxW E := ZFSet.zfComp_isFunc heFunc hrepFunc
      obtain ⟨f, hfM, hfFunc, hfSpec⟩ := exists_diag_func hzf hW.Psub_mem hVxM hEM
        (fun s hs ↦ ((hW.mem_Psub_iff s).mp hs).2.1) hEFunc
      have hPsubV1 : powersetM M (rankSlice M x.rank) ⊆ rankSlice M (x.rank + 1) := fun Y hY ↦ by
        obtain ⟨hYsub, hYM⟩ := mem_powersetM_iff.mp hY
        have hYrk : Y.rank ≤ x.rank :=
          ZFSet.subset_vonNeumann.mp fun w hw ↦ (mem_rankSlice_iff.mp (hYsub hw)).1
        exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le hYrk), hYM⟩
      have hfFθ : f ∈ funcSpaceM M Psub_lam (rankSlice M θ) :=
        mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
          obtain ⟨s, hs, Y, hY, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hp)
          exact ZFSet.pair_mem_prod.mpr
            ⟨hs, rankSlice_subset_of_le (Order.succ_le_of_lt hxrθ) (hPsubV1 hY)⟩, hfFunc.2⟩, hfM⟩
      have hfValW : ucW.val f = x := by
        refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨g, hgF, rfl⟩ :=
            ucW.exists_rep (ucW.hNtr _ (ucW.val_mem_N hzf hW.Psub_mem hW.U_mem hVθM hfFθ) hz)
          obtain ⟨β, hβlam, hEqW⟩ := exists_index_of_diag_mem hM hW hEM hfM
            (mem_funcSpaceM_iff.mp hgF).2 hEFunc hfFunc hfSpec
            ((ucW.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hW)
              hVθM hgF hfFθ).mp hz)
          have hβMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam
          have hvalEq :=
            (ucW.val_eq_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hW) hVθM hgF
              (hfunc_sub hxrθ.le (zfApp_mem_of_isFunc hEFunc hβMem))).mpr hEqW
          obtain ⟨_, _, y, hβy, hyE⟩ :=
            ZFSet.pair_mem_zfComp_iff.mp (pair_zfApp_mem_of_isFunc hEFunc hβMem)
          have hyx : y ∈ x := (ZFSet.pair_mem_prod.mp (heFunc.1 hβy)).2
          exact (hvalEq.trans (hrepVal y hyx _ hyE).2) ▸ hyx
        · obtain ⟨β, hβlam, hβz⟩ := heSurj z hz
          have hβMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam
          obtain ⟨g, hzg, _⟩ := hrepFunc.2 z hz
          have hβg : ZFSet.pair β.toZFSet g ∈ E :=
            ZFSet.pair_mem_zfComp_iff.mpr
              ⟨hβMem, (ZFSet.pair_mem_prod.mp (hrepFunc.1 hzg)).2, z, hβz, hzg⟩
          have hgEq : g = ZFSet.zfApp E β.toZFSet :=
            (ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hβg).symm
          have hgFθ := (hrepVal z hz g hzg).1
          rw [← (hrepVal z hz g hzg).2]
          refine (ucW.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hW)
            hVθM hgFθ hfFθ).mpr <|
            hW.upward _ (hW.fine β hβlam) _
              (ultMemSet_mem hzf hW.Psub_mem (mem_funcSpaceM_iff.mp hgFθ).2 hfM)
              (fun s hs ↦ ?_) ZFSet.sep_subset
          obtain ⟨hsP, hβs⟩ := ZFSet.mem_sep.mp hs
          exact mem_ultMemSet_iff.mpr ⟨hsP, ZFSet.zfApp g s, ZFSet.zfApp f s,
            pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hgFθ).1 hsP,
            pair_zfApp_mem_of_isFunc hfFunc hsP,
            (hfSpec s hsP _).mpr ⟨β.toZFSet, hβs, hgEq ▸ rfl⟩⟩
      -- Prove `k x = x`: `x ⊆ k x` by `factorMap_mem_iff` + IH, and `k x ⊆ x` by Fodor on `P_κ(μ)`.
      refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rw [← hfValW, ucW.factorMap_val hzf hU hW hVθM ucU hfFθ] at hz
        have hlfF := liftFunc_mem_funcSpaceM hzf hU hW hVθM hfFθ
        obtain ⟨g, hgF, rfl⟩ :=
          ucU.exists_rep (ucU.hNtr _ (ucU.val_mem_N hzf hU.Psub_mem hU.U_mem hVθM hlfF) hz)
        have hmemU :=
          (ucU.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU)
            hVθM hgF hlfF).mp hz
        let A := ultMemSet Psub_μ g (liftFunc Psub_μ lam (rankSlice M θ) f)
        have hAM : A ∈ M := ultMemSet_mem hzf hU.Psub_mem (mem_funcSpaceM_iff.mp hgF).2
          (mem_funcSpaceM_iff.mp hlfF).2
        have h0μ : (∅ : ZFSet.{u}) ∈ μ.toZFSet := Ordinal.toZFSet_zero ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr
            ((Ordinal.omega0_pos.trans hU.omega0_lt).trans_le hU.le_lam)
        let Rk : ZFSet.{u} → ZFSet.{u} → Prop := fun s β ↦
          (s ∈ A ∧ β ∈ s ∧ β ∈ lam.toZFSet ∧ ∃ y h,
            ZFSet.pair s y ∈ g ∧ ZFSet.pair β h ∈ E ∧ ZFSet.pair (s ∩ lam.toZFSet) y ∈ h) ∨
          (s ∉ A ∧ β = ∅)
        have hRkdef : ModelDef M 2 fun xs ↦ Rk (xs 0).val (xs 1).val :=
          ModelDef.congr (fun xs ↦ by
            simp only [Rk, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Subtype.ext_iff]
            refine or_congr_left (and_congr_right fun _ ↦ and_congr_right fun _ ↦
              and_congr_right fun _ ↦ ?_)
            constructor
            · rintro ⟨y, h, hsy, hβh, hty⟩
              exact ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (mem_funcSpaceM_iff.mp hgF).2 hsy)⟩,
                ⟨h, pfa_pairR_mem htr (htr.mem_of_mem hEM hβh)⟩, hsy, hβh,
                ⟨(xs 0).val ∩ lam.toZFSet, hrud.inter_mem (xs 0).property hW.lam_card.1⟩, rfl, hty⟩
            · rintro ⟨y, h, hsy, hβh, t, ht, hty⟩; exact ⟨y.val, h.val, hsy, hβh, ht ▸ hty⟩) <|
            ((ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <| (ModelDef.of_mem 1 0).and <|
              (ModelDef.of_mem_const 1 ⟨lam.toZFSet, hW.lam_card.1⟩).and <|
              ModelDef.ex <| ModelDef.ex <|
                (mDef_pairMem_const htr ⟨g, (mem_funcSpaceM_iff.mp hgF).2⟩ 2 1).and <|
                (mDef_pairMem_const htr ⟨E, hEM⟩ 3 0).and <|
                ModelDef.ex <|
                  ((((uDef_isInter.toModelDef htr).relabel ![1, 0, 2]).fix
                    ⟨lam.toZFSet, hW.lam_card.1⟩).relabel ![3, 0]).and
                  ((uDef_pairMem.toModelDef htr).relabel ![0, 2, 1])).or <|
            ((ModelDef.of_mem_const 0 ⟨A, hAM⟩).not.and (ModelDef.of_const_eq 1 ⟨∅, hrud.1⟩))
        have htotk : ∀ s ∈ Psub_μ, ∃ β ∈ μ.toZFSet, Rk s β := fun s hsP ↦ by
          by_cases hsA : s ∈ A
          · obtain ⟨_, y, u, hsy, hsu, hyu⟩ := mem_ultMemSet_iff.mp hsA
            have huEq : u = ZFSet.zfApp f (s ∩ lam.toZFSet) := by
              rw [← liftFunc_zfApp hzf hU hW hVθM hfFθ hsP]
              exact (ZFSet.zfApp_eq_of_pair_mem (mem_funcSpaceM_iff.mp hlfF).1.isZFPartialFunc
                hsu).symm
            have hts := inter_lam_mem_Psub hzf hU hW hsP
            obtain ⟨β, hβt, hyEq⟩ := (hfSpec (s ∩ lam.toZFSet) hts y).mp (huEq ▸ hyu)
            obtain ⟨hβs, hβlam⟩ := ZFSet.mem_inter.mp hβt
            have hβμ : β ∈ μ.toZFSet := ((hU.mem_Psub_iff s).mp hsP).2.1 hβs
            have hEβF := zfApp_mem_of_isFunc hEFunc hβlam
            exact ⟨β, hβμ, .inl ⟨hsA, hβs, hβlam, y, ZFSet.zfApp E β, hsy,
              pair_zfApp_mem_of_isFunc hEFunc hβlam,
              hyEq ▸ pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hEβF).1 hts⟩⟩
          · exact ⟨∅, h0μ, .inr ⟨hsA, rfl⟩⟩
        obtain ⟨ch, hchM, hchFunc, hchR⟩ :=
          hM.pfa_exists_choice hU.Psub_mem hU.lam_card.1 hRkdef htotk
        have hreg : Psub_μ.sep (fun s ↦ ∃ β, ZFSet.pair s β ∈ ch ∧ β ∈ s) ∈ U := by
          have hregM : Psub_μ.sep (fun s ↦ ∃ β, ZFSet.pair s β ∈ ch ∧ β ∈ s) ∈ M :=
            (ModelDef.congr (fun xs ↦ by
              simp only [Matrix.cons_val_zero, Matrix.cons_val]
              exact ⟨fun ⟨β, hβ, hβs⟩ ↦ ⟨⟨β, htr.mem_of_mem (xs 0).property hβs⟩, hβ, hβs⟩,
                fun ⟨β, hβ, hβs⟩ ↦ ⟨β.val, hβ, hβs⟩⟩) <|
              ModelDef.ex <| (mDef_pairMem_const htr ⟨ch, hchM⟩ 1 0).and
                (ModelDef.of_mem 0 1)).sep_mem htr hzf.satisfiesComprehension hU.Psub_mem
          refine hU.upward A hmemU _ hregM (fun s hsA ↦ ?_) ZFSet.sep_subset
          have hsP : s ∈ Psub_μ := (mem_ultMemSet_iff.mp hsA).1
          obtain ⟨β, hsβ, _⟩ := hchFunc.2 s hsP
          rcases hchR s hsP β hsβ with ⟨_, hβs, _⟩ | ⟨hn, _⟩
          · exact ZFSet.mem_sep.mpr ⟨hsP, β, hsβ, hβs⟩
          · exact (hn hsA).elim
        obtain ⟨β, _, hβU⟩ := hU.fodor hzf hchM hchFunc hreg
        have hInt := hU.inter_mem hzf hmemU hβU
        obtain ⟨s₀, hs₀⟩ := hU.nonempty_of_mem hInt
        have hβlam : β.toZFSet ∈ lam.toZFSet := by
          obtain ⟨hs₀A, hs₀β⟩ := ZFSet.mem_inter.mp hs₀
          obtain ⟨hs₀P, hsch⟩ := ZFSet.mem_sep.mp hs₀β
          rcases hchR s₀ hs₀P β.toZFSet hsch with ⟨_, _, hbl, _⟩ | ⟨hn, _⟩
          · exact hbl
          · exact (hn hs₀A).elim
        have hEβFθ : ZFSet.zfApp E β.toZFSet ∈ funcSpaceM M Psub_lam (rankSlice M θ) :=
          hfunc_sub hxrθ.le (zfApp_mem_of_isFunc hEFunc hβlam)
        have hLEβF := liftFunc_mem_funcSpaceM hzf hU hW hVθM hEβFθ
        have hEqU : ultEqSet Psub_μ g
            (liftFunc Psub_μ lam (rankSlice M θ) (ZFSet.zfApp E β.toZFSet)) ∈ U :=
          hU.upward _ hInt _ (ultEqSet_mem hzf hU.Psub_mem (mem_funcSpaceM_iff.mp hgF).2
            (mem_funcSpaceM_iff.mp hLEβF).2) (fun s hs ↦ by
            obtain ⟨hsA, hsβ⟩ := ZFSet.mem_inter.mp hs
            obtain ⟨hsP, hsch⟩ := ZFSet.mem_sep.mp hsβ
            rcases hchR s hsP β.toZFSet hsch with ⟨_, _, _, y, k, hsy, hβk, hty⟩ | ⟨hn, _⟩
            · have hkEq : k = ZFSet.zfApp E β.toZFSet :=
                (ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hβk).symm
              have hyθ : y ∈ rankSlice M θ :=
                (ZFSet.pair_mem_prod.mp ((mem_funcSpaceM_iff.mp hgF).1.1 hsy)).2
              exact mem_ultEqSet_iff.mpr ⟨hsP, y, hsy,
                mem_liftFunc_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hyθ⟩, s, y, rfl, hkEq ▸ hty⟩⟩
            · exact (hn hsA).elim) ZFSet.sep_subset
        have hvalU : ucU.val g = ucW.factorMap ucU (ucW.val (ZFSet.zfApp E β.toZFSet)) := by
          rw [ucW.factorMap_val hzf hU hW hVθM ucU hEβFθ]
          exact (ucU.val_eq_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU)
            hVθM hgF hLEβF).mpr hEqU
        obtain ⟨_, _, y, hβy, hyE⟩ :=
          ZFSet.pair_mem_zfComp_iff.mp (pair_zfApp_mem_of_isFunc hEFunc hβlam)
        have hyx : y ∈ x := (ZFSet.pair_mem_prod.mp (heFunc.1 hβy)).2
        have hvalY : ucW.val (ZFSet.zfApp E β.toZFSet) = y := (hrepVal y hyx _ hyE).2
        rw [hvalU, hvalY, ih y hyx (hVθtr x hxθ hyx) (hylam y hyx)]
        exact hyx
      · have hzNW : z ∈ ucW.N := ucW.hNtr x hxNW hz
        rw [← ih z hz (hVθtr x hxθ hz) (hylam z hz)]
        exact (ucW.factorMap_mem_iff hM hU hW hVθM hempθ ucU hzNW hxNW).mpr hz
    · have hx0 : x = ∅ := ZFSet.ext fun z ↦
        ⟨fun hz ↦ (hne ⟨z, hz⟩).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
      subst hx0
      have h0FixW : ucW.jApp ∅ = ∅ := ucW.jApp_empty hM hW hVθM hVθtr hempθ
      have h0FixU : ucU.jApp ∅ = ∅ := ucU.jApp_empty hM hU hVθM hVθtr hempθ
      calc ucW.factorMap ucU ∅
          = ucW.factorMap ucU (ucW.jApp ∅) := by rw [h0FixW]
        _ = ucU.jApp ∅ := ucW.factorMap_jApp hzf hU hW hVθM ucU hempθ
        _ = ∅ := h0FixU

end PaperLib.SetTheory

end FactorMap
