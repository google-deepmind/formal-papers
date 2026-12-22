module

public import PaperLib.SetTheory.IteratedProperForcing.PfaModelCards

/-!
# Cardinal Arithmetic and Uniform Definability of Cardinals in `M`

Cardinal arithmetic and first-order definability (under standard Lean axioms) of cardinal notions
inside a
transitive model `M` (`M.IsZFCModel`), building on `ModelCardinals`:

1. **Choice Functions and Cardinal Arithmetic**:
   - `ZFClass.IsZFCModel.pfa_exists_choice`: definable choice functions `f : A → B` in `M`.
   - `ZFClass.IsZFCModel.modelCard_prod_le`, `ZFClass.IsZFCModel.modelCard_union_le`,
     `ZFClass.IsZFCModel.modelCard_sUnion_le`,
     `ZFClass.IsZFCModel.modelCard_funcSpaceM_le_powersetM`,
     `ZFClass.IsZFCModel.modelCard_powersetM_le_of_le`.
   - `ZFClass.IsZFCModel.pfa_isReg_ordSucc` and
     `ZFClass.IsZFCModel.pfa_isReg_omegaOne`.
   - `ZFClass.IsZFCModel.pfa_countable_sUnion`: countable unions of countable sets are countable.
   - `ZFClass.IsZFModel.exists_rankSlice_func` and `ZFClass.IsZFModel.exists_rank_func`.
2. **Uniform First-Order Definability of Cardinals**:
   - `ZFClass.IsModelCardinalSet`, `ZFClass.IsModelRegularCardinalSet`,
     `ZFClass.uDef_isModelCardinalSet`, `ZFClass.uDef_isModelCountable`,
     `ZFClass.uDef_isModelOmegaOne`, `ZFClass.uDef_isModelRegularCardinalSet`.

## Main declarations

- `ZFClass.IsZFCModel.pfa_exists_choice`, `ZFClass.IsZFCModel.modelCard_prod_le`,
  `ZFClass.IsZFCModel.modelCard_union_le`, `ZFClass.IsZFCModel.modelCard_sUnion_le`,
  `ZFClass.IsZFCModel.pfa_isReg_ordSucc`,
  `ZFClass.IsZFCModel.pfa_isReg_omegaOne`,
  `ZFClass.IsModelCardinalSet`, `ZFClass.IsModelRegularCardinalSet`,
  `ZFClass.uDef_isModelCardinalSet`, `ZFClass.uDef_isModelCountable`,
  `ZFClass.uDef_isModelOmegaOne`, `ZFClass.uDef_isModelRegularCardinalSet`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder

namespace ZFClass

/-! ### 1. Definable Choice Functions and Cardinal Arithmetic in `M` -/

section CardArith

/-- **Definable Choice in `M`**: if `A, B ∈ M` and `R` is an `M`-definable binary relation such
that every `a ∈ A` relates to some `b ∈ B`, then `M` contains a function `f : A → B` selecting
a witness `R a (f a)` for every `a ∈ A`. -/
theorem IsZFCModel.pfa_exists_choice {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ModelDef M 2 (fun xs ↦ R (xs 0).val (xs 1).val))
    (htot : ∀ a ∈ A, ∃ b ∈ B, R a b) :
    ∃ f ∈ M, ZFSet.IsFunc A B f ∧ ∀ a ∈ A, ∀ b, ZFSet.pair a b ∈ f → R a b := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hdefS : ModelDef M 2 (fun xs ↦
      ∀ z : M, z.val ∈ (xs 1).val ↔ z.val ∈ B ∧ R (xs 0).val z.val) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ModelDef.all ((ModelDef.of_mem 0 2).iff
        ((ModelDef.of_mem_const 0 ⟨B, hBM⟩).and (hR.relabel ![1, 0])))
  have hSmem : ∀ a : M, B.sep (fun b ↦ R a.val b) ∈ M := fun a ↦
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one])
      (hR.fix a)).sep_mem htr hzf.satisfiesComprehension hBM
  have huniq : ∀ a : M, a.val ∈ A →
      ∃! s : M, ∀ z : M, z.val ∈ s.val ↔ z.val ∈ B ∧ R a.val z.val := fun a _ ↦ by
    refine ⟨⟨B.sep (fun b ↦ R a.val b), hSmem a⟩, fun z ↦ ZFSet.mem_sep, fun s hs ↦ Subtype.ext ?_⟩
    ext z
    rw [ZFSet.mem_sep]
    exact ⟨fun hzs ↦ (hs ⟨z, htr.mem_of_mem s.property hzs⟩).mp hzs,
      fun ⟨hzB, hRz⟩ ↦ (hs ⟨z, htr.mem_of_mem hBM hzB⟩).mpr ⟨hzB, hRz⟩⟩
  obtain ⟨G, hGM, hG⟩ := hdefS.replacement hzf.satisfiesReplacement hAM huniq
  have hnoEmpty : (∅ : ZFSet.{u}) ∉ G := by
    intro h0
    obtain ⟨_, a, haA, hS⟩ := (hG ∅).mp h0
    obtain ⟨b, hbB, hRab⟩ := htot a.val haA
    exact ZFSet.notMem_empty b ((hS ⟨b, htr.mem_of_mem hBM hbB⟩).mpr ⟨hbB, hRab⟩)
  obtain ⟨c, hcM, hcFunc, hcMem⟩ := hM.satisfiesChoice G hGM hnoEmpty
  let f := (A.prod B).sep fun p ↦
    ∃ a b s : M, p = ZFSet.pair a.val b.val ∧
      (∀ z : M, z.val ∈ s.val ↔ z.val ∈ B ∧ R a.val z.val) ∧ ZFSet.pair s.val b.val ∈ c
  have hfM : f ∈ M := by
    have hbody : ModelDef M 4 (fun xs ↦
        (xs 3).val = ZFSet.pair (xs 2).val (xs 1).val ∧
        (∀ z : M, z.val ∈ (xs 0).val ↔ z.val ∈ B ∧ R (xs 2).val z.val) ∧
        ZFSet.pair (xs 0).val (xs 1).val ∈ c) :=
      ((uDef_isPair.toModelDef htr).relabel ![2, 1, 3]).and <|
      (hdefS.relabel ![2, 0]).and (mDef_pairMem_const htr ⟨c, hcM⟩ 0 1)
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex hbody))).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hAM hBM)
  have hpairF : ∀ a b, ZFSet.pair a b ∈ f ↔
      a ∈ A ∧ b ∈ B ∧ ZFSet.pair (B.sep (fun z ↦ R a z)) b ∈ c := fun a b ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨ha, hb⟩, a', b', s, hp, hS, hsc⟩
      obtain ⟨haEq, hbEq⟩ := ZFSet.pair_injective hp
      have hsEq : s.val = B.sep (fun z ↦ R a z) := ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_sep]
        exact ⟨fun hzs ↦ haEq ▸ (hS ⟨z, htr.mem_of_mem s.property hzs⟩).mp hzs,
          fun ⟨hzB, hRz⟩ ↦ (hS ⟨z, htr.mem_of_mem hBM hzB⟩).mpr ⟨hzB, haEq.symm ▸ hRz⟩⟩
      exact ⟨ha, hb, hsEq ▸ hbEq ▸ hsc⟩
    · rintro ⟨ha, hb, hsc⟩
      have haM : a ∈ M := htr.mem_of_mem hAM ha
      exact ⟨⟨ha, hb⟩, ⟨a, haM⟩, ⟨b, htr.mem_of_mem hBM hb⟩, ⟨_, hSmem ⟨a, haM⟩⟩,
        rfl, fun z ↦ ZFSet.mem_sep, hsc⟩
  refine ⟨f, hfM, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a ha b hab ↦ ?_⟩
  · have haM : a ∈ M := htr.mem_of_mem hAM ha
    have hSG : B.sep (fun z ↦ R a z) ∈ G := (hG _).mpr
      ⟨hSmem ⟨a, haM⟩, ⟨a, haM⟩, ha, fun z ↦ ZFSet.mem_sep⟩
    obtain ⟨b, hcb, huniqC⟩ := hcFunc.2 _ hSG
    have hbS : b ∈ B.sep (fun z ↦ R a z) := hcMem _ hSG b hcb
    exact ⟨b, (hpairF a b).mpr ⟨ha, (ZFSet.mem_sep.mp hbS).1, hcb⟩,
      fun b' hb' ↦ huniqC b' ((hpairF a b').mp hb').2.2⟩
  · have haM : a ∈ M := htr.mem_of_mem hAM ha
    have hSG : B.sep (fun z ↦ R a z) ∈ G := (hG _).mpr
      ⟨hSmem ⟨a, haM⟩, ⟨a, haM⟩, ha, fun z ↦ ZFSet.mem_sep⟩
    exact (ZFSet.mem_sep.mp (hcMem _ hSG b ((hpairF a b).mp hab).2.2)).2

/-- If `a, b ∈ M` have `M`-cardinalities `≤ κ` for an infinite `M`-cardinal `κ`, then
`M.modelCard (a.prod b) ≤ κ`. -/
theorem IsZFCModel.modelCard_prod_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {a b : ZFSet.{u}} (haM : a ∈ M) (hbM : b ∈ M) {κ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ)
    (ha : M.modelCard a ≤ κ) (hb : M.modelCard b ≤ κ) :
    M.modelCard (a.prod b) ≤ κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hfa := (hM.modelCard_le_iff_exists_injection haM hκ.1).mp
    (by simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] using ha)
  have hfb := (hM.modelCard_le_iff_exists_injection hbM hκ.1).mp
    (by simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] using hb)
  obtain ⟨fa, hfaM, hfaInj⟩ := hfa
  obtain ⟨fb, hfbM, hfbInj⟩ := hfb
  obtain ⟨hp, hpM, hpInj⟩ := hzf.pfa_exists_inj_prod hω hκ
  let g := ((a.prod b).prod (κ.toZFSet.prod κ.toZFSet)).sep fun p ↦
    ∃ u v x y : M, p = ZFSet.pair (ZFSet.pair u.val v.val) (ZFSet.pair x.val y.val) ∧
      ZFSet.pair u.val x.val ∈ fa ∧ ZFSet.pair v.val y.val ∈ fb
  have hgM : g ∈ M := by
    have hbody : ModelDef M 7 (fun xs ↦
        (xs 6).val = ZFSet.pair (xs 1).val (xs 0).val ∧
        (xs 1).val = ZFSet.pair (xs 5).val (xs 4).val ∧
        (xs 0).val = ZFSet.pair (xs 3).val (xs 2).val ∧
        ZFSet.pair (xs 5).val (xs 3).val ∈ fa ∧ ZFSet.pair (xs 4).val (xs 2).val ∈ fb) :=
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 6]).and <|
      ((uDef_isPair.toModelDef htr).relabel ![5, 4, 1]).and <|
      ((uDef_isPair.toModelDef htr).relabel ![3, 2, 0]).and <|
      (mDef_pairMem_const htr ⟨fa, hfaM⟩ 5 3).and (mDef_pairMem_const htr ⟨fb, hfbM⟩ 4 2)
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨u, v, x, y, hpEq, h1, h2⟩
        exact ⟨u, v, x, y, ⟨_, hrud.pair_mem u.property v.property⟩, ⟨_, hrud.pair_mem x.property
            y.property⟩,
          hpEq, rfl, rfl, h1, h2⟩
      · rintro ⟨u, v, x, y, p1, p2, hpEq, hp1, hp2, h1, h2⟩
        exact ⟨u, v, x, y, by rw [hpEq, hp1, hp2], h1, h2⟩) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex
        (ModelDef.ex (ModelDef.ex hbody)))))).sep_mem
      htr hzf.satisfiesComprehension
      (hrud.prod_mem (hrud.prod_mem haM hbM) (hrud.prod_mem hκ.1 hκ.1))
  have hgInj : ZFSet.IsZFInjection (a.prod b) (κ.toZFSet.prod κ.toZFSet) g := by
    refine ⟨⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩, fun z₁ _ z₂ _ w h1 h2 ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp hz
      obtain ⟨x, hux, hxu⟩ := hfaInj.1.2 u hu
      obtain ⟨y, hvy, hyu⟩ := hfbInj.1.2 v hv
      have hx : x ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hfaInj.1.1 hux)).2
      have hy : y ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hfbInj.1.1 hvy)).2
      refine ⟨ZFSet.pair x y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hz, ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩⟩, ⟨u, htr.mem_of_mem haM hu⟩,
        ⟨v, htr.mem_of_mem hbM hv⟩, ⟨x, htr.mem_of_mem hκ.1 hx⟩,
        ⟨y, htr.mem_of_mem hκ.1 hy⟩, rfl, hux, hvy⟩, fun w' hw' ↦ ?_⟩
      obtain ⟨_, u', v', x', y', hpEq, h1, h2⟩ := ZFSet.mem_sep.mp hw'
      obtain ⟨hL, hR⟩ := ZFSet.pair_injective hpEq
      obtain ⟨huEq, hvEq⟩ := ZFSet.pair_injective hL
      rw [← huEq] at h1; rw [← hvEq] at h2
      rw [hR, hxu x'.val h1, hyu y'.val h2]
    · obtain ⟨_, u₁, v₁, x₁, y₁, hp1, h1a, h1b⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, u₂, v₂, x₂, y₂, hp2, h2a, h2b⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨hz1, hw1⟩ := ZFSet.pair_injective hp1
      obtain ⟨hz2, hw2⟩ := ZFSet.pair_injective hp2
      obtain ⟨hxEq, hyEq⟩ := ZFSet.pair_injective (hw1.symm.trans hw2)
      rw [← hxEq] at h2a; rw [← hyEq] at h2b
      rw [hz1, hz2,
          hfaInj.2 _ (ZFSet.pair_mem_prod.mp (hfaInj.1.1 h1a)).1 _
            (ZFSet.pair_mem_prod.mp (hfaInj.1.1 h2a)).1 _ h1a h2a,
          hfbInj.2 _ (ZFSet.pair_mem_prod.mp (hfbInj.1.1 h1b)).1 _
            (ZFSet.pair_mem_prod.mp (hfbInj.1.1 h2b)).1 _ h1b h2b]
  have hcomp := ZFSet.pfaCmp_isZFInj hgInj hpInj
  have hle := (hM.modelCard_le_iff_exists_injection (hrud.prod_mem haM hbM) hκ.1).mpr
    ⟨_, hzf.pfaComp_mem (hrud.prod_mem haM hbM) hκ.1 hgM hpM, hcomp⟩
  simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] using hle

/-- If `a, b ∈ M` have `M`-cardinalities `≤ κ` for an infinite `M`-cardinal `κ`, then
`M.modelCard (a ∪ b) ≤ κ`. -/
theorem IsZFCModel.modelCard_union_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {a b : ZFSet.{u}} (haM : a ∈ M) (hbM : b ∈ M) {κ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ)
    (ha : M.modelCard a ≤ κ) (hb : M.modelCard b ≤ κ) :
    M.modelCard (a ∪ b) ≤ κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have h2κ : (2 : Ordinal.{u}) ≤ κ :=
    ((Ordinal.natCast_lt_omega0 2).le).trans hω
  have h0M : (0 : Ordinal.{u}).toZFSet ∈ M :=
    hzf.ord_mem_of_lt (Ordinal.omega0_pos.trans_le hω) hκ.1
  have h1M : (1 : Ordinal.{u}).toZFSet ∈ M :=
    hzf.ord_mem_of_lt (by simpa using (Ordinal.natCast_lt_omega0 1).trans_le hω) hκ.1
  have h0ne1 : (0 : Ordinal.{u}).toZFSet ≠ (1 : Ordinal.{u}).toZFSet := fun h ↦ by
    have := Ordinal.toZFSet_injective h; norm_num at this
  obtain ⟨fa, hfaM, hfaInj⟩ := (hM.modelCard_le_iff_exists_injection haM hκ.1).mp
    (by simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] using ha)
  obtain ⟨fb, hfbM, hfbInj⟩ := (hM.modelCard_le_iff_exists_injection hbM hκ.1).mp
    (by simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] using hb)
  let two := ({(0 : Ordinal.{u}).toZFSet, (1 : Ordinal.{u}).toZFSet} : ZFSet.{u})
  have htwoM : two ∈ M := hrud.insert_mem h0M (hrud.singleton_mem h1M)
  have htwoCard : M.modelCard two ≤ κ := by
    have hsub : two ⊆ κ.toZFSet := fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hω)
      · rw [ZFSet.mem_singleton.mp hz']
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (by simpa using (Ordinal.natCast_lt_omega0 1).trans_le hω)
    simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] using
      hM.modelCard_le_of_subset htwoM hκ.1 hsub
  let g := ((a ∪ b).prod (two.prod κ.toZFSet)).sep fun p ↦
    ∃ x y : M,
      (p = ZFSet.pair x.val (ZFSet.pair (0 : Ordinal.{u}).toZFSet y.val) ∧
        x.val ∈ a ∧ ZFSet.pair x.val y.val ∈ fa) ∨
      (p = ZFSet.pair x.val (ZFSet.pair (1 : Ordinal.{u}).toZFSet y.val) ∧
        x.val ∉ a ∧ x.val ∈ b ∧ ZFSet.pair x.val y.val ∈ fb)
  have hgM : g ∈ M := by
    have hbody : ModelDef M 5 (fun xs ↦
        (xs 4).val = ZFSet.pair (xs 3).val (xs 1).val ∧
        (xs 1).val = ZFSet.pair (xs 0).val (xs 2).val ∧
        (((xs 0).val = (0 : Ordinal.{u}).toZFSet ∧ (xs 3).val ∈ a ∧
            ZFSet.pair (xs 3).val (xs 2).val ∈ fa) ∨
         ((xs 0).val = (1 : Ordinal.{u}).toZFSet ∧ (xs 3).val ∉ a ∧ (xs 3).val ∈ b ∧
            ZFSet.pair (xs 3).val (xs 2).val ∈ fb))) :=
      ModelDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
      ((uDef_isPair.toModelDef htr).relabel ![3, 1, 4]).and <|
      ((uDef_isPair.toModelDef htr).relabel ![0, 2, 1]).and <|
      (((ModelDef.of_const_eq 0 ⟨_, h0M⟩).and
          ((ModelDef.of_mem_const 3 ⟨a, haM⟩).and (mDef_pairMem_const htr ⟨fa, hfaM⟩ 3 2))).or
        ((ModelDef.of_const_eq 0 ⟨_, h1M⟩).and
          ((ModelDef.of_mem_const 3 ⟨a, haM⟩).not.and
            ((ModelDef.of_mem_const 3 ⟨b, hbM⟩).and (mDef_pairMem_const htr ⟨fb, hfbM⟩ 3 2)))))
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨x, y, ⟨hp, hxa, hxy⟩ | ⟨hp, hxna, hxb, hxy⟩⟩
        · exact ⟨x, y, ⟨_, hrud.pair_mem h0M y.property⟩, ⟨_, h0M⟩, hp, rfl, .inl ⟨rfl, hxa, hxy⟩⟩
        · exact ⟨x, y, ⟨_, hrud.pair_mem h1M y.property⟩, ⟨_, h1M⟩, hp, rfl, .inr ⟨rfl, hxna, hxb,
            hxy⟩⟩
      · rintro ⟨x, y, q, t, hp, hq, ⟨ht, hxa, hxy⟩ | ⟨ht, hxna, hxb, hxy⟩⟩
        · exact ⟨x, y, .inl ⟨by rw [hp, hq, ht], hxa, hxy⟩⟩
        · exact ⟨x, y, .inr ⟨by rw [hp, hq, ht], hxna, hxb, hxy⟩⟩) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex hbody)))).sep_mem
      htr hzf.satisfiesComprehension
      (hrud.prod_mem (hrud.union_mem haM hbM) (hrud.prod_mem htwoM hκ.1))
  have hgInj : ZFSet.IsZFInjection (a ∪ b) (two.prod κ.toZFSet) g := by
    refine ⟨⟨ZFSet.sep_subset, fun x hx ↦ ?_⟩, fun x₁ _ x₂ _ w h1 h2 ↦ ?_⟩
    · by_cases hxa : x ∈ a
      · obtain ⟨y, hxy, hyu⟩ := hfaInj.1.2 x hxa
        have hy : y ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hfaInj.1.1 hxy)).2
        refine ⟨ZFSet.pair (0 : Ordinal.{u}).toZFSet y, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hx, ZFSet.pair_mem_prod.mpr
            ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), hy⟩⟩,
           ⟨x, htr.mem_of_mem haM hxa⟩, ⟨y, htr.mem_of_mem hκ.1 hy⟩,
           .inl ⟨rfl, hxa, hxy⟩⟩, fun w' hw' ↦ ?_⟩
        obtain ⟨_, x', y', ⟨hp, _, hxy'⟩ | ⟨_, hxna, _, _⟩⟩ := ZFSet.mem_sep.mp hw'
        · obtain ⟨hxEq, hwEq⟩ := ZFSet.pair_injective hp
          rw [← hxEq] at hxy'
          rw [hwEq, hyu y'.val hxy']
        · obtain ⟨hxEq, _⟩ := ZFSet.pair_injective (by assumption : _)
          exact (hxna (hxEq ▸ hxa)).elim
      · have hxb : x ∈ b := (ZFSet.mem_union.mp hx).resolve_left hxa
        obtain ⟨y, hxy, hyu⟩ := hfbInj.1.2 x hxb
        have hy : y ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hfbInj.1.1 hxy)).2
        refine ⟨ZFSet.pair (1 : Ordinal.{u}).toZFSet y, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hx, ZFSet.pair_mem_prod.mpr
            ⟨ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)), hy⟩⟩,
           ⟨x, htr.mem_of_mem hbM hxb⟩, ⟨y, htr.mem_of_mem hκ.1 hy⟩,
           .inr ⟨rfl, hxa, hxb, hxy⟩⟩, fun w' hw' ↦ ?_⟩
        obtain ⟨_, x', y', ⟨hp, hxa', _⟩ | ⟨hp, _, _, hxy'⟩⟩ := ZFSet.mem_sep.mp hw'
        · obtain ⟨hxEq, _⟩ := ZFSet.pair_injective hp
          exact (hxa (hxEq.symm ▸ hxa')).elim
        · obtain ⟨hxEq, hwEq⟩ := ZFSet.pair_injective hp
          rw [← hxEq] at hxy'
          rw [hwEq, hyu y'.val hxy']
    · obtain ⟨_, x₁', y₁', ⟨hp1, h1a, h1f⟩ | ⟨hp1, _, h1b, h1f⟩⟩ := ZFSet.mem_sep.mp h1 <;>
      obtain ⟨_, x₂', y₂', ⟨hp2, h2a, h2f⟩ | ⟨hp2, _, h2b, h2f⟩⟩ := ZFSet.mem_sep.mp h2
      · obtain ⟨hx1, hw1⟩ := ZFSet.pair_injective hp1
        obtain ⟨hx2, hw2⟩ := ZFSet.pair_injective hp2
        have hyEq := (ZFSet.pair_injective (hw1.symm.trans hw2)).2
        rw [← hyEq] at h2f
        rw [hx1, hx2]
        exact hfaInj.2 _ h1a _ h2a _ h1f h2f
      · obtain ⟨_, hw1⟩ := ZFSet.pair_injective hp1
        obtain ⟨_, hw2⟩ := ZFSet.pair_injective hp2
        exact (h0ne1 (ZFSet.pair_injective (hw1.symm.trans hw2)).1).elim
      · obtain ⟨_, hw1⟩ := ZFSet.pair_injective hp1
        obtain ⟨_, hw2⟩ := ZFSet.pair_injective hp2
        exact (h0ne1 (ZFSet.pair_injective (hw2.symm.trans hw1)).1).elim
      · obtain ⟨hx1, hw1⟩ := ZFSet.pair_injective hp1
        obtain ⟨hx2, hw2⟩ := ZFSet.pair_injective hp2
        have hyEq := (ZFSet.pair_injective (hw1.symm.trans hw2)).2
        rw [← hyEq] at h2f
        rw [hx1, hx2]
        exact hfbInj.2 _ h1b _ h2b _ h1f h2f
  have hle1 := (hM.modelCard_le_iff_exists_injection (hrud.union_mem haM hbM)
    (hrud.prod_mem htwoM hκ.1)).mpr ⟨g, hgM, hgInj⟩
  have hle2 := hM.modelCard_prod_le htwoM hκ.1 hω hκ htwoCard
    (by simp [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ])
  exact hle1.trans hle2

/-- **Cardinal Bound for Indexed Unions in `M`**: if `F ∈ M`, `κ` is an infinite `M`-cardinal,
`M.modelCard F ≤ κ`, and every `x ∈ F` has `M.modelCard x ≤ κ`, then
`M.modelCard (ZFSet.sUnion F) ≤ κ`. -/
theorem IsZFCModel.modelCard_sUnion_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {F : ZFSet.{u}} (hFM : F ∈ M) {κ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ)
    (hF : M.modelCard F ≤ κ) (hmem : ∀ x ∈ F, M.modelCard x ≤ κ) :
    M.modelCard (ZFSet.sUnion F) ≤ κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let U := ZFSet.sUnion F
  have hUM : U ∈ M := hrud.sUnion_mem hFM
  have hB_mem : powersetM M (U.prod κ.toZFSet) ∈ M :=
    hzf.powersetM_mem (hrud.prod_mem hUM hκ.1)
  have hRdef : ModelDef M 2 (fun xs ↦ ZFSet.IsZFInjection (xs 0).val κ.toZFSet (xs 1).val) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
      (((uDef_isInj.toModelDef htr).relabel ![1, 0, 2]).fix ⟨κ.toZFSet, hκ.1⟩)
  have hRtot : ∀ x ∈ F, ∃ f ∈ powersetM M (U.prod κ.toZFSet),
      ZFSet.IsZFInjection x κ.toZFSet f := fun x hxF ↦ by
    have hxM : x ∈ M := htr.mem_of_mem hFM hxF
    obtain ⟨f, hfM, hfInj⟩ := (hM.modelCard_le_iff_exists_injection hxM hκ.1).mp
      (by simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] using hmem x hxF)
    refine ⟨f, mem_powersetM_iff.mpr ⟨fun p hp ↦ ?_, hfM⟩, hfInj⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hfInj.1.1 hp)
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_sUnion.mpr ⟨x, hxF, ha⟩, hb⟩
  obtain ⟨ch, hchM, hchFunc, hchSpec⟩ := hM.pfa_exists_choice hFM hB_mem hRdef hRtot
  obtain ⟨e, heM, heInj⟩ := (hM.modelCard_le_iff_exists_injection hFM hκ.1).mp
    (by simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] using hF)
  have hU_mem_def : ModelDef M 2 (fun xs ↦ (xs 0).val ∈ (xs 1).val) := ModelDef.of_mem 0 1
  have hU_tot : ∀ y ∈ U, ∃ x ∈ F, y ∈ x := fun y hy ↦ by
    obtain ⟨x, hxF, hyx⟩ := ZFSet.mem_sUnion.mp hy
    exact ⟨x, hxF, hyx⟩
  obtain ⟨wit, hwitM, hwitFunc, hwitSpec⟩ := hM.pfa_exists_choice hUM hFM hU_mem_def hU_tot
  let g := (U.prod (κ.toZFSet.prod κ.toZFSet)).sep fun p ↦
    ∃ y x f α β : M,
      p = ZFSet.pair y.val (ZFSet.pair α.val β.val) ∧
      ZFSet.pair y.val x.val ∈ wit ∧ ZFSet.pair x.val α.val ∈ e ∧
      ZFSet.pair x.val f.val ∈ ch ∧ ZFSet.pair y.val β.val ∈ f.val
  have hgM : g ∈ M := by
    have hbody : ModelDef M 7 (fun xs ↦
        (xs 6).val = ZFSet.pair (xs 5).val (xs 0).val ∧
        (xs 0).val = ZFSet.pair (xs 2).val (xs 1).val ∧
        ZFSet.pair (xs 5).val (xs 4).val ∈ wit ∧
        ZFSet.pair (xs 4).val (xs 2).val ∈ e ∧
        ZFSet.pair (xs 4).val (xs 3).val ∈ ch ∧
        ZFSet.pair (xs 5).val (xs 1).val ∈ (xs 3).val) :=
      ((uDef_isPair.toModelDef htr).relabel ![5, 0, 6]).and <|
      ((uDef_isPair.toModelDef htr).relabel ![2, 1, 0]).and <|
      (mDef_pairMem_const htr ⟨wit, hwitM⟩ 5 4).and <|
      (mDef_pairMem_const htr ⟨e, heM⟩ 4 2).and <|
      (mDef_pairMem_const htr ⟨ch, hchM⟩ 4 3).and
      ((uDef_pairMem.toModelDef htr).relabel ![5, 1, 3])
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨y, x, f, α, β, hp, h1, h2, h3, h4⟩
        exact ⟨y, x, f, α, β, ⟨_, hrud.pair_mem α.property β.property⟩, hp, rfl, h1, h2, h3, h4⟩
      · rintro ⟨y, x, f, α, β, q, hp, hq, h1, h2, h3, h4⟩
        exact ⟨y, x, f, α, β, by rw [hp, hq], h1, h2, h3, h4⟩) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex
        (ModelDef.ex (ModelDef.ex hbody)))))).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hUM (hrud.prod_mem hκ.1 hκ.1))
  have hgInj : ZFSet.IsZFInjection U (κ.toZFSet.prod κ.toZFSet) g := by
    refine ⟨⟨ZFSet.sep_subset, fun y hy ↦ ?_⟩, fun y₁ _ y₂ _ w h1 h2 ↦ ?_⟩
    · obtain ⟨x, hyx, hxu⟩ := hwitFunc.2 y hy
      have hxF : x ∈ F := (ZFSet.pair_mem_prod.mp (hwitFunc.1 hyx)).2
      have hyInX : y ∈ x := hwitSpec y hy x hyx
      obtain ⟨α, hxα, hαu⟩ := heInj.1.2 x hxF
      have hα : α ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (heInj.1.1 hxα)).2
      obtain ⟨f, hxf, hfu⟩ := hchFunc.2 x hxF
      have hfInj : ZFSet.IsZFInjection x κ.toZFSet f := hchSpec x hxF f hxf
      obtain ⟨β, hyβ, hβu⟩ := hfInj.1.2 y hyInX
      have hβ : β ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hfInj.1.1 hyβ)).2
      refine ⟨ZFSet.pair α β, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hy, ZFSet.pair_mem_prod.mpr ⟨hα, hβ⟩⟩, ⟨y, htr.mem_of_mem hUM hy⟩,
        ⟨x, htr.mem_of_mem hFM hxF⟩, ⟨f, pfa_pairR_mem htr (htr.mem_of_mem hchM hxf)⟩,
        ⟨α, htr.mem_of_mem hκ.1 hα⟩, ⟨β, htr.mem_of_mem hκ.1 hβ⟩,
        rfl, hyx, hxα, hxf, hyβ⟩, fun w' hw' ↦ ?_⟩
      obtain ⟨_, y', x', f', α', β', hpEq, h1, h2, h3, h4⟩ := ZFSet.mem_sep.mp hw'
      obtain ⟨hyEq, hwEq⟩ := ZFSet.pair_injective hpEq
      rw [← hyEq] at h1 h4
      have hxEq : x'.val = x := hxu x'.val h1
      rw [hxEq] at h2 h3
      have hαEq : α'.val = α := hαu α'.val h2
      have hfEq : f'.val = f := hfu f'.val h3
      rw [hfEq] at h4
      rw [hwEq, hαEq, hβu β'.val h4]
    · obtain ⟨_, y₁', x₁', f₁', α₁', β₁', hp1, h1w, h1e, h1c, h1f⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, y₂', x₂', f₂', α₂', β₂', hp2, h2w, h2e, h2c, h2f⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨hy1, hw1⟩ := ZFSet.pair_injective hp1
      obtain ⟨hy2, hw2⟩ := ZFSet.pair_injective hp2
      obtain ⟨hαEq, hβEq⟩ := ZFSet.pair_injective (hw1.symm.trans hw2)
      rw [← hαEq] at h2e; rw [← hβEq] at h2f
      have hx1F : x₁'.val ∈ F := (ZFSet.pair_mem_prod.mp (hwitFunc.1 h1w)).2
      have hx2F : x₂'.val ∈ F := (ZFSet.pair_mem_prod.mp (hwitFunc.1 h2w)).2
      have hxEq : x₁'.val = x₂'.val := heInj.2 _ hx1F _ hx2F _ h1e h2e
      have hfEq : f₁'.val = f₂'.val := by
        obtain ⟨f₀, _, hfu⟩ := hchFunc.2 _ hx1F
        exact (hfu _ h1c).trans (hfu _ (hxEq ▸ h2c)).symm
      have hfInj : ZFSet.IsZFInjection x₁'.val κ.toZFSet f₁'.val := hchSpec _ hx1F _ h1c
      have hy1In : y₁'.val ∈ x₁'.val := (ZFSet.pair_mem_prod.mp (hfInj.1.1 h1f)).1
      have hy2In : y₂'.val ∈ x₁'.val := (ZFSet.pair_mem_prod.mp (hfInj.1.1 (hfEq ▸ h2f))).1
      rw [hy1, hy2]
      exact hfInj.2 _ hy1In _ hy2In _ h1f (hfEq ▸ h2f)
  have hle1 := (hM.modelCard_le_iff_exists_injection hUM (hrud.prod_mem hκ.1 hκ.1)).mpr
    ⟨g, hgM, hgInj⟩
  have hle2 := hM.modelCard_prod_le hκ.1 hκ.1 hω hκ
    (by simp [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ])
    (by simp [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ])
  exact hle1.trans hle2

/-- In any `M.IsZFCModel`, the cardinal successor `M.innerModelOrdSucc α` of every infinite
ordinal `α` (with `α.toZFSet ∈ M`) is an `M`-regular cardinal. -/
theorem IsZFCModel.pfa_isReg_ordSucc {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {α : Ordinal.{u}} (hω : Ordinal.omega0 ≤ α) (hαM : α.toZFSet ∈ M) :
    M.IsInnerModelRegularCardinal (M.innerModelOrdSucc α) := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hαlt, hκCard, hκMin⟩ := hzf.pfa_ordSucc_spec hαM
  set κ := M.innerModelOrdSucc α
  have hκω : Ordinal.omega0 ≤ κ := hω.trans hαlt.le
  refine ⟨hκω, hκCard, fun γ hγκ ⟨f, hfM, hfFunc, hcof⟩ ↦ ?_⟩
  have hγM : γ.toZFSet ∈ M := hzf.ord_mem_of_lt hγκ hκCard.1
  have hθCard : M.IsInnerModelCardinal (max Ordinal.omega0 (M.modelCard α.toZFSet)) := by
    rcases le_total Ordinal.omega0 (M.modelCard α.toZFSet) with h | h
    · rw [max_eq_right h]; exact hM.isInnerModelCardinal_modelCard hαM
    · rw [max_eq_left h]; exact hM.isInnerModelCardinal_omega0
  set θ := max Ordinal.omega0 (M.modelCard α.toZFSet)
  have hθω : Ordinal.omega0 ≤ θ := le_max_left _ _
  have hθltκ : θ < κ := max_lt (hω.trans_lt hαlt) ((hM.modelCard_toZFSet_le hαM).trans_lt hαlt)
  have hleθ : ∀ δ < κ, M.modelCard δ.toZFSet ≤ θ := fun δ hδκ ↦ by
    have hδM : δ.toZFSet ∈ M := hzf.ord_mem_of_lt hδκ hκCard.1
    have hcardδ := hM.isInnerModelCardinal_modelCard hδM
    have hltκ : M.modelCard δ.toZFSet < κ := (hM.modelCard_toZFSet_le hδM).trans_lt hδκ
    have hleα : M.modelCard δ.toZFSet ≤ α := by
      by_contra! hgt
      exact not_le_of_gt hltκ (hκMin _ hgt hcardδ)
    have hleC : M.modelCard δ.toZFSet ≤ M.modelCard α.toZFSet := by
      have := hM.modelCard_le_of_subset hcardδ.1 hαM
        (Ordinal.toZFSet_subset_toZFSet_iff.mpr hleα)
      simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hcardδ] using this
    exact hleC.trans (le_max_right _ _)
  let F := ZFSet.zfImage f γ.toZFSet
  have hFM : F ∈ M := hzf.zfImage_mem hfM hγM
  have hF_card : M.modelCard F ≤ θ :=
    (hM.modelCard_zfImage_le hfM hγM hfFunc.isZFPartialFunc).trans (hleθ γ hγκ)
  have hF_mem : ∀ x ∈ F, M.modelCard x ≤ θ := fun x hxF ↦ by
    obtain ⟨a, _, hax⟩ := ZFSet.mem_zfImage_iff.mp hxF
    have hxκ : x ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hfFunc.1 hax)).2
    obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxκ
    exact hleθ δ hδκ
  have hU_card : M.modelCard (ZFSet.sUnion F) ≤ θ :=
    hM.modelCard_sUnion_le hFM hθω hθCard hF_card hF_mem
  have hκSub : κ.toZFSet ⊆ ZFSet.sUnion F := fun b hb ↦ by
    obtain ⟨β, hβκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    have hβ1 : β + 1 < κ := (hzf.pfa_isSuccLim_card hκω hκCard).succ_lt hβκ
    obtain ⟨a, haγ, c, hcκ, hac, hbc⟩ := hcof (β + 1).toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ1)
    have hcF : c ∈ F := ZFSet.mem_zfImage_iff.mpr ⟨a, haγ, hac⟩
    have hβc : β.toZFSet ∈ c := by
      obtain ⟨δ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hcκ
      rcases hbc with hEq | hlt
      · rw [← hEq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ β)
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          ((Order.lt_succ β).trans (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt))
    exact ZFSet.mem_sUnion.mpr ⟨c, hcF, hβc⟩
  have hκle : κ ≤ θ := by
    have h1 := hM.modelCard_le_of_subset hκCard.1 (hrud.sUnion_mem hFM) hκSub
    rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hκCard] at h1
    exact h1.trans hU_card
  exact not_lt_of_ge hκle hθltκ

/-- In any `M.IsZFCModel`, `M.modelOmegaOne` is an `M`-regular cardinal. -/
theorem IsZFCModel.pfa_isReg_omegaOne {M : ZFClass.{u}}
    (hM : M.IsZFCModel) : M.IsInnerModelRegularCardinal M.modelOmegaOne :=
  hM.pfa_isReg_ordSucc le_rfl hM.isZFModel.pfa_omega0_mem

/-- In any `M.IsZFCModel`, the union of an `M`-countable family of `M`-countable sets is
`M`-countable. -/
theorem IsZFCModel.pfa_countable_sUnion {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {F : ZFSet.{u}} (hF : M.IsModelCountable F) (hmem : ∀ x ∈ F, M.IsModelCountable x) :
    M.IsModelCountable (ZFSet.sUnion F) := by
  have hUM : ZFSet.sUnion F ∈ M := hM.isZFModel.isRudimentaryClosed.sUnion_mem hF.1
  rw [hM.isModelCountable_iff_modelCard_le_omega0 hUM]
  exact hM.modelCard_sUnion_le hF.1 le_rfl hM.isInnerModelCardinal_omega0
    ((hM.isModelCountable_iff_modelCard_le_omega0 hF.1).mp hF)
    (fun x hx ↦ (hM.isModelCountable_iff_modelCard_le_omega0 (hmem x hx).1).mp (hmem x hx))

/-- `M.modelCard (funcSpaceM M A B) ≤ M.modelCard (powersetM M (A.prod B))`. -/
theorem IsZFCModel.modelCard_funcSpaceM_le_powersetM {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) :
    M.modelCard (funcSpaceM M A B) ≤ M.modelCard (powersetM M (A.prod B)) :=
  hM.modelCard_le_of_subset (hM.isZFModel.funcSpaceM_mem hAM hBM)
    (hM.isZFModel.powersetM_mem (hM.isZFModel.isRudimentaryClosed.prod_mem hAM hBM))
    ZFSet.sep_subset

/-- Monotonicity of internal powerset cardinality: if `M.modelCard A ≤ M.modelCard B`, then
`M.modelCard (powersetM M A) ≤ M.modelCard (powersetM M B)`. -/
theorem IsZFCModel.modelCard_powersetM_le_of_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hle : M.modelCard A ≤ M.modelCard B) :
    M.modelCard (powersetM M A) ≤ M.modelCard (powersetM M B) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨e, heM, heInj⟩ := (hM.modelCard_le_iff_exists_injection hAM hBM).mp hle
  let P1 := powersetM M A; let P2 := powersetM M B
  have hP1M : P1 ∈ M := hzf.powersetM_mem hAM
  have hP2M : P2 ∈ M := hzf.powersetM_mem hBM
  let imMap := (P1.prod P2).sep fun p ↦
    ∃ S T : M, p = ZFSet.pair S.val T.val ∧
      ∀ y : M, y.val ∈ T.val ↔ ∃ x : M, x.val ∈ S.val ∧ ZFSet.pair x.val y.val ∈ e
  have himM : imMap ∈ M := by
    have hbody : ModelDef M 3 (fun xs ↦
        (xs 2).val = ZFSet.pair (xs 1).val (xs 0).val ∧
        ∀ y : M, y.val ∈ (xs 0).val ↔ ∃ x : M, x.val ∈ (xs 1).val ∧ ZFSet.pair x.val y.val ∈ e) :=
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
        (ModelDef.all ((ModelDef.of_mem 0 1).iff
          (ModelDef.ex ((ModelDef.of_mem 0 3).and (mDef_pairMem_const htr ⟨e, heM⟩ 0 1)))))
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
      ModelDef.ex (ModelDef.ex hbody)).sep_mem htr hzf.satisfiesComprehension
      (hrud.prod_mem hP1M hP2M)
  have himInj : ZFSet.IsZFInjection P1 P2 imMap := by
    refine ⟨⟨ZFSet.sep_subset, fun S hSP1 ↦ ?_⟩, fun S₁ hS1 S₂ hS2 T h1 h2 ↦ ?_⟩
    · have hSM : S ∈ M := htr.mem_of_mem hP1M hSP1
      let T := ZFSet.zfImage e S
      have hTM : T ∈ M := hzf.zfImage_mem heM hSM
      have hTP2 : T ∈ P2 := mem_powersetM_iff.mpr ⟨fun y hy ↦ by
        obtain ⟨x, _, hxy⟩ := ZFSet.mem_zfImage_iff.mp hy
        exact (ZFSet.pair_mem_prod.mp (heInj.1.1 hxy)).2, hTM⟩
      refine ⟨T, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hSP1, hTP2⟩,
        ⟨S, hSM⟩, ⟨T, hTM⟩, rfl, fun y ↦ by
          rw [ZFSet.mem_zfImage_iff]
          exact ⟨fun ⟨x, hxS, hxy⟩ ↦ ⟨⟨x, htr.mem_of_mem hSM hxS⟩, hxS, hxy⟩,
            fun ⟨x, hxS, hxy⟩ ↦ ⟨x.val, hxS, hxy⟩⟩⟩, fun T' hT' ↦ ?_⟩
      obtain ⟨_, S', T'', hp, hsp⟩ := ZFSet.mem_sep.mp hT'
      obtain ⟨hSEq, hTEq⟩ := ZFSet.pair_injective hp
      have hT'M : T' ∈ M := htr.mem_of_mem hP2M (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hT').1).2
      ext y; rw [ZFSet.mem_zfImage_iff, hTEq]
      constructor
      · intro hyT
        obtain ⟨x, hxS, hxy⟩ := (hsp ⟨y, htr.mem_of_mem hT'M (hTEq ▸ hyT)⟩).mp hyT
        exact ⟨x.val, hSEq ▸ hxS, hxy⟩
      · rintro ⟨x, hxS, hxy⟩
        have hyM : y ∈ M := htr.mem_of_mem hBM (ZFSet.pair_mem_prod.mp (heInj.1.1 hxy)).2
        exact (hsp ⟨y, hyM⟩).mpr ⟨⟨x, htr.mem_of_mem hSM hxS⟩, hSEq.symm ▸ hxS, hxy⟩
    · obtain ⟨_, S₁', T₁', hp1, hsp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, S₂', T₂', hp2, hsp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨hS1Eq, hT1Eq⟩ := ZFSet.pair_injective hp1
      obtain ⟨hS2Eq, hT2Eq⟩ := ZFSet.pair_injective hp2
      have hS1sub : S₁ ⊆ A := (mem_powersetM_iff.mp hS1).1
      have hS2sub : S₂ ⊆ A := (mem_powersetM_iff.mp hS2).1
      ext x
      constructor
      · intro hx1
        obtain ⟨y, hxy, _⟩ := heInj.1.2 x (hS1sub hx1)
        have hyM : y ∈ M := htr.mem_of_mem hBM (ZFSet.pair_mem_prod.mp (heInj.1.1 hxy)).2
        have hyT : y ∈ T := hT1Eq ▸ (hsp1 ⟨y, hyM⟩).mpr
          ⟨⟨x, htr.mem_of_mem (htr.mem_of_mem hP1M hS1) hx1⟩, hS1Eq.symm ▸ hx1, hxy⟩
        obtain ⟨x₂, hx2, hx2y⟩ := (hsp2 ⟨y, hyM⟩).mp (hT2Eq.symm ▸ hyT)
        have hx2S : x₂.val ∈ S₂ := hS2Eq ▸ hx2
        exact (heInj.2 x (hS1sub hx1) x₂.val (hS2sub hx2S) y hxy hx2y) ▸ hx2S
      · intro hx2
        obtain ⟨y, hxy, _⟩ := heInj.1.2 x (hS2sub hx2)
        have hyM : y ∈ M := htr.mem_of_mem hBM (ZFSet.pair_mem_prod.mp (heInj.1.1 hxy)).2
        have hyT : y ∈ T := hT2Eq ▸ (hsp2 ⟨y, hyM⟩).mpr
          ⟨⟨x, htr.mem_of_mem (htr.mem_of_mem hP1M hS2) hx2⟩, hS2Eq.symm ▸ hx2, hxy⟩
        obtain ⟨x₁, hx1, hx1y⟩ := (hsp1 ⟨y, hyM⟩).mp (hT1Eq.symm ▸ hyT)
        have hx1S : x₁.val ∈ S₁ := hS1Eq ▸ hx1
        exact (heInj.2 x (hS2sub hx2) x₁.val (hS1sub hx1S) y hxy hx1y) ▸ hx1S
  exact (hM.modelCard_le_iff_exists_injection hP1M hP2M).mpr ⟨imMap, himM, himInj⟩

/-- For every ordinal `α` with `α.toZFSet ∈ M`, `M` contains the function sending each `β < α`
to the rank slice `rankSlice M β`. -/
theorem IsZFModel.exists_rankSlice_func {M : ZFClass.{u}} (hM : M.IsZFModel) {α : Ordinal.{u}}
    (hα : α.toZFSet ∈ M) :
    ∃ F ∈ M, ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = α.toZFSet ∧
      ∀ β < α, ZFSet.zfApp F β.toZFSet = rankSlice M β := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let E := ZFSet.epsRel α.toZFSet
  have hEM : E ∈ M := hM.epsRel_mem hα
  have hwfV : WellFounded (fun u v : α.toZFSet ↦ ZFSet.pair u.val v.val ∈ E) :=
    ZFSet.wellFounded_epsRel α.toZFSet
  let G : M → M → M → Prop := fun _ h y ↦
    ∀ z : M, z.val ∈ y.val ↔ ∃ b w : M, ZFSet.pair b.val w.val ∈ h.val ∧ z.val ⊆ w.val
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by simp [G, Function.comp_apply]) <|
      ModelDef.all ((ModelDef.of_mem 0 3).iff (ModelDef.ex (ModelDef.ex
        (((uDef_pairMem.toModelDef htr).relabel ![1, 0, 4]).and
          ((uDef_sub.toModelDef htr).relabel ![2, 0])))))
  have htot : ∀ a : M, a.val ∈ α.toZFSet → ∀ h : M, ZFSet.IsZFPartialFunc h.val →
      ZFSet.pfaDm h.val = ZFSet.predRel α.toZFSet E a.val → ∃! y : M, G a h y := by
    intro _ _ h _ _
    let U := (ZFSet.pfaRn h.val).sUnion
    have hUM : U ∈ M := hrud.sUnion_mem (hM.zfRan_mem h.property)
    let y := (powersetM M U).sep (fun z ↦ ∃ b w : M, ZFSet.pair b.val w.val ∈ h.val ∧ z ⊆ w.val)
    have hyM : y ∈ M := (ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      ModelDef.ex (ModelDef.ex ((mDef_pairMem_const htr h 1 0).and
        ((uDef_sub.toModelDef htr).relabel ![2, 0])))).sep_mem htr hM.satisfiesComprehension
        (hM.powersetM_mem hUM)
    refine ⟨⟨y, hyM⟩, fun z ↦ ?_, fun y' hy' ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    · simp only [y, ZFSet.mem_sep, mem_powersetM_iff]
      refine ⟨fun ⟨_, ex⟩ ↦ ex, fun ⟨b, w, hbw, hzw⟩ ↦ ⟨⟨fun t htz ↦
        ZFSet.mem_sUnion.mpr ⟨w.val, ZFSet.pfa_mem_ran_i.mpr ⟨b.val, hbw⟩, hzw htz⟩, z.property⟩,
        b, w, hbw, hzw⟩⟩
    · constructor
      · intro hz
        obtain ⟨b, w, hbw, hzw⟩ := (hy' ⟨z, htr.mem_of_mem y'.property hz⟩).mp hz
        change z ∈ y
        exact ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr
          ⟨fun t htz ↦ ZFSet.mem_sUnion.mpr ⟨w.val, ZFSet.pfa_mem_ran_i.mpr ⟨b.val, hbw⟩, hzw htz⟩,
            htr.mem_of_mem y'.property hz⟩, b, w, hbw, hzw⟩
      · intro hz
        change z ∈ y at hz
        obtain ⟨_, b, w, hbw, hzw⟩ := ZFSet.mem_sep.mp hz
        exact (hy' ⟨z, htr.mem_of_mem hyM hz⟩).mpr ⟨b, w, hbw, hzw⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hM.exists_wfRec hα hEM (isModelWellFounded_of_wellFounded M hwfV) hdefG htot
  have hval : ∀ a : α.toZFSet, ZFSet.zfApp F a.val = rankSlice M a.val.rank := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      have haOrd : a.val.IsOrdinal := (ZFSet.isOrdinal_toZFSet α).mem a.property
      have haM : a.val ∈ M := htr.mem_of_mem hα a.property
      ext z; rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann]
      constructor
      · intro hz
        have hzM : z ∈ M := htr.mem_of_mem (hM.zfApp_mem hFM) hz
        obtain ⟨b, w, hbw, hzw⟩ := (hFG ⟨a.val, haM⟩ a.property ⟨z, hzM⟩).mp hz
        obtain ⟨hbwF, hbPred⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hbw
        obtain ⟨hbA, hbaE⟩ := ZFSet.mem_predRel_iff.mp hbPred
        have hba : b.val ∈ a.val := (ZFSet.pair_mem_epsRel_iff.mp hbaE).2.2
        have hwEq : w.val = rankSlice M b.val.rank :=
          (ZFSet.zfApp_eq_of_pair_mem hFpf hbwF).symm.trans (ih ⟨b.val, hbA⟩ hbaE)
        rw [hwEq] at hzw
        have hlt : z.rank ≤ b.val.rank := ZFSet.subset_vonNeumann.mp fun t ht ↦
          (mem_rankSlice_iff.mp (hzw ht)).1
        exact ⟨hlt.trans_lt (ZFSet.rank_lt_of_mem hba), hzM⟩
      · rintro ⟨hza, hzM⟩
        have hbMem : z.rank.toZFSet ∈ a.val :=
          haOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hza
        have hbA : z.rank.toZFSet ∈ α.toZFSet :=
          (ZFSet.isOrdinal_toZFSet α).isTransitive a.val a.property hbMem
        have hbaE : ZFSet.pair z.rank.toZFSet a.val ∈ E :=
          ZFSet.pair_mem_epsRel_iff.mpr ⟨hbA, a.property, hbMem⟩
        have hwEq : ZFSet.zfApp F z.rank.toZFSet = rankSlice M z.rank := by
          simpa using ih ⟨z.rank.toZFSet, hbA⟩ hbaE
        have hbw : ZFSet.pair z.rank.toZFSet (rankSlice M z.rank) ∈
            ZFSet.zfRestrict F (ZFSet.predRel α.toZFSet E a.val) :=
          ZFSet.pair_mem_zfRestrict_iff.mpr
            ⟨hwEq ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hbA),
              ZFSet.mem_predRel_iff.mpr ⟨hbA, hbaE⟩⟩
        refine (hFG ⟨a.val, haM⟩ a.property ⟨z, hzM⟩).mpr
          ⟨⟨z.rank.toZFSet, htr.mem_of_mem hα hbA⟩,
           ⟨rankSlice M z.rank, hwEq ▸ hM.zfApp_mem hFM⟩, hbw, fun t htz ↦
            mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem htz),
              htr.mem_of_mem hzM htz⟩⟩
  exact ⟨F, hFM, hFpf, hFdom, fun β hβ ↦ by
    have h := hval ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ⟩
    rwa [Ordinal.rank_toZFSet] at h⟩

/-- For every set `A ∈ M`, `M` contains the partial function `r` with domain `A` mapping each
`x ∈ A` to `x.rank.toZFSet`. -/
theorem IsZFModel.exists_rank_func {M : ZFClass.{u}} (hM : M.IsZFModel) {A : ZFSet.{u}}
    (hAM : A ∈ M) :
    ∃ r ∈ M, ZFSet.IsZFPartialFunc r ∧ ZFSet.pfaDm r = A ∧
      ∀ x ∈ A, ZFSet.pair x x.rank.toZFSet ∈ r := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let T := ZFSet.trcl A
  have hTM : T ∈ M := hM.trcl_mem hAM
  let E := ZFSet.epsRel T
  have hEM : E ∈ M := hM.epsRel_mem hTM
  have hwfV : WellFounded (fun u v : T ↦ ZFSet.pair u.val v.val ∈ E) := ZFSet.wellFounded_epsRel T
  let G : M → M → M → Prop := fun _ h y ↦
    ∀ z : M, z.val ∈ y.val ↔
        ∃ b w : M, ZFSet.pair b.val w.val ∈ h.val ∧ (z.val ∈ w.val ∨ z.val = w.val)
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by
      simp [G, Function.comp_apply, Subtype.ext_iff]) <|
      ModelDef.all ((ModelDef.of_mem 0 3).iff (ModelDef.ex (ModelDef.ex
        (((uDef_pairMem.toModelDef htr).relabel ![1, 0, 4]).and
          ((ModelDef.of_mem 2 0).or (ModelDef.of_eq 2 0))))))
  have htot : ∀ a : M, a.val ∈ T → ∀ h : M, ZFSet.IsZFPartialFunc h.val →
      ZFSet.pfaDm h.val = ZFSet.predRel T E a.val → ∃! y : M, G a h y := by
    intro _ _ h _ _
    let ran := ZFSet.pfaRn h.val
    have hranM : ran ∈ M := hM.zfRan_mem h.property
    let y := ran.sUnion ∪ ran
    have hyM : y ∈ M := hrud.union_mem (hrud.sUnion_mem hranM) hranM
    refine ⟨⟨y, hyM⟩, fun z ↦ ?_, fun y' hy' ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    · simp only [y, ran, ZFSet.mem_union, ZFSet.mem_sUnion, ZFSet.pfa_mem_ran_i]
      constructor
      · rintro (⟨w, ⟨b, hbw⟩, hzw⟩ | ⟨b, hbz⟩)
        · exact ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.property hbw)⟩,
            ⟨w, pfa_pairR_mem htr (htr.mem_of_mem h.property hbw)⟩, hbw, .inl hzw⟩
        · exact ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.property hbz)⟩, z, hbz, .inr rfl⟩
      · rintro ⟨b, w, hbw, hzw | hzw⟩
        · exact .inl ⟨w.val, ⟨b.val, hbw⟩, hzw⟩
        · exact .inr ⟨b.val, hzw ▸ hbw⟩
    · constructor
      · intro hz
        obtain ⟨b, w, hbw, hzw | hzw⟩ := (hy' ⟨z, htr.mem_of_mem y'.property hz⟩).mp hz
        · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_sUnion.mpr
            ⟨w.val, ZFSet.pfa_mem_ran_i.mpr ⟨b.val, hbw⟩, hzw⟩))
        · change z = w.val at hzw
          exact ZFSet.mem_union.mpr (.inr (ZFSet.pfa_mem_ran_i.mpr ⟨b.val, hzw.symm ▸ hbw⟩))
      · intro hz
        change z ∈ y at hz
        rcases ZFSet.mem_union.mp hz with hz1 | hz2
        · obtain ⟨w, hwR, hzw⟩ := ZFSet.mem_sUnion.mp hz1
          obtain ⟨b, hbw⟩ := ZFSet.pfa_mem_ran_i.mp hwR
          exact (hy' ⟨z, htr.mem_of_mem hyM hz⟩).mpr
            ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.property hbw)⟩,
             ⟨w, pfa_pairR_mem htr (htr.mem_of_mem h.property hbw)⟩, hbw, .inl hzw⟩
        · obtain ⟨b, hbz⟩ := ZFSet.pfa_mem_ran_i.mp hz2
          exact (hy' ⟨z, htr.mem_of_mem hyM hz⟩).mpr
            ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.property hbz)⟩,
             ⟨z, htr.mem_of_mem hyM hz⟩, hbz, .inr rfl⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hM.exists_wfRec hTM hEM (isModelWellFounded_of_wellFounded M hwfV) hdefG htot
  have hval : ∀ a : T, ZFSet.zfApp F a.val = a.val.rank.toZFSet := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      have haM : a.val ∈ M := htr.mem_of_mem hTM a.property
      ext z
      constructor
      · intro hz
        have hzM : z ∈ M := htr.mem_of_mem (hM.zfApp_mem hFM) hz
        obtain ⟨b, w, hbw, hzw⟩ := (hFG ⟨a.val, haM⟩ a.property ⟨z, hzM⟩).mp hz
        obtain ⟨hbwF, hbPred⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hbw
        obtain ⟨hbT, hbaE⟩ := ZFSet.mem_predRel_iff.mp hbPred
        have hba : b.val ∈ a.val := (ZFSet.pair_mem_epsRel_iff.mp hbaE).2.2
        have hwEq : w.val = b.val.rank.toZFSet :=
          (ZFSet.zfApp_eq_of_pair_mem hFpf hbwF).symm.trans (ih ⟨b.val, hbT⟩ hbaE)
        rw [hwEq] at hzw
        rcases hzw with hzlt | rfl
        · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzlt
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans (ZFSet.rank_lt_of_mem hba))
        · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem hba)
      · intro hz
        obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        have hex : ∃ b ∈ a.val, γ ≤ b.rank := by
          by_contra! h
          have hsub : a.val ⊆ ZFSet.vonNeumann γ := fun b hb ↦ ZFSet.mem_vonNeumann.mpr (h b hb)
          exact not_le_of_gt hγ (ZFSet.subset_vonNeumann.mp hsub)
        obtain ⟨b, hba, hγle⟩ := hex
        have hbT : b ∈ T := (ZFSet.isTransitive_trcl A).mem_trans hba a.property
        have hbaE : ZFSet.pair b a.val ∈ E := ZFSet.pair_mem_epsRel_iff.mpr ⟨hbT, a.property, hba⟩
        have hwEq : ZFSet.zfApp F b = b.rank.toZFSet := ih ⟨b, hbT⟩ hbaE
        have hbw : ZFSet.pair b b.rank.toZFSet ∈ ZFSet.zfRestrict F (ZFSet.predRel T E a.val) :=
          ZFSet.pair_mem_zfRestrict_iff.mpr
            ⟨hwEq ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hbT),
              ZFSet.mem_predRel_iff.mpr ⟨hbT, hbaE⟩⟩
        refine (hFG ⟨a.val, haM⟩ a.property ⟨γ.toZFSet, hM.ord_mem_of_lt hγ
            (hM.pfa_rank_mem haM)⟩).mpr
          ⟨⟨b, htr.mem_of_mem hTM hbT⟩,
           ⟨b.rank.toZFSet, hM.pfa_rank_mem (htr.mem_of_mem hTM hbT)⟩,
           hbw, ?_⟩
        rcases lt_or_eq_of_le hγle with hlt | rfl
        · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
        · exact .inr rfl
  let r := ZFSet.zfRestrict F A
  refine ⟨r, hM.zfRestrict_mem hFM hAM,
    ⟨fun p hp ↦ hFpf.1 p (ZFSet.mem_zfRestrict_iff.mp hp).1,
     fun x y₁ y₂ h1 h2 ↦ hFpf.2 x y₁ y₂
       (ZFSet.pair_mem_zfRestrict_iff.mp h1).1 (ZFSet.pair_mem_zfRestrict_iff.mp h2).1⟩,
    ?_, fun x hx ↦ ?_⟩
  · ext x
    rw [ZFSet.pfa_mem_dom_i]
    constructor
    · rintro ⟨y, hxy⟩; exact (ZFSet.pair_mem_zfRestrict_iff.mp hxy).2
    · intro hx
      have hxT : x ∈ T := ZFSet.subset_trcl A hx
      exact ⟨x.rank.toZFSet, ZFSet.pair_mem_zfRestrict_iff.mpr
        ⟨(hval ⟨x, hxT⟩) ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hxT), hx⟩⟩
  · have hxT : x ∈ T := ZFSet.subset_trcl A hx
    exact ZFSet.pair_mem_zfRestrict_iff.mpr
      ⟨(hval ⟨x, hxT⟩) ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hxT), hx⟩

end CardArith

/-! ### 2. Uniform First-Order Definability of Cardinals -/

section UniformCardDef

/-- Set-level predicate stating that `x` is a cardinal ordinal inside `M`. -/
def IsModelCardinalSet (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  x.IsOrdinal ∧ ∀ y ∈ x, ¬ ∃ f ∈ M, ZFSet.IsZFBijection y x f

/-- Set-level predicate stating that `x` is an infinite regular cardinal inside `M`. -/
def IsModelRegularCardinalSet (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  M.IsModelCardinalSet x ∧ (Ordinal.omega0.toZFSet = x ∨ Ordinal.omega0.toZFSet ∈ x) ∧
    ∀ y ∈ x, ∀ f ∈ M, ZFSet.IsFunc y x f →
      ∃ z ∈ x, ∀ a ∈ y, ∀ c ∈ x, ZFSet.pair a c ∈ f → ¬ (z = c ∨ z ∈ c)

@[simp]
theorem isModelCardinalSet_empty (M : ZFClass.{u}) : M.IsModelCardinalSet ∅ :=
  ⟨ZFSet.isOrdinal_empty, fun _ hy ↦ (ZFSet.notMem_empty _ hy).elim⟩

@[simp]
theorem not_isModelRegularCardinalSet_empty (M : ZFClass.{u}) :
    ¬ M.IsModelRegularCardinalSet ∅ := by
  rintro ⟨_, hEq | hMem, _⟩
  · exact ZFSet.notMem_empty (0 : Ordinal.{u}).toZFSet
      (hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)
  · exact ZFSet.notMem_empty _ hMem

theorem isModelCardinalSet_toZFSet_iff {M : ZFClass.{u}}
    {κ : Ordinal.{u}} (hκM : κ.toZFSet ∈ M) :
    M.IsModelCardinalSet κ.toZFSet ↔ M.IsInnerModelCardinal κ := by
  simp only [IsModelCardinalSet, ZFSet.isOrdinal_toZFSet, true_and, isInnerModelCardinal_iff, hκM]
  constructor
  · intro h α hα ⟨f, hfM, hf⟩
    exact h α.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα) ⟨f, hfM, hf⟩
  · intro h y hy ⟨f, hfM, hf⟩
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact h α hα ⟨f, hfM, hf⟩

theorem isModelRegularCardinalSet_toZFSet_iff {M : ZFClass.{u}}
    {κ : Ordinal.{u}} (hκM : κ.toZFSet ∈ M) :
    M.IsModelRegularCardinalSet κ.toZFSet ↔ M.IsInnerModelRegularCardinal κ := by
  rw [IsModelRegularCardinalSet, isModelCardinalSet_toZFSet_iff hκM,
    isInnerModelRegularCardinal_iff]
  have hω : (Ordinal.omega0.toZFSet = κ.toZFSet ∨ Ordinal.omega0.toZFSet ∈ κ.toZFSet) ↔
      Ordinal.omega0 ≤ κ := by
    rw [Ordinal.toZFSet_injective.eq_iff, Ordinal.toZFSet_mem_toZFSet_iff, le_iff_eq_or_lt]
  rw [hω]
  constructor
  · rintro ⟨hcard, hle, hreg⟩
    refine ⟨hle, hcard, fun γ hγκ ⟨f, hfM, hfFunc, hcof⟩ ↦ ?_⟩
    obtain ⟨z, hzκ, hz⟩ := hreg γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγκ) f hfM hfFunc
    obtain ⟨a, haγ, c, hcκ, hac, hzc⟩ := hcof z hzκ
    exact hz a haγ c hcκ hac hzc
  · rintro ⟨hle, hcard, hreg⟩
    refine ⟨hcard, hle, fun y hy f hfM hfFunc ↦ ?_⟩
    obtain ⟨γ, hγκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    by_contra! h
    exact hreg γ hγκ ⟨f, hfM, hfFunc, fun z hzκ ↦ by
      obtain ⟨a, haγ, c, hcκ, hac, hzc⟩ := h z hzκ
      exact ⟨a, haγ, c, hcκ, hac, hzc⟩⟩

/-- `M.IsModelCardinalSet` is uniformly definable across transitive classes. -/
theorem uDef_isModelCardinalSet :
    UniformDef IsTransitiveClass.{u} 1 (fun M xs ↦ M.IsModelCardinalSet (xs 0).val) :=
  UniformDef.congr (fun M hM xs ↦ by
    simp only [IsModelCardinalSet, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦
      ⟨fun h y hy ⟨f, hf⟩ ↦ h y.val hy ⟨f.val, f.property, hf⟩,
       fun h y hy ⟨f, hfM, hf⟩ ↦ h ⟨y, hM.mem_of_mem (xs 0).property hy⟩ hy ⟨⟨f, hfM⟩, hf⟩⟩) <|
    uDef_isOrd.and (UniformDef.all ((UniformDef.of_mem 0 1).imp
      (UniformDef.ex (uDef_isBij.relabel ![1, 2, 0])).not))

/-- `M.IsModelCountable` is uniformly definable across `ZF`-models. -/
theorem uDef_isModelCountable :
    UniformDef IsZFModel.{u} 1 (fun M xs ↦ M.IsModelCountable (xs 0).val) :=
  UniformDef.congr (fun M hM xs ↦ by
    simp only [isModelCountable_iff,
        (xs 0).property, true_and, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨f, hfM, hf⟩
      exact ⟨⟨Ordinal.omega0.toZFSet, hM.pfa_omega0_mem⟩, ⟨f, hfM⟩, rfl, hf⟩
    · rintro ⟨om, f, hom, hf⟩
      exact ⟨f.val, f.property, hom ▸ hf⟩) <|
    UniformDef.ex (UniformDef.ex
      (((uDef_isOmega.mono fun _ h ↦ h.isTransitiveClass).relabel ![1]).and
        ((uDef_isInj.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 1, 0])))

/-- Equality with `M.modelOmegaOne.toZFSet` is uniformly definable across `ZF`-models. -/
theorem uDef_isModelOmegaOne :
    UniformDef IsZFModel.{u} 1 (fun M xs ↦ (xs 0).val = M.modelOmegaOne.toZFSet) := by
  have hchar : ∀ {M : ZFClass.{u}} (hM : M.IsZFModel) (x : M),
      x.val = M.modelOmegaOne.toZFSet ↔
        M.IsModelCardinalSet x.val ∧
          ∃ om : M, om.val = Ordinal.omega0.toZFSet ∧ om.val ∈ x.val ∧
            ∀ y : M, y.val ∈ x.val → om.val ∈ y.val → ¬ M.IsModelCardinalSet y.val :=
                fun {M} hM x ↦ by
    have hsp := hM.pfa_omegaOne_spec
    have htr := hM.isTransitiveClass
    constructor
    · rintro hEq
      have hcard : M.IsModelCardinalSet x.val := by
        rw [hEq, isModelCardinalSet_toZFSet_iff hsp.2.1.1]; exact hsp.2.1
      refine ⟨hcard, ⟨_, hM.pfa_omega0_mem⟩, rfl,
        hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hsp.1, fun y hyx hωy hyc ↦ ?_⟩
      obtain ⟨β, hβ, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp (hEq ▸ hyx)
      rw [← hyEq] at hωy hyc
      exact not_le_of_gt hβ (hsp.2.2 β (Ordinal.toZFSet_mem_toZFSet_iff.mp hωy)
        ((isModelCardinalSet_toZFSet_iff (htr.mem_of_mem x.property (hyEq ▸ hyx))).mp hyc))
    · rintro ⟨hcard, om, hom, hωx, hmin⟩
      have hxEq : x.val = x.val.rank.toZFSet := hcard.1.toZFSet_rank_eq.symm
      have hκM : x.val.rank.toZFSet ∈ M := hxEq ▸ x.property
      have hκCard : M.IsInnerModelCardinal x.val.rank :=
        (isModelCardinalSet_toZFSet_iff hκM).mp (hxEq ▸ hcard)
      have hωlt : Ordinal.omega0 < x.val.rank :=
        Ordinal.toZFSet_mem_toZFSet_iff.mp (hom ▸ hxEq ▸ hωx)
      have hle : M.modelOmegaOne ≤ x.val.rank := hsp.2.2 _ hωlt hκCard
      rcases lt_or_eq_of_le hle with hlt | hEq
      · exfalso
        have hmem : M.modelOmegaOne.toZFSet ∈ x.val :=
          hxEq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
        exact hmin ⟨_, hsp.2.1.1⟩ hmem (hom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hsp.1)
          ((isModelCardinalSet_toZFSet_iff hsp.2.1.1).mpr hsp.2.1)
      · exact hxEq.trans (congrArg Ordinal.toZFSet hEq.symm)
  exact UniformDef.congr (fun M hM xs ↦ by
    simpa [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      hchar hM (xs 0)) <|
    (uDef_isModelCardinalSet.mono fun _ h ↦ h.isTransitiveClass).and
      (UniformDef.ex (((uDef_isOmega.mono fun _ h ↦ h.isTransitiveClass).relabel ![0]).and
        ((UniformDef.of_mem 0 1).and (UniformDef.all ((UniformDef.of_mem 0 2).imp
          ((UniformDef.of_mem 1 0).imp
            ((uDef_isModelCardinalSet.mono fun _ h ↦ h.isTransitiveClass).relabel ![0]).not))))))

/-- `M.IsModelRegularCardinalSet` is uniformly definable across `ZF`-models. -/
theorem uDef_isModelRegularCardinalSet :
    UniformDef IsZFModel.{u} 1 (fun M xs ↦ M.IsModelRegularCardinalSet (xs 0).val) :=
  UniformDef.congr (fun M hM xs ↦ by
    simp only [IsModelRegularCardinalSet, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact ⟨fun h ↦ ⟨⟨_, hM.pfa_omega0_mem⟩, rfl, h⟩, fun ⟨om, hom, h⟩ ↦ hom ▸ h⟩
    · have htr := hM.isTransitiveClass
      constructor
      · intro h y hy f hf
        obtain ⟨z, hzx, hz⟩ := h y.val hy f.val f.property hf
        exact ⟨⟨z, htr.mem_of_mem (xs 0).property hzx⟩, hzx,
          fun a ha c hc hac ↦ hz a.val ha c.val hc hac⟩
      · intro h y hy f hfM hf
        have hyM := htr.mem_of_mem (xs 0).property hy
        obtain ⟨z, hzx, hz⟩ := h ⟨y, hyM⟩ hy ⟨f, hfM⟩ hf
        exact ⟨z.val, hzx, fun a ha c hc hac ↦
          hz ⟨a, htr.mem_of_mem hyM ha⟩ ha ⟨c, htr.mem_of_mem (xs 0).property hc⟩ hc hac⟩) <|
    (uDef_isModelCardinalSet.mono fun _ h ↦ h.isTransitiveClass).and <|
      (UniformDef.ex (((uDef_isOmega.mono fun _ h ↦ h.isTransitiveClass).relabel ![0]).and
        ((UniformDef.of_eq 0 1).or (UniformDef.of_mem 0 1)))).and <|
      UniformDef.all ((UniformDef.of_mem 0 1).imp (UniformDef.all
        (((uDef_isFunc.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 2, 0]).imp
          (UniformDef.ex ((UniformDef.of_mem 0 3).and (UniformDef.all ((UniformDef.of_mem 0 3).imp
            (UniformDef.all ((UniformDef.of_mem 0 5).imp
              (((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 0, 3]).imp
                ((UniformDef.of_eq 2 0).or (UniformDef.of_mem 2 0)).not))))))))))

end UniformCardDef

end ZFClass
