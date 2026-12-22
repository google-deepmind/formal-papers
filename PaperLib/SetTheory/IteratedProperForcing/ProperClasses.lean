module

public import PaperLib.SetTheory.IteratedProperForcing.ProperCover

/-!
# Standard Classes of Internal Proper Forcing and the Collapse Poset

This module establishes the fundamental classes of internal proper forcing (`IsModelProper`) inside
any transitive $\mathrm{ZFC}$ model `M`, together with the countable-conditions collapse forcing
$\mathrm{Col}(\omega_1^M, \beta)$:

1. **General closure clubs**: `ZFClass.IsZFCModel.isModelClub_closed_under_family` shows that
   subsets of `[H]^ω` containing a countable base `Y₀` and closed under a unary countable-valued
   operator `F : H → [H]^ω` and a binary operator `G : H × H → H` form an `M`-club.
2. **Countable, trivial, ccc, and `σ`-closed forcing are proper**:
   - `ZFClass.IsZFCModel.isModelCountable_omega0`, `ZFClass.IsZFCModel.isModelCountable_singleton`
   - `ZFClass.IsZFCModel.exists_surj_omega_of_isModelCountable`
   - `ZFClass.IsZFCModel.isModelProper_of_isModelCountable`
   - `ZFClass.IsZFCModel.isModelProper_trivial`
   - `ZFClass.IsZFCModel.isModelProper_of_hasModelCCC`
   - `ZFClass.IsModelSigmaClosed` and `ZFClass.IsZFCModel.isModelProper_of_isModelSigmaClosed`
3. **Countable-conditions collapse forcing `Col(ω₁^M, β)`**:
   `ZFClass.collapsePoset`, `ZFClass.collapseLe` — shown to be an `M`-`σ`-closed (hence `M`-proper)
   forcing poset of `M`-cardinality `< κ` whenever `κ` is $M$-supercompact and `β < κ`, which
   generically adds an injection `β.toZFSet → (M.modelOmegaOne).toZFSet` in `M[G]`.
-/

@[expose] public section

universe u

namespace ZFClass

section ClosureClubs

/-- `Ordinal.omega0.toZFSet` is `M`-countable in any `M.IsZFCModel`. -/
theorem IsZFCModel.isModelCountable_omega0 {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    M.IsModelCountable Ordinal.omega0.toZFSet := by
  rw [hM.isModelCountable_iff_modelCard_le_omega0 hM.isZFModel.pfa_omega0_mem]
  exact hM.modelCard_toZFSet_le hM.isZFModel.pfa_omega0_mem

/-- Any singleton `{x}` of an element `x ∈ M` is `M`-countable. -/
theorem IsZFCModel.isModelCountable_singleton {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x : ZFSet.{u}} (hxM : x ∈ M) : M.IsModelCountable ({x} : ZFSet.{u}) := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hsM : ({x} : ZFSet.{u}) ∈ M := hrud.singleton_mem hxM
  rw [hM.isModelCountable_iff_modelCard_le_omega0 hsM]
  have h1lt : (1 : Ordinal.{u}) < Ordinal.omega0 := by
    exact_mod_cast Ordinal.natCast_lt_omega0 1
  have h0lt : (0 : Ordinal.{u}) < Ordinal.omega0 := by
    exact_mod_cast Ordinal.natCast_lt_omega0 0
  have h1M : (1 : Ordinal.{u}).toZFSet ∈ M := hzf.ord_mem_of_lt h1lt hzf.pfa_omega0_mem
  have h01 : (0 : Ordinal.{u}).toZFSet ∈ (1 : Ordinal.{u}).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (by simp)
  have hInj : ZFSet.IsZFInjection ({x} : ZFSet.{u}) (1 : Ordinal.{u}).toZFSet
      {ZFSet.pair x (0 : Ordinal.{u}).toZFSet} :=
    ⟨⟨fun w hw ↦ by
      rw [ZFSet.mem_singleton.mp hw]
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, h01⟩,
      fun a ha ↦ ⟨(0 : Ordinal.{u}).toZFSet, by
        rw [ZFSet.mem_singleton.mp ha]; exact ZFSet.mem_singleton.mpr rfl,
        fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩,
      fun x₁ hx₁ x₂ hx₂ _ _ _ ↦
        (ZFSet.mem_singleton.mp hx₁).trans (ZFSet.mem_singleton.mp hx₂).symm⟩
  have hfM : ({ZFSet.pair x (0 : Ordinal.{u}).toZFSet} : ZFSet.{u}) ∈ M :=
    hrud.singleton_mem (hrud.pair_mem hxM (hzf.ord_mem_of_lt h0lt hzf.pfa_omega0_mem))
  exact (((hM.modelCard_le_iff_exists_injection hsM h1M).mpr ⟨_, hfM, hInj⟩).trans
    (hM.modelCard_toZFSet_le h1M)).trans h1lt.le

/-- Any nonempty `M`-countable set `A` admits a surjection `e : ω → A` inside `M`. -/
theorem IsZFCModel.exists_surj_omega_of_isModelCountable {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A a₀ : ZFSet.{u}} (hAcnt : M.IsModelCountable A) (ha₀ : a₀ ∈ A) :
    ∃ e ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet A e ∧
      ∀ a ∈ A, ∃ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet a ∈ e := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hAM, f, hfM, hfInj⟩ := hAcnt
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have ha₀M : a₀ ∈ M := htr.mem_of_mem hAM ha₀
  let e := (Ordinal.omega0.toZFSet.prod A).sep fun w ↦
    ∃ n ∈ Ordinal.omega0.toZFSet, ∃ a ∈ A, w = ZFSet.pair n a ∧
      (ZFSet.pair a n ∈ f ∨ (¬ ∃ a' ∈ A, ZFSet.pair a' n ∈ f) ∧ a = a₀)
  have heM : e ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨n, hn, a, ha, hw, h⟩
        refine ⟨⟨n, htr.mem_of_mem hωM hn⟩, hn, ⟨a, htr.mem_of_mem hAM ha⟩, ha, hw, h.imp id ?_⟩
        rintro ⟨hne, haEq⟩
        exact ⟨fun ⟨a', ha', haf⟩ ↦ hne ⟨a'.val, ha', haf⟩, haEq⟩
      · rintro ⟨n, hn, a, ha, hw, h⟩
        refine ⟨n.val, hn, a.val, ha, hw, h.imp id ?_⟩
        rintro ⟨hne, haEq⟩
        exact ⟨fun ⟨a', ha', haf⟩ ↦ hne ⟨⟨a', htr.mem_of_mem hAM ha'⟩, ha', haf⟩, haEq⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        (mDef_pairMem_const htr ⟨f, hfM⟩ 0 1).or <|
          (ModelDef.not <| ModelDef.ex <|
            (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and (mDef_pairMem_const htr ⟨f, hfM⟩ 0 2)).and
            (mDef_eq_const 0 ⟨a₀, ha₀M⟩)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hωM hAM)
  have heFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet A e := by
    refine ⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩
    by_cases hEx : ∃ a' ∈ A, ZFSet.pair a' n ∈ f
    · obtain ⟨a, ha, haf⟩ := hEx
      refine ⟨a, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, ha⟩, n, hn, a, ha, rfl, .inl haf⟩,
        fun b hb ↦ ?_⟩
      obtain ⟨_, n', _, b', hb', hEq, hcase⟩ := ZFSet.mem_sep.mp hb
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hcase with hbf | ⟨hne, _⟩
      · exact hfInj.2 b hb' a ha n hbf haf
      · exact (hne ⟨a, ha, haf⟩).elim
    · refine ⟨a₀, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hn, ha₀⟩, n, hn, a₀, ha₀, rfl, .inr ⟨hEx, rfl⟩⟩, fun b hb ↦ ?_⟩
      obtain ⟨_, n', _, b', hb', hEq, hcase⟩ := ZFSet.mem_sep.mp hb
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hcase with hbf | ⟨_, hbEq⟩
      · exact (hEx ⟨b, hb', hbf⟩).elim
      · exact hbEq
  refine ⟨e, heM, heFunc, fun a ha ↦ ?_⟩
  obtain ⟨w, haw, _⟩ := hfInj.1.2 a ha
  have hwω : w ∈ Ordinal.omega0.toZFSet := (ZFSet.pair_mem_prod.mp (hfInj.1.1 haw)).2
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hwω
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
  exact ⟨n, ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨hwω, ha⟩, _, hwω, a, ha, rfl, .inl haw⟩⟩

/-- **General Closure Club Lemma**: given `H ∈ M`, an `M`-countable base `Y₀ ⊆ H`, a unary
operator `F : H → powersetM M H` with countable values, and a binary operator `G : H × H → H`,
the family of `M`-countable subsets of `H` containing `Y₀` and closed under `F` and `G` forms an
`M`-club in `[H]^ω`. -/
theorem IsZFCModel.isModelClub_closed_under_family {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H Y₀ F G : ZFSet.{u}} (hHM : H ∈ M) (hY₀M : Y₀ ∈ M) (hY₀sub : Y₀ ⊆ H)
    (hY₀cnt : M.IsModelCountable Y₀)
    (hFM : F ∈ M) (hFFunc : ZFSet.IsFunc H (M.powersetM H) F)
    (hFcnt : ∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp F a))
    (hGM : G ∈ M) (hGFunc : ZFSet.IsFunc (H.prod H) H G) :
    let C := (M.powersetM H).sep fun X ↦
      M.IsModelCountable X ∧ Y₀ ⊆ X ∧
      (∀ a ∈ X, ∀ W, ZFSet.pair a W ∈ F → W ⊆ X) ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ c, ZFSet.pair (ZFSet.pair a b) c ∈ G → c ∈ X)
    C ∈ M ∧ M.IsModelClub H C := by
  intro C
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hPHM : M.powersetM H ∈ M := hzf.powersetM_mem hHM
  have hPairG : ModelDef M 3 (fun xs ↦
      ZFSet.pair (ZFSet.pair (xs 0).val (xs 1).val) (xs 2).val ∈ G) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun hG ↦ ⟨⟨ZFSet.pair (xs 0).val (xs 1).val, hrud.pair_mem (xs 0).property
          (xs 1).property⟩, rfl, hG⟩,
        fun ⟨w, hw, hG⟩ ↦ hw ▸ hG⟩) <|
      ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 2, 0]).and
        (mDef_pairMem_const htr ⟨G, hGM⟩ 0 3)
  have hCM : C ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
      · constructor
        · intro h a ha W hW haW
          exact h a.val ha W.val haW
        · intro h a ha W haW
          have hWM : W ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hFM haW)
          exact h ⟨a, htr.mem_of_mem (xs 0).property ha⟩ ha ⟨W, hWM⟩
            (ZFSet.pair_mem_prod.mp (hFFunc.1 haW)).2 haW
      · constructor
        · intro h a ha b hb c hc hG
          exact h a.val ha b.val hb c.val hG
        · intro h a ha b hb c hG
          have hcM : c ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hGM hG)
          exact h ⟨a, htr.mem_of_mem (xs 0).property ha⟩ ha ⟨b, htr.mem_of_mem
              (xs 0).property hb⟩ hb
            ⟨c, hcM⟩ (ZFSet.pair_mem_prod.mp (hGFunc.1 hG)).2 hG) <|
      (uDef_isModelCountable.toModelDef hzf).and <|
      (((uDef_sub.toModelDef htr).fix ⟨Y₀, hY₀M⟩).relabel ![0]).and <|
      (ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
        ModelDef.all <| (ModelDef.of_mem_const 0 ⟨M.powersetM H, hPHM⟩).imp <|
          (mDef_pairMem_const htr ⟨F, hFM⟩ 1 0).imp
            ((uDef_sub.toModelDef htr).relabel ![0, 2])).and <|
      (ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
        ModelDef.all <| (ModelDef.of_mem 0 2).imp <|
          ModelDef.all <| (ModelDef.of_mem_const 0 ⟨H, hHM⟩).imp <|
            (hPairG.relabel ![2, 1, 0]).imp (ModelDef.of_mem 0 3))).sep_mem
      htr hzf.satisfiesComprehension hPHM
  refine ⟨hCM, ?_, ?_, ?_⟩
  · intro X hXC
    obtain ⟨hXP, hXcnt, _⟩ := ZFSet.mem_sep.mp hXC
    exact ⟨(mem_powersetM_iff.mp hXP).1, hXcnt⟩
  · intro Y hYM hYH hYcnt
    let Y' := Y ∪ Y₀
    have hY'M : Y' ∈ M := hrud.union_mem hYM hY₀M
    have hY'H : Y' ⊆ H := fun z hz ↦ (ZFSet.mem_union.mp hz).elim (fun h ↦ hYH h) (fun h ↦ hY₀sub h)
    have hY'cnt : M.IsModelCountable Y' := hM.pfa_countable_union hYcnt hY₀cnt
    let step : ZFSet.{u} → ZFSet.{u} := fun Z ↦
      Z ∪ H.sep fun z ↦
        (∃ a ∈ Z, ∃ W ∈ M.powersetM H, ZFSet.pair a W ∈ F ∧ z ∈ W) ∨
        (∃ a ∈ Z, ∃ b ∈ Z, ZFSet.pair (ZFSet.pair a b) z ∈ G)
    have hstepBodyDef : ModelDef M 2 fun xs ↦
        (∃ a ∈ (xs 0).val, ∃ W ∈ M.powersetM H, ZFSet.pair a W ∈ F ∧ (xs 1).val ∈ W) ∨
        (∃ a ∈ (xs 0).val, ∃ b ∈ (xs 0).val, ZFSet.pair (ZFSet.pair a b) (xs 1).val ∈ G) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine or_congr ?_ ?_
        · exact ⟨fun ⟨a, ha, W, hW, haW, hzW⟩ ↦
              ⟨⟨a, htr.mem_of_mem (xs 0).property ha⟩, ha, ⟨W, htr.mem_of_mem hPHM hW⟩, hW, haW,
                  hzW⟩,
            fun ⟨a, ha, W, hW, haW, hzW⟩ ↦ ⟨a.val, ha, W.val, hW, haW, hzW⟩⟩
        · exact ⟨fun ⟨a, ha, b, hb, hG⟩ ↦
              ⟨⟨a, htr.mem_of_mem (xs 0).property ha⟩, ha, ⟨b, htr.mem_of_mem
                  (xs 0).property hb⟩, hb, hG⟩,
            fun ⟨a, ha, b, hb, hG⟩ ↦ ⟨a.val, ha, b.val, hb, hG⟩⟩) <|
        (ModelDef.ex <| (ModelDef.of_mem 0 1).and <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.powersetM H, hPHM⟩).and <|
            (mDef_pairMem_const htr ⟨F, hFM⟩ 1 0).and (ModelDef.of_mem 3 0)).or
        (ModelDef.ex <| (ModelDef.of_mem 0 1).and <|
          ModelDef.ex <| (ModelDef.of_mem 0 2).and (hPairG.relabel ![1, 0, 3]))
    have hstepMem : ∀ Z ∈ M, step Z ∈ M := fun Z hZM ↦
      hrud.union_mem hZM <| (ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) (hstepBodyDef.fix ⟨Z, hZM⟩)).sep_mem
        htr hzf.satisfiesComprehension hHM
    have hstepDef : ModelDef M 2 fun xs ↦ (xs 1).val = step (xs 0).val :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro hEq z
          rw [hEq]; dsimp only [step]; rw [ZFSet.mem_union, ZFSet.mem_sep]
        · intro hiff
          refine ZFSet.ext fun z ↦ ?_
          dsimp only [step]; rw [ZFSet.mem_union, ZFSet.mem_sep]
          constructor
          · intro hz
            exact (hiff ⟨z, htr.mem_of_mem (xs 1).property hz⟩).mp hz
          · rintro (hzZ | ⟨hzH, hbody⟩)
            · exact (hiff ⟨z, htr.mem_of_mem (xs 0).property hzZ⟩).mpr (.inl hzZ)
            · exact (hiff ⟨z, htr.mem_of_mem hHM hzH⟩).mpr (.inr ⟨hzH, hbody⟩)) <|
        ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
          (ModelDef.of_mem 0 1).or <|
            (ModelDef.of_mem_const 0 ⟨H, hHM⟩).and (hstepBodyDef.relabel ![1, 0])
    have hstepKeep : ∀ Z ∈ M, Z ⊆ H → M.IsModelCountable Z →
        step Z ⊆ H ∧ M.IsModelCountable (step Z) := fun Z hZM hZH hZcnt ↦ by
      have hsub : step Z ⊆ H := fun z hz ↦
        (ZFSet.mem_union.mp hz).elim (fun h ↦ hZH h) (fun h ↦ (ZFSet.mem_sep.mp h).1)
      let Fz := ZFSet.zfRestrict F Z
      have hFzM : Fz ∈ M := hzf.zfRestrict_mem hFM hZM
      have hFzFunc : ZFSet.IsFunc Z (M.powersetM H) Fz :=
        ⟨fun w hw ↦ by
          obtain ⟨hab, a, haZ, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
          exact ZFSet.pair_mem_prod.mpr ⟨haZ, (ZFSet.pair_mem_prod.mp (hFFunc.1 hab)).2⟩,
         fun a ha ↦ by
          obtain ⟨W, haW, huniq⟩ := hFFunc.2 a (hZH ha)
          exact ⟨W, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨haW, ha⟩,
            fun W' hW' ↦ huniq W' (ZFSet.pair_mem_zfRestrict_iff.mp hW').1⟩⟩
      have hU₁cnt : M.IsModelCountable (ZFSet.sUnion (ZFSet.pfaRn Fz)) :=
        hM.pfa_countable_sUnion (hM.isModelCountable_zfRan_of_isFunc hZcnt hFzM hFzFunc)
          fun W hW ↦ by
            obtain ⟨a, haW⟩ := ZFSet.pfa_mem_ran_i.mp hW
            obtain ⟨haWF, haZ⟩ := ZFSet.pair_mem_zfRestrict_iff.mp haW
            have hWeq : W = ZFSet.zfApp F a :=
              (ZFSet.zfApp_eq_of_pair_mem hFFunc.isZFPartialFunc haWF).symm
            exact hWeq ▸ hFcnt a (hZH haZ)
      let Gz := ZFSet.zfRestrict G (Z.prod Z)
      have hZZM : Z.prod Z ∈ M := hrud.prod_mem hZM hZM
      have hZZcnt : M.IsModelCountable (Z.prod Z) := by
        rw [hM.isModelCountable_iff_modelCard_le_omega0 hZZM]
        exact hM.modelCard_prod_le hZM hZM le_rfl hM.isInnerModelCardinal_omega0
          ((hM.isModelCountable_iff_modelCard_le_omega0 hZM).mp hZcnt)
          ((hM.isModelCountable_iff_modelCard_le_omega0 hZM).mp hZcnt)
      have hGzM : Gz ∈ M := hzf.zfRestrict_mem hGM hZZM
      have hGzFunc : ZFSet.IsFunc (Z.prod Z) H Gz :=
        ⟨fun w hw ↦ by
          obtain ⟨habc, ab, hab, c, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
          exact ZFSet.pair_mem_prod.mpr ⟨hab, (ZFSet.pair_mem_prod.mp (hGFunc.1 habc)).2⟩,
         fun ab hab ↦ by
          obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hab
          obtain ⟨c, habc, huniq⟩ := hGFunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hZH ha, hZH hb⟩)
          exact ⟨c, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨habc, hab⟩,
            fun c' hc' ↦ huniq c' (ZFSet.pair_mem_zfRestrict_iff.mp hc').1⟩⟩
      have hU₂cnt : M.IsModelCountable (ZFSet.pfaRn Gz) :=
        hM.isModelCountable_zfRan_of_isFunc hZZcnt hGzM hGzFunc
      have hEq : step Z = Z ∪ (ZFSet.sUnion (ZFSet.pfaRn Fz) ∪ ZFSet.pfaRn Gz) := by
        ext z
        simp only [step, ZFSet.mem_union, ZFSet.mem_sep, ZFSet.mem_sUnion, ZFSet.pfa_mem_ran_i]
        constructor
        · rintro (hz | ⟨_, ⟨a, ha, W, _, haW, hzW⟩ | ⟨a, ha, b, hb, hG⟩⟩)
          · exact .inl hz
          · exact .inr (.inl ⟨W, ⟨a, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨haW, ha⟩⟩, hzW⟩)
          · exact .inr (.inr ⟨ZFSet.pair a b,
              ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hG, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩⟩)
        · rintro (hz | ⟨W, ⟨a, haW'⟩, hzW⟩ | ⟨ab, hG'⟩)
          · exact .inl hz
          · obtain ⟨haW, ha⟩ := ZFSet.pair_mem_zfRestrict_iff.mp haW'
            have hWP := (ZFSet.pair_mem_prod.mp (hFFunc.1 haW)).2
            exact .inr ⟨(mem_powersetM_iff.mp hWP).1 hzW, .inl ⟨a, ha, W, hWP, haW, hzW⟩⟩
          · obtain ⟨hG, hab⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hG'
            obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hab
            exact .inr ⟨(ZFSet.pair_mem_prod.mp (hGFunc.1 hG)).2, .inr ⟨a, ha, b, hb, hG⟩⟩
      exact ⟨hsub, hEq ▸ hM.pfa_countable_union hZcnt (hM.pfa_countable_union hU₁cnt hU₂cnt)⟩
    obtain ⟨seq, U, _, hUM, _, hseqMono, hUeq, hUH, hY'U, hUcnt, hUstep⟩ :=
      hM.exists_omega_iter_union hY'M hY'H hY'cnt hstepMem hstepDef
        (fun _ _ _ hz ↦ ZFSet.mem_union.mpr (.inl hz)) hstepKeep
    have hUC : U ∈ C := by
      refine ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨hUH, hUM⟩, hUcnt,
        fun z hz ↦ hY'U (ZFSet.mem_union.mpr (.inr hz)), ?_, ?_⟩
      · intro a haU W haWF z hzW
        rw [hUeq] at haU
        obtain ⟨_, n, X, hnX, haX⟩ := ZFSet.mem_sep.mp haU
        have hWP := (ZFSet.pair_mem_prod.mp (hFFunc.1 haWF)).2
        exact hUstep n X hnX (ZFSet.mem_union.mpr
          (.inr (ZFSet.mem_sep.mpr ⟨(mem_powersetM_iff.mp hWP).1 hzW,
            .inl ⟨a, haX, W, hWP, haWF, hzW⟩⟩)))
      · intro a haU b hbU c habc
        rw [hUeq] at haU hbU
        obtain ⟨_, n₁, X₁, hn₁, haX₁⟩ := ZFSet.mem_sep.mp haU
        obtain ⟨_, n₂, X₂, hn₂, hbX₂⟩ := ZFSet.mem_sep.mp hbU
        rcases le_total n₁ n₂ with hle | hle
        · have haX₂ : a ∈ X₂ := hseqMono n₁ n₂ hle X₁ X₂ hn₁ hn₂ haX₁
          exact hUstep n₂ X₂ hn₂ (ZFSet.mem_union.mpr
            (.inr (ZFSet.mem_sep.mpr ⟨(ZFSet.pair_mem_prod.mp (hGFunc.1 habc)).2,
              .inr ⟨a, haX₂, b, hbX₂, habc⟩⟩)))
        · have hbX₁ : b ∈ X₁ := hseqMono n₂ n₁ hle X₂ X₁ hn₂ hn₁ hbX₂
          exact hUstep n₁ X₁ hn₁ (ZFSet.mem_union.mpr
            (.inr (ZFSet.mem_sep.mpr ⟨(ZFSet.pair_mem_prod.mp (hGFunc.1 habc)).2,
              .inr ⟨a, haX₁, b, hbX₁, habc⟩⟩)))
    exact ⟨U, hUC, fun z hz ↦ hY'U (ZFSet.mem_union.mpr (.inl hz))⟩
  · intro f hfM hfFunc hfMono
    let U := H.sep fun z ↦
      ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X
    have hUeq : U = ZFSet.sUnion (ZFSet.pfaRn f) := by
      ext z
      simp only [U, ZFSet.mem_sep, ZFSet.mem_sUnion, ZFSet.pfa_mem_ran_i]
      constructor
      · rintro ⟨_, n, X, hnX, hzX⟩
        exact ⟨X, ⟨(n : Ordinal.{u}).toZFSet, hnX⟩, hzX⟩
      · rintro ⟨X, ⟨w, hwX⟩, hzX⟩
        have hwω := (ZFSet.pair_mem_prod.mp (hfFunc.1 hwX)).1
        have hXC := (ZFSet.pair_mem_prod.mp (hfFunc.1 hwX)).2
        obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hwω
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact ⟨(mem_powersetM_iff.mp (ZFSet.mem_sep.mp hXC).1).1 hzX, n, X, hwX, hzX⟩
    have hUcnt : M.IsModelCountable U := hUeq ▸ hM.pfa_countable_sUnion
      (hM.isModelCountable_zfRan_of_isFunc hM.isModelCountable_omega0 hfM hfFunc)
      fun X hX ↦ by
        obtain ⟨w, hwX⟩ := ZFSet.pfa_mem_ran_i.mp hX
        exact (ZFSet.mem_sep.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hwX)).2).2.1
    refine ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hUcnt.1⟩, hUcnt, ?_, ?_, ?_⟩
    · intro z hzY₀
      obtain ⟨X₀, h0X₀, _⟩ := hfFunc.2 ((0 : ℕ) : Ordinal.{u}).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0))
      have hX₀C := (ZFSet.pair_mem_prod.mp (hfFunc.1 h0X₀)).2
      exact ZFSet.mem_sep.mpr ⟨hY₀sub hzY₀, 0, X₀, h0X₀, (ZFSet.mem_sep.mp hX₀C).2.2.1 hzY₀⟩
    · intro a haU W haWF z hzW
      obtain ⟨_, n, X, hnX, haX⟩ := ZFSet.mem_sep.mp haU
      have hXC := (ZFSet.pair_mem_prod.mp (hfFunc.1 hnX)).2
      exact ZFSet.mem_sep.mpr
        ⟨(mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 haWF)).2).1 hzW,
          n, X, hnX, (ZFSet.mem_sep.mp hXC).2.2.2.1 a haX W haWF hzW⟩
    · intro a haU b hbU c habc
      obtain ⟨_, n₁, X₁, hn₁, haX₁⟩ := ZFSet.mem_sep.mp haU
      obtain ⟨_, n₂, X₂, hn₂, hbX₂⟩ := ZFSet.mem_sep.mp hbU
      rcases le_total n₁ n₂ with hle | hle
      · have hX₂C := (ZFSet.pair_mem_prod.mp (hfFunc.1 hn₂)).2
        exact ZFSet.mem_sep.mpr ⟨(ZFSet.pair_mem_prod.mp (hGFunc.1 habc)).2,
          n₂, X₂, hn₂, (ZFSet.mem_sep.mp hX₂C).2.2.2.2 a (hfMono n₁ n₂ hle X₁ X₂ hn₁ hn₂ haX₁)
            b hbX₂ c habc⟩
      · have hX₁C := (ZFSet.pair_mem_prod.mp (hfFunc.1 hn₁)).2
        exact ZFSet.mem_sep.mpr ⟨(ZFSet.pair_mem_prod.mp (hGFunc.1 habc)).2,
          n₁, X₁, hn₁, (ZFSet.mem_sep.mp hX₁C).2.2.2.2 a haX₁
            b (hfMono n₂ n₁ hle X₂ X₁ hn₂ hn₁ hbX₂) c habc⟩

end ClosureClubs

section ProperClasses

/-- Every `M`-countable forcing poset is `M`-proper. -/
theorem IsZFCModel.isModelProper_of_isModelCountable {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    (hcnt : M.IsModelCountable pSet) : M.IsModelProper pSet leSet one := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  rw [hM.isModelProper_iff_isModelProperOn_base]
  refine ⟨hP, hpM, hleM, honeM, ?_⟩
  let H := properBase M pSet
  have hHM : H ∈ M := hzf.properBase_mem hpM
  have honeH : one ∈ H := subset_properBase M pSet hP.1
  let F := H.prod ({∅} : ZFSet.{u})
  let G := (H.prod H).prod ({one} : ZFSet.{u})
  have hFM : F ∈ M := hrud.prod_mem hHM (hrud.singleton_mem hrud.1)
  have hGM : G ∈ M := hrud.prod_mem (hrud.prod_mem hHM hHM) (hrud.singleton_mem honeM)
  have hFFunc : ZFSet.IsFunc H (M.powersetM H) F :=
    ⟨fun w hw ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
      rw [ZFSet.mem_singleton.mp hb]
      exact ZFSet.pair_mem_prod.mpr ⟨ha, mem_powersetM_iff.mpr ⟨ZFSet.empty_subset _, hrud.1⟩⟩,
     fun a ha ↦ ⟨∅, ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_singleton.mpr rfl⟩,
       fun b hb ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hb).2⟩⟩
  have hFcnt : ∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp F a) := fun a ha ↦ by
    have hEq : ZFSet.zfApp F a = ∅ :=
      (ZFSet.zfApp_eq_of_pair_mem hFFunc.isZFPartialFunc
        (ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_singleton.mpr rfl⟩))
    rw [hEq]
    exact ⟨hrud.1, ∅, hrud.1, ⟨⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩⟩
  have hGFunc : ZFSet.IsFunc (H.prod H) H G :=
    ⟨fun w hw ↦ by
      obtain ⟨ab, hab, c, hc, rfl⟩ := ZFSet.mem_prod.mp hw
      rw [ZFSet.mem_singleton.mp hc]
      exact ZFSet.pair_mem_prod.mpr ⟨hab, honeH⟩,
     fun ab hab ↦ ⟨one, ZFSet.pair_mem_prod.mpr ⟨hab, ZFSet.mem_singleton.mpr rfl⟩,
       fun c hc ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hc).2⟩⟩
  obtain ⟨hCM, hCclub⟩ := hM.isModelClub_closed_under_family hHM hpM (subset_properBase M pSet)
    hcnt hFM hFFunc hFcnt hGM hGFunc
  refine ⟨_, hCM, hCclub, fun X hXC p hpX hpP ↦ ⟨p, hpP, hP.2.2.1 p hpP, ?_⟩⟩
  have hpSubX : pSet ⊆ X := (ZFSet.mem_sep.mp hXC).2.2.1
  intro D hDX hDdense r hrP _
  obtain ⟨d, hdD, hdr⟩ := hDdense.2 r hrP
  exact ⟨d, hdD, hpSubX (hDdense.1 hdD), d, hDdense.1 hdD, hdr, hP.2.2.1 d (hDdense.1 hdD)⟩

/-- Any singleton trivial forcing poset `({one}, {pair one one}, one)` in `M` is `M`-proper. -/
theorem IsZFCModel.isModelProper_trivial {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {one : ZFSet.{u}} (honeM : one ∈ M) :
    M.IsModelProper ({one} : ZFSet.{u}) ({ZFSet.pair one one} : ZFSet.{u}) one := by
  let hrud := hM.isZFModel.isRudimentaryClosed
  have hP : ZFSet.IsZFForcingPoset ({one} : ZFSet.{u}) ({ZFSet.pair one one} : ZFSet.{u}) one :=
    ⟨ZFSet.mem_singleton.mpr rfl,
     fun w hw ↦ by
       rw [ZFSet.mem_singleton.mp hw]
       exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl⟩,
     fun x hx ↦ by rw [ZFSet.mem_singleton.mp hx]; exact ZFSet.mem_singleton.mpr rfl,
     fun x hx _ _ z hz _ _ ↦ by
       rw [ZFSet.mem_singleton.mp hx, ZFSet.mem_singleton.mp hz]; exact ZFSet.mem_singleton.mpr rfl,
     fun x hx ↦ by rw [ZFSet.mem_singleton.mp hx]; exact ZFSet.mem_singleton.mpr rfl⟩
  exact hM.isModelProper_of_isModelCountable hP (hrud.singleton_mem honeM)
    (hrud.singleton_mem (hrud.pair_mem honeM honeM)) honeM (hM.isModelCountable_singleton honeM)

/-- Every `M`-ccc forcing poset is `M`-proper. -/
theorem IsZFCModel.isModelProper_of_hasModelCCC {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hccc : M.HasModelCCC pSet leSet one) :
    M.IsModelProper pSet leSet one := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hP, hpM, hleM, honeM, _, hAnt⟩ := hccc
  rw [hM.isModelProper_iff_isModelProperOn_base]
  refine ⟨hP, hpM, hleM, honeM, ?_⟩
  let H := properBase M pSet
  have hHM : H ∈ M := hzf.properBase_mem hpM
  have hPHM : M.powersetM H ∈ M := hzf.powersetM_mem hHM
  have honeH : one ∈ H := subset_properBase M pSet hP.1
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun D A ↦
    (IsModelDenseSubset pSet leSet D ∧ IsModelAntichain pSet leSet A ∧ A ⊆ D ∧
      ∀ d ∈ D, ∃ a ∈ A, IsModelCompat pSet leSet d a) ∨
    (¬ IsModelDenseSubset pSet leSet D ∧ A = ∅)
  have hDenseDef : ModelDef M 1 fun xs ↦ IsModelDenseSubset pSet leSet (xs 0).val :=
    ((uDef_isDense.toModelDef htr).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩
  have hAntDef : ModelDef M 1 fun xs ↦ IsModelAntichain pSet leSet (xs 0).val :=
    ((uDef_isModelAntichain.toModelDef htr).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩
  have hCompatDef : ModelDef M 2 fun xs ↦ IsModelCompat pSet leSet (xs 0).val (xs 1).val :=
    ((uDef_isModelCompat.toModelDef htr).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩
  have hRDef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, R]
      refine or_congr_left (and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩)
      · obtain ⟨a, ha, hc⟩ := h d.val hd
        exact ⟨⟨a, htr.mem_of_mem (xs 1).property ha⟩, ha, hc⟩
      · obtain ⟨a, ha, hc⟩ := h ⟨d, htr.mem_of_mem (xs 0).property hd⟩ hd
        exact ⟨a.val, ha, hc⟩) <|
      ((hDenseDef.relabel ![0]).and <| (hAntDef.relabel ![1]).and <|
        ((uDef_sub.toModelDef htr).relabel ![1, 0]).and <|
        ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
          ModelDef.ex <| (ModelDef.of_mem 0 3).and (hCompatDef.relabel ![1, 0])).or
      ((ModelDef.not (hDenseDef.relabel ![0])).and (mDef_eq_const 1 ⟨∅, hrud.1⟩))
  have hRtot : ∀ D ∈ H, ∃ A ∈ M.powersetM H, R D A := fun D hDH ↦ by
    by_cases hD : IsModelDenseSubset pSet leSet D
    · obtain ⟨A, hAM, hAD, hAant, hAmax⟩ :=
        hM.exists_maxAntichain_subset hP hpM hleM (htr.mem_of_mem hHM hDH) hD.1
      exact ⟨A, mem_powersetM_iff.mpr
        ⟨fun a ha ↦ subset_properBase M pSet (hD.1 (hAD ha)), hAM⟩,
        .inl ⟨hD, hAant, hAD, hAmax⟩⟩
    · exact ⟨∅, mem_powersetM_iff.mpr ⟨ZFSet.empty_subset _, hrud.1⟩, .inr ⟨hD, rfl⟩⟩
  obtain ⟨F, hFM, hFFunc, hFR⟩ := hM.pfa_exists_choice hHM hPHM hRDef hRtot
  have hFDom : ZFSet.pfaDm F = H := (ZFSet.isFunc_iff_partialFunc.mp hFFunc).2.1
  have hFcnt : ∀ D ∈ H, M.IsModelCountable (ZFSet.zfApp F D) := fun D hDH ↦ by
    have hpair := ZFSet.pair_zfApp_mem (hFDom.symm ▸ hDH)
    have hAM : ZFSet.zfApp F D ∈ M :=
      (mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 hpair)).2).2
    rcases hFR D hDH _ hpair with ⟨_, hAant, _, _⟩ | ⟨_, hEq⟩
    · obtain ⟨α, hαω1, f, hfM, hfInj⟩ := hAnt _ hAM hAant.1
        (fun p hp q hq hne h ↦ hAant.2 p hp q hq hne ⟨hAant.1 hp, hAant.1 hq, h⟩)
      have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hαω1 hzf.pfa_omegaOne_spec.2.1.1
      have hcard : M.modelCard (ZFSet.zfApp F D) < M.modelOmegaOne :=
        (((hM.modelCard_le_iff_exists_injection hAM hαM).mpr ⟨f, hfM, hfInj⟩).trans
          (hM.modelCard_toZFSet_le hαM)).trans_lt hαω1
      rw [hM.isModelCountable_iff_modelCard_le_omega0 hAM]
      by_contra hlt
      exact not_le_of_gt hcard
        (hzf.pfa_omegaOne_spec.2.2 _ (lt_of_not_ge hlt) (hM.modelCard_spec hAM).1)
    · rw [hEq]
      exact ⟨hrud.1, ∅, hrud.1, ⟨⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
        fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩⟩
  let G := (H.prod H).prod ({one} : ZFSet.{u})
  have hGM : G ∈ M := hrud.prod_mem (hrud.prod_mem hHM hHM) (hrud.singleton_mem honeM)
  have hGFunc : ZFSet.IsFunc (H.prod H) H G :=
    ⟨fun w hw ↦ by
      obtain ⟨ab, hab, c, hc, rfl⟩ := ZFSet.mem_prod.mp hw
      rw [ZFSet.mem_singleton.mp hc]
      exact ZFSet.pair_mem_prod.mpr ⟨hab, honeH⟩,
     fun ab hab ↦ ⟨one, ZFSet.pair_mem_prod.mpr ⟨hab, ZFSet.mem_singleton.mpr rfl⟩,
       fun c hc ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hc).2⟩⟩
  have hempCnt : M.IsModelCountable (∅ : ZFSet.{u}) :=
    ⟨hrud.1, ∅, hrud.1, ⟨⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩⟩
  obtain ⟨hCM, hCclub⟩ := hM.isModelClub_closed_under_family hHM hrud.1 (ZFSet.empty_subset H)
    hempCnt hFM hFFunc hFcnt hGM hGFunc
  refine ⟨_, hCM, hCclub, fun X hXC p hpX hpP ↦ ⟨p, hpP, hP.2.2.1 p hpP, ?_⟩⟩
  intro D hDX hDdense r hrP _
  have hDH : D ∈ H := (mem_powersetM_iff.mp (ZFSet.mem_sep.mp hXC).1).1 hDX
  have hpair := ZFSet.pair_zfApp_mem (hFDom.symm ▸ hDH)
  have hAX : ZFSet.zfApp F D ⊆ X := (ZFSet.mem_sep.mp hXC).2.2.2.1 D hDX _ hpair
  rcases hFR D hDH _ hpair with ⟨_, _, hAD, hAmax⟩ | ⟨hnotD, _⟩
  · obtain ⟨d, hdD, hdr⟩ := hDdense.2 r hrP
    obtain ⟨a, haA, _, _, s, hsP, hsd, hsa⟩ := hAmax d hdD
    exact ⟨a, hAD haA, hAX haA, s, hsP, hP.2.2.2.1 s hsP d (hDdense.1 hdD) r hrP hsd hdr, hsa⟩
  · exact (hnotD hDdense).elim

/-- Internal `σ`-closure (`ω₁`-closure) of a forcing poset `(pSet, leSet, one)` inside `M`: every
descending `ω`-sequence in `M` has a lower bound in `pSet`. -/
def IsModelSigmaClosed (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) : Prop :=
  ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
  ∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet pSet f →
    (∀ n : ℕ, ZFSet.pair (ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)
      (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈ leSet) →
    ∃ q ∈ pSet, ∀ n : ℕ,
      ZFSet.pair q (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈ leSet

@[simp]
theorem isModelSigmaClosed_iff {M : ZFClass.{u}} {pSet leSet one : ZFSet.{u}} :
    M.IsModelSigmaClosed pSet leSet one ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
      ∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet pSet f →
        (∀ n : ℕ, ZFSet.pair (ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)
          (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈ leSet) →
        ∃ q ∈ pSet, ∀ n : ℕ,
          ZFSet.pair q (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈ leSet := Iff.rfl

/-- Every `M`-`σ`-closed forcing poset is `M`-proper. -/
theorem IsZFCModel.isModelProper_of_isModelSigmaClosed {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hsc : M.IsModelSigmaClosed pSet leSet one) :
    M.IsModelProper pSet leSet one := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hP, hpM, hleM, honeM, hLower⟩ := hsc
  rw [hM.isModelProper_iff_isModelProperOn_base]
  refine ⟨hP, hpM, hleM, honeM, ?_⟩
  let H := properBase M pSet
  have hHM : H ∈ M := hzf.properBase_mem hpM
  have honeH : one ∈ H := subset_properBase M pSet hP.1
  have hDenseDef : ModelDef M 1 fun xs ↦ IsModelDenseSubset pSet leSet (xs 0).val :=
    ((uDef_isDense.toModelDef htr).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun w c ↦
    ∃ p ∈ H, ∃ D ∈ H, w = ZFSet.pair p D ∧
      ((p ∈ pSet ∧ IsModelDenseSubset pSet leSet D ∧ c ∈ D ∧ ZFSet.pair c p ∈ leSet) ∨
        (¬ (p ∈ pSet ∧ IsModelDenseSubset pSet leSet D) ∧ c = one))
  have hRDef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, R]
      exact ⟨fun ⟨p, hp, D, hD, hw, h⟩ ↦
          ⟨⟨p, htr.mem_of_mem hHM hp⟩, hp, ⟨D, htr.mem_of_mem hHM hD⟩, hD, hw, h⟩,
        fun ⟨p, hp, D, hD, hw, h⟩ ↦ ⟨p.val, hp, D.val, hD, hw, h⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨H, hHM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨H, hHM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ((ModelDef.of_mem_const 1 ⟨pSet, hpM⟩).and <| (hDenseDef.relabel ![0]).and <|
          (ModelDef.of_mem 3 0).and (mDef_pairMem_const htr ⟨leSet, hleM⟩ 3 1)).or
        ((ModelDef.not <| (ModelDef.of_mem_const 1 ⟨pSet, hpM⟩).and (hDenseDef.relabel ![0])).and
          (mDef_eq_const 3 ⟨one, honeM⟩))
  have hRtot : ∀ w ∈ H.prod H, ∃ c ∈ H, R w c := fun w hw ↦ by
    obtain ⟨p, hpH, D, hDH, rfl⟩ := ZFSet.mem_prod.mp hw
    by_cases hcond : p ∈ pSet ∧ IsModelDenseSubset pSet leSet D
    · obtain ⟨c, hcD, hcp⟩ := hcond.2.2 p hcond.1
      exact ⟨c, subset_properBase M pSet (hcond.2.1 hcD),
        p, hpH, D, hDH, rfl, .inl ⟨hcond.1, hcond.2, hcD, hcp⟩⟩
    · exact ⟨one, honeH, p, hpH, D, hDH, rfl, .inr ⟨hcond, rfl⟩⟩
  obtain ⟨G, hGM, hGFunc, hGR⟩ := hM.pfa_exists_choice (hrud.prod_mem hHM hHM) hHM hRDef hRtot
  let F := H.prod ({∅} : ZFSet.{u})
  have hFM : F ∈ M := hrud.prod_mem hHM (hrud.singleton_mem hrud.1)
  have hFFunc : ZFSet.IsFunc H (M.powersetM H) F :=
    ⟨fun w hw ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
      rw [ZFSet.mem_singleton.mp hb]
      exact ZFSet.pair_mem_prod.mpr ⟨ha, mem_powersetM_iff.mpr ⟨ZFSet.empty_subset _, hrud.1⟩⟩,
     fun a ha ↦ ⟨∅, ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_singleton.mpr rfl⟩,
       fun b hb ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hb).2⟩⟩
  have hFcnt : ∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp F a) := fun a ha ↦ by
    have hEq : ZFSet.zfApp F a = ∅ :=
      ZFSet.zfApp_eq_of_pair_mem hFFunc.isZFPartialFunc
        (ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_singleton.mpr rfl⟩)
    rw [hEq]
    exact ⟨hrud.1, ∅, hrud.1, ⟨⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩⟩
  have hempCnt : M.IsModelCountable (∅ : ZFSet.{u}) :=
    ⟨hrud.1, ∅, hrud.1, ⟨⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩⟩
  obtain ⟨hCM, hCclub⟩ := hM.isModelClub_closed_under_family hHM hrud.1 (ZFSet.empty_subset H)
    hempCnt hFM hFFunc hFcnt hGM hGFunc
  refine ⟨_, hCM, hCclub, fun X hXC p hpX hpP ↦ ?_⟩
  obtain ⟨hXP, hXcnt, _, _, hXcl⟩ := ZFSet.mem_sep.mp hXC
  obtain ⟨hXH, hXM⟩ := mem_powersetM_iff.mp hXP
  let DX := X.sep fun D ↦ IsModelDenseSubset pSet leSet D
  have hDXM : DX ∈ M := hDenseDef.sep_mem htr hzf.satisfiesComprehension hXM
  by_cases hDXne : ∃ D₀, D₀ ∈ DX
  · obtain ⟨D₀, hD₀⟩ := hDXne
    have hDXcnt : M.IsModelCountable DX := hM.isModelCountable_subset hDXM hXcnt ZFSet.sep_subset
    obtain ⟨e, heM, heFunc, heSurj⟩ := hM.exists_surj_omega_of_isModelCountable hDXcnt hD₀
    have heDom : ZFSet.pfaDm e = Ordinal.omega0.toZFSet :=
      (ZFSet.isFunc_iff_partialFunc.mp heFunc).2.1
    have hGDom : ZFSet.pfaDm G = H.prod H := (ZFSet.isFunc_iff_partialFunc.mp hGFunc).2.1
    -- Build sequence `seq : ω → (ω × pSet)` carrying `(n, p_n)` so step depends on `n`.
    let S : M → M → Prop := fun st st' ↦
      ∃ n ∈ Ordinal.omega0.toZFSet, ∃ r ∈ H, ∃ D ∈ DX, ∃ r' ∈ H,
        st.val = ZFSet.pair n r ∧ ZFSet.pair n D ∈ e ∧
        ZFSet.pair (ZFSet.pair r D) r' ∈ G ∧ st'.val = ZFSet.pair (insert n n) r'
    have hSDef : ModelDef M 2 fun xs ↦ S (xs 0) (xs 1) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, S]
        constructor
        · rintro ⟨n, hn, r, hr, D, hD, r', hr', hst, hnD, hG, hst'⟩
          exact ⟨⟨n, htr.mem_of_mem hzf.pfa_omega0_mem hn⟩, hn,
            ⟨r, htr.mem_of_mem hHM hr⟩, hr, ⟨D, htr.mem_of_mem hDXM hD⟩, hD,
            ⟨r', htr.mem_of_mem hHM hr'⟩, hr',
            ⟨ZFSet.pair r D, hrud.pair_mem (htr.mem_of_mem hHM hr) (htr.mem_of_mem hDXM hD)⟩,
            ⟨insert n n, hrud.insert_mem (htr.mem_of_mem hzf.pfa_omega0_mem hn)
              (htr.mem_of_mem hzf.pfa_omega0_mem hn)⟩,
            rfl, (fun z ↦ by rw [ZFSet.mem_insert_iff, Subtype.ext_iff]), hst, hnD, hG, hst'⟩
        · rintro ⟨n, hn, r, hr, D, hD, r', hr', rD, ns, hrD, hns, hst, hnD, hG, hst'⟩
          have hnsEq : ns.val = insert n.val n.val := ZFSet.ext fun z ↦ by
            rw [ZFSet.mem_insert_iff]
            constructor
            · intro hz
              exact ((hns ⟨z, htr.mem_of_mem ns.property hz⟩).mp hz).imp
                (fun h ↦ congrArg Subtype.val h) id
            · rintro (rfl | hz)
              · exact (hns n).mpr (.inl rfl)
              · exact (hns ⟨z, htr.mem_of_mem n.property hz⟩).mpr (.inr hz)
          exact ⟨n.val, hn, r.val, hr, D.val, hD, r'.val, hr', hst, hnD, hrD ▸ hG, hnsEq ▸ hst'⟩) <|
        ModelDef.ex <|
          (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hzf.pfa_omega0_mem⟩).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨H, hHM⟩).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨DX, hDXM⟩).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨H, hHM⟩).and <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![4, 3, 1]).and <|
          (ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
            (ModelDef.of_eq 0 6).or (ModelDef.of_mem 0 6)).and <|
          ((uDef_isPair.toModelDef htr).relabel ![5, 4, 6]).and <|
          (mDef_pairMem_const htr ⟨e, heM⟩ 5 3).and <|
          (mDef_pairMem_const htr ⟨G, hGM⟩ 1 2).and <|
          ((uDef_isPair.toModelDef htr).relabel ![0, 2, 7])
    let S' : M → M → Prop := fun st st' ↦
      S st st' ∨ (¬ ∃ w : M, S st w) ∧ st'.val = ∅
    have hS'Def : ModelDef M 2 fun xs ↦ S' (xs 0) (xs 1) :=
      hSDef.or ((ModelDef.not (ModelDef.ex (hSDef.relabel ![1, 0]))).and
        (mDef_eq_const 1 ⟨∅, hrud.1⟩))
    have hSuniq : ∀ st w₁ w₂ : M, S st w₁ → S st w₂ → w₁ = w₂ := by
      rintro st w₁ w₂ ⟨n₁, _, r₁, _, D₁, _, r₁', _, hst₁, hD₁, hG₁, hw₁⟩
        ⟨n₂, _, r₂, _, D₂, _, r₂', _, hst₂, hD₂, hG₂, hw₂⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hst₁.symm.trans hst₂)
      have hDeq : D₁ = D₂ := heFunc.isZFPartialFunc.2 _ _ _ hD₁ hD₂
      subst hDeq
      have hrEq : r₁' = r₂' := hGFunc.isZFPartialFunc.2 _ _ _ hG₁ hG₂
      exact Subtype.ext (hw₁.trans (hrEq ▸ hw₂.symm))
    have hS'tot : ∀ st : M, ∃! w : M, S' st w := fun st ↦ by
      by_cases hEx : ∃ w : M, S st w
      · obtain ⟨w, hw⟩ := hEx
        exact ⟨w, .inl hw, fun w' hw' ↦ hw'.elim (fun h ↦ hSuniq st w' w h hw)
          (fun h ↦ (h.1 ⟨w, hw⟩).elim)⟩
      · exact ⟨⟨∅, hrud.1⟩, .inr ⟨hEx, rfl⟩, fun w' hw' ↦ hw'.elim
          (fun h ↦ (hEx ⟨w', h⟩).elim) (fun h ↦ Subtype.ext h.2)⟩
    have h0ω : ((0 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
    have hst0M : ZFSet.pair ((0 : ℕ) : Ordinal.{u}).toZFSet p ∈ M :=
      hrud.pair_mem (htr.mem_of_mem hzf.pfa_omega0_mem h0ω) (htr.mem_of_mem hpM hpP)
    obtain ⟨seq, hseqM, hseqPF, hseqDom, hseq0, hseqStep⟩ :=
      hzf.exists_nat_rec hst0M hS'Def hS'tot
    have hsuccOrd : ∀ n : ℕ,
        insert ((n : Ordinal.{u}).toZFSet) ((n : Ordinal.{u}).toZFSet) =
          (((n + 1 : ℕ) : Ordinal.{u}).toZFSet) := fun n ↦ by
      ext z
      rw [ZFSet.mem_insert_iff, Ordinal.mem_toZFSet_iff, Ordinal.mem_toZFSet_iff]
      constructor
      · rintro (rfl | ⟨α, hα, rfl⟩)
        · exact ⟨(n : Ordinal.{u}), Nat.cast_lt.mpr (Nat.lt_succ_self n), rfl⟩
        · exact ⟨α, hα.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n)), rfl⟩
      · rintro ⟨α, hα, rfl⟩
        have hα' : α < (n : Ordinal.{u}) + 1 := by simpa using hα
        rcases (Order.lt_succ_iff.mp hα').lt_or_eq with hlt | rfl
        · exact .inr ⟨α, hlt, rfl⟩
        · exact .inl rfl
    have hseqInv : ∀ n : ℕ, ∃ r ∈ X, r ∈ pSet ∧
        ZFSet.pair (n : Ordinal.{u}).toZFSet (ZFSet.pair (n : Ordinal.{u}).toZFSet r) ∈ seq := by
      intro n
      induction n with
      | zero => exact ⟨p, hpX, hpP, hseq0⟩
      | succ n ih =>
        obtain ⟨r, hrX, hrP, hnr⟩ := ih
        have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
        have hDpair := ZFSet.pair_zfApp_mem (heDom.symm ▸ hnω)
        let D := ZFSet.zfApp e (n : Ordinal.{u}).toZFSet
        have hDDX : D ∈ DX := (ZFSet.pair_mem_prod.mp (heFunc.1 hDpair)).2
        have hDX' : D ∈ X := ZFSet.sep_subset hDDX
        have hDdense : IsModelDenseSubset pSet leSet D := (ZFSet.mem_sep.mp hDDX).2
        have hrDH : ZFSet.pair r D ∈ H.prod H :=
          ZFSet.pair_mem_prod.mpr ⟨hXH hrX, hXH hDX'⟩
        have hGpair := ZFSet.pair_zfApp_mem (hGDom.symm ▸ hrDH)
        let r' := ZFSet.zfApp G (ZFSet.pair r D)
        have hr'H : r' ∈ H := (ZFSet.pair_mem_prod.mp (hGFunc.1 hGpair)).2
        have hr'X : r' ∈ X := hXcl r hrX D hDX' r' hGpair
        have hr'Prop : r' ∈ D ∧ ZFSet.pair r' r ∈ leSet := by
          obtain ⟨p₁, _, D₁, _, hEq, hcase⟩ := hGR _ hrDH r' hGpair
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          rcases hcase with ⟨_, _, h1, h2⟩ | ⟨hnot, _⟩
          · exact ⟨h1, h2⟩
          · exact (hnot ⟨hrP, hDdense⟩).elim
        have hnsM : ZFSet.pair (((n + 1 : ℕ) : Ordinal.{u}).toZFSet) r' ∈ M :=
          hrud.pair_mem
            (htr.mem_of_mem hzf.pfa_omega0_mem
              (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))))
            (htr.mem_of_mem hHM hr'H)
        have hShold : S ⟨ZFSet.pair (n : Ordinal.{u}).toZFSet r,
            pfa_pairR_mem htr (htr.mem_of_mem hseqM hnr)⟩
            ⟨ZFSet.pair (((n + 1 : ℕ) : Ordinal.{u}).toZFSet) r', hnsM⟩ :=
          ⟨(n : Ordinal.{u}).toZFSet, hnω, r, hXH hrX, D, hDDX, r', hr'H,
            rfl, hDpair, hGpair, by rw [hsuccOrd n]⟩
        have hnextM : ZFSet.zfApp seq (((n + 1 : ℕ) : Ordinal.{u}).toZFSet) ∈ M :=
          pfa_pairR_mem htr (htr.mem_of_mem hseqM
            (ZFSet.pair_zfApp_mem (hseqDom.symm ▸
              Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1)))))
        have hstep := hseqStep n
          ⟨ZFSet.pair (n : Ordinal.{u}).toZFSet r,
            pfa_pairR_mem htr (htr.mem_of_mem hseqM hnr)⟩
          ⟨ZFSet.zfApp seq (((n + 1 : ℕ) : Ordinal.{u}).toZFSet), hnextM⟩
          hnr (ZFSet.pair_zfApp_mem (hseqDom.symm ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))))
        have hEq : ZFSet.zfApp seq (((n + 1 : ℕ) : Ordinal.{u}).toZFSet) =
            ZFSet.pair (((n + 1 : ℕ) : Ordinal.{u}).toZFSet) r' := by
          rcases hstep with hS' | ⟨hnot, _⟩
          · exact congrArg Subtype.val (hSuniq _ _ _ hS' hShold)
          · exact (hnot ⟨_, hShold⟩).elim
        refine ⟨r', hr'X, hDdense.1 hr'Prop.1, ?_⟩
        rw [← hEq]
        exact ZFSet.pair_zfApp_mem (hseqDom.symm ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1)))
    -- Project `seq` to `f : ω → pSet` (`n ↦ second coordinate of seq(n)`).
    let f := (Ordinal.omega0.toZFSet.prod pSet).sep fun w ↦
      ∃ n ∈ Ordinal.omega0.toZFSet, ∃ r ∈ pSet,
        w = ZFSet.pair n r ∧ ZFSet.pair n (ZFSet.pair n r) ∈ seq
    have hfM : f ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨n, hn, r, hr, hw, hnr⟩ ↦
            ⟨⟨n, htr.mem_of_mem hzf.pfa_omega0_mem hn⟩, hn,
              ⟨r, htr.mem_of_mem hpM hr⟩, hr, hw, hw.symm ▸ hnr⟩,
          fun ⟨n, hn, r, hr, hw, hnr⟩ ↦ ⟨n.val, hn, r.val, hr, hw, hw ▸ hnr⟩⟩) <|
        ModelDef.ex <|
          (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hzf.pfa_omega0_mem⟩).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
          (mDef_pairMem_const htr ⟨seq, hseqM⟩ 1 2)).sep_mem
        htr hzf.satisfiesComprehension (hrud.prod_mem hzf.pfa_omega0_mem hpM)
    have hfFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet pSet f := by
      refine ⟨ZFSet.sep_subset, fun w hw ↦ ?_⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      obtain ⟨r, _, hrP, hnr⟩ := hseqInv n
      refine ⟨r, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hw, hrP⟩, _, hw, r, hrP, rfl, hnr⟩,
        fun r' hr' ↦ ?_⟩
      obtain ⟨_, _, _, r'', _, hEq, hnr'⟩ := ZFSet.mem_sep.mp hr'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact (ZFSet.pair_injective (hseqPF.2 _ _ _ hnr' hnr)).2
    have hfDom : ZFSet.pfaDm f = Ordinal.omega0.toZFSet :=
      (ZFSet.isFunc_iff_partialFunc.mp hfFunc).2.1
    have hfAt : ∀ n : ℕ, ZFSet.zfApp f (n : Ordinal.{u}).toZFSet ∈ X ∧
        ZFSet.pair (n : Ordinal.{u}).toZFSet
          (ZFSet.pair (n : Ordinal.{u}).toZFSet
            (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet)) ∈ seq := fun n ↦ by
      obtain ⟨r, hrX, hrP, hnr⟩ := hseqInv n
      have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
      have hrf : ZFSet.pair (n : Ordinal.{u}).toZFSet r ∈ f :=
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hrP⟩, _, hnω, r, hrP, rfl, hnr⟩
      have hEq : ZFSet.zfApp f (n : Ordinal.{u}).toZFSet = r :=
        ZFSet.zfApp_eq_of_pair_mem hfFunc.isZFPartialFunc hrf
      exact hEq ▸ ⟨hrX, hnr⟩
    have hf0 : ZFSet.zfApp f ((0 : ℕ) : Ordinal.{u}).toZFSet = p :=
      (ZFSet.pair_injective (hseqPF.2 _ _ _ (hfAt 0).2 hseq0)).2
    have hfStep : ∀ n : ℕ,
        ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈
          ZFSet.zfApp e (n : Ordinal.{u}).toZFSet ∧
        ZFSet.pair (ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)
          (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈ leSet := fun n ↦ by
      have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
      have hDpair := ZFSet.pair_zfApp_mem (heDom.symm ▸ hnω)
      let D := ZFSet.zfApp e (n : Ordinal.{u}).toZFSet
      have hDDX : D ∈ DX := (ZFSet.pair_mem_prod.mp (heFunc.1 hDpair)).2
      have hDdense : IsModelDenseSubset pSet leSet D := (ZFSet.mem_sep.mp hDDX).2
      have hrP : ZFSet.zfApp f (n : Ordinal.{u}).toZFSet ∈ pSet :=
        (ZFSet.pair_mem_prod.mp (hfFunc.1 (ZFSet.pair_zfApp_mem (hfDom.symm ▸ hnω)))).2
      have hstep := hseqStep n
        ⟨ZFSet.pair (n : Ordinal.{u}).toZFSet (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet),
          pfa_pairR_mem htr (htr.mem_of_mem hseqM (hfAt n).2)⟩
        ⟨ZFSet.pair ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
          (ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet),
          pfa_pairR_mem htr (htr.mem_of_mem hseqM (hfAt (n + 1)).2)⟩
        (hfAt n).2 (hfAt (n + 1)).2
      rcases hstep with ⟨n₁, _, r₁, _, D₁, _, r₁', _, hst₁, hD₁, hG₁, hst₂⟩ | ⟨_, hemp⟩
      · obtain ⟨rfl, hrEq⟩ := ZFSet.pair_injective hst₁
        rw [← hrEq] at hG₁
        have hDeq : D₁ = D := heFunc.isZFPartialFunc.2 _ _ _ hD₁ hDpair
        subst hDeq
        have hr'Eq : ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet = r₁' :=
          (ZFSet.pair_injective hst₂).2
        rw [hr'Eq]
        have hrDH : ZFSet.pair (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) D ∈ H.prod H :=
          ZFSet.pair_mem_prod.mpr ⟨hXH (hfAt n).1, hXH (ZFSet.sep_subset hDDX)⟩
        obtain ⟨p₁, _, D₂, _, hEq, hcase⟩ := hGR _ hrDH r₁' hG₁
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        rcases hcase with ⟨_, _, h1, h2⟩ | ⟨hnot, _⟩
        · exact ⟨h1, h2⟩
        · exact (hnot ⟨hrP, hDdense⟩).elim
      · exfalso
        have hne : ({(((n + 1 : ℕ) : Ordinal.{u}).toZFSet)} : ZFSet.{u}) ∈
            ZFSet.pair (((n + 1 : ℕ) : Ordinal.{u}).toZFSet)
              (ZFSet.zfApp f (((n + 1 : ℕ) : Ordinal.{u}).toZFSet)) := by
          rw [ZFSet.pair]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
        dsimp only at hemp
        exact ZFSet.notMem_empty _ (hemp ▸ hne)
    obtain ⟨q, hqP, hqle⟩ := hLower f hfM hfFunc (fun n ↦ (hfStep n).2)
    refine ⟨q, hqP, hf0 ▸ hqle 0, fun D hDX hDdense r hrP hrq ↦ ?_⟩
    obtain ⟨n, hnD⟩ := heSurj D (ZFSet.mem_sep.mpr ⟨hDX, hDdense⟩)
    have hDeq : ZFSet.zfApp e (n : Ordinal.{u}).toZFSet = D :=
      ZFSet.zfApp_eq_of_pair_mem heFunc.isZFPartialFunc hnD
    have hdD : ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ D := hDeq ▸ (hfStep n).1
    have hdX : ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ X := (hfAt (n + 1)).1
    exact ⟨_, hdD, hdX, r, hrP, hP.2.2.1 r hrP,
      hP.2.2.2.1 r hrP q hqP _ (hDdense.1 hdD) hrq (hqle (n + 1))⟩
  · refine ⟨p, hpP, hP.2.2.1 p hpP, fun D hDX hDdense ↦ ?_⟩
    exact (hDXne ⟨D, ZFSet.mem_sep.mpr ⟨hDX, hDdense⟩⟩).elim

end ProperClasses

section CollapseForcing

/-- Countable-conditions collapse forcing $\mathrm{Col}(\omega_1^M, \beta)$ inside `M`: partial
functions `p : α → β` in `M` whose domain is a countable ordinal `α < M.modelOmegaOne`. -/
noncomputable def collapsePoset (M : ZFClass.{u}) (β : Ordinal.{u}) : ZFSet.{u} :=
  (M.powersetM (M.modelOmegaOne.toZFSet.prod β.toZFSet)).sep fun p ↦
    ZFSet.IsZFPartialFunc p ∧ ZFSet.pfaDm p ∈ M.modelOmegaOne.toZFSet

/-- Extension ordering on $\mathrm{Col}(\omega_1^M, \beta)$: `q ≤ p` iff `p ⊆ q`. -/
noncomputable def collapseLe (M : ZFClass.{u}) (β : Ordinal.{u}) : ZFSet.{u} :=
  ((collapsePoset M β).prod (collapsePoset M β)).sep fun w ↦
    ∃ q ∈ collapsePoset M β, ∃ p ∈ collapsePoset M β, w = ZFSet.pair q p ∧ p ⊆ q

@[simp]
theorem mem_collapsePoset_iff {M : ZFClass.{u}} {β : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ collapsePoset M β ↔
      p ⊆ M.modelOmegaOne.toZFSet.prod β.toZFSet ∧ p ∈ M ∧
      ZFSet.IsZFPartialFunc p ∧ ZFSet.pfaDm p ∈ M.modelOmegaOne.toZFSet := by
  simp [collapsePoset, mem_powersetM_iff, and_assoc]

@[simp]
theorem mem_collapseLe_iff {M : ZFClass.{u}} {β : Ordinal.{u}} {w : ZFSet.{u}} :
    w ∈ collapseLe M β ↔
      ∃ q ∈ collapsePoset M β, ∃ p ∈ collapsePoset M β, w = ZFSet.pair q p ∧ p ⊆ q := by
  simp only [collapseLe, ZFSet.mem_sep, ZFSet.mem_prod]
  constructor
  · rintro ⟨_, q, hq, p, hp, rfl, hsub⟩
    exact ⟨q, hq, p, hp, rfl, hsub⟩
  · rintro ⟨q, hq, p, hp, rfl, hsub⟩
    exact ⟨⟨q, hq, p, hp, rfl⟩, q, hq, p, hp, rfl, hsub⟩

theorem pair_mem_collapseLe_iff {M : ZFClass.{u}} {β : Ordinal.{u}} {q p : ZFSet.{u}} :
    ZFSet.pair q p ∈ collapseLe M β ↔
      q ∈ collapsePoset M β ∧ p ∈ collapsePoset M β ∧ p ⊆ q := by
  rw [mem_collapseLe_iff]
  constructor
  · rintro ⟨q', hq', p', hp', hEq, hsub⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    exact ⟨hq', hp', hsub⟩
  · rintro ⟨hq, hp, hsub⟩
    exact ⟨q, hq, p, hp, rfl, hsub⟩

/-- `collapsePoset M β ∈ M` whenever `β.toZFSet ∈ M`. -/
theorem IsZFModel.collapsePoset_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {β : Ordinal.{u}} (hβM : β.toZFSet ∈ M) : collapsePoset M β ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hM.pfa_omegaOne_spec.2.1.1
  have hDomDef : ModelDef M 1 fun xs ↦ ZFSet.pfaDm (xs 0).val ∈ M.modelOmegaOne.toZFSet :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro hdω1
        refine ⟨⟨ZFSet.pfaDm (xs 0).val, hM.zfDom_mem (xs 0).property⟩, hdω1, fun z ↦ ?_⟩
        change z.val ∈ ZFSet.pfaDm (xs 0).val ↔ _
        rw [ZFSet.pfa_mem_dom_i]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hy)⟩, hy⟩,
          fun ⟨y, hy⟩ ↦ ⟨y.val, hy⟩⟩
      · rintro ⟨d, hdω1, hdEq⟩
        have hEq : d.val = ZFSet.pfaDm (xs 0).val := ZFSet.ext fun z ↦ by
          rw [ZFSet.pfa_mem_dom_i]
          constructor
          · intro hz
            obtain ⟨y, hy⟩ := (hdEq ⟨z, htr.mem_of_mem d.property hz⟩).mp hz
            exact ⟨y.val, hy⟩
          · rintro ⟨y, hy⟩
            exact (hdEq ⟨z, pfa_pairL_mem htr (htr.mem_of_mem (xs 0).property hy)⟩).mpr
              ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hy)⟩, hy⟩
        exact hEq ▸ hdω1) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.modelOmegaOne.toZFSet, hω1M⟩).and <|
        ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
          ModelDef.ex <| (uDef_pairMem.toModelDef htr).relabel ![1, 0, 3]
  exact ((uDef_isPartialFunc.toModelDef htr).and hDomDef).sep_mem
    htr hM.satisfiesComprehension (hM.powersetM_mem (hrud.prod_mem hω1M hβM))

/-- `collapseLe M β ∈ M` whenever `β.toZFSet ∈ M`. -/
theorem IsZFModel.collapseLe_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {β : Ordinal.{u}} (hβM : β.toZFSet ∈ M) : collapseLe M β ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hPM : collapsePoset M β ∈ M := hM.collapsePoset_mem hβM
  exact (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨q, hq, p, hp, hw, hsub⟩ ↦
        ⟨⟨q, htr.mem_of_mem hPM hq⟩, hq, ⟨p, htr.mem_of_mem hPM hp⟩, hp, hw, hsub⟩,
      fun ⟨q, hq, p, hp, hw, hsub⟩ ↦ ⟨q.val, hq, p.val, hp, hw, hsub⟩⟩) <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨collapsePoset M β, hPM⟩).and <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨collapsePoset M β, hPM⟩).and <|
    ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
      ((uDef_sub.toModelDef htr).relabel ![0, 1])).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hPM hPM)

/-- `(collapsePoset M β, collapseLe M β, ∅)` is a forcing poset in any `M.IsZFModel`. -/
theorem IsZFModel.collapsePoset_isZFForcingPoset {M : ZFClass.{u}} (hM : M.IsZFModel)
    (β : Ordinal.{u}) : ZFSet.IsZFForcingPoset (collapsePoset M β) (collapseLe M β) ∅ := by
  have hempDom : ZFSet.pfaDm (∅ : ZFSet.{u}) = (0 : Ordinal.{u}).toZFSet := by
    ext z; simp [ZFSet.pfa_mem_dom_i]
  have h0ω1 : (0 : Ordinal.{u}).toZFSet ∈ M.modelOmegaOne.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hM.pfa_omegaOne_spec.1)
  have hempP : (∅ : ZFSet.{u}) ∈ collapsePoset M β :=
    mem_collapsePoset_iff.mpr ⟨ZFSet.empty_subset _, hM.isRudimentaryClosed.1,
      ⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim, fun _ _ _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      hempDom ▸ h0ω1⟩
  refine ⟨hempP, ZFSet.sep_subset,
    fun p hp ↦ pair_mem_collapseLe_iff.mpr ⟨hp, hp, fun _ h ↦ h⟩,
    fun p hp q hq r hr hpq hqr ↦ pair_mem_collapseLe_iff.mpr
      ⟨hp, hr, fun z hz ↦ (pair_mem_collapseLe_iff.mp hpq).2.2
        ((pair_mem_collapseLe_iff.mp hqr).2.2 hz)⟩,
    fun p hp ↦ pair_mem_collapseLe_iff.mpr ⟨hp, hempP, ZFSet.empty_subset _⟩⟩

/-- `Col(ω₁^M, β)` is `M`-`σ`-closed for any `β.toZFSet ∈ M`. -/
theorem IsZFCModel.collapsePoset_isModelSigmaClosed {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {β : Ordinal.{u}} (hβM : β.toZFSet ∈ M) :
    M.IsModelSigmaClosed (collapsePoset M β) (collapseLe M β) ∅ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hPM : collapsePoset M β ∈ M := hzf.collapsePoset_mem hβM
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  refine ⟨hzf.collapsePoset_isZFForcingPoset β, hPM, hzf.collapseLe_mem hβM, hrud.1,
    fun f hfM hfFunc hfDesc ↦ ?_⟩
  have hfDom : ZFSet.pfaDm f = Ordinal.omega0.toZFSet :=
    (ZFSet.isFunc_iff_partialFunc.mp hfFunc).2.1
  let fAt : ℕ → ZFSet.{u} := fun n ↦ ZFSet.zfApp f (n : Ordinal.{u}).toZFSet
  have hfAtPair : ∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet (fAt n) ∈ f := fun n ↦
    ZFSet.pair_zfApp_mem
      (hfDom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
  have hfAtP : ∀ n : ℕ, fAt n ∈ collapsePoset M β := fun n ↦
    (ZFSet.pair_mem_prod.mp (hfFunc.1 (hfAtPair n))).2
  have hfMono : ∀ m n : ℕ, m ≤ n → fAt m ⊆ fAt n := fun m n hle ↦ by
    induction hle with
    | refl => exact fun _ h ↦ h
    | @step k _ ih =>
      exact fun z hz ↦ (pair_mem_collapseLe_iff.mp (hfDesc k)).2.2 (ih hz)
  let q := ZFSet.sUnion (ZFSet.pfaRn f)
  have hqM : q ∈ M := hrud.sUnion_mem (hzf.zfRan_mem hfM)
  have hqSub : q ⊆ M.modelOmegaOne.toZFSet.prod β.toZFSet := fun w hw ↦ by
    obtain ⟨p, hpRan, hwp⟩ := ZFSet.mem_sUnion.mp hw
    obtain ⟨k, hkp⟩ := ZFSet.pfa_mem_ran_i.mp hpRan
    exact (mem_collapsePoset_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hkp)).2).1 hwp
  have hqPF : ZFSet.IsZFPartialFunc q := by
    refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
    · obtain ⟨p, hpRan, hwp⟩ := ZFSet.mem_sUnion.mp hw
      obtain ⟨k, hkp⟩ := ZFSet.pfa_mem_ran_i.mp hpRan
      exact (mem_collapsePoset_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hkp)).2).2.2.1.1 w hwp
    · obtain ⟨p₁, hp₁Ran, h1p⟩ := ZFSet.mem_sUnion.mp h1
      obtain ⟨w₁, hw₁p⟩ := ZFSet.pfa_mem_ran_i.mp hp₁Ran
      obtain ⟨α₁, hα₁, rfl⟩ :=
        Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hw₁p)).1
      obtain ⟨n₁, rfl⟩ := Ordinal.lt_omega0.mp hα₁
      have hp₁Eq : p₁ = fAt n₁ := (ZFSet.zfApp_eq_of_pair_mem hfFunc.isZFPartialFunc hw₁p).symm
      obtain ⟨p₂, hp₂Ran, h2p⟩ := ZFSet.mem_sUnion.mp h2
      obtain ⟨w₂, hw₂p⟩ := ZFSet.pfa_mem_ran_i.mp hp₂Ran
      obtain ⟨α₂, hα₂, rfl⟩ :=
        Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hw₂p)).1
      obtain ⟨n₂, rfl⟩ := Ordinal.lt_omega0.mp hα₂
      have hp₂Eq : p₂ = fAt n₂ := (ZFSet.zfApp_eq_of_pair_mem hfFunc.isZFPartialFunc hw₂p).symm
      rw [hp₁Eq] at h1p; rw [hp₂Eq] at h2p
      rcases le_total n₁ n₂ with hle | hle
      · exact (mem_collapsePoset_iff.mp (hfAtP n₂)).2.2.1.2 a b₁ b₂ (hfMono n₁ n₂ hle h1p) h2p
      · exact (mem_collapsePoset_iff.mp (hfAtP n₁)).2.2.1.2 a b₁ b₂ h1p (hfMono n₂ n₁ hle h2p)
  -- Show `pfaDm q ∈ M.modelOmegaOne.toZFSet` using regularity of `M.modelOmegaOne`.
  let dMap := (Ordinal.omega0.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun w ↦
    ∃ n ∈ Ordinal.omega0.toZFSet, ∃ d ∈ M.modelOmegaOne.toZFSet,
      w = ZFSet.pair n d ∧ ∃ p ∈ collapsePoset M β, ZFSet.pair n p ∈ f ∧ d = ZFSet.pfaDm p
  have hdMapM : dMap ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨n, hn, d, hd, hw, p, hp, hnp, hdEq⟩
        refine ⟨⟨n, htr.mem_of_mem hzf.pfa_omega0_mem hn⟩, hn,
          ⟨d, htr.mem_of_mem hω1M hd⟩, hd, hw, ⟨p, htr.mem_of_mem hPM hp⟩, hp, hnp, fun z ↦ ?_⟩
        change z.val ∈ d ↔ _
        rw [hdEq, ZFSet.pfa_mem_dom_i]
        exact ⟨fun ⟨y, hy⟩ ↦
            ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (htr.mem_of_mem hPM hp) hy)⟩, hy⟩,
          fun ⟨y, hy⟩ ↦ ⟨y.val, hy⟩⟩
      · rintro ⟨n, hn, d, hd, hw, p, hp, hnp, hdIff⟩
        refine ⟨n.val, hn, d.val, hd, hw, p.val, hp, hnp, ZFSet.ext fun z ↦ ?_⟩
        rw [ZFSet.pfa_mem_dom_i]
        constructor
        · intro hz
          obtain ⟨y, hy⟩ := (hdIff ⟨z, htr.mem_of_mem d.property hz⟩).mp hz
          exact ⟨y.val, hy⟩
        · rintro ⟨y, hy⟩
          exact (hdIff ⟨z, pfa_pairL_mem htr (htr.mem_of_mem p.property hy)⟩).mpr
            ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem p.property hy)⟩, hy⟩) <|
      ModelDef.ex <|
        (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hzf.pfa_omega0_mem⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.modelOmegaOne.toZFSet, hω1M⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨collapsePoset M β, hPM⟩).and <|
        (mDef_pairMem_const htr ⟨f, hfM⟩ 2 0).and <|
        ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
          ModelDef.ex <| (uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hzf.pfa_omega0_mem hω1M)
  have hdMapFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet dMap := by
    refine ⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩
    obtain ⟨p, hnp, _⟩ := hfFunc.2 n hn
    have hpP : p ∈ collapsePoset M β := (ZFSet.pair_mem_prod.mp (hfFunc.1 hnp)).2
    have hdω1 : ZFSet.pfaDm p ∈ M.modelOmegaOne.toZFSet := (mem_collapsePoset_iff.mp hpP).2.2.2
    refine ⟨ZFSet.pfaDm p, ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hdω1⟩, n, hn, _, hdω1, rfl, p, hpP, hnp, rfl⟩,
      fun d' hd' ↦ ?_⟩
    obtain ⟨_, _, _, _, _, hEq, p', _, hnp', hd'Eq⟩ := ZFSet.mem_sep.mp hd'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rw [hd'Eq, hfFunc.isZFPartialFunc.2 _ _ _ hnp' hnp]
  let D := ZFSet.pfaRn dMap
  have hDM : D ∈ M := hzf.zfRan_mem hdMapM
  have hDsub : D ⊆ M.modelOmegaOne.toZFSet := fun d hd ↦ by
    obtain ⟨n, hnd⟩ := ZFSet.pfa_mem_ran_i.mp hd
    exact (ZFSet.pair_mem_prod.mp (hdMapFunc.1 hnd)).2
  have hDcard : M.modelCard D < M.modelOmegaOne :=
    ((hM.isModelCountable_iff_modelCard_le_omega0 hDM).mp
      (hM.isModelCountable_zfRan_of_isFunc hM.isModelCountable_omega0 hdMapM hdMapFunc)).trans_lt
      hzf.pfa_omegaOne_spec.1
  obtain ⟨γ, hγω1, hDlt⟩ :=
    hM.exists_strict_bound_of_modelCard_lt hM.pfa_isReg_omegaOne
      hDM hDsub hDcard
  have hqDomEq : ZFSet.pfaDm q = ZFSet.sUnion D := by
    ext a
    simp only [q, D, ZFSet.pfa_mem_dom_i, ZFSet.mem_sUnion, ZFSet.pfa_mem_ran_i]
    constructor
    · rintro ⟨b, p, ⟨n, hnp⟩, hab⟩
      have hnω := (ZFSet.pair_mem_prod.mp (hfFunc.1 hnp)).1
      have hpP := (ZFSet.pair_mem_prod.mp (hfFunc.1 hnp)).2
      have hdω1 := (mem_collapsePoset_iff.mp hpP).2.2.2
      exact ⟨ZFSet.pfaDm p, ⟨n, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hdω1⟩, n, hnω, _, hdω1, rfl, p, hpP, hnp, rfl⟩⟩,
        ZFSet.pfa_mem_dom_i.mpr ⟨b, hab⟩⟩
    · rintro ⟨d, ⟨n, hnd⟩, had⟩
      obtain ⟨_, _, _, _, _, hEq, p, _, hnp, hdEq⟩ := ZFSet.mem_sep.mp hnd
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      obtain ⟨b, hab⟩ := ZFSet.pfa_mem_dom_i.mp (hdEq ▸ had)
      exact ⟨b, p, ⟨n, hnp⟩, hab⟩
  have hsUDord : (ZFSet.sUnion D).IsOrdinal := by
    refine ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr ⟨?_, ?_⟩
    · intro x hx y hy
      obtain ⟨d, hdD, hxd⟩ := ZFSet.mem_sUnion.mp hx
      exact ZFSet.mem_sUnion.mpr
        ⟨d, hdD, ((ZFSet.isOrdinal_toZFSet _).mem (hDsub hdD)).isTransitive x hxd hy⟩
    · intro x hx
      obtain ⟨d, hdD, hxd⟩ := ZFSet.mem_sUnion.mp hx
      exact (((ZFSet.isOrdinal_toZFSet _).mem (hDsub hdD)).mem hxd).isTransitive
  obtain ⟨o, hoω1, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγω1
  have hsUDsub : ZFSet.sUnion D ⊆ o.toZFSet := fun x hx ↦ by
    obtain ⟨d, hdD, hxd⟩ := ZFSet.mem_sUnion.mp hx
    exact (ZFSet.isOrdinal_toZFSet o).isTransitive d (hγEq ▸ hDlt d hdD) hxd
  have hsUDrk : (ZFSet.sUnion D).rank ≤ o := by
    have h1 : (ZFSet.sUnion D).rank ≤ o.toZFSet.rank := ZFSet.subset_vonNeumann.mp fun z hz ↦
      ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hsUDsub hz))
    simpa [Ordinal.rank_toZFSet] using h1
  have hqDomω1 : ZFSet.pfaDm q ∈ M.modelOmegaOne.toZFSet := by
    rw [hqDomEq, ← hsUDord.toZFSet_rank_eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hsUDrk.trans_lt hoω1)
  have hqP : q ∈ collapsePoset M β := mem_collapsePoset_iff.mpr ⟨hqSub, hqM, hqPF, hqDomω1⟩
  refine ⟨q, hqP, fun n ↦ pair_mem_collapseLe_iff.mpr ⟨hqP, hfAtP n, fun w hw ↦
    ZFSet.mem_sUnion.mpr ⟨fAt n, ZFSet.pfa_mem_ran_i.mpr ⟨_, hfAtPair n⟩, hw⟩⟩⟩

/-- `Col(ω₁^M, β)` is `M`-proper for any `β.toZFSet ∈ M`. -/
theorem IsZFCModel.collapsePoset_isModelProper {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {β : Ordinal.{u}} (hβM : β.toZFSet ∈ M) :
    M.IsModelProper (collapsePoset M β) (collapseLe M β) ∅ :=
  hM.isModelProper_of_isModelSigmaClosed (hM.collapsePoset_isModelSigmaClosed hβM)

/-- If `κ` is $M$-supercompact and `β < κ`, then `M.modelCard (collapsePoset M β) < κ`. -/
theorem IsZFCModel.modelCard_collapsePoset_lt {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ β : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) (hβ : β < κ) :
    M.modelCard (collapsePoset M β) < κ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβ hκ.2.1.1
  have hω1lt : M.modelOmegaOne < κ := hM.modelOmegaOne_lt_of_isModelSupercompact hκ
  have hProdM : M.modelOmegaOne.toZFSet.prod β.toZFSet ∈ M := hrud.prod_mem hω1M hβM
  have hProdLt : M.modelCard (M.modelOmegaOne.toZFSet.prod β.toZFSet) < κ := by
    let μ := max M.modelOmegaOne (M.modelCard β.toZFSet)
    have hμlt : μ < κ := max_lt hω1lt ((hM.modelCard_toZFSet_le hβM).trans_lt hβ)
    have hμCard : M.IsInnerModelCardinal μ := by
      rcases le_total M.modelOmegaOne (M.modelCard β.toZFSet) with h | h
      · simpa [μ, max_eq_right h] using (hM.modelCard_spec hβM).1
      · simpa [μ, max_eq_left h] using hzf.pfa_omegaOne_spec.2.1
    have hμInf : Ordinal.omega0 ≤ μ := hzf.pfa_omegaOne_spec.1.le.trans (le_max_left _ _)
    have hω1Card : M.modelCard M.modelOmegaOne.toZFSet ≤ μ := by
      rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hzf.pfa_omegaOne_spec.2.1]
      exact le_max_left _ _
    exact (hM.modelCard_prod_le hω1M hβM hμInf hμCard hω1Card (le_max_right _ _)).trans_lt hμlt
  have hPowLe : M.modelCard (M.powersetM (M.modelOmegaOne.toZFSet.prod β.toZFSet)) ≤
      M.modelCard (M.powersetM (M.modelCard (M.modelOmegaOne.toZFSet.prod β.toZFSet)).toZFSet) :=
    hM.modelCard_powersetM_le_of_le hProdM (hM.modelCard_spec hProdM).1.1 (by
      rw [hM.modelCard_toZFSet_of_isInnerModelCardinal (hM.modelCard_spec hProdM).1])
  exact ((hM.modelCard_le_of_subset (hzf.collapsePoset_mem hβM) (hzf.powersetM_mem hProdM)
    ZFSet.sep_subset).trans hPowLe).trans_lt
    (hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hProdLt)

/-- Forcing with `Col(ω₁^M, β)` adds an injection `β.toZFSet → M.modelOmegaOne.toZFSet` in
every generic extension `M[G]`. -/
theorem IsZFCModel.collapsePoset_exists_injection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {β : Ordinal.{u}} (hβM : β.toZFSet ∈ M) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter (collapsePoset M β) (collapseLe M β) ∅ G) :
    ∃ h ∈ M.genericExtension G, ZFSet.IsZFInjection β.toZFSet M.modelOmegaOne.toZFSet h := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hP := hzf.collapsePoset_isZFForcingPoset β
  have hPM : collapsePoset M β ∈ M := hzf.collapsePoset_mem hβM
  have hleM : collapseLe M β ∈ M := hzf.collapseLe_mem hβM
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hMGzfc := genericExtension_isZFCModel hM hP hPM hleM hG
  have hMGzf := hMGzfc.isZFModel; have hMGtr := hMGzf.isTransitiveClass
  have hMGrud := hMGzf.isRudimentaryClosed
  obtain ⟨gName, hgNameM, hgVal⟩ := hzf.exists_gName hPM hrud.1
  let gSet := ZFSet.nameVal G gName
  have hgSetMG : gSet ∈ M.genericExtension G := ⟨gName, hgNameM, rfl⟩
  have hmemG : ∀ p, p ∈ gSet ↔ p ∈ G := hgVal G hG.1 hG.2.1
  let F := ZFSet.sUnion gSet
  have hFMG : F ∈ M.genericExtension G := hMGrud.sUnion_mem hgSetMG
  have hFPF : ZFSet.IsZFPartialFunc F := by
    refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
    · obtain ⟨p, hpG, hwp⟩ := ZFSet.mem_sUnion.mp hw
      exact (mem_collapsePoset_iff.mp (hG.1 p ((hmemG p).mp hpG))).2.2.1.1 w hwp
    · obtain ⟨p₁, hp₁, h1p⟩ := ZFSet.mem_sUnion.mp h1
      obtain ⟨p₂, hp₂, h2p⟩ := ZFSet.mem_sUnion.mp h2
      obtain ⟨r, hrG, hrp₁, hrp₂⟩ := hG.2.2.2.1 p₁ ((hmemG p₁).mp hp₁) p₂ ((hmemG p₂).mp hp₂)
      have h1r := (pair_mem_collapseLe_iff.mp hrp₁).2.2 h1p
      have h2r := (pair_mem_collapseLe_iff.mp hrp₂).2.2 h2p
      exact (mem_collapsePoset_iff.mp (hG.1 r hrG)).2.2.1.2 a b₁ b₂ h1r h2r
  have hSurj : ∀ ξ ∈ β.toZFSet, ∃ α ∈ M.modelOmegaOne.toZFSet, ZFSet.pair α ξ ∈ F := by
    intro ξ hξβ
    have hξM : ξ ∈ M := htr.mem_of_mem hβM hξβ
    let D := (collapsePoset M β).sep fun p ↦
      ∃ α ∈ M.modelOmegaOne.toZFSet, ZFSet.pair α ξ ∈ p
    have hDM : D ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun ⟨α, hα, hmem⟩ ↦ ⟨⟨α, htr.mem_of_mem hω1M hα⟩, hα, hmem⟩,
          fun ⟨α, hα, hmem⟩ ↦ ⟨α.val, hα, hmem⟩⟩) <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.modelOmegaOne.toZFSet, hω1M⟩).and <|
          ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).fix ⟨ξ, hξM⟩).sep_mem
        htr hzf.satisfiesComprehension hPM
    have hDdense : IsModelDenseSubset (collapsePoset M β) (collapseLe M β) D := by
      refine ⟨ZFSet.sep_subset, fun p hpP ↦ ?_⟩
      obtain ⟨hpSub, hpM, hpPF, hpDomω1⟩ := mem_collapsePoset_iff.mp hpP
      obtain ⟨γ, hγω1, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hpDomω1
      let q := insert (ZFSet.pair γ.toZFSet ξ) p
      have hγM : γ.toZFSet ∈ M := htr.mem_of_mem hω1M (hγEq ▸ hpDomω1)
      have hqM : q ∈ M := hrud.insert_mem (hrud.pair_mem hγM hξM) hpM
      have hqSub : q ⊆ M.modelOmegaOne.toZFSet.prod β.toZFSet := fun w hw ↦ by
        rcases ZFSet.mem_insert_iff.mp hw with rfl | hwp
        · exact ZFSet.pair_mem_prod.mpr ⟨hγEq ▸ hpDomω1, hξβ⟩
        · exact hpSub hwp
      have hγNotDom : γ.toZFSet ∉ ZFSet.pfaDm p := fun hmem ↦
        (not_lt_of_ge (le_refl γ)) (Ordinal.toZFSet_mem_toZFSet_iff.mp (hγEq ▸ hmem))
      have hqPF : ZFSet.IsZFPartialFunc q := by
        refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
        · rcases ZFSet.mem_insert_iff.mp hw with rfl | hwp
          · exact ⟨γ.toZFSet, ξ, rfl⟩
          · exact hpPF.1 w hwp
        · rcases ZFSet.mem_insert_iff.mp h1 with h1' | h1p <;>
          rcases ZFSet.mem_insert_iff.mp h2 with h2' | h2p
          · exact (ZFSet.pair_injective (h1'.trans h2'.symm)).2
          · exfalso
            obtain ⟨rfl, _⟩ := ZFSet.pair_injective h1'
            exact hγNotDom (ZFSet.pfa_mem_dom_i.mpr ⟨b₂, h2p⟩)
          · exfalso
            obtain ⟨rfl, _⟩ := ZFSet.pair_injective h2'
            exact hγNotDom (ZFSet.pfa_mem_dom_i.mpr ⟨b₁, h1p⟩)
          · exact hpPF.2 a b₁ b₂ h1p h2p
      have hqDom : ZFSet.pfaDm q = (γ + 1).toZFSet := by
        ext z
        simp only [q, ZFSet.pfa_mem_dom_i, ZFSet.mem_insert_iff, Ordinal.mem_toZFSet_iff]
        constructor
        · rintro ⟨b, hpair | hbp⟩
          · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
            exact ⟨γ, Order.lt_succ γ, rfl⟩
          · have hzDom : z ∈ γ.toZFSet := hγEq ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hbp⟩
            obtain ⟨δ, hδγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzDom
            exact ⟨δ, hδγ.trans (Order.lt_succ γ), rfl⟩
        · rintro ⟨δ, hδ, rfl⟩
          rcases (Order.lt_succ_iff.mp hδ).lt_or_eq with hlt | rfl
          · have hzDom : δ.toZFSet ∈ ZFSet.pfaDm p :=
              hγEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
            obtain ⟨b, hbp⟩ := ZFSet.pfa_mem_dom_i.mp hzDom
            exact ⟨b, .inr hbp⟩
          · exact ⟨ξ, .inl rfl⟩
      have hγ1ω1 : γ + 1 < M.modelOmegaOne :=
        (hzf.pfa_isSuccLim_card hzf.pfa_omegaOne_spec.1.le
          hzf.pfa_omegaOne_spec.2.1).succ_lt hγω1
      have hqP : q ∈ collapsePoset M β := mem_collapsePoset_iff.mpr
        ⟨hqSub, hqM, hqPF, hqDom ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ1ω1⟩
      exact ⟨q, ZFSet.mem_sep.mpr ⟨hqP, γ.toZFSet, hγEq ▸ hpDomω1,
        ZFSet.mem_insert_iff.mpr (.inl rfl)⟩,
        pair_mem_collapseLe_iff.mpr ⟨hqP, hpP, fun w hw ↦ ZFSet.mem_insert_iff.mpr (.inr hw)⟩⟩
    obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 D hDM hDdense.1 hDdense.2
    obtain ⟨_, α, hαω1, hmem⟩ := ZFSet.mem_sep.mp hpD
    exact ⟨α, hαω1, ZFSet.mem_sUnion.mpr ⟨p, (hmemG p).mpr hpG, hmem⟩⟩
  have hβMG : β.toZFSet ∈ M.genericExtension G := pfa_subset_genExt hzf hrud.1 hG hβM
  have hω1MG : M.modelOmegaOne.toZFSet ∈ M.genericExtension G :=
    pfa_subset_genExt hzf hrud.1 hG hω1M
  obtain ⟨h, hhMG, hhFunc, hhSpec⟩ := hMGzfc.pfa_exists_choice hβMG hω1MG
    (mDef_pairMem_const hMGtr ⟨F, hFMG⟩ 1 0) hSurj
  refine ⟨h, hhMG, hhFunc, fun ξ₁ hξ₁ ξ₂ hξ₂ α h1 h2 ↦ ?_⟩
  exact hFPF.2 α ξ₁ ξ₂ (hhSpec ξ₁ hξ₁ α h1) (hhSpec ξ₂ hξ₂ α h2)

end CollapseForcing

end ZFClass

