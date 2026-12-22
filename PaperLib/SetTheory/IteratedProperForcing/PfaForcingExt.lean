module

public import PaperLib.SetTheory.IteratedProperForcing.CohenForcing

/-!
# Generic Extensions and the Fundamental Theorem of Forcing

Builds the Fundamental Theorem of Forcing for arbitrary transitive $\mathrm{ZF}$- and
$\mathrm{ZFC}$-model classes `M` and internal forcing preorders `(pSet, leSet, one) ∈ M`:

1. **Uniform definability of cumulative rank slices**: `ZFClass.uDef_isRankSlice`.
2. **Name combinators, generic filter name, and rank/ordinal absoluteness**:
   `ZFSet.pfaUpairN`, `ZFSet.singletonName`, `ZFSet.pfaPairN`, their uniform definability,
   `ZFClass.IsZFModel.exists_checkName_func`, `ZFClass.IsZFModel.exists_gName`,
   `ZFSet.pfa_rank_val_le`, `ZFClass.pfa_subset_genExt`,
   `ZFClass.pfa_ord_mem_genExt_iff`, and `ZFClass.genericExtension_isTransitiveClass`.
3. **ZFC in generic extensions**:
   - `ZFClass.genericExtension_satisfiesComprehension`
   - `ZFClass.genericExtension_satisfiesPowerset`
   - `ZFClass.genericExtension_isRudimentaryClosed`
   - `ZFClass.genericExtension_satisfiesReplacement`
   - `ZFClass.genericExtension_isZFModel`
   - `ZFClass.genericExtension_satisfiesChoice`
   - `ZFClass.genericExtension_isZFCModel`
-/

@[expose] public section

universe u

open scoped Ordinal
open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

section NameConstructors

/-- Canonical $\mathbb{P}$-name `pfaUpairN one σ τ = {⟨σ, 1⟩, ⟨τ, 1⟩}` for
`{val_G(σ), val_G(τ)}`. -/
noncomputable def pfaUpairN (one σ τ : ZFSet.{u}) : ZFSet.{u} :=
  {pair σ one, pair τ one}

/-- Canonical $\mathbb{P}$-name `singletonName one σ = {⟨σ, 1⟩}` for `{val_G(σ)}`. -/
noncomputable def singletonName (one σ : ZFSet.{u}) : ZFSet.{u} :=
  {pair σ one}

/-- Canonical $\mathbb{P}$-name for the Kuratowski ordered pair `⟨val_G(σ), val_G(τ)⟩`. -/
noncomputable def pfaPairN (one σ τ : ZFSet.{u}) : ZFSet.{u} :=
  pfaUpairN one (singletonName one σ) (pfaUpairN one σ τ)

@[simp]
theorem pfaVal_upairName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
    (σ τ : ZFSet.{u}) :
    nameVal G (pfaUpairN one σ τ) = {nameVal G σ, nameVal G τ} := by
  ext z
  rw [mem_nameVal_iff, mem_insert_iff, mem_singleton]
  simp only [pfaUpairN, mem_insert_iff, mem_singleton]
  constructor
  · rintro ⟨π, p, _, hEq | hEq, hval⟩
    · exact .inl (hval.symm.trans (congrArg (nameVal G) (pair_injective hEq).1))
    · exact .inr (hval.symm.trans (congrArg (nameVal G) (pair_injective hEq).1))
  · rintro (rfl | rfl)
    · exact ⟨σ, one, hone, .inl rfl, rfl⟩
    · exact ⟨τ, one, hone, .inr rfl, rfl⟩

@[simp]
theorem nameVal_singletonName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
    (σ : ZFSet.{u}) :
    nameVal G (singletonName one σ) = {nameVal G σ} := by
  ext z
  rw [mem_nameVal_iff, mem_singleton]
  simp only [singletonName, mem_singleton]
  constructor
  · rintro ⟨π, p, _, hEq, hval⟩
    exact hval.symm.trans (congrArg (nameVal G) (pair_injective hEq).1)
  · rintro rfl
    exact ⟨σ, one, hone, rfl, rfl⟩

@[simp]
theorem pfaVal_pairName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
    (σ τ : ZFSet.{u}) :
    nameVal G (pfaPairN one σ τ) = pair (nameVal G σ) (nameVal G τ) := by
  rw [pfaPairN, pfaVal_upairName hone, nameVal_singletonName hone, pfaVal_upairName hone, pair]

/-- Valuation never increases von Neumann rank: `(nameVal G τ).rank ≤ τ.rank`. -/
theorem pfa_rank_val_le (G : Set ZFSet.{u}) (τ : ZFSet.{u}) : (nameVal G τ).rank ≤ τ.rank := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    apply subset_vonNeumann.mp
    intro y hy
    obtain ⟨σ, p, _, hmem, rfl⟩ := mem_nameVal_iff.mp hy
    exact mem_vonNeumann.mpr ((ih σ (rank_lt_of_pair_mem hmem)).trans_lt (rank_lt_of_pair_mem hmem))

end NameConstructors

end ZFSet

namespace ZFClass

/-! ### 1. Uniform Definability of `rankSlice` and Name Constructors -/

section UniformHelpers

/-- `x.IsOrdinal ∧ y = rankSlice M x.rank` is uniformly definable across transitive `ZF`-models. -/
theorem uDef_isRankSlice :
    UniformDef IsZFModel.{u} 2
      (fun M xs ↦ (xs 0).val.IsOrdinal ∧ (xs 1).val = rankSlice M (xs 0).val.rank) := by
  have hchar : ∀ {M : ZFClass.{u}} (hM : M.IsZFModel) (x y : M),
      (x.val.IsOrdinal ∧ y.val = rankSlice M x.val.rank) ↔
        x.val.IsOrdinal ∧ ∃ F D : M, ZFSet.IsZFPartialFunc F.val ∧
          D.val = insert x.val x.val ∧ D.val = ZFSet.pfaDm F.val ∧ ZFSet.pair x.val y.val ∈ F.val ∧
          ∀ a : M, a.val ∈ D.val → ∀ v : M, ZFSet.pair a.val v.val ∈ F.val →
            ∀ z : M, z.val ∈ v.val ↔
              ∃ b : M, b.val ∈ a.val ∧ ∃ w : M, ZFSet.pair b.val w.val ∈ F.val ∧ z.val ⊆ w.val := by
    intro M hM x y
    let htr := hM.isTransitiveClass
    refine and_congr_right fun hxOrd ↦ ⟨fun hyEq ↦ ?_, ?_⟩
    · let α := x.val.rank
      have hxEq : x.val = α.toZFSet := hxOrd.toZFSet_rank_eq.symm
      have hαM : α.toZFSet ∈ M := hxEq ▸ x.property
      have hα1M : (α + 1).toZFSet ∈ M := hM.succ_ord_mem hαM
      obtain ⟨F, hFM, hFpf, hFdom, hFval⟩ := hM.exists_rankSlice_func hα1M
      have hD : (α + 1).toZFSet = insert x.val x.val := by rw [Ordinal.toZFSet_add_one, ← hxEq]
      have hxDom : x.val ∈ ZFSet.pfaDm F := by
        rw [hFdom, hxEq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one α)
      have hxyF : ZFSet.pair x.val y.val ∈ F := by
        have hv : ZFSet.zfApp F x.val = y.val := by
          rw [hxEq, hFval α (lt_add_one α), hyEq]
        exact hv ▸ ZFSet.pair_zfApp_mem hxDom
      refine ⟨⟨F, hFM⟩, ⟨(α + 1).toZFSet, hα1M⟩, hFpf, hD, hFdom.symm, hxyF, fun a ha v hav z ↦ ?_⟩
      obtain ⟨β, hβ, haEq⟩ := Ordinal.mem_toZFSet_iff.mp ha
      have hvEq : v.val = rankSlice M β := by
        rw [← hFval β hβ, haEq, ZFSet.zfApp_eq_of_pair_mem hFpf hav]
      rw [hvEq, mem_rankSlice_iff, ZFSet.mem_vonNeumann, and_iff_left z.property]
      constructor
      · intro hlt
        have hbMem : z.val.rank.toZFSet ∈ a.val :=
          haEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
        have hbDom : z.val.rank.toZFSet ∈ ZFSet.pfaDm F := by
          rw [hFdom]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hlt.trans hβ)
        have hbw : ZFSet.pair z.val.rank.toZFSet (rankSlice M z.val.rank) ∈ F := by
          have := hFval z.val.rank (hlt.trans hβ)
          exact this ▸ ZFSet.pair_zfApp_mem hbDom
        exact ⟨⟨z.val.rank.toZFSet, htr.mem_of_mem a.property hbMem⟩, hbMem,
          ⟨rankSlice M z.val.rank, pfa_pairR_mem htr (htr.mem_of_mem hFM hbw)⟩, hbw,
          fun t ht ↦ mem_rankSlice_iff.mpr
            ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem ht), htr.mem_of_mem z.property ht⟩⟩
      · rintro ⟨b, hba, w, hbw, hzw⟩
        obtain ⟨γ, hγ, hbEq⟩ := Ordinal.mem_toZFSet_iff.mp (haEq.symm ▸ hba)
        have hwEq : w.val = rankSlice M γ := by
          rw [← hFval γ (hγ.trans hβ), hbEq, ZFSet.zfApp_eq_of_pair_mem hFpf hbw]
        have hle : z.val.rank ≤ γ := ZFSet.subset_vonNeumann.mp fun t ht ↦
          (mem_rankSlice_iff.mp (hwEq ▸ hzw ht)).1
        exact hle.trans_lt hγ
    · rintro ⟨F, D, hFpf, hDins, hDdom, hxyF, hstep⟩
      let α := x.val.rank
      have hxEq : x.val = α.toZFSet := hxOrd.toZFSet_rank_eq.symm
      have hDEq : D.val = (α + 1).toZFSet := by rw [hDins, hxEq, Ordinal.toZFSet_add_one]
      have hval : ∀ β : Ordinal.{u}, β < α + 1 →
          ∀ v : ZFSet.{u}, ZFSet.pair β.toZFSet v ∈ F.val → v = rankSlice M β := by
        intro β
        induction β using (wellFounded_lt (α := Ordinal.{u})).induction with
        | h β ih =>
          intro hβ v hv
          have hβD : β.toZFSet ∈ D.val := hDEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
          have hβM : β.toZFSet ∈ M := htr.mem_of_mem D.property hβD
          have hvM : v ∈ M := pfa_pairR_mem htr (htr.mem_of_mem F.property hv)
          ext z
          rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann]
          constructor
          · intro hzv
            have hzM : z ∈ M := htr.mem_of_mem hvM hzv
            obtain ⟨b, hbβ, w, hbw, hzw⟩ := (hstep ⟨_, hβM⟩ hβD ⟨v, hvM⟩ hv ⟨z, hzM⟩).mp hzv
            obtain ⟨γ, hγ, hbEq⟩ := Ordinal.mem_toZFSet_iff.mp hbβ
            have hwEq : w.val = rankSlice M γ := ih γ hγ (hγ.trans hβ) w.val (hbEq ▸ hbw)
            have hle : z.rank ≤ γ := ZFSet.subset_vonNeumann.mp fun t ht ↦
              (mem_rankSlice_iff.mp (hwEq ▸ hzw ht)).1
            exact ⟨hle.trans_lt hγ, hzM⟩
          · rintro ⟨hzlt, hzM⟩
            have hγD : z.rank.toZFSet ∈ D.val :=
              hDEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hzlt.trans hβ)
            have hγDom : z.rank.toZFSet ∈ ZFSet.pfaDm F.val := hDdom ▸ hγD
            let w := ZFSet.zfApp F.val z.rank.toZFSet
            have hbw : ZFSet.pair z.rank.toZFSet w ∈ F.val := ZFSet.pair_zfApp_mem hγDom
            have hwEq : w = rankSlice M z.rank := ih z.rank hzlt (hzlt.trans hβ) w hbw
            refine (hstep ⟨_, hβM⟩ hβD ⟨v, hvM⟩ hv ⟨z, hzM⟩).mpr
              ⟨⟨z.rank.toZFSet, htr.mem_of_mem D.property hγD⟩,
                Ordinal.toZFSet_mem_toZFSet_iff.mpr hzlt,
                ⟨w, pfa_pairR_mem htr (htr.mem_of_mem F.property hbw)⟩, hbw, fun t ht ↦ ?_⟩
            dsimp only
            rw [hwEq, mem_rankSlice_iff]
            exact ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem ht), htr.mem_of_mem hzM ht⟩
      exact hval α (lt_add_one α) y.val (hxEq ▸ hxyF)
  exact UniformDef.congr (fun M hM xs ↦ by
    simpa [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      hchar hM (xs 0) (xs 1)) <|
    (uDef_isOrd.mono fun _ h ↦ h.isTransitiveClass).relabel ![0] |>.and <|
    UniformDef.ex (UniformDef.ex <|
      ((uDef_isPartialFunc.mono fun _ h ↦ h.isTransitiveClass).relabel ![1]).and <|
      ((uDef_isInsert.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 2, 0]).and <|
      ((uDef_isDom.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 0]).and <|
      ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 3, 1]).and <|
      UniformDef.all ((UniformDef.of_mem 0 1).imp <| UniformDef.all <|
        ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 0, 3]).imp <|
          UniformDef.all ((UniformDef.of_mem 0 1).iff <|
            UniformDef.ex ((UniformDef.of_mem 0 3).and <| UniformDef.ex <|
              ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 0, 6]).and
                ((uDef_sub.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 0])))))

theorem uDef_isUpairName :
    UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦ (xs 3).val = ZFSet.pfaUpairN (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ZFSet.pfaUpairN]
    refine ⟨fun h ↦ ⟨⟨_, hM.mem_of_mem (xs 3).property (h ▸ ZFSet.mem_insert _ _)⟩,
        ⟨_, hM.mem_of_mem (xs 3).property (h ▸ ZFSet.mem_insert_of_mem _
            (ZFSet.mem_singleton.mpr rfl))⟩,
        rfl, rfl, h⟩,
      fun ⟨_, _, h1, h2, h3⟩ ↦ by rw [h3, h1, h2]⟩) <|
    UniformDef.ex (UniformDef.ex <|
      (uDef_isPair.relabel ![3, 2, 1]).and <|
      (uDef_isPair.relabel ![4, 2, 0]).and <|
      (uDef_isUpair.relabel ![1, 0, 5]))

theorem uDef_isSingletonName :
    UniformDef IsTransitiveClass.{u} 3
      (fun _ xs ↦ (xs 2).val = ZFSet.singletonName (xs 0).val (xs 1).val) :=
  UniformDef.congr (fun _ _ xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ZFSet.singletonName, ZFSet.pfaUpairN]
    constructor <;> intro h
    · rw [h]; ext z; simp
    · rw [h]; ext z; simp) <|
    uDef_isUpairName.relabel ![0, 1, 1, 2]

theorem uDef_isPairName :
    UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦ (xs 3).val = ZFSet.pfaPairN (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun M hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ZFSet.pfaPairN]
    refine ⟨fun h ↦ ?_, fun ⟨_, _, h1, h2, h3⟩ ↦ by rw [h3, h1, h2]⟩
    have h' : (xs 3).val = {ZFSet.pair (ZFSet.singletonName (xs 0).val (xs 1).val) (xs 0).val,
        ZFSet.pair (ZFSet.pfaUpairN (xs 0).val (xs 1).val (xs 2).val) (xs 0).val} := h
    have h1M : ZFSet.singletonName (xs 0).val (xs 1).val ∈ M :=
      pfa_pairL_mem hM (hM.mem_of_mem (xs 3).property (h' ▸ ZFSet.mem_insert _ _))
    have h2M : ZFSet.pfaUpairN (xs 0).val (xs 1).val (xs 2).val ∈ M :=
      pfa_pairL_mem hM (hM.mem_of_mem (xs 3).property
        (h' ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    exact ⟨⟨_, h1M⟩, ⟨_, h2M⟩, rfl, rfl, h⟩) <|
    UniformDef.ex (UniformDef.ex <|
      (uDef_isSingletonName.relabel ![2, 3, 1]).and <|
      (uDef_isUpairName.relabel ![2, 3, 4, 0]).and <|
      (uDef_isUpairName.relabel ![2, 1, 0, 5]))

end UniformHelpers

/-! ### 2. Check-Name Function, Generic Name, and Basic Properties of `M[G]` -/

section GenericBasics

theorem IsRudimentaryClosed.pfa_upairN_mem {M : ZFClass.{u}} (hM : M.IsRudimentaryClosed)
    {one σ τ : ZFSet.{u}} (hone : one ∈ M) (hσ : σ ∈ M) (hτ : τ ∈ M) :
    ZFSet.pfaUpairN one σ τ ∈ M :=
  hM.upair_mem (hM.pair_mem hσ hone) (hM.pair_mem hτ hone)

theorem IsRudimentaryClosed.singletonName_mem {M : ZFClass.{u}} (hM : M.IsRudimentaryClosed)
    {one σ : ZFSet.{u}} (hone : one ∈ M) (hσ : σ ∈ M) :
    ZFSet.singletonName one σ ∈ M :=
  hM.singleton_mem (hM.pair_mem hσ hone)

theorem IsRudimentaryClosed.pfa_pairN_mem {M : ZFClass.{u}} (hM : M.IsRudimentaryClosed)
    {one σ τ : ZFSet.{u}} (hone : one ∈ M) (hσ : σ ∈ M) (hτ : τ ∈ M) :
    ZFSet.pfaPairN one σ τ ∈ M :=
  hM.pfa_upairN_mem hone (hM.singletonName_mem hone hσ) (hM.pfa_upairN_mem hone hσ hτ)

/-- For every `one, A ∈ M` in a transitive `ZF`-model `M`, `M` contains the function mapping each
`x ∈ A` to `ZFSet.checkName one x`. -/
theorem IsZFModel.exists_checkName_func {M : ZFClass.{u}} (hM : M.IsZFModel)
    {one A : ZFSet.{u}} (hone : one ∈ M) (hA : A ∈ M) :
    ∃ f ∈ M, ZFSet.IsZFPartialFunc f ∧ ZFSet.pfaDm f = A ∧
      ∀ x ∈ A, ZFSet.pair x (ZFSet.checkName one x) ∈ f := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let T := ZFSet.trcl A
  have hTM : T ∈ M := hM.trcl_mem hA
  let E := ZFSet.epsRel T
  have hEM : E ∈ M := hM.epsRel_mem hTM
  have hwfV : WellFounded (fun u v : T ↦ ZFSet.pair u.val v.val ∈ E) := ZFSet.wellFounded_epsRel T
  let G : M → M → M → Prop := fun _ h y ↦ y.val = (ZFSet.pfaRn h.val).prod {one}
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by
      simp only [G, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hM.zfRan_mem (xs 1).property⟩, rfl, h⟩, fun ⟨_, hr, h⟩ ↦ hr ▸ h⟩) <|
      ModelDef.ex (((uDef_isRan.toModelDef htr).relabel ![2, 0]).and
        ((((uDef_isProd.toModelDef htr).relabel ![1, 0, 2]).fix
          ⟨{one}, hrud.singleton_mem hone⟩).relabel ![0, 3]))
  have htot : ∀ a : M, a.val ∈ T → ∀ h : M, ZFSet.IsZFPartialFunc h.val →
      ZFSet.pfaDm h.val = ZFSet.predRel T E a.val → ∃! y : M, G a h y :=
    fun _ _ h _ _ ↦ ⟨⟨_, hrud.prod_mem (hM.zfRan_mem h.property) (hrud.singleton_mem hone)⟩, rfl,
      fun _ hy ↦ Subtype.ext hy⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hM.exists_wfRec hTM hEM (isModelWellFounded_of_wellFounded M hwfV) hdefG htot
  have hval : ∀ a : T, ZFSet.zfApp F a.val = ZFSet.checkName one a.val := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      have hrec : ZFSet.zfApp F a.val =
          (ZFSet.pfaRn (ZFSet.zfRestrict F (ZFSet.predRel T E a.val))).prod {one} :=
        hFG ⟨a.val, htr.mem_of_mem hTM a.property⟩ a.property
      have hcheck : ZFSet.checkName one a.val =
          ZFSet.iUnion fun y : a.val ↦ {ZFSet.pair (ZFSet.checkName one y.val) one} :=
        WellFounded.fix_eq _ _ _
      ext p
      rw [hrec, ZFSet.mem_prod, hcheck, ZFSet.mem_iUnion]
      simp only [ZFSet.pfa_mem_ran_i, ZFSet.mem_singleton, ZFSet.pair_mem_zfRestrict_iff,
        ZFSet.mem_predRel_iff]
      constructor
      · rintro ⟨w, ⟨b, hbw, hbT, hbaE⟩, q, hq, rfl⟩
        have hba : b ∈ a.val := (ZFSet.pair_mem_epsRel_iff.mp hbaE).2.2
        have hwEq : w = ZFSet.checkName one b :=
          (ZFSet.zfApp_eq_of_pair_mem hFpf hbw).symm.trans (ih ⟨b, hbT⟩ hbaE)
        exact ⟨⟨b, hba⟩, by rw [hq, hwEq]⟩
      · rintro ⟨⟨b, hba⟩, rfl⟩
        have hbT : b ∈ T := (ZFSet.isTransitive_trcl A) a.val a.property hba
        have hbaE : ZFSet.pair b a.val ∈ E := ZFSet.pair_mem_epsRel_iff.mpr ⟨hbT, a.property, hba⟩
        have hbEq := ih ⟨b, hbT⟩ hbaE
        exact ⟨ZFSet.checkName one b, ⟨b, hbEq ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hbT),
          hbT, hbaE⟩, one, rfl, rfl⟩
  let f := ZFSet.zfRestrict F A
  refine ⟨f, hM.zfRestrict_mem hFM hA,
    ⟨fun p hp ↦ hFpf.1 p (ZFSet.mem_zfRestrict_iff.mp hp).1,
     fun x y₁ y₂ h1 h2 ↦ hFpf.2 x y₁ y₂
       (ZFSet.pair_mem_zfRestrict_iff.mp h1).1 (ZFSet.pair_mem_zfRestrict_iff.mp h2).1⟩,
    ?_, fun x hx ↦ ?_⟩
  · ext x; rw [ZFSet.pfa_mem_dom_i]
    refine ⟨fun ⟨y, hxy⟩ ↦ (ZFSet.pair_mem_zfRestrict_iff.mp hxy).2, fun hx ↦ ?_⟩
    have hxT : x ∈ T := ZFSet.subset_trcl A hx
    exact ⟨ZFSet.checkName one x, ZFSet.pair_mem_zfRestrict_iff.mpr
      ⟨(hval ⟨x, hxT⟩) ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hxT), hx⟩⟩
  · have hxT : x ∈ T := ZFSet.subset_trcl A hx
    exact ZFSet.pair_mem_zfRestrict_iff.mpr
      ⟨(hval ⟨x, hxT⟩) ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hxT), hx⟩

/-- Canonical name `gName ∈ M` for the generic filter `G`: `p ∈ nameVal G gName ↔ p ∈ G`. -/
theorem IsZFModel.exists_gName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet one : ZFSet.{u}} (hpSet : pSet ∈ M) (hone : one ∈ M) :
    ∃ gName ∈ M, ∀ (G : Set ZFSet.{u}), (∀ p ∈ G, p ∈ pSet) → one ∈ G →
      ∀ z : ZFSet.{u}, z ∈ ZFSet.nameVal G gName ↔ z ∈ G := by
  obtain ⟨f, hfM, hfpf, _, hfval⟩ := hM.exists_checkName_func hone hpSet
  let gName := ZFSet.pfaIv (ZFSet.pfaRn f) pSet f
  refine ⟨gName, hM.pfaInv_mem (hM.zfRan_mem hfM) hpSet hfM, fun G hGsub honeG z ↦ ?_⟩
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨σ, p, hpG, hmem, rfl⟩
    obtain ⟨_, hpP, hpf⟩ := ZFSet.pair_mem_zfInv_iff.mp hmem
    have hσEq : σ = ZFSet.checkName one p := hfpf.2 p σ _ hpf (hfval p hpP)
    rw [hσEq, ZFSet.nameVal_checkName honeG]
    exact hpG
  · intro hzG
    have hzP : z ∈ pSet := hGsub z hzG
    have hzf : ZFSet.pair z (ZFSet.checkName one z) ∈ f := hfval z hzP
    refine ⟨ZFSet.checkName one z, z, hzG, ZFSet.pair_mem_zfInv_iff.mpr
      ⟨ZFSet.pfa_mem_ran_i.mpr ⟨z, hzf⟩, hzP, hzf⟩, ZFSet.nameVal_checkName honeG z⟩

/-- The ground model embeds in every generic extension: `M ⊆ M.genericExtension G`. -/
theorem pfa_subset_genExt {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hone : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    M ⊆ M.genericExtension G :=
  fun x hx ↦ ⟨ZFSet.checkName one x, hM.pfa_check_mem hone hx, ZFSet.nameVal_checkName hG.2.1 x⟩

/-- Generic extensions preserve the exact class of ordinals: `α.toZFSet ∈ M[G] ↔ α.toZFSet ∈ M`. -/
theorem pfa_ord_mem_genExt_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hone : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) (α : Ordinal.{u}) :
    α.toZFSet ∈ M.genericExtension G ↔ α.toZFSet ∈ M := by
  refine ⟨?_, fun h ↦ pfa_subset_genExt hM hone hG h⟩
  rintro ⟨τ, hτM, hτEq⟩
  have hle : α ≤ τ.rank := by
    calc α = α.toZFSet.rank := (Ordinal.rank_toZFSet α).symm
      _ = (ZFSet.nameVal G τ).rank := by rw [hτEq]
      _ ≤ τ.rank := ZFSet.pfa_rank_val_le G τ
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact hM.ord_mem_of_lt hlt (hM.pfa_rank_mem hτM)
  · exact hM.pfa_rank_mem hτM

/-- Every generic extension of a transitive class is a transitive class. -/
theorem genericExtension_isTransitiveClass {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (G : Set ZFSet.{u}) : (M.genericExtension G).IsTransitiveClass := by
  intro y hy z hzy
  obtain ⟨τ, hτM, rfl⟩ := hy
  obtain ⟨σ, p, _, hmem, rfl⟩ := ZFSet.mem_nameVal_iff.mp hzy
  exact ⟨σ, pfa_pairL_mem hM (hM.mem_of_mem hτM hmem), rfl⟩

end GenericBasics

/-! ### 3. Verification of ZFC in Generic Extensions -/

section ZFCInExtension

private noncomputable def chooseName {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (a : M.genericExtension G) : M :=
  ⟨Classical.choose a.property, (Classical.choose_spec a.property).1⟩

private lemma nameVal_chooseName {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (a : M.genericExtension G) : ZFSet.nameVal G (chooseName a).val = a.val :=
  (Classical.choose_spec a.property).2

/-- **Comprehension** holds in every generic extension `M[G]` of a transitive `ZF`-model `M`. -/
theorem genericExtension_satisfiesComprehension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesComprehension := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  rw [satisfiesComprehension_iff_boundedFormula]
  intro x hx φ
  obtain ⟨τ, hτM, rfl⟩ := hx
  let v : M.genericExtension G → M := chooseName
  have hvId : (fun a : M.genericExtension G ↦
      (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val, (v a).property, rfl⟩⟩ : M.genericExtension G)) =
          id :=
    funext fun a ↦ Subtype.ext (nameVal_chooseName a)
  let D := ZFSet.pfaDm τ
  have hDM : D ∈ M := hM.zfDom_mem hτM
  let σSub := (D.prod pSet).sep fun u ↦
    ∃ π p : ZFSet.{u}, u = ZFSet.pair π p ∧
      PfaForces M pSet leSet p φ (fun a ↦ (v a).val) ![π] ∧
      ForcesMem pSet leSet p π τ
  have hσSubM : σSub ∈ M := by
    have hF : ModelDef M 2 fun args ↦
        PfaForces M pSet leSet (args 0).val φ (fun a ↦ (v a).val) ![(args 1).val] :=
      ModelDef.congr (fun args ↦ iff_of_eq (congrArg
        (PfaForces M pSet leSet (args 0).val φ (fun a ↦ (v a).val))
        (funext (Fin.forall_fin_one.mpr rfl) : ![(args 1).val] =
            fun i : Fin 1 ↦ (args i.succ).val)))
        (mDef_forces hM hpSet hleSet v φ)
    have hMem : ModelDef M 2 fun args ↦ ForcesMem pSet leSet (args 0).val (args 1).val τ :=
      ModelDef.congr (fun args ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
        (((((uDef_forcesMem.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
          ![1, 2, 0]).fix ⟨τ, hτM⟩)
    have hdef : ModelDef M 1 fun xs ↦
        ∃ π p : ZFSet.{u}, (xs 0).val = ZFSet.pair π p ∧
          PfaForces M pSet leSet p φ (fun a ↦ (v a).val) ![π] ∧
          ForcesMem pSet leSet p π τ :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨π, p, hEq, h1, h2⟩ ↦
            ⟨⟨π, pfa_pairL_mem htr (hEq ▸ (xs 0).property)⟩,
             ⟨p, pfa_pairR_mem htr (hEq ▸ (xs 0).property)⟩, hEq, h1, h2⟩,
          fun ⟨π, p, hEq, h1, h2⟩ ↦ ⟨π.val, p.val, hEq, h1, h2⟩⟩) <|
        ModelDef.ex (ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
          (hF.relabel ![0, 1]).and (hMem.relabel ![0, 1]))
    exact hdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hDM hpSet)
  refine ⟨σSub, hσSubM, ZFSet.ext fun z ↦ ?_⟩
  rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sep]
  constructor
  · rintro ⟨π, p, hpG, hmem, rfl⟩
    obtain ⟨hprod, π', p', hEq, hfor, hfm⟩ := ZFSet.mem_sep.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hπM : π ∈ M := htr.mem_of_mem hDM (ZFSet.pair_mem_prod.mp hprod).1
    have hmemVal : ZFSet.nameVal G π ∈ ZFSet.nameVal G τ :=
      (pfaMem_truth_iff hM hP hpSet hleSet hG hπM hτM).mpr ⟨p, hpG, hfm⟩
    refine ⟨hmemVal, ⟨π, hπM, rfl⟩, ?_⟩
    have htr' := (pfa_truth_iff hM hP hpSet hleSet hG v φ ![⟨π, hπM⟩]).mpr ⟨p, hpG, by
      convert hfor using 1; exact funext (Fin.forall_fin_one.mpr rfl)⟩
    rw [hvId] at htr'
    have harg : (fun i : Fin 1 ↦
        (⟨ZFSet.nameVal G ((![(⟨π, hπM⟩ : M)] : Fin 1 → M) i).val,
          ⟨((![(⟨π, hπM⟩ : M)] : Fin 1 → M) i).val, ((![(⟨π, hπM⟩ : M)] : Fin 1 →
              M) i).property, rfl⟩⟩ :
          M.genericExtension G)) = ![⟨ZFSet.nameVal G π, ⟨π, hπM, rfl⟩⟩] :=
      funext (Fin.forall_fin_one.mpr rfl)
    rw [harg] at htr'
    exact htr'
  · rintro ⟨hzτ, hzExt, hreal⟩
    obtain ⟨π, q₀, hq₀G, hπq₀, rfl⟩ := ZFSet.mem_nameVal_iff.mp hzτ
    have hπD : π ∈ D := ZFSet.pfa_mem_dom_i.mpr ⟨q₀, hπq₀⟩
    have hπM : π ∈ M := htr.mem_of_mem hDM hπD
    obtain ⟨q₁, hq₁G, hq₁m⟩ := (pfaMem_truth_iff hM hP hpSet hleSet hG hπM hτM).mp hzτ
    have harg : (fun i : Fin 1 ↦
        (⟨ZFSet.nameVal G ((![(⟨π, hπM⟩ : M)] : Fin 1 → M) i).val,
          ⟨((![(⟨π, hπM⟩ : M)] : Fin 1 → M) i).val, ((![(⟨π, hπM⟩ : M)] : Fin 1 →
              M) i).property, rfl⟩⟩ :
          M.genericExtension G)) = ![⟨ZFSet.nameVal G π, hzExt⟩] :=
      funext (Fin.forall_fin_one.mpr rfl)
    obtain ⟨q₂, hq₂G, hq₂f⟩ := (pfa_truth_iff hM hP hpSet hleSet hG v φ ![⟨π, hπM⟩]).mp (by
      rw [hvId, harg]; exact hreal)
    obtain ⟨r, hrG, hrq₁, hrq₂⟩ := hG.2.2.2.1 q₁ hq₁G q₂ hq₂G
    have hr : r ∈ pSet := hG.1 r hrG
    have hrf : PfaForces M pSet leSet r φ (fun a ↦ (v a).val) ![π] := by
      convert hq₂f.mono hP hr hrq₂ using 1; exact funext (Fin.forall_fin_one.mpr rfl)
    exact ⟨π, r, hrG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπD, hr⟩,
      π, r, rfl, hrf, hq₁m.mono hP hr hrq₁⟩, rfl⟩

/-- **Power Set** holds in every generic extension `M[G]` of a transitive `ZF`-model `M`. -/
theorem genericExtension_satisfiesPowerset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesPowerset := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hone : one ∈ M := htr.mem_of_mem hpSet hP.1
  intro x hx
  obtain ⟨τ, hτM, rfl⟩ := hx
  let D := ZFSet.pfaDm τ
  have hDM : D ∈ M := hM.zfDom_mem hτM
  let B := powersetM M (D.prod pSet)
  have hBM : B ∈ M := hM.powersetM_mem (hrud.prod_mem hDM hpSet)
  let powSupName := B.prod {one}
  have hSupM : powSupName ∈ M := hrud.prod_mem hBM (hrud.singleton_mem hone)
  let P := ZFSet.nameVal G powSupName
  have hPM : P ∈ M.genericExtension G := ⟨powSupName, hSupM, rfl⟩
  have htrExt : (M.genericExtension G).IsTransitiveClass :=
    genericExtension_isTransitiveClass htr G
  have hcompExt := genericExtension_satisfiesComprehension hM hP hpSet hleSet hG
  have hEq : (ZFSet.nameVal G τ).powerset.sep (· ∈ M.genericExtension G) =
      P.sep (fun y ↦ y ⊆ ZFSet.nameVal G τ) := by
    ext y
    simp only [ZFSet.mem_sep, ZFSet.mem_powerset]
    constructor
    · rintro ⟨hysub, σ, hσM, rfl⟩
      refine ⟨?_, hysub⟩
      let σ' := (D.prod pSet).sep fun u ↦
        ∃ π p : ZFSet.{u}, u = ZFSet.pair π p ∧ ForcesMem pSet leSet p π σ
      have hσ'M : σ' ∈ M := by
        have hMem : ModelDef M 2 fun args ↦ ForcesMem pSet leSet (args 0).val (args 1).val σ :=
          ModelDef.congr (fun args ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val])
            (((((uDef_forcesMem.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
              ![1, 2, 0]).fix ⟨σ, hσM⟩)
        have hdef : ModelDef M 1 fun xs ↦
            ∃ π p : ZFSet.{u}, (xs 0).val = ZFSet.pair π p ∧ ForcesMem pSet leSet p π σ :=
          ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            exact ⟨fun ⟨π, p, hEq, hfm⟩ ↦
                ⟨⟨π, pfa_pairL_mem htr (hEq ▸ (xs 0).property)⟩,
                 ⟨p, pfa_pairR_mem htr (hEq ▸ (xs 0).property)⟩, hEq, hfm⟩,
              fun ⟨π, p, hEq, hfm⟩ ↦ ⟨π.val, p.val, hEq, hfm⟩⟩) <|
            ModelDef.ex (ModelDef.ex <|
              ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hMem.relabel ![0, 1]))
        exact hdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hDM hpSet)
      have hσ'B : σ' ∈ B := mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hσ'M⟩
      have hvalEq : ZFSet.nameVal G σ' = ZFSet.nameVal G σ := by
        ext z
        constructor
        · intro hz
          obtain ⟨π, p, hpG, hmem, rfl⟩ := ZFSet.mem_nameVal_iff.mp hz
          obtain ⟨hprod, π', p', hEq, hfm⟩ := ZFSet.mem_sep.mp hmem
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          have hπM : π ∈ M := htr.mem_of_mem hDM (ZFSet.pair_mem_prod.mp hprod).1
          exact (pfaMem_truth_iff hM hP hpSet hleSet hG hπM hσM).mpr ⟨p, hpG, hfm⟩
        · intro hz
          obtain ⟨π, q, _, hπq, rfl⟩ := ZFSet.mem_nameVal_iff.mp (hysub hz)
          have hπD : π ∈ D := ZFSet.pfa_mem_dom_i.mpr ⟨q, hπq⟩
          have hπM : π ∈ M := htr.mem_of_mem hDM hπD
          obtain ⟨p, hpG, hfm⟩ := (pfaMem_truth_iff hM hP hpSet hleSet hG hπM hσM).mp hz
          exact ZFSet.mem_nameVal_iff.mpr ⟨π, p, hpG, ZFSet.mem_sep.mpr
            ⟨ZFSet.pair_mem_prod.mpr ⟨hπD, hG.1 p hpG⟩, π, p, rfl, hfm⟩, rfl⟩
      exact ZFSet.mem_nameVal_iff.mpr ⟨σ', one, hG.2.1,
        ZFSet.pair_mem_prod.mpr ⟨hσ'B, ZFSet.mem_singleton.mpr rfl⟩, hvalEq⟩
    · rintro ⟨hyP, hysub⟩
      exact ⟨hysub, htrExt.mem_of_mem hPM hyP⟩
  rw [hEq]
  exact (((uDef_sub.toModelDef htrExt).relabel ![1, 0]).fix
    ⟨ZFSet.nameVal G τ, ⟨τ, hτM, rfl⟩⟩).sep_mem htrExt hcompExt hPM

/-- **Rudimentary closure** holds in every generic extension `M[G]` of a transitive
`ZF`-model `M`. -/
theorem genericExtension_isRudimentaryClosed {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsRudimentaryClosed := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hone : one ∈ M := htr.mem_of_mem hpSet hP.1
  have hsub := pfa_subset_genExt hM hone hG
  have htrExt := genericExtension_isTransitiveClass htr G
  have hcompExt := genericExtension_satisfiesComprehension hM hP hpSet hleSet hG
  have hpowExt := genericExtension_satisfiesPowerset hM hP hpSet hleSet hG
  have hupair : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M.genericExtension G → y ∈ M.genericExtension G →
      ({x, y} : ZFSet.{u}) ∈ M.genericExtension G := by
    rintro _ _ ⟨σ, hσM, rfl⟩ ⟨τ, hτM, rfl⟩
    exact ⟨ZFSet.pfaUpairN one σ τ, hrud.pfa_upairN_mem hone hσM hτM,
      ZFSet.pfaVal_upairName hG.2.1 σ τ⟩
  have hsUnion : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M.genericExtension G →
      ZFSet.sUnion x ∈ M.genericExtension G := by
    rintro _ ⟨τ, hτM, rfl⟩
    let U := ZFSet.trcl τ
    have hUM : U ∈ M := hM.trcl_mem hτM
    let uName := (U.prod pSet).sep fun u ↦
      ∃ ρ r σ p q : ZFSet.{u}, u = ZFSet.pair ρ r ∧
        ZFSet.pair σ p ∈ τ ∧ ZFSet.pair ρ q ∈ σ ∧
        p ∈ pSet ∧ q ∈ pSet ∧ ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet
    have huNameM : uName ∈ M := by
      have hdef : ModelDef M 1 fun xs ↦
          ∃ ρ r σ p q : ZFSet.{u}, (xs 0).val = ZFSet.pair ρ r ∧
            ZFSet.pair σ p ∈ τ ∧ ZFSet.pair ρ q ∈ σ ∧
            p ∈ pSet ∧ q ∈ pSet ∧ ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet :=
        ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun ⟨ρ, r, σ, p, q, hEq, hστ, hρσ, hp, hq, hrp, hrq⟩ ↦
              ⟨⟨ρ, pfa_pairL_mem htr (hEq ▸ (xs 0).property)⟩,
               ⟨r, pfa_pairR_mem htr (hEq ▸ (xs 0).property)⟩,
               ⟨σ, pfa_pairL_mem htr (htr.mem_of_mem hτM hστ)⟩,
               ⟨p, htr.mem_of_mem hpSet hp⟩,
               ⟨q, htr.mem_of_mem hpSet hq⟩,
               hEq, hστ, hρσ, hp, hq, hrp, hrq⟩,
            fun ⟨ρ, r, σ, p, q, hEq, hστ, hρσ, hp, hq, hrp, hrq⟩ ↦
              ⟨ρ.val, r.val, σ.val, p.val, q.val, hEq, hστ, hρσ, hp, hq, hrp, hrq⟩⟩) <|
          ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![4, 3, 5]).and <|
            (mDef_pairMem_const htr ⟨τ, hτM⟩ 2 1).and <|
            ((uDef_pairMem.toModelDef htr).relabel ![4, 0, 2]).and <|
            (ModelDef.of_mem_const 1 ⟨pSet, hpSet⟩).and <|
            (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
            (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 3 1).and
            (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 3 0)))))
      exact hdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hUM hpSet)
    refine ⟨uName, huNameM, ZFSet.ext fun z ↦ ?_⟩
    rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨ρ, r, hrG, hmem, rfl⟩
      obtain ⟨_, ρ', r', σ, p, q, hEq, hστ, hρσ, hp, hq, hrp, hrq⟩ := ZFSet.mem_sep.mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨ZFSet.nameVal G σ,
        ZFSet.mem_nameVal_iff.mpr ⟨σ, p, hG.2.2.1 r hrG p hp hrp, hστ, rfl⟩,
        ZFSet.mem_nameVal_iff.mpr ⟨ρ, q, hG.2.2.1 r hrG q hq hrq, hρσ, rfl⟩⟩
    · rintro ⟨y, hyτ, hzy⟩
      obtain ⟨σ, p, hpG, hστ, rfl⟩ := ZFSet.mem_nameVal_iff.mp hyτ
      obtain ⟨ρ, q, hqG, hρσ, rfl⟩ := ZFSet.mem_nameVal_iff.mp hzy
      have hσU : σ ∈ U := pfa_pairL_mem (ZFSet.isTransitive_trcl τ) (ZFSet.subset_trcl τ hστ)
      have hρU : ρ ∈ U :=
        pfa_pairL_mem (ZFSet.isTransitive_trcl τ) ((ZFSet.isTransitive_trcl τ) σ hσU hρσ)
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
      exact ⟨ρ, r, hrG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hρU, hG.1 r hrG⟩,
        ρ, r, σ, p, q, rfl, hστ, hρσ, hG.1 p hpG, hG.1 q hqG, hrp, hrq⟩, rfl⟩
  have hsdiff : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M.genericExtension G → y ∈ M.genericExtension G →
      x \ y ∈ M.genericExtension G := fun x y hx hy ↦ by
    have hEq : x \ y = x.sep (fun z ↦ z ∉ y) := by ext z; simp [ZFSet.mem_sdiff]
    rw [hEq]
    exact (ModelDef.of_mem_const 0 ⟨y, hy⟩).not.sep_mem htrExt hcompExt hx
  have hprod : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M.genericExtension G → y ∈ M.genericExtension G →
      ZFSet.prod x y ∈ M.genericExtension G := fun x y hx hy ↦ by
    have hU : x ∪ y ∈ M.genericExtension G := by
      have : x ∪ y = ZFSet.sUnion {x, y} := by ext z; simp
      rw [this]; exact hsUnion (hupair hx hy)
    let P₁ := (x ∪ y).powerset.sep (· ∈ M.genericExtension G)
    have hP₁ : P₁ ∈ M.genericExtension G := hpowExt (x ∪ y) hU
    let P₂ := P₁.powerset.sep (· ∈ M.genericExtension G)
    have hP₂ : P₂ ∈ M.genericExtension G := hpowExt P₁ hP₁
    have hEq : ZFSet.prod x y = P₂.sep fun z ↦ ∃ a ∈ x, ∃ b ∈ y, z = ZFSet.pair a b := by
      ext z; rw [ZFSet.mem_sep, ZFSet.mem_prod]
      refine ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨?_, a, ha, b, hb, hz⟩, fun ⟨_, h⟩ ↦ h⟩
      have haM := htrExt.mem_of_mem hx ha
      have hbM := htrExt.mem_of_mem hy hb
      have hsing : ({a} : ZFSet.{u}) ∈ P₁ := ZFSet.mem_sep.mpr
        ⟨ZFSet.mem_powerset.mpr fun t ht ↦
          ZFSet.mem_union.mpr (.inl (ZFSet.mem_singleton.mp ht ▸ ha)),
          by simpa using hupair haM haM⟩
      have hpair : ({a, b} : ZFSet.{u}) ∈ P₁ := ZFSet.mem_sep.mpr
        ⟨ZFSet.mem_powerset.mpr fun t ht ↦ by
          rcases ZFSet.mem_insert_iff.mp ht with rfl | ht'
          · exact ZFSet.mem_union.mpr (.inl ha)
          · exact ZFSet.mem_union.mpr (.inr (ZFSet.mem_singleton.mp ht' ▸ hb)),
          hupair haM hbM⟩
      have hpairM : ZFSet.pair a b ∈ M.genericExtension G :=
        hupair (by simpa using hupair haM haM) (hupair haM hbM)
      refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun t ht ↦ ?_, hz ▸ hpairM⟩
      rw [hz, ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hsing
      · exact hpair
    rw [hEq]
    have hdef : ModelDef (M.genericExtension G) 1 fun xs ↦
        ∃ a ∈ x, ∃ b ∈ y, (xs 0).val = ZFSet.pair a b :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨a, ha, b, hb, hEq⟩ ↦
            ⟨⟨a, htrExt.mem_of_mem hx ha⟩, ha, ⟨b, htrExt.mem_of_mem hy hb⟩, hb, hEq⟩,
          fun ⟨a, ha, b, hb, hEq⟩ ↦ ⟨a.val, ha, b.val, hb, hEq⟩⟩) <|
        ModelDef.ex ((ModelDef.of_mem_const 0 ⟨x, hx⟩).and <|
          ModelDef.ex ((ModelDef.of_mem_const 0 ⟨y, hy⟩).and
            ((uDef_isPair.toModelDef htrExt).relabel ![1, 0, 2])))
    exact hdef.sep_mem htrExt hcompExt hP₂
  exact ⟨hsub hrud.empty_mem, hsub hrud.omega_mem, hupair, hsUnion, hsdiff, hprod⟩

/-- **Replacement** holds in every generic extension `M[G]` of a transitive `ZF`-model `M`. -/
theorem genericExtension_satisfiesReplacement {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesReplacement := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hone : one ∈ M := htr.mem_of_mem hpSet hP.1
  have htrExt := genericExtension_isTransitiveClass htr G
  have hcompExt := genericExtension_satisfiesComprehension hM hP hpSet hleSet hG
  rw [satisfiesReplacement_iff_boundedFormula]
  intro x hx ψ huniq
  obtain ⟨τ, hτM, rfl⟩ := hx
  let v : M.genericExtension G → M := chooseName
  have hvId : (fun a : M.genericExtension G ↦
      (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val, (v a).property, rfl⟩⟩ : M.genericExtension G)) =
          id :=
    funext fun a ↦ Subtype.ext (nameVal_chooseName a)
  let A := (ZFSet.pfaDm τ).prod pSet
  have hAM : A ∈ M := hrud.prod_mem (hM.zfDom_mem hτM) hpSet
  let HasF : M → M → Prop := fun u α ↦
    α.val.IsOrdinal ∧ ∃ σ p V ρ : M, u.val = ZFSet.pair σ.val p.val ∧
      V.val = rankSlice M α.val.rank ∧ ρ.val ∈ V.val ∧
      PfaForces M pSet leSet p.val ψ (fun a ↦ (v a).val) ![σ.val, ρ.val]
  have hHasF : ModelDef M 2 fun xs ↦ HasF (xs 0) (xs 1) := by
    have hFor2 : ModelDef M 3 fun args ↦
        PfaForces M pSet leSet (args 0).val ψ (fun a ↦ (v a).val) ![(args 1).val, (args 2).val] :=
      ModelDef.congr (fun args ↦ iff_of_eq (congrArg
        (PfaForces M pSet leSet (args 0).val ψ (fun a ↦ (v a).val))
        (funext fun i ↦ by fin_cases i <;> rfl))) (mDef_forces hM hpSet hleSet v ψ)
    exact ModelDef.congr (fun xs ↦ by
      simp only [HasF, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨hOrd, σ, p, V, ρ, hu, hV, hρ, hf⟩ ↦ ⟨σ, p, V, ρ, hu, ⟨hOrd, hV⟩, hρ, hf⟩,
        fun ⟨σ, p, V, ρ, hu, ⟨hOrd, hV⟩, hρ, hf⟩ ↦ ⟨hOrd, σ, p, V, ρ, hu, hV, hρ, hf⟩⟩) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![3, 2, 4]).and <|
        ((uDef_isRankSlice.toModelDef hM).relabel ![5, 1]).and <|
        (ModelDef.of_mem 0 1).and (hFor2.relabel ![2, 3, 0]))))
  let R : M → M → Prop := fun u y ↦
    (HasF u y ∧ ∀ γ : M, γ.val ∈ y.val → ¬ HasF u γ) ∨
    ((¬ ∃ α : M, HasF u α) ∧ y.val = ∅)
  have hR : ModelDef M 2 fun xs ↦ R (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val])
      ((hHasF.and (ModelDef.all ((ModelDef.of_mem 0 2).imp (hHasF.relabel ![1, 0]).not))).or <|
        (ModelDef.ex (hHasF.relabel ![1, 0])).not.and ((uDef_isEmpty.toModelDef htr).relabel ![1]))
  have htot : ∀ u : M, u.val ∈ A → ∃! y : M, R u y := fun u _ ↦ by
    by_cases hex : ∃ α : M, HasF u α
    · let S : Set Ordinal.{u} := {o | ∃ ho : o.toZFSet ∈ M, HasF u ⟨o.toZFSet, ho⟩}
      have hSne : S.Nonempty := by
        obtain ⟨α, hα⟩ := hex
        have hEq : α.val.rank.toZFSet = α.val := hα.1.toZFSet_rank_eq
        exact ⟨α.val.rank, hEq.symm ▸ α.property, by convert hα using 1; exact Subtype.ext hEq⟩
      obtain ⟨ho₀, hHas0⟩ := csInf_mem hSne
      refine ⟨⟨(sInf S).toZFSet, ho₀⟩, .inl ⟨hHas0, fun γ hγ hγHas ↦ ?_⟩, fun y hy ↦ ?_⟩
      · obtain ⟨o, ho, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ
        have hoS : o ∈ S := ⟨hγEq ▸ γ.property, by convert hγHas using 1; exact Subtype.ext hγEq⟩
        exact not_le_of_gt ho (csInf_le (OrderBot.bddBelow S) hoS)
      · rcases hy with ⟨hyHas, hyMin⟩ | ⟨hno, _⟩
        · have hyOrd : y.val.IsOrdinal := hyHas.1
          apply Subtype.ext
          rcases lt_trichotomy y.val.rank (sInf S) with hlt | hEq | hgt
          · exfalso
            have hyMem : y.val ∈ (sInf S).toZFSet :=
              hyOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
            have hoS : y.val.rank ∈ S := ⟨hyOrd.toZFSet_rank_eq.symm ▸ y.property, by
              convert hyHas using 1; exact Subtype.ext hyOrd.toZFSet_rank_eq⟩
            exact not_le_of_gt hlt (csInf_le (OrderBot.bddBelow S) hoS)
          · exact hyOrd.toZFSet_rank_eq.symm.trans (congrArg Ordinal.toZFSet hEq)
          · exfalso
            exact hyMin ⟨(sInf S).toZFSet, ho₀⟩
              (hyOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) hHas0
        · exact (hno hex).elim
    · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨hex, rfl⟩, fun y hy ↦ ?_⟩
      rcases hy with ⟨hyHas, _⟩ | ⟨_, hy0⟩
      · exact (hex ⟨y, hyHas⟩).elim
      · exact Subtype.ext hy0
  obtain ⟨B, hBM, hBiff⟩ := hR.replacement hM.satisfiesReplacement hAM htot
  let β := B.rank
  have hβM : β.toZFSet ∈ M := hM.pfa_rank_mem hBM
  let supName := (rankSlice M β).prod {one}
  have hSupM : supName ∈ M := hrud.prod_mem (hM.pfa_rSlice_mem hβM) (hrud.singleton_mem hone)
  let Y := ZFSet.nameVal G supName
  have hYM : Y ∈ M.genericExtension G := ⟨supName, hSupM, rfl⟩
  let img := Y.sep fun z ↦
    ∃ hz : z ∈ M.genericExtension G, ∃ a : M.genericExtension G,
      a.val ∈ ZFSet.nameVal G τ ∧ ψ.Realize id ![a, ⟨z, hz⟩]
  have himgM : img ∈ M.genericExtension G := by
    have hψDef : ModelDef (M.genericExtension G) 2 fun xs ↦ ψ.Realize id xs :=
      ⟨ψ.toFormula, fun xs ↦ by
        simp only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]⟩
    have hdef : ModelDef (M.genericExtension G) 1 fun xs ↦
        ∃ hz : (xs 0).val ∈ M.genericExtension G, ∃ a : M.genericExtension G,
          a.val ∈ ZFSet.nameVal G τ ∧ ψ.Realize id ![a, ⟨(xs 0).val, hz⟩] :=
      ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero]
        refine ⟨fun ⟨_, a, ha, hr⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, hr⟩ ↦ ⟨(xs 0).property, a, ha, ?_⟩⟩
        · convert hr using 2; funext i; fin_cases i <;> rfl
        · convert hr using 2; funext i; fin_cases i <;> rfl) <|
        ModelDef.ex ((ModelDef.of_mem_const 0
          (⟨ZFSet.nameVal G τ, ⟨τ, hτM, rfl⟩⟩ : M.genericExtension G)).and
          (hψDef.relabel ![0, 1]))
    exact hdef.sep_mem htrExt hcompExt hYM
  refine ⟨img, himgM, fun z ↦ ?_⟩
  rw [ZFSet.mem_sep]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hzExt, a, haτ, hreal⟩ ↦ ⟨?_, hzExt, a, haτ, hreal⟩⟩
  obtain ⟨σ, q₀, _, hστ, hσEq⟩ := ZFSet.mem_nameVal_iff.mp haτ
  have hσD : σ ∈ ZFSet.pfaDm τ := ZFSet.pfa_mem_dom_i.mpr ⟨q₀, hστ⟩
  have hσM : σ ∈ M := htr.mem_of_mem (hM.zfDom_mem hτM) hσD
  have ⟨ρ₀, hρ₀M, hρ₀Eq⟩ := hzExt
  have harg0 : (fun i : Fin 2 ↦
      (⟨ZFSet.nameVal G ((![⟨σ, hσM⟩, ⟨ρ₀, hρ₀M⟩] : Fin 2 → M) i).val,
        ⟨((![⟨σ, hσM⟩, ⟨ρ₀, hρ₀M⟩] : Fin 2 → M) i).val,
         ((![⟨σ, hσM⟩, ⟨ρ₀, hρ₀M⟩] : Fin 2 → M) i).property, rfl⟩⟩ : M.genericExtension G)) =
      ![a, ⟨z, hzExt⟩] := by
    funext i; fin_cases i
    · exact Subtype.ext hσEq
    · exact Subtype.ext hρ₀Eq
  obtain ⟨p, hpG, hpfor⟩ :=
    (pfa_truth_iff hM hP hpSet hleSet hG v ψ ![⟨σ, hσM⟩, ⟨ρ₀, hρ₀M⟩]).mp (by
      rw [hvId, harg0]; exact hreal)
  have huA : ZFSet.pair σ p ∈ A := ZFSet.pair_mem_prod.mpr ⟨hσD, hG.1 p hpG⟩
  have huM : ZFSet.pair σ p ∈ M := htr.mem_of_mem hAM huA
  have hexHas : ∃ α : M, HasF ⟨ZFSet.pair σ p, huM⟩ α := by
    let α₀ := ρ₀.rank + 1
    have hα₀M : α₀.toZFSet ∈ M := hM.succ_ord_mem (hM.pfa_rank_mem hρ₀M)
    refine ⟨⟨α₀.toZFSet, hα₀M⟩, ZFSet.isOrdinal_toZFSet α₀, ⟨σ, hσM⟩, ⟨p, htr.mem_of_mem hpSet
      (hG.1 p hpG)⟩, ⟨rankSlice M α₀, hM.pfa_rSlice_mem hα₀M⟩, ⟨ρ₀, hρ₀M⟩, rfl, ?_, ?_, ?_⟩
    · rw [Ordinal.rank_toZFSet]
    · rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann]
      exact ⟨lt_add_one ρ₀.rank, hρ₀M⟩
    · convert hpfor using 1; funext i; fin_cases i <;> rfl
  obtain ⟨y, hyR, _⟩ := htot ⟨ZFSet.pair σ p, huM⟩ huA
  have hyB : y.val ∈ B := (hBiff y.val).mpr ⟨y.property, ⟨ZFSet.pair σ p, huM⟩, huA, hyR⟩
  rcases hyR with ⟨⟨_, σ', p', V, ρ, hEq, hV, hρV, hfor'⟩, _⟩ | ⟨hno, _⟩
  · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hρlt : ρ.val.rank < β :=
      (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp (hV ▸ hρV)).1).trans
        (ZFSet.rank_lt_of_mem hyB)
    have hρSlice : ρ.val ∈ rankSlice M β :=
      mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hρlt, ρ.property⟩
    have hvalY : ZFSet.nameVal G ρ.val ∈ Y := ZFSet.mem_nameVal_iff.mpr
      ⟨ρ.val, one, hG.2.1, ZFSet.pair_mem_prod.mpr ⟨hρSlice, ZFSet.mem_singleton.mpr rfl⟩, rfl⟩
    have harg1 : (fun i : Fin 2 ↦
        (⟨ZFSet.nameVal G ((![⟨σ'.val, σ'.property⟩, ρ] : Fin 2 → M) i).val,
          ⟨((![⟨σ'.val, σ'.property⟩, ρ] : Fin 2 → M) i).val,
           ((![⟨σ'.val, σ'.property⟩, ρ] : Fin 2 → M) i).property, rfl⟩⟩ : M.genericExtension G)) =
        ![a, ⟨ZFSet.nameVal G ρ.val, ⟨ρ.val, ρ.property, rfl⟩⟩] := by
      funext i; fin_cases i
      · exact Subtype.ext hσEq
      · rfl
    have hreal' : ψ.Realize id ![a, ⟨ZFSet.nameVal G ρ.val, ⟨ρ.val, ρ.property, rfl⟩⟩] := by
      have h := (pfa_truth_iff hM hP hpSet hleSet hG v ψ ![σ', ρ]).mpr ⟨p'.val, hpG, by
        convert hfor' using 1; funext i; fin_cases i <;> rfl⟩
      rw [hvId, harg1] at h
      exact h
    have hzEq : (⟨ZFSet.nameVal G ρ.val, ⟨ρ.val, ρ.property, rfl⟩⟩ : M.genericExtension G) =
        ⟨z, hzExt⟩ :=
      (huniq a haτ).unique hreal' hreal
    have hval : ZFSet.nameVal G ρ.val = z := congrArg Subtype.val hzEq
    exact hval ▸ hvalY
  · exact (hno hexHas).elim

/-- **Fundamental Theorem of Forcing (`ZF`)**: every generic extension `M[G]` of a transitive
`ZF`-model `M` is a transitive `ZF`-model. -/
theorem genericExtension_isZFModel {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFModel :=
  ⟨genericExtension_isTransitiveClass hM.isTransitiveClass G,
   genericExtension_isRudimentaryClosed hM hP hpSet hleSet hG,
   genericExtension_satisfiesPowerset hM hP hpSet hleSet hG,
   genericExtension_satisfiesComprehension hM hP hpSet hleSet hG,
   genericExtension_satisfiesReplacement hM hP hpSet hleSet hG⟩

/-- For any `one, A ∈ M`, there exists a name `evalName ∈ M` whose evaluation in any extension
with `one ∈ G` is the evaluation map `π ↦ nameVal G π` on `A`. -/
theorem IsZFModel.exists_nameVal_map {M : ZFClass.{u}} (hM : M.IsZFModel)
    {one A : ZFSet.{u}} (hone : one ∈ M) (hA : A ∈ M) :
    ∃ evalName : ZFSet.{u}, evalName ∈ M ∧
      ∀ G : Set ZFSet.{u}, one ∈ G →
        ∀ w : ZFSet.{u}, w ∈ ZFSet.nameVal G evalName ↔
          ∃ π ∈ A, w = ZFSet.pair π (ZFSet.nameVal G π) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hM.exists_checkName_func hone hA
  let R : M → M → Prop := fun π z ↦
    ∃ c pn : M, ZFSet.pair π.val c.val ∈ cf ∧
      pn.val = ZFSet.pfaPairN one c.val π.val ∧ z.val = ZFSet.pair pn.val one
  have hR : ModelDef M 2 fun xs ↦ R (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val])
      (ModelDef.ex (ModelDef.ex <|
        (mDef_pairMem_const htr ⟨cf, hcfM⟩ 2 1).and <|
        (((uDef_isPairName.toModelDef htr).fix ⟨one, hone⟩).relabel ![1, 2, 0]).and
        ((((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).fix ⟨one, hone⟩).relabel ![0, 3])))
  have htot : ∀ π : M, π.val ∈ A → ∃! z : M, R π z := fun π hπA ↦ by
    let c := ZFSet.checkName one π.val
    have hcM : c ∈ M := hM.pfa_check_mem hone π.property
    let pn := ZFSet.pfaPairN one c π.val
    have hpnM : pn ∈ M := hrud.pfa_pairN_mem hone hcM π.property
    refine ⟨⟨ZFSet.pair pn one, hrud.pair_mem hpnM hone⟩,
      ⟨⟨c, hcM⟩, ⟨pn, hpnM⟩, hcfval π.val hπA, rfl, rfl⟩, ?_⟩
    rintro z ⟨c', pn', hc', hpn', hz'⟩
    have hcEq : c'.val = c := hcfpf.2 π.val c'.val c hc' (hcfval π.val hπA)
    exact Subtype.ext (by rw [hz', hpn', hcEq])
  obtain ⟨evalName, hevalNameM, hevalIff⟩ :=
    hR.replacement hM.satisfiesReplacement hA htot
  refine ⟨evalName, hevalNameM, fun G honeG w ↦ ?_⟩
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨pn, p, _, hmem, rfl⟩
    obtain ⟨_, π, hπA, c, pn', hπc, hpn', hEq⟩ := (hevalIff (ZFSet.pair pn p)).mp hmem
    obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEq
    have hcEq : c.val = ZFSet.checkName one π.val := hcfpf.2 π.val c.val _ hπc (hcfval π.val hπA)
    refine ⟨π.val, hπA, ?_⟩
    rw [hpn', hcEq, ZFSet.pfaVal_pairName honeG, ZFSet.nameVal_checkName honeG]
  · rintro ⟨π, hπA, rfl⟩
    have hπM : π ∈ M := htr.mem_of_mem hA hπA
    let c := ZFSet.checkName one π
    have hcM : c ∈ M := hM.pfa_check_mem hone hπM
    let pn := ZFSet.pfaPairN one c π
    have hpnM : pn ∈ M := hrud.pfa_pairN_mem hone hcM hπM
    have hmem : ZFSet.pair pn one ∈ evalName := (hevalIff (ZFSet.pair pn one)).mpr
      ⟨hrud.pair_mem hpnM hone, ⟨π, hπM⟩, hπA, ⟨c, hcM⟩, ⟨pn, hpnM⟩,
        hcfval π hπA, rfl, rfl⟩
    exact ⟨pn, one, honeG, hmem, by
      rw [ZFSet.pfaVal_pairName honeG, ZFSet.nameVal_checkName honeG]⟩

/-- **Axiom of Choice** holds in every generic extension `M[G]` of a transitive `ZFC`-model `M`. -/
theorem genericExtension_satisfiesChoice {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesChoice := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  have hone : one ∈ M := htr.mem_of_mem hpSet hP.1
  have hMG : (M.genericExtension G).IsZFModel :=
    genericExtension_isZFModel hZF hP hpSet hleSet hG
  let htrExt := hMG.isTransitiveClass; let hrudExt := hMG.isRudimentaryClosed
  have hsub := pfa_subset_genExt hZF hone hG
  intro x hx h0notx
  obtain ⟨τ, hτM, rfl⟩ := hx
  let U := ZFSet.trcl τ
  have hUM : U ∈ M := hZF.trcl_mem hτM
  obtain ⟨μ, hμCard, e, heM, heBij⟩ := hM.pfa_ord_bijection hUM
  obtain ⟨evalName, hevalNameM, hevalSpec⟩ := hZF.exists_nameVal_map hone hUM
  let E := ZFSet.nameVal G evalName
  have hEMG : E ∈ M.genericExtension G := ⟨evalName, hevalNameM, rfl⟩
  have hEiff := hevalSpec G hG.2.1
  have hEfunc : ZFSet.IsFunc U (ZFSet.pfaRn E) E := by
    refine ⟨fun w hw ↦ ?_, fun π hπU ↦ ?_⟩
    · obtain ⟨π, hπU, rfl⟩ := (hEiff w).mp hw
      exact ZFSet.pair_mem_prod.mpr ⟨hπU, ZFSet.pfa_mem_ran_i.mpr ⟨π, hw⟩⟩
    · refine ⟨ZFSet.nameVal G π, (hEiff _).mpr ⟨π, hπU, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨π', _, hEq⟩ := (hEiff _).mp hy
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rfl
  let W := ZFSet.pfaRn E
  have hWMG : W ∈ M.genericExtension G := hMG.zfRan_mem hEMG
  have hμMG : μ.toZFSet ∈ M.genericExtension G := hsub hμCard.1
  have heMG : e ∈ M.genericExtension G := hsub heM
  let g := ZFSet.pfaCmp μ.toZFSet W e E
  have hgMG : g ∈ M.genericExtension G := hMG.pfaComp_mem hμMG hWMG heMG hEMG
  have hgFunc : ZFSet.IsFunc μ.toZFSet W g := ZFSet.zfComp_isFunc heBij.1 hEfunc
  have hgsurj : ∀ y ∈ ZFSet.sUnion (ZFSet.nameVal G τ),
      ∃ α < μ, ZFSet.pair α.toZFSet y ∈ g := by
    intro y hy
    obtain ⟨a, haτ, hya⟩ := ZFSet.mem_sUnion.mp hy
    obtain ⟨σ, _, _, hστ, rfl⟩ := ZFSet.mem_nameVal_iff.mp haτ
    obtain ⟨π, _, _, hπσ, rfl⟩ := ZFSet.mem_nameVal_iff.mp hya
    have hσU : σ ∈ U := pfa_pairL_mem (ZFSet.isTransitive_trcl τ) (ZFSet.subset_trcl τ hστ)
    have hπU : π ∈ U :=
      pfa_pairL_mem (ZFSet.isTransitive_trcl τ) ((ZFSet.isTransitive_trcl τ) σ hσU hπσ)
    obtain ⟨u, huμ, huπ⟩ := heBij.2.2 π hπU
    obtain ⟨α, hαμ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp huμ
    have hπy : ZFSet.pair π (ZFSet.nameVal G π) ∈ E := (hEiff _).mpr ⟨π, hπU, rfl⟩
    exact ⟨α, hαμ, ZFSet.pair_mem_zfComp_iff.mpr
      ⟨huμ, ZFSet.pfa_mem_ran_i.mpr ⟨π, hπy⟩, π, huπ, hπy⟩⟩
  let S := ZFSet.sUnion (ZFSet.nameVal G τ)
  have hSMG : S ∈ M.genericExtension G := hrudExt.sUnion_mem ⟨τ, hτM, rfl⟩
  let ch := ((ZFSet.nameVal G τ).prod S).sep fun z ↦
    ∃ a y α : ZFSet.{u}, z = ZFSet.pair a y ∧ y ∈ a ∧
      α ∈ μ.toZFSet ∧ ZFSet.pair α y ∈ g ∧
      ∀ β ∈ α, ∀ y' : ZFSet.{u}, ZFSet.pair β y' ∈ g → y' ∉ a
  have hchMG : ch ∈ M.genericExtension G := by
    have hdef : ModelDef (M.genericExtension G) 1 fun xs ↦
        ∃ a y α : ZFSet.{u}, (xs 0).val = ZFSet.pair a y ∧ y ∈ a ∧
          α ∈ μ.toZFSet ∧ ZFSet.pair α y ∈ g ∧
          ∀ β ∈ α, ∀ y' : ZFSet.{u}, ZFSet.pair β y' ∈ g → y' ∉ a :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨fun ⟨a, y, α, hEq, hya, hα, hαy, hmin⟩ ↦
            ⟨⟨a, pfa_pairL_mem htrExt (hEq ▸ (xs 0).property)⟩,
             ⟨y, pfa_pairR_mem htrExt (hEq ▸ (xs 0).property)⟩,
             ⟨α, htrExt.mem_of_mem hμMG hα⟩, hEq, hya, hα, hαy,
             fun β hβα y' hβy' ↦ hmin β.val hβα y'.val hβy'⟩,
          fun ⟨a, y, α, hEq, hya, hα, hαy, hmin⟩ ↦
            ⟨a.val, y.val, α.val, hEq, hya, hα, hαy, fun β hβα y' hβy' ↦
              hmin ⟨β, htrExt.mem_of_mem α.property hβα⟩ hβα
                ⟨y', pfa_pairR_mem htrExt (htrExt.mem_of_mem hgMG hβy')⟩ hβy'⟩⟩) <|
        ModelDef.ex (ModelDef.ex (ModelDef.ex <|
          ((uDef_isPair.toModelDef htrExt).relabel ![2, 1, 3]).and <|
          (ModelDef.of_mem 1 2).and <|
          (ModelDef.of_mem_const 0 ⟨μ.toZFSet, hμMG⟩).and <|
          (mDef_pairMem_const htrExt ⟨g, hgMG⟩ 0 1).and <|
          ModelDef.all ((ModelDef.of_mem 0 1).imp <| ModelDef.all <|
            (mDef_pairMem_const htrExt ⟨g, hgMG⟩ 1 0).imp (ModelDef.of_mem 0 4).not)))
    exact hdef.sep_mem htrExt hMG.satisfiesComprehension (hrudExt.prod_mem ⟨τ, hτM, rfl⟩ hSMG)
  refine ⟨ch, hchMG, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a _ y hay ↦ ?_⟩
  · have hane : ∃ y, y ∈ a := by
      by_contra! hemp
      have h0 : a = ∅ := ZFSet.ext fun y ↦
        ⟨fun hy ↦ (hemp y hy).elim, fun hy ↦ (ZFSet.notMem_empty y hy).elim⟩
      exact h0notx (h0 ▸ ha)
    let T : Set Ordinal.{u} := {α | α < μ ∧ ∃ y ∈ a, ZFSet.pair α.toZFSet y ∈ g}
    have hTne : T.Nonempty := by
      obtain ⟨y, hya⟩ := hane
      obtain ⟨α, hαμ, hαy⟩ := hgsurj y (ZFSet.mem_sUnion.mpr ⟨a, ha, hya⟩)
      exact ⟨α, hαμ, y, hya, hαy⟩
    obtain ⟨hα₀μ, y₀, hy₀a, hα₀y₀⟩ := csInf_mem hTne
    refine ⟨y₀, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨ha, ZFSet.mem_sUnion.mpr ⟨a, ha, hy₀a⟩⟩, a, y₀, (sInf T).toZFSet, rfl, hy₀a,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₀μ, hα₀y₀, fun β hβ y' hβy' hy'a ↦ ?_⟩,
      fun y₁ hy₁ ↦ ?_⟩
    · obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
      exact not_le_of_gt ho (csInf_le (OrderBot.bddBelow T) ⟨ho.trans hα₀μ, y', hy'a, hβy'⟩)
    · obtain ⟨_, a', y₁', α₁, hEq, hy₁a, hα₁μ, hα₁y₁, hmin₁⟩ := ZFSet.mem_sep.mp hy₁
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      obtain ⟨o₁, ho₁μ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα₁μ
      have ho₁Eq : o₁ = sInf T := by
        rcases lt_trichotomy o₁ (sInf T) with hlt | hEq | hgt
        · exact (not_le_of_gt hlt (csInf_le (OrderBot.bddBelow T) ⟨ho₁μ, y₁, hy₁a, hα₁y₁⟩)).elim
        · exact hEq
        · exact (hmin₁ (sInf T).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) y₀ hα₀y₀
            hy₀a).elim
      exact (hgFunc.2 (sInf T).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₀μ)).unique
        (ho₁Eq ▸ hα₁y₁) hα₀y₀
  · obtain ⟨_, a', y', _, hEq, hya, _, _, _⟩ := ZFSet.mem_sep.mp hay
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    exact hya

/-- **Fundamental Theorem of Forcing (`ZFC`)**: every generic extension `M[G]` of a transitive
`ZFC`-model `M` is a transitive `ZFC`-model. -/
theorem genericExtension_isZFCModel {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFCModel :=
  ⟨genericExtension_isZFModel hM.isZFModel hP hpSet hleSet hG,
   genericExtension_satisfiesChoice hM hP hpSet hleSet hG⟩

end ZFCInExtension

end ZFClass
