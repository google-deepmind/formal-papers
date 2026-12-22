module

public import PaperLib.SetTheory.IteratedProperForcing.NamePoset

/-!
# Bounded Name Slices and Transitive-Class Bounded Forcing

This file develops the bounded `P`-name hierarchy `nameSlice` and transitive-class bounded forcing
`ClassForces`, together with the syntactic relativization equivalence bridging
`PfaForces (setClass K)`
and `PfaForces M (relativizeBounded φ)`:

1. **Bounded Name Slices (`nameSlice`, `HasNameSlice`)**:
   - `nameSlice M pSet α`: `P`-names in `M` of name-rank `< α`.
   - `IsZFModel.exists_nameSlice_func`, `IsZFModel.nameSlice_mem`,
     `IsZFModel.checkName_mem_nameSlice`.
   - `nameVal_nameSlice_prod_singleton`: `((nameSlice M pSet α).prod {one})^G = rankSlice M[G] α`.
   - `HasNameSlice`: `UniformDef IsTransitiveClass` characterization of `nameSlice`, exact on
     `M`, on `rankSlice M θ`, and downward across transitive subclasses `C₁ ⊆ C₂`.
2. **Transitive-Class Bounded Forcing (`ClassForces`) & Relativization Equivalence**:
   - `ClassForces`, `uDef_classForces`, `classForces_iff_forces`.
   - `forces_setClass_iff_relativize`: `PfaForces (setClass K) pSet leSet p φ v xs` equals
     `PfaForces M pSet leSet p (relativizeBounded φ) (vecCons (K.prod {one}) v) xs`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

/-! ### 1. Bounded Name Slices (`nameSlice` and `HasNameSlice`) -/

section NameSlices

/-- The hierarchy of `P`-names in `M` of name-rank `< α`:
`z ∈ nameSlice M pSet α ↔ z ∈ M ∧ ∃ β < α, z ⊆ (nameSlice M pSet β).prod pSet`. -/
noncomputable def nameSlice (M : ZFClass.{u}) (pSet : ZFSet.{u}) : Ordinal.{u} → ZFSet.{u} :=
  WellFoundedLT.fix fun α ih ↦
    ZFSet.iUnion fun b : α.toZFSet ↦
      M.powersetM ((ih b.val.rank (by
        obtain ⟨β, hβ, hb⟩ := Ordinal.mem_toZFSet_iff.mp b.property
        rw [← hb, Ordinal.rank_toZFSet]; exact hβ)).prod pSet)

@[simp]
theorem mem_nameSlice_iff {M : ZFClass.{u}} {pSet : ZFSet.{u}} {α : Ordinal.{u}}
    {z : ZFSet.{u}} :
    z ∈ nameSlice M pSet α ↔
      z ∈ M ∧ ∃ β < α, z ⊆ (nameSlice M pSet β).prod pSet := by
  conv_lhs => rw [nameSlice, WellFoundedLT.fix_eq]
  rw [ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨b, hb⟩, hz⟩
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    rw [mem_powersetM_iff] at hz
    have hsub : z ⊆ (nameSlice M pSet β.toZFSet.rank).prod pSet := hz.1
    rw [Ordinal.rank_toZFSet] at hsub
    exact ⟨hz.2, β, hβ, hsub⟩
  · rintro ⟨hzM, β, hβ, hsub⟩
    refine ⟨⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ⟩, ?_⟩
    rw [mem_powersetM_iff]
    refine ⟨?_, hzM⟩
    change z ⊆ (nameSlice M pSet β.toZFSet.rank).prod pSet
    rw [Ordinal.rank_toZFSet]
    exact hsub

theorem nameSlice_zero (M : ZFClass.{u}) (pSet : ZFSet.{u}) :
    nameSlice M pSet 0 = ∅ := by
  ext z; simp

theorem nameSlice_subset_of_le {M : ZFClass.{u}} {pSet : ZFSet.{u}}
    {α β : Ordinal.{u}} (h : α ≤ β) :
    nameSlice M pSet α ⊆ nameSlice M pSet β := fun _ hz ↦ by
  obtain ⟨hzM, γ, hγ, hsub⟩ := mem_nameSlice_iff.mp hz
  exact mem_nameSlice_iff.mpr ⟨hzM, γ, hγ.trans_le h, hsub⟩

theorem mem_nameSlice_add_one_iff {M : ZFClass.{u}} {pSet : ZFSet.{u}} {α : Ordinal.{u}}
    {z : ZFSet.{u}} :
    z ∈ nameSlice M pSet (α + 1) ↔ z ∈ M ∧ z ⊆ (nameSlice M pSet α).prod pSet := by
  rw [mem_nameSlice_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨α, Order.lt_succ α, h⟩⟩
  rintro ⟨β, hβ, hsub⟩
  have hβα : β ≤ α := Order.le_of_lt_succ hβ
  exact fun w hw ↦ by
    obtain ⟨a, ha, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hsub hw)
    exact ZFSet.pair_mem_prod.mpr ⟨nameSlice_subset_of_le hβα ha, hp⟩

/-- Every `x ∈ M` with `x.rank < α` has `ZFSet.checkName one x ∈ nameSlice M pSet α` (when
`one ∈ pSet` and `one ∈ M`). -/
theorem IsZFModel.checkName_mem_nameSlice {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet one : ZFSet.{u}} (hone : one ∈ pSet) (honeM : one ∈ M) :
    ∀ x ∈ M, ∀ {α : Ordinal.{u}}, x.rank < α →
      ZFSet.checkName one x ∈ nameSlice M pSet α := by
  intro x
  induction x using ZFSet.inductionOn with
  | h x ih =>
    intro hxM α hxα
    refine mem_nameSlice_iff.mpr ⟨hM.pfa_check_mem honeM hxM, x.rank, hxα, fun w hw ↦ ?_⟩
    obtain ⟨y, hyx, rfl⟩ := ZFSet.pfa_mem_check_iff.mp hw
    exact ZFSet.pair_mem_prod.mpr
      ⟨ih y hyx (hM.isTransitiveClass.mem_of_mem hxM hyx) (ZFSet.rank_lt_of_mem hyx), hone⟩

/-- If `C₁ ⊆ C₂` and `nameSlice C₂ pSet α ⊆ C₁`, then
`nameSlice C₁ pSet α = nameSlice C₂ pSet α`. -/
theorem nameSlice_eq_of_sub {C₁ C₂ : ZFClass.{u}} {pSet : ZFSet.{u}}
    (hsub : ∀ z, z ∈ C₁ → z ∈ C₂) :
    ∀ {α : Ordinal.{u}}, (∀ z ∈ nameSlice C₂ pSet α, z ∈ C₁) →
      nameSlice C₁ pSet α = nameSlice C₂ pSet α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    ext z
    rw [mem_nameSlice_iff, mem_nameSlice_iff]
    constructor
    · rintro ⟨hz1, β, hβα, hzb⟩
      have hβeq := ih β hβα fun u hu ↦ hα u (nameSlice_subset_of_le hβα.le hu)
      exact ⟨hsub z hz1, β, hβα, hβeq ▸ hzb⟩
    · rintro ⟨hz2, β, hβα, hzb⟩
      have hzC1 : z ∈ C₁ := hα z (mem_nameSlice_iff.mpr ⟨hz2, β, hβα, hzb⟩)
      have hβeq := ih β hβα fun u hu ↦ hα u (nameSlice_subset_of_le hβα.le hu)
      exact ⟨hzC1, β, hβα, hβeq.symm ▸ hzb⟩

/-- For every ordinal `α` with `α.toZFSet ∈ M` and `pSet ∈ M`, `M` contains the function mapping
each `β < α` to `nameSlice M pSet β`. -/
theorem IsZFModel.exists_nameSlice_func {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet : ZFSet.{u}} (hpM : pSet ∈ M) {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) :
    ∃ F ∈ M, ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = α.toZFSet ∧
      ∀ β < α, ZFSet.zfApp F β.toZFSet = nameSlice M pSet β := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let E := ZFSet.epsRel α.toZFSet
  have hEM : E ∈ M := hM.epsRel_mem hα
  have hwfV : WellFounded (fun u v : α.toZFSet ↦ ZFSet.pair u.val v.val ∈ E) :=
    ZFSet.wellFounded_epsRel α.toZFSet
  let G : M → M → M → Prop := fun _ h y ↦
    ∀ z : M, z.val ∈ y.val ↔
      ∃ b w wp : M, ZFSet.pair b.val w.val ∈ h.val ∧ wp.val = w.val.prod pSet ∧ z.val ⊆ wp.val
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by
      simp only [G, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ModelDef.all <| (ModelDef.of_mem 0 3).iff <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          ((uDef_pairMem.toModelDef htr).relabel ![2, 1, 5]).and <|
          ((((uDef_isProd.toModelDef htr).relabel ![1, 0, 2]).fix ⟨pSet, hpM⟩).relabel
            ![1, 0]).and
          ((uDef_sub.toModelDef htr).relabel ![3, 0])
  have htot : ∀ a : M, a.val ∈ α.toZFSet → ∀ h : M, ZFSet.IsZFPartialFunc h.val →
      ZFSet.pfaDm h.val = ZFSet.predRel α.toZFSet E a.val → ∃! y : M, G a h y := by
    intro _ _ h _ _
    let U := ((ZFSet.pfaRn h.val).sUnion).prod pSet
    have hUM : U ∈ M := hrud.prod_mem (hrud.sUnion_mem (hM.zfRan_mem h.property)) hpM
    let y := (M.powersetM U).sep fun z ↦
      ∃ b w wp : M, ZFSet.pair b.val w.val ∈ h.val ∧ wp.val = w.val.prod pSet ∧ z ⊆ wp.val
    have hyM : y ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          (mDef_pairMem_const htr h 2 1).and <|
          ((((uDef_isProd.toModelDef htr).relabel ![1, 0, 2]).fix ⟨pSet, hpM⟩).relabel
            ![1, 0]).and
          ((uDef_sub.toModelDef htr).relabel ![3, 0])).sep_mem
        htr hM.satisfiesComprehension (hM.powersetM_mem hUM)
    have hsubU : ∀ {z : ZFSet.{u}} {b w wp : M},
        ZFSet.pair b.val w.val ∈ h.val → wp.val = w.val.prod pSet → z ⊆ wp.val → z ⊆ U := by
      intro z b w wp hbw hwp hzw t ht
      obtain ⟨u, hu, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hwp ▸ hzw ht)
      exact ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_sUnion.mpr ⟨w.val, ZFSet.pfa_mem_ran_i.mpr ⟨b.val, hbw⟩, hu⟩, hp⟩
    refine ⟨⟨y, hyM⟩, fun z ↦ ?_, fun y' hy' ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    · simp only [y, ZFSet.mem_sep, mem_powersetM_iff]
      exact ⟨fun ⟨_, ex⟩ ↦ ex,
        fun ⟨b, w, wp, hbw, hwp, hzw⟩ ↦ ⟨⟨hsubU hbw hwp hzw, z.property⟩, b, w, wp, hbw, hwp, hzw⟩⟩
    · constructor
      · intro hz
        obtain ⟨b, w, wp, hbw, hwp, hzw⟩ := (hy' ⟨z, htr.mem_of_mem y'.property hz⟩).mp hz
        change z ∈ y
        exact ZFSet.mem_sep.mpr
          ⟨mem_powersetM_iff.mpr ⟨hsubU hbw hwp hzw, htr.mem_of_mem y'.property hz⟩,
            b, w, wp, hbw, hwp, hzw⟩
      · intro hz
        change z ∈ y at hz
        obtain ⟨_, b, w, wp, hbw, hwp, hzw⟩ := ZFSet.mem_sep.mp hz
        exact (hy' ⟨z, htr.mem_of_mem hyM hz⟩).mpr ⟨b, w, wp, hbw, hwp, hzw⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hM.exists_wfRec hα hEM (isModelWellFounded_of_wellFounded M hwfV) hdefG htot
  have hval : ∀ a : α.toZFSet, ZFSet.zfApp F a.val = nameSlice M pSet a.val.rank := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      have haOrd : a.val.IsOrdinal := (ZFSet.isOrdinal_toZFSet α).mem a.property
      have haM : a.val ∈ M := htr.mem_of_mem hα a.property
      ext z
      rw [mem_nameSlice_iff]
      constructor
      · intro hz
        have hzM : z ∈ M := htr.mem_of_mem (hM.zfApp_mem hFM) hz
        obtain ⟨b, w, wp, hbw, hwp, hzw⟩ := (hFG ⟨a.val, haM⟩ a.property ⟨z, hzM⟩).mp hz
        obtain ⟨hbwF, hbPred⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hbw
        obtain ⟨hbA, hbaE⟩ := ZFSet.mem_predRel_iff.mp hbPred
        have hba : b.val ∈ a.val := (ZFSet.pair_mem_epsRel_iff.mp hbaE).2.2
        have hwEq : w.val = nameSlice M pSet b.val.rank :=
          (ZFSet.zfApp_eq_of_pair_mem hFpf hbwF).symm.trans (ih ⟨b.val, hbA⟩ hbaE)
        exact ⟨hzM, b.val.rank, ZFSet.rank_lt_of_mem hba, hwEq ▸ hwp ▸ hzw⟩
      · rintro ⟨hzM, β, hβa, hsub⟩
        have hbMem : β.toZFSet ∈ a.val :=
          haOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβa
        have hbA : β.toZFSet ∈ α.toZFSet :=
          (ZFSet.isOrdinal_toZFSet α).isTransitive a.val a.property hbMem
        have hbaE : ZFSet.pair β.toZFSet a.val ∈ E :=
          ZFSet.pair_mem_epsRel_iff.mpr ⟨hbA, a.property, hbMem⟩
        have hwEq : ZFSet.zfApp F β.toZFSet = nameSlice M pSet β := by
          simpa [Ordinal.rank_toZFSet] using ih ⟨β.toZFSet, hbA⟩ hbaE
        have hwM : nameSlice M pSet β ∈ M := hwEq ▸ hM.zfApp_mem hFM
        have hbw : ZFSet.pair β.toZFSet (nameSlice M pSet β) ∈
            ZFSet.zfRestrict F (ZFSet.predRel α.toZFSet E a.val) :=
          ZFSet.pair_mem_zfRestrict_iff.mpr
            ⟨hwEq ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hbA),
              ZFSet.mem_predRel_iff.mpr ⟨hbA, hbaE⟩⟩
        exact (hFG ⟨a.val, haM⟩ a.property ⟨z, hzM⟩).mpr
          ⟨⟨β.toZFSet, htr.mem_of_mem hα hbA⟩, ⟨nameSlice M pSet β, hwM⟩,
            ⟨(nameSlice M pSet β).prod pSet, hrud.prod_mem hwM hpM⟩, hbw, rfl, hsub⟩
  exact ⟨F, hFM, hFpf, hFdom, fun β hβ ↦ by
    have h := hval ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ⟩
    rw [Ordinal.rank_toZFSet] at h
    exact h⟩

/-- For every ordinal `α` with `α.toZFSet ∈ M` and `pSet ∈ M`, `nameSlice M pSet α ∈ M`. -/
theorem IsZFModel.nameSlice_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet : ZFSet.{u}} (hpM : pSet ∈ M) {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) :
    nameSlice M pSet α ∈ M := by
  have hα1 : (α + 1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]; exact hM.isRudimentaryClosed.insert_mem hα hα
  obtain ⟨F, hFM, _, _, hFapp⟩ := hM.exists_nameSlice_func hpM hα1
  rw [← hFapp α (Order.lt_succ α)]
  exact hM.zfApp_mem hFM

/-- Evaluation of the canonical name `(nameSlice M pSet α).prod {one}` in any generic extension
`M[G]` is **exactly** `rankSlice (M.genericExtension G) α`. -/
theorem nameVal_nameSlice_prod_singleton {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    ∀ {α : Ordinal.{u}}, α.toZFSet ∈ M →
      ZFSet.nameVal G ((nameSlice M pSet α).prod {one}) =
        rankSlice (M.genericExtension G) α := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hsub : ∀ α : Ordinal.{u}, ∀ τ ∈ nameSlice M pSet α,
      (ZFSet.nameVal G τ).rank < α := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro τ hτ
      obtain ⟨_, β, hβα, hτsub⟩ := mem_nameSlice_iff.mp hτ
      have hrk : (ZFSet.nameVal G τ).rank ≤ β := ZFSet.subset_vonNeumann.mp fun y hy ↦ by
        obtain ⟨π, p, _, hπp, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
        exact ZFSet.mem_vonNeumann.mpr (ih β hβα π (ZFSet.pair_mem_prod.mp (hτsub hπp)).1)
      exact hrk.trans_lt hβα
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hαM
    ext y
    rw [ZFSet.mem_nameVal_iff, mem_rankSlice_iff, ZFSet.mem_vonNeumann]
    constructor
    · rintro ⟨τ, p, _, hτp, rfl⟩
      have hτ := (ZFSet.pair_mem_prod.mp hτp).1
      exact ⟨hsub α τ hτ, ⟨τ, (mem_nameSlice_iff.mp hτ).1, rfl⟩⟩
    · rintro ⟨hyα, σ, hσM, rfl⟩
      let β := (ZFSet.nameVal G σ).rank
      have hβα : β < α := hyα
      have hβM : β.toZFSet ∈ M := hM.ord_mem_of_lt hβα hαM
      have hnsβM : nameSlice M pSet β ∈ M := hM.nameSlice_mem hpM hβM
      let τ := ((nameSlice M pSet β).prod pSet).sep fun w ↦
        ∃ π p : M, w = ZFSet.pair π.val p.val ∧ ForcesMem pSet leSet p.val π.val σ
      have hτM : τ ∈ M := by
        have hU : UniformDef IsZFModel.{u} 4 fun C xs ↦
            ∃ π p : C, (xs 0).val = ZFSet.pair π.val p.val ∧
              ForcesMem (xs 1).val (xs 2).val p.val π.val (xs 3).val :=
          UniformDef.ex <| UniformDef.ex <|
            ((uDef_isPair.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 0, 2]).and
              (uDef_forcesMem.relabel ![3, 4, 0, 1, 5])
        have hDef : ModelDef M 1 fun xs ↦
            ∃ π p : M, (xs 0).val = ZFSet.pair π.val p.val ∧
              ForcesMem pSet leSet p.val π.val σ :=
          ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
            (((hU.toModelDef hM).relabel ![3, 0, 1, 2]).fix ⟨pSet, hpM⟩
              |>.fix ⟨leSet, hleM⟩ |>.fix ⟨σ, hσM⟩)
        exact hDef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hnsβM hpM)
      have hτns : τ ∈ nameSlice M pSet α :=
        mem_nameSlice_iff.mpr ⟨hτM, β, hβα, ZFSet.sep_subset⟩
      have hvalEq : ZFSet.nameVal G τ = ZFSet.nameVal G σ := by
        ext u
        rw [ZFSet.mem_nameVal_iff]
        constructor
        · rintro ⟨π, p, hpG, hπp, rfl⟩
          obtain ⟨_, π', p', hEq, hfor⟩ := ZFSet.mem_sep.mp hπp
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact (pfaMem_truth_iff hM hP hpM hleM hG π'.property hσM).mpr ⟨p'.val, hpG, hfor⟩
        · intro hu
          have huR : u ∈ rankSlice (M.genericExtension G) β :=
            mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hu),
              (genericExtension_isTransitiveClass htr G).mem_of_mem ⟨σ, hσM, rfl⟩ hu⟩
          rw [← ih β hβα hβM, ZFSet.mem_nameVal_iff] at huR
          obtain ⟨π, q, _, hπq, rfl⟩ := huR
          have hπns : π ∈ nameSlice M pSet β := (ZFSet.pair_mem_prod.mp hπq).1
          have hπM : π ∈ M := (mem_nameSlice_iff.mp hπns).1
          obtain ⟨p, hpG, hfor⟩ := (pfaMem_truth_iff hM hP hpM hleM hG hπM hσM).mp hu
          have hpP : p ∈ pSet := hG.1 p hpG
          exact ⟨π, p, hpG, ZFSet.mem_sep.mpr
            ⟨ZFSet.pair_mem_prod.mpr ⟨hπns, hpP⟩,
              ⟨π, hπM⟩, ⟨p, htr.mem_of_mem hpM hpP⟩, rfl, hfor⟩, rfl⟩
      exact ⟨τ, one, hG.2.1, ZFSet.pair_mem_prod.mpr ⟨hτns, ZFSet.mem_singleton.mpr rfl⟩,
        hvalEq⟩

/-- Transitive-class uniform characterization of `y = nameSlice C pSet x.rank` for an ordinal
`x`. -/
def HasNameSlice (C : ZFClass.{u}) (pSet x y : ZFSet.{u}) : Prop :=
  pSet ∈ C ∧ x ∈ C ∧ y ∈ C ∧ x.IsOrdinal ∧
  ∃ x' ∈ C, x' = insert x x ∧
  ∃ F ∈ C, ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = x' ∧ ZFSet.pair x y ∈ F ∧
    ∀ a ∈ x', ∀ w, ZFSet.pair a w ∈ F →
      ∀ z ∈ C, z ∈ w ↔
        ∃ b ∈ a, ∃ u, ZFSet.pair b u ∈ F ∧
          ∀ t ∈ z, ∃ u₁ ∈ u, ∃ p ∈ pSet, t = ZFSet.pair u₁ p

theorem hasNameSlice_iff {C : ZFClass.{u}} {pSet x y : ZFSet.{u}} :
    HasNameSlice C pSet x y ↔
      pSet ∈ C ∧ x ∈ C ∧ y ∈ C ∧ x.IsOrdinal ∧
      ∃ x' ∈ C, x' = insert x x ∧
      ∃ F ∈ C, ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = x' ∧ ZFSet.pair x y ∈ F ∧
        ∀ a ∈ x', ∀ w, ZFSet.pair a w ∈ F →
          ∀ z ∈ C, z ∈ w ↔
            ∃ b ∈ a, ∃ u, ZFSet.pair b u ∈ F ∧
              ∀ t ∈ z, ∃ u₁ ∈ u, ∃ p ∈ pSet, t = ZFSet.pair u₁ p := Iff.rfl

@[simp]
theorem not_hasNameSlice_empty {pSet x y : ZFSet.{u}} :
    ¬ HasNameSlice (setClass ∅) pSet x y :=
  fun h ↦ ZFSet.notMem_empty _ h.1

/-- `HasNameSlice` is uniformly first-order definable across all transitive classes. -/
theorem uDef_hasNameSlice :
    UniformDef IsTransitiveClass.{u} 3
      (fun C xs ↦ HasNameSlice C (xs 0).val (xs 1).val (xs 2).val) := by
  have hSubProd : UniformDef IsTransitiveClass.{u} 3
      (fun _ xs ↦ ∀ t ∈ (xs 0).val, ∃ u₁ ∈ (xs 1).val, ∃ p ∈ (xs 2).val, t = ZFSet.pair u₁ p) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h t ht
        obtain ⟨u₁, hu₁, p, hp, hteq⟩ := h t.val ht
        exact ⟨⟨u₁, htr.mem_of_mem (xs 1).property hu₁⟩, hu₁,
          ⟨p, htr.mem_of_mem (xs 2).property hp⟩, hp, hteq⟩
      · intro h t ht
        obtain ⟨u₁, hu₁, p, hp, hteq⟩ := h ⟨t, htr.mem_of_mem (xs 0).property ht⟩ ht
        exact ⟨u₁.val, hu₁, p.val, hp, hteq⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
        UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 5).and (uDef_isPair.relabel ![1, 0, 2])
  have hStep : UniformDef IsTransitiveClass.{u} 3
      (fun C xs ↦ ∀ a ∈ (xs 1).val, ∀ w, ZFSet.pair a w ∈ (xs 2).val →
        ∀ z ∈ C, z ∈ w ↔
          ∃ b ∈ a, ∃ u, ZFSet.pair b u ∈ (xs 2).val ∧
            ∀ t ∈ z, ∃ u₁ ∈ u, ∃ p ∈ (xs 0).val, t = ZFSet.pair u₁ p) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h a ha w haw z
        rw [h a.val ha w.val haw z.val z.property]
        exact ⟨fun ⟨b, hb, u, hbu, hsub⟩ ↦
            ⟨⟨b, htr.mem_of_mem a.property hb⟩, hb,
              ⟨u, pfa_pairR_mem htr (htr.mem_of_mem (xs 2).property hbu)⟩, hbu, hsub⟩,
          fun ⟨b, hb, u, hbu, hsub⟩ ↦ ⟨b.val, hb, u.val, hbu, hsub⟩⟩
      · intro h a ha w haw z hzC
        rw [h ⟨a, htr.mem_of_mem (xs 1).property ha⟩ ha
          ⟨w, pfa_pairR_mem htr (htr.mem_of_mem (xs 2).property haw)⟩ haw ⟨z, hzC⟩]
        exact ⟨fun ⟨b, hb, u, hbu, hsub⟩ ↦ ⟨b.val, hb, u.val, hbu, hsub⟩,
          fun ⟨b, hb, u, hbu, hsub⟩ ↦
            ⟨⟨b, htr.mem_of_mem (htr.mem_of_mem (xs 1).property ha) hb⟩, hb,
              ⟨u, pfa_pairR_mem htr (htr.mem_of_mem (xs 2).property hbu)⟩, hbu, hsub⟩⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
      UniformDef.all <| (uDef_pairMem.relabel ![1, 0, 4]).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 1).iff <|
        UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
        UniformDef.ex <| (uDef_pairMem.relabel ![1, 0, 7]).and (hSubProd.relabel ![2, 0, 5])
  exact UniformDef.congr (fun _ _ xs ↦ by
    simp only [hasNameSlice_iff, (xs 0).property, (xs 1).property,
        (xs 2).property, true_and, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr_right fun _ ↦
      ⟨fun ⟨x', hx'C, hx', F, hFC, hFpf, hFdom, hrest⟩ ↦
          ⟨⟨x', hx'C⟩, hx', ⟨F, hFC⟩, hFpf, hFdom.symm, hrest⟩,
       fun ⟨x', hx', F, hFpf, hFdom, hrest⟩ ↦
          ⟨x'.val, x'.property, hx', F.val, F.property, hFpf, hFdom.symm, hrest⟩⟩) <|
    (uDef_isOrd.relabel ![1]).and <|
    UniformDef.ex <| (uDef_isInsert.relabel ![2, 2, 0]).and <|
    UniformDef.ex <|
      (uDef_isPartialFunc.relabel ![0]).and <|
      (uDef_isDom.relabel ![0, 1]).and <|
      (uDef_pairMem.relabel ![3, 4, 0]).and (hStep.relabel ![2, 1, 0])

/-- Soundness and uniqueness of `HasNameSlice`: in ANY transitive class `C`,
`HasNameSlice C pSet x y` forces `y = nameSlice C pSet x.rank`. -/
theorem HasNameSlice.eq {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {pSet x y : ZFSet.{u}} (h : HasNameSlice C pSet x y) :
    y = nameSlice C pSet x.rank := by
  obtain ⟨_, _, _, hxOrd, x', _, hx', F, hFC, hFpf, hFdom, hxyF, hstep⟩ := h
  have hx'Ord : x'.IsOrdinal := by
    rw [hx', ← hxOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hmatch : ∀ a, a ∈ x' → ∀ w, ZFSet.pair a w ∈ F → w = nameSlice C pSet a.rank := by
    intro a
    induction a using ZFSet.inductionOn with
    | h a ih =>
      intro ha w haw
      have haOrd : a.IsOrdinal := hx'Ord.mem ha
      have hwC : w ∈ C := pfa_pairR_mem htr (htr.mem_of_mem hFC haw)
      ext z
      rw [mem_nameSlice_iff]
      constructor
      · intro hzw
        have hzC : z ∈ C := htr.mem_of_mem hwC hzw
        obtain ⟨b, hba, u, hbu, hzsub⟩ := (hstep a ha w haw z hzC).mp hzw
        have hbEq : u = nameSlice C pSet b.rank := ih b hba (hx'Ord.isTransitive a ha hba) u hbu
        refine ⟨hzC, b.rank, ZFSet.rank_lt_of_mem hba, fun t ht ↦ ?_⟩
        obtain ⟨u₁, hu₁, p, hp, rfl⟩ := hzsub t ht
        exact ZFSet.pair_mem_prod.mpr ⟨hbEq ▸ hu₁, hp⟩
      · rintro ⟨hzC, β, hβa, hzsub⟩
        have hbMem : β.toZFSet ∈ a :=
          haOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβa
        have hbx' : β.toZFSet ∈ x' := hx'Ord.isTransitive a ha hbMem
        obtain ⟨u, hbu⟩ := ZFSet.pfa_mem_dom_i.mp (hFdom.symm ▸ hbx')
        have huEq : u = nameSlice C pSet β := by
          have h1 := ih β.toZFSet hbMem hbx' u hbu
          rw [Ordinal.rank_toZFSet] at h1
          exact h1
        refine (hstep a ha w haw z hzC).mpr ⟨β.toZFSet, hbMem, u, hbu, fun t ht ↦ ?_⟩
        obtain ⟨u₁, hu₁, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hzsub ht)
        exact ⟨u₁, huEq.symm ▸ hu₁, p, hp, rfl⟩
  exact hmatch x (hx'.symm ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)) y hxyF

/-- Internal witness tuple for `HasNameSlice M pSet α.toZFSet (nameSlice M pSet α)`. -/
theorem IsZFModel.exists_nameSlice_witness {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet : ZFSet.{u}} (hpM : pSet ∈ M) {α : Ordinal.{u}} (hαM : α.toZFSet ∈ M) :
    ∃ F ∈ M, ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = (α + 1).toZFSet ∧
      ZFSet.pair α.toZFSet (nameSlice M pSet α) ∈ F ∧
      (∀ β < α + 1, ZFSet.zfApp F β.toZFSet = nameSlice M pSet β) ∧
      ∀ a ∈ (α + 1).toZFSet, ∀ w, ZFSet.pair a w ∈ F →
        ∀ z ∈ M, z ∈ w ↔
          ∃ b ∈ a, ∃ u, ZFSet.pair b u ∈ F ∧
            ∀ t ∈ z, ∃ u₁ ∈ u, ∃ p ∈ pSet, t = ZFSet.pair u₁ p := by
  have hα1 : (α + 1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]; exact hM.isRudimentaryClosed.insert_mem hαM hαM
  obtain ⟨F, hFM, hFpf, hFdom, hFapp⟩ := hM.exists_nameSlice_func hpM hα1
  have hxy : ZFSet.pair α.toZFSet (nameSlice M pSet α) ∈ F := by
    rw [← hFapp α (Order.lt_succ α)]
    exact ZFSet.pair_zfApp_mem (hFdom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ α))
  refine ⟨F, hFM, hFpf, hFdom, hxy, hFapp, fun a ha w haw z hzM ↦ ?_⟩
  obtain ⟨γ, hγα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  have hwEq : w = nameSlice M pSet γ :=
    (ZFSet.zfApp_eq_of_pair_mem hFpf haw).symm.trans (hFapp γ hγα)
  rw [hwEq, mem_nameSlice_iff]
  simp only [hzM, true_and]
  constructor
  · rintro ⟨β, hβγ, hsub⟩
    have hβα : β < α + 1 := hβγ.trans hγα
    have hbu : ZFSet.pair β.toZFSet (nameSlice M pSet β) ∈ F := by
      rw [← hFapp β hβα]
      exact ZFSet.pair_zfApp_mem (hFdom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα)
    exact ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβγ, nameSlice M pSet β, hbu,
      fun t ht ↦ let ⟨u₁, hu₁, p, hp, hteq⟩ := ZFSet.mem_prod.mp (hsub ht)
        ⟨u₁, hu₁, p, hp, hteq⟩⟩
  · rintro ⟨b, hbγ, u, hbu, hsub⟩
    obtain ⟨β, hβγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hbγ
    have huEq : u = nameSlice M pSet β :=
      (ZFSet.zfApp_eq_of_pair_mem hFpf hbu).symm.trans (hFapp β (hβγ.trans hγα))
    exact ⟨β, hβγ, fun t ht ↦ let ⟨u₁, hu₁, p, hp, hteq⟩ := hsub t ht
      hteq ▸ ZFSet.pair_mem_prod.mpr ⟨huEq ▸ hu₁, hp⟩⟩

/-- On any transitive `ZF`-model `M`, `HasNameSlice M pSet α.toZFSet y ↔ y = nameSlice M pSet α`. -/
theorem hasNameSlice_iff_eq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet : ZFSet.{u}} (hpM : pSet ∈ M) {α : Ordinal.{u}} (hαM : α.toZFSet ∈ M) {y : ZFSet.{u}} :
    HasNameSlice M pSet α.toZFSet y ↔ y = nameSlice M pSet α := by
  refine ⟨fun h ↦ by simpa [Ordinal.rank_toZFSet] using h.eq hM.isTransitiveClass, ?_⟩
  rintro rfl
  have hα1 : (α + 1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]; exact hM.isRudimentaryClosed.insert_mem hαM hαM
  obtain ⟨F, hFM, hFpf, hFdom, hxy, _, hstep⟩ := hM.exists_nameSlice_witness hpM hαM
  exact ⟨hpM, hαM, hM.nameSlice_mem hpM hαM, ZFSet.isOrdinal_toZFSet α,
    (α + 1).toZFSet, hα1, Ordinal.toZFSet_add_one α, F, hFM, hFpf, hFdom, hxy, hstep⟩

/-- Downward transfer of `HasNameSlice`: if `C₁ ⊆ C₂` are transitive and the witnesses `x', F`
belong to `C₁`, then `HasNameSlice C₁` holds. -/
theorem HasNameSlice.of_sub {C₁ C₂ : ZFClass.{u}} (hsub : ∀ z, z ∈ C₁ → z ∈ C₂)
    {pSet x y : ZFSet.{u}}
    (hp1 : pSet ∈ C₁) (hx1 : x ∈ C₁) (hy1 : y ∈ C₁) (hxOrd : x.IsOrdinal)
    {x' F : ZFSet.{u}} (hx'1 : x' ∈ C₁) (hx'eq : x' = insert x x)
    (hF1 : F ∈ C₁) (hFpf : ZFSet.IsZFPartialFunc F) (hFdom : ZFSet.pfaDm F = x')
    (hxyF : ZFSet.pair x y ∈ F)
    (hstep : ∀ a ∈ x', ∀ w, ZFSet.pair a w ∈ F →
      ∀ z ∈ C₂, z ∈ w ↔
        ∃ b ∈ a, ∃ u, ZFSet.pair b u ∈ F ∧
          ∀ t ∈ z, ∃ u₁ ∈ u, ∃ p ∈ pSet, t = ZFSet.pair u₁ p) :
    HasNameSlice C₁ pSet x y :=
  ⟨hp1, hx1, hy1, hxOrd, x', hx'1, hx'eq, F, hF1, hFpf, hFdom, hxyF,
    fun a ha w haw z hz1 ↦ hstep a ha w haw z (hsub z hz1)⟩

/-- On `setClass (rankSlice M θ)` (`ω < θ` an `M`-cardinal), `HasNameSlice` equals
`y = nameSlice M pSet α` whenever `pSet, α.toZFSet, nameSlice M pSet α ∈ rankSlice M θ`. -/
theorem hasNameSlice_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet : ZFSet.{u}} (hpθ : pSet ∈ rankSlice M θ)
    {α : Ordinal.{u}} (hαθ : α.toZFSet ∈ rankSlice M θ)
    (hKθ : nameSlice M pSet α ∈ rankSlice M θ) {y : ZFSet.{u}} :
    HasNameSlice (setClass (rankSlice M θ)) pSet α.toZFSet y ↔ y = nameSlice M pSet α := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hVtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hKeq : nameSlice (setClass (rankSlice M θ)) pSet α = nameSlice M pSet α :=
    nameSlice_eq_of_sub (fun _ h ↦ (mem_rankSlice_iff.mp h).2) (fun z hz ↦ hVtr _ hKθ hz)
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : y = nameSlice (setClass (rankSlice M θ)) pSet α.toZFSet.rank := h.eq hVtr
    rw [Ordinal.rank_toZFSet, hKeq] at h1
    exact h1
  rintro rfl
  have hpM := (mem_rankSlice_iff.mp hpθ).2
  have hαM := (mem_rankSlice_iff.mp hαθ).2
  obtain ⟨F, hFM, hFpf, hFdom, hxy, hFapp, hstep⟩ := hzf.exists_nameSlice_witness hpM hαM
  have hlt1 : ∀ {γ : Ordinal.{u}}, γ < θ → γ + 1 < θ := fun hγ ↦
    hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ hγ
  have hαlt : α < θ := by
    simpa [Ordinal.rank_toZFSet] using ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hαθ).1
  have hKlt : (nameSlice M pSet α).rank < θ :=
    ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hKθ).1
  have hα1θ : (α + 1).toZFSet ∈ rankSlice M θ :=
    ord_mem_rankSlice (by
      rw [Ordinal.toZFSet_add_one]; exact hzf.isRudimentaryClosed.insert_mem hαM hαM) (hlt1 hαlt)
  have hFθ : F ∈ rankSlice M θ := by
    let μ := max (α + 1) (nameSlice M pSet α).rank
    have hμθ : μ < θ := max_lt (hlt1 hαlt) hKlt
    have hFrk : F.rank ≤ μ + 3 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
      obtain ⟨a, b, rfl⟩ := hFpf.1 w hw
      have haα1 : a ∈ (α + 1).toZFSet := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hw⟩
      obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haα1
      have hbEq : b = nameSlice M pSet β :=
        (ZFSet.zfApp_eq_of_pair_mem hFpf hw).symm.trans (hFapp β hβα)
      have hbrk : b.rank ≤ (nameSlice M pSet α).rank := ZFSet.subset_vonNeumann.mp fun u hu ↦
        ZFSet.mem_vonNeumann.mpr
          (ZFSet.rank_lt_of_mem (nameSlice_subset_of_le (Order.le_of_lt_succ hβα) (hbEq ▸ hu)))
      have haR : β.toZFSet ∈ rankSlice M (μ + 1) := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (by
          rw [Ordinal.rank_toZFSet]
          exact (hβα.trans_le (le_max_left _ _)).trans (Order.lt_succ μ)),
          htr.mem_of_mem (mem_rankSlice_iff.mp hα1θ).2 haα1⟩
      have hbR : b ∈ rankSlice M (μ + 1) := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr ((hbrk.trans (le_max_right _ _)).trans_lt (Order.lt_succ μ)),
          pfa_pairR_mem htr (htr.mem_of_mem hFM hw)⟩
      have hpR := pair_mem_rankSlice hzf haR hbR
      rw [show (μ + 1) + 2 = μ + 3 by rw [add_assoc]; norm_num] at hpR
      exact (mem_rankSlice_iff.mp hpR).1
    have hlt4 : μ + 4 < θ := by
      have h := hlt1 (hlt1 (hlt1 (hlt1 hμθ)))
      simpa [add_assoc, show (1 : Ordinal.{u}) + (1 + (1 + 1)) = 4 by
        exact_mod_cast (by decide : 1 + (1 + (1 + 1)) = 4)] using h
    have hFrk4 : F.rank < μ + 4 := hFrk.trans_lt (by
      rw [show μ + 4 = (μ + 3) + 1 by rw [add_assoc]; norm_num]
      exact Order.lt_succ _)
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hFrk4.trans hlt4), hFM⟩
  exact HasNameSlice.of_sub (fun _ h ↦ (mem_rankSlice_iff.mp h).2)
    hpθ hαθ hKθ (ZFSet.isOrdinal_toZFSet α) hα1θ (Ordinal.toZFSet_add_one α) hFθ hFpf hFdom hxy
    hstep

end NameSlices

/-! ### 2. Transitive-Class Bounded Forcing (`ClassForces`) and Relativization -/

section ClassForcing

/-- Structurally recursive worker for `ClassForces`: bounded forcing over a name set `K` using
transitive-class atomic forcing `HasForcesEq C` / `HasForcesMem C`. -/
def classForcesAux (C : ZFClass.{u}) (K pSet leSet : ZFSet.{u}) {α : Type*} :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n →
      ZFSet.{u} → (α → ZFSet.{u}) → (Fin n → ZFSet.{u}) → Prop
  | _, .falsum, _, _, _ => False
  | _, .equal t₁ t₂, p, v, xs =>
      HasForcesEq C pSet leSet p (evalSetTerm t₁ v xs) (evalSetTerm t₂ v xs)
  | _, .rel R ts, p, v, xs =>
      match R with
      | .mem => HasForcesMem C pSet leSet p (evalSetTerm (ts 0) v xs) (evalSetTerm (ts 1) v xs)
  | _, .imp φ ψ, p, v, xs =>
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        classForcesAux C K pSet leSet φ q v xs → classForcesAux C K pSet leSet ψ q v xs
  | _, .all φ, p, v, xs =>
      p ∈ pSet ∧ ∀ τ ∈ K, classForcesAux C K pSet leSet φ p v (Fin.snoc xs τ)

/-- Transitive-class bounded forcing relation `ClassForces C K pSet leSet p φ v xs`. -/
def ClassForces (C : ZFClass.{u}) (K pSet leSet : ZFSet.{u}) {α : Type*} {n : ℕ}
    (p : ZFSet.{u}) (φ : Language.set.BoundedFormula α n)
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) : Prop :=
  classForcesAux C K pSet leSet φ p v xs

@[simp]
theorem classForcesAux_falsum {C : ZFClass.{u}} {K pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    classForcesAux C K pSet leSet (.falsum : Language.set.BoundedFormula α n) p v xs ↔ False :=
  Iff.rfl

@[simp]
theorem classForces_falsum {C : ZFClass.{u}} {K pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ClassForces C K pSet leSet p (.falsum : Language.set.BoundedFormula α n) v xs ↔ False := Iff.rfl

@[simp]
theorem classForces_equal {C : ZFClass.{u}} {K pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ClassForces C K pSet leSet p (.equal t₁ t₂) v xs ↔
      HasForcesEq C pSet leSet p (evalSetTerm t₁ v xs) (evalSetTerm t₂ v xs) := Iff.rfl

@[simp]
theorem classForces_mem {C : ZFClass.{u}} {K pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ClassForces C K pSet leSet p (.rel Language.memSymb ts) v xs ↔
      HasForcesMem C pSet leSet p (evalSetTerm (ts 0) v xs) (evalSetTerm (ts 1) v xs) := Iff.rfl

@[simp]
theorem classForces_imp {C : ZFClass.{u}} {K pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (φ ψ : Language.set.BoundedFormula α n) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ClassForces C K pSet leSet p (.imp φ ψ) v xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ClassForces C K pSet leSet q φ v xs → ClassForces C K pSet leSet q ψ v xs := Iff.rfl

@[simp]
theorem classForces_all {C : ZFClass.{u}} {K pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α (n + 1)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ClassForces C K pSet leSet p (.all φ) v xs ↔
      p ∈ pSet ∧ ∀ τ ∈ K, ClassForces C K pSet leSet p φ v (Fin.snoc xs τ) := Iff.rfl

private def cfTermIdx {k m : ℕ} : Language.set.Term (Fin k ⊕ Fin m) → Fin (4 + k + m)
  | .var (Sum.inl i) => ⟨4 + i.val, by omega⟩
  | .var (Sum.inr j) => ⟨4 + k + j.val, by omega⟩
  | .func f _ => Empty.elim f

private lemma evalSetTerm_cfTermIdx {C : ZFClass.{u}} {k m : ℕ}
    (args : Fin (4 + k + m) → C) (t : Language.set.Term (Fin k ⊕ Fin m)) :
    evalSetTerm t (fun i ↦ (args ⟨4 + i.val, by omega⟩).val)
      (fun j ↦ (args ⟨4 + k + j.val, by omega⟩).val) = (args (cfTermIdx t)).val := by
  cases t with
  | var x => cases x <;> rfl
  | func f _ => exact Empty.elim f

private lemma vecCons_cf_pos {β : Type*} {n : ℕ} (x : β) (xs : Fin n → β)
    {j : ℕ} (hj : j < n + 1) (hpos : 0 < j) :
    Matrix.vecCons x xs ⟨j, hj⟩ = xs ⟨j - 1, by omega⟩ := by
  have h : (⟨j, hj⟩ : Fin (n + 1)) = (⟨j - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
  rw [h, Matrix.cons_val_succ]

private lemma vecCons_cf5 {β : Type*} {k m : ℕ} (q : β) (args : Fin (4 + k + m) → β)
    (i : Fin k) :
    Matrix.vecCons q args ⟨5 + i.val, by omega⟩ = args ⟨4 + i.val, by omega⟩ := by
  rw [vecCons_cf_pos q args _ (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma vecCons_cf5k {β : Type*} {k m : ℕ} (q : β) (args : Fin (4 + k + m) → β)
    (j : Fin m) :
    Matrix.vecCons q args ⟨5 + k + j.val, by omega⟩ = args ⟨4 + k + j.val, by omega⟩ := by
  rw [vecCons_cf_pos q args _ (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma uDef_classForces_relabelQ {k m : ℕ} {φ : Language.set.BoundedFormula (Fin k) m}
    (ih : UniformDef IsTransitiveClass.{u} (4 + k + m) fun C args ↦
      ClassForces C (args ⟨0, by omega⟩).val (args ⟨1, by omega⟩).val (args ⟨2, by omega⟩).val
        (args ⟨3, by omega⟩).val φ
        (fun i ↦ (args ⟨4 + i.val, by omega⟩).val) (fun j ↦ (args ⟨4 + k + j.val, by omega⟩).val)) :
    UniformDef IsTransitiveClass.{u} (4 + k + m + 1) fun C ys ↦
      ClassForces C (ys ⟨1, by omega⟩).val (ys ⟨2, by omega⟩).val (ys ⟨3, by omega⟩).val
          (ys 0).val φ
        (fun i ↦ (ys ⟨5 + i.val, by omega⟩).val) (fun j ↦ (ys ⟨5 + k + j.val, by omega⟩).val) := by
  let rQ : Fin (4 + k + m) → Fin (4 + k + m + 1) := fun i ↦ if i.val = 3 then 0 else i.succ
  refine UniformDef.congr (fun _ _ ys ↦ ?_) (ih.relabel rQ)
  simp only [Function.comp_apply, rQ]
  have hv : (fun i : Fin k ↦ (ys (if 4 + i.val = 3 then 0 else
      (⟨4 + i.val, by omega⟩ : Fin _).succ)).val) = fun i ↦ (ys ⟨5 + i.val, by omega⟩).val :=
    funext fun i ↦ by
      have hi : 4 + i.val ≠ 3 := by omega
      simp only [hi, ↓reduceIte]
      exact congrArg (fun idx ↦ (ys idx).val) (Fin.ext (by simp; omega))
  have hxs : (fun j : Fin m ↦ (ys (if 4 + k + j.val = 3 then 0 else
      (⟨4 + k + j.val, by omega⟩ : Fin _).succ)).val) =
          fun j ↦ (ys ⟨5 + k + j.val, by omega⟩).val :=
    funext fun j ↦ by
      have hj : 4 + k + j.val ≠ 3 := by omega
      simp only [hj, ↓reduceIte]
      exact congrArg (fun idx ↦ (ys idx).val) (Fin.ext (by simp; omega))
  rw [hv, hxs]; rfl

/-- `ClassForces` is uniformly parameter-free definable across all transitive classes for every
fixed `Language.set` bounded formula `φ`. -/
theorem uDef_classForces {k m : ℕ} (φ : Language.set.BoundedFormula (Fin k) m) :
    UniformDef IsTransitiveClass.{u} (4 + k + m) fun C args ↦
      ClassForces C (args ⟨0, by omega⟩).val (args ⟨1, by omega⟩).val (args ⟨2, by omega⟩).val
        (args ⟨3, by omega⟩).val φ
        (fun i ↦ (args ⟨4 + i.val, by omega⟩).val)
        (fun j ↦ (args ⟨4 + k + j.val, by omega⟩).val) := by
  induction φ with
  | falsum => exact UniformDef.of_false
  | equal t₁ t₂ =>
    refine UniformDef.congr (fun _ _ args ↦ ?_)
      (uDef_hasForcesEq.relabel ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
        cfTermIdx t₁, cfTermIdx t₂])
    simp only [classForces_equal, evalSetTerm_cfTermIdx, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  | rel R ts =>
    cases R
    refine UniformDef.congr (fun _ _ args ↦ ?_)
      (uDef_hasForcesMem.relabel ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
        cfTermIdx (ts 0), cfTermIdx (ts 1)])
    simp only [classForces_mem, evalSetTerm_cfTermIdx, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  | @imp m φ ψ ihφ ihψ =>
    have hbody : UniformDef IsTransitiveClass.{u} (4 + k + m + 1) fun C ys ↦
        (ys 0).val ∈ (ys ⟨2, by omega⟩).val →
        ZFSet.pair (ys 0).val (ys ⟨4, by omega⟩).val ∈ (ys ⟨3, by omega⟩).val →
        ClassForces C (ys ⟨1, by omega⟩).val (ys ⟨2, by omega⟩).val (ys ⟨3, by omega⟩).val
            (ys 0).val φ
          (fun i ↦ (ys ⟨5 + i.val, by omega⟩).val) (fun j ↦ (ys ⟨5 + k + j.val, by omega⟩).val) →
        ClassForces C (ys ⟨1, by omega⟩).val (ys ⟨2, by omega⟩).val (ys ⟨3, by omega⟩).val
            (ys 0).val ψ
          (fun i ↦ (ys ⟨5 + i.val, by omega⟩).val) (fun j ↦ (ys ⟨5 + k + j.val, by omega⟩).val) :=
      (UniformDef.of_mem 0 ⟨2, by omega⟩).imp <|
      (uDef_pairMem.relabel ![0, ⟨4, by omega⟩, ⟨3, by omega⟩]).imp <|
      (uDef_classForces_relabelQ ihφ).imp (uDef_classForces_relabelQ ihψ)
    refine UniformDef.congr (fun C htr args ↦ ?_)
      ((UniformDef.of_mem ⟨3, by omega⟩ ⟨1, by omega⟩).and (UniformDef.all hbody))
    simp only [classForces_imp, Matrix.cons_val_zero, vecCons_cf5, vecCons_cf5k]
    exact and_congr_right fun _ ↦
      ⟨fun h q hq hqp hφ ↦ h q.val hq hqp hφ,
       fun h q hq hqp hφ ↦ h ⟨q, htr.mem_of_mem (args ⟨1, by omega⟩).property hq⟩ hq hqp hφ⟩
  | @all m φ ih =>
    let rAll : Fin (4 + k + (m + 1)) → Fin (4 + k + m + 1) :=
      fun i ↦ if h : i.val < 4 + k + m then ⟨i.val + 1, by omega⟩ else 0
    have hbody : UniformDef IsTransitiveClass.{u} (4 + k + m + 1) fun C ys ↦
        (ys 0).val ∈ (ys ⟨1, by omega⟩).val →
        ClassForces C (ys ⟨1, by omega⟩).val (ys ⟨2, by omega⟩).val (ys ⟨3, by omega⟩).val
          (ys ⟨4, by omega⟩).val φ
          (fun i ↦ (ys ⟨5 + i.val, by omega⟩).val)
          (Fin.snoc (fun j : Fin m ↦ (ys ⟨5 + k + j.val, by omega⟩).val) (ys 0).val) := by
      refine (UniformDef.of_mem 0 ⟨1, by omega⟩).imp ?_
      refine UniformDef.congr (fun _ _ ys ↦ ?_) (ih.relabel rAll)
      simp only [Function.comp_apply, rAll]
      have h0 : 0 < 4 + k + m := by omega
      have h1 : 1 < 4 + k + m := by omega
      have h2 : 2 < 4 + k + m := by omega
      have h3 : 3 < 4 + k + m := by omega
      simp only [h0, h1, h2, h3, ↓reduceDIte]
      have hv : (fun i : Fin k ↦ (ys (if h : 4 + i.val < 4 + k + m then
          ⟨4 + i.val + 1, by omega⟩ else 0)).val) = fun i ↦ (ys ⟨5 + i.val, by omega⟩).val :=
        funext fun i ↦ by
          have hi : 4 + i.val < 4 + k + m := by omega
          simp only [hi, ↓reduceDIte]
          exact congrArg (fun idx ↦ (ys idx).val) (Fin.ext (by simp; omega))
      have hxs : (fun j : Fin (m + 1) ↦ (ys (if h : 4 + k + j.val < 4 + k + m then
          ⟨4 + k + j.val + 1, by omega⟩ else 0)).val) =
          Fin.snoc (fun j : Fin m ↦ (ys ⟨5 + k + j.val, by omega⟩).val) (ys 0).val :=
        funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by
          have hi : 4 + k + i.val < 4 + k + m := by omega
          simp only [Fin.val_castSucc, hi, ↓reduceDIte, Fin.snoc_castSucc]
          exact congrArg (fun idx ↦ (ys idx).val) (Fin.ext (by simp; omega))) j
      rw [hv, hxs]
    refine UniformDef.congr (fun C htr args ↦ ?_)
      ((UniformDef.of_mem ⟨3, by omega⟩ ⟨1, by omega⟩).and (UniformDef.all hbody))
    simp only [classForces_all, Matrix.cons_val_zero, vecCons_cf5, vecCons_cf5k]
    exact and_congr_right fun _ ↦
      ⟨fun h τ hτ ↦ h τ.val hτ,
       fun h τ hτ ↦ h ⟨τ, htr.mem_of_mem (args ⟨0, by omega⟩).property hτ⟩ hτ⟩

/-- Exact agreement of `ClassForces` with `PfaForces (setClass K)` whenever `HasForcesEq C` and
`HasForcesMem C` agree with `ForcesEq` and `ForcesMem` on a set `S` containing `K` and all
parameters. -/
theorem classForces_iff_forces {C : ZFClass.{u}} {K pSet leSet : ZFSet.{u}}
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {S : Set ZFSet.{u}} (hKS : ∀ τ ∈ K, τ ∈ S)
    (hEq : ∀ q σ τ, σ ∈ S → τ ∈ S →
      (HasForcesEq C pSet leSet q σ τ ↔ ForcesEq pSet leSet q σ τ))
    (hMem : ∀ q σ τ, σ ∈ S → τ ∈ S →
      (HasForcesMem C pSet leSet q σ τ ↔ ForcesMem pSet leSet q σ τ)) :
    ∀ {p : ZFSet.{u}} {v : α → ZFSet.{u}} {xs : Fin n → ZFSet.{u}},
      (∀ a, v a ∈ S) → (∀ i, xs i ∈ S) →
      (ClassForces C K pSet leSet p φ v xs ↔ PfaForces (setClass K) pSet leSet p φ v xs) := by
  have hevalS : ∀ {m : ℕ} {v : α → ZFSet.{u}} {xs : Fin m → ZFSet.{u}},
      (∀ a, v a ∈ S) → (∀ i, xs i ∈ S) →
      ∀ t : Language.set.Term (α ⊕ Fin m), evalSetTerm t v xs ∈ S := by
    intro m v xs hv hxs t
    cases t with
    | var x => cases x with
      | inl a => exact hv a
      | inr i => exact hxs i
    | func f _ => exact Empty.elim f
  induction φ with
  | falsum => intro _ _ _ _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro p v xs hv hxs
    exact hEq p _ _ (hevalS hv hxs t₁) (hevalS hv hxs t₂)
  | rel R ts =>
    cases R
    intro p v xs hv hxs
    exact hMem p _ _ (hevalS hv hxs (ts 0)) (hevalS hv hxs (ts 1))
  | imp φ ψ ihφ ihψ =>
    intro p v xs hv hxs
    simp only [classForces_imp, pfa_imp]
    exact and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦
      imp_congr (ihφ hv hxs) (ihψ hv hxs)
  | all φ ih =>
    intro p v xs hv hxs
    simp only [classForces_all, pfa_all, mem_setClass_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun τ hτ ↦ ih hv (fun j ↦ ?_)
    exact Fin.lastCases (by simpa using hKS τ hτ) (fun i ↦ by simpa using hxs i) j

private lemma evalSetTerm_relabel_succ {k m : ℕ} (t : Language.set.Term (Fin k ⊕ Fin m))
    (K' : ZFSet.{u}) (v : Fin k → ZFSet.{u}) (xs : Fin m → ZFSet.{u}) :
    evalSetTerm (t.relabel (Sum.map Fin.succ id)) (Matrix.vecCons K' v) xs =
      evalSetTerm t v xs := by
  cases t with
  | var x => cases x <;> simp
  | func f _ => exact Empty.elim f

/-- **Bounded-Forcing Relativization Equivalence**: forcing `φ` over `setClass K` is syntactically
equivalent to forcing `relativizeBounded φ` over `M` with bounding parameter `K.prod {one}`. -/
theorem forces_setClass_iff_relativize {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {pSet leSet one K : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hKM : K ∈ M) {k m : ℕ} (φ : Language.set.BoundedFormula (Fin k) m) :
    ∀ {p : ZFSet.{u}} {v : Fin k → ZFSet.{u}} {xs : Fin m → ZFSet.{u}},
      PfaForces (setClass K) pSet leSet p φ v xs ↔
        PfaForces M pSet leSet p (relativizeBounded φ) (Matrix.vecCons (K.prod {one}) v) xs := by
  induction φ with
  | falsum => intro _ _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro p v xs
    change ForcesEq pSet leSet p (evalSetTerm t₁ v xs) (evalSetTerm t₂ v xs) ↔
      ForcesEq pSet leSet p
        (evalSetTerm (t₁.relabel (Sum.map Fin.succ id)) (Matrix.vecCons (K.prod {one}) v) xs)
        (evalSetTerm (t₂.relabel (Sum.map Fin.succ id)) (Matrix.vecCons (K.prod {one}) v) xs)
    rw [evalSetTerm_relabel_succ, evalSetTerm_relabel_succ]
  | rel R ts =>
    cases R
    intro p v xs
    change ForcesMem pSet leSet p (evalSetTerm (ts 0) v xs) (evalSetTerm (ts 1) v xs) ↔
      ForcesMem pSet leSet p
        (evalSetTerm ((ts 0).relabel (Sum.map Fin.succ id)) (Matrix.vecCons (K.prod {one}) v) xs)
        (evalSetTerm ((ts 1).relabel (Sum.map Fin.succ id)) (Matrix.vecCons (K.prod {one}) v) xs)
    rw [evalSetTerm_relabel_succ, evalSetTerm_relabel_succ]
  | imp φ ψ ihφ ihψ =>
    intro p v xs
    change (p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        PfaForces (setClass K) pSet leSet q φ v xs → PfaForces (setClass K) pSet leSet q ψ v xs) ↔
      (p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        PfaForces M pSet leSet q (relativizeBounded φ) (Matrix.vecCons (K.prod {one}) v) xs →
        PfaForces M pSet leSet q (relativizeBounded ψ) (Matrix.vecCons (K.prod {one}) v) xs)
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
      imp_congr ihφ ihψ
  | all φ ih =>
    intro p v xs
    change (p ∈ pSet ∧ ∀ τ ∈ K, PfaForces (setClass K) pSet leSet p φ v (Fin.snoc xs τ)) ↔
      (p ∈ pSet ∧ ∀ σ ∈ M, PfaForces M pSet leSet p
        (((Term.var (Sum.inr (Fin.last _))).bdMem (Term.var (Sum.inl 0))).imp
          (relativizeBounded φ))
        (Matrix.vecCons (K.prod {one}) v) (Fin.snoc xs σ))
    simp only [pfa_imp, pfa_bdMem, evalSetTerm_var_inr, evalSetTerm_var_inl, Fin.snoc_last,
      Matrix.cons_val_zero]
    constructor
    · rintro ⟨hp, hall⟩
      refine ⟨hp, fun σ _ ↦ ⟨hp, fun q hq hqp hmem ↦ ?_⟩⟩
      refine forces_of_dense hP hq fun q' hq' hq'q ↦ ?_
      obtain ⟨r, hr, hrq', π', s', hπ's', _, _, hEq⟩ := hmem.2 q' hq' hq'q
      have hπ'K : π' ∈ K := (ZFSet.pair_mem_prod.mp hπ's').1
      have hrp : ZFSet.pair r p ∈ leSet :=
        hP.2.2.2.1 r hr q' hq' p hp hrq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
      have hπ'for := ih.mp ((hall π' hπ'K).mono hP hr hrp)
      refine ⟨r, hr, hrq', hπ'for.congr_eq hP (fun _ ↦ forcesEq_refl hP hr) (fun j ↦ ?_)⟩
      exact Fin.lastCases (by simpa using hEq.symm) (fun _ ↦ by simpa using forcesEq_refl hP hr) j
    · rintro ⟨hp, hall⟩
      refine ⟨hp, fun τ hτK ↦ ?_⟩
      have hτM : τ ∈ M := htr.mem_of_mem hKM hτK
      have hmem : ForcesMem pSet leSet p τ (K.prod {one}) :=
        forcesMem_of_pair_mem hP hp hP.1 (hP.2.2.2.2 p hp)
          (ZFSet.pair_mem_prod.mpr ⟨hτK, ZFSet.mem_singleton.mpr rfl⟩)
      exact ih.mpr ((hall τ hτM).2 p hp (hP.2.2.1 p hp) hmem)

end ClassForcing

end ZFClass
