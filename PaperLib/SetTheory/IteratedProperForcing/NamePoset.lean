module

public import PaperLib.SetTheory.IteratedProperForcing.NameSlice

/-!
# Canonical Name Posets, Atom-Level Poset Laws, and Mixing

This file formalizes canonical `P`-name forcing posets `(Q, leDot, ∅)` with ground-model carrier
`Q` (containing top `∅`) and order name `leDot ⊆ checkImage ∅ (Q × Q) × pSet`:

- `IsNamePoset` and its transitive-class uniformly definable counterpart `IsClassNamePoset`
  (`uDef_isClassNamePoset`, `isClassNamePoset_iff_isNamePoset`, `UltCollapse.isNamePoset_jApp_iff`).
- Atom-level poset laws for arbitrary `P`-names forced in `checkName ∅ Q`:
  `IsNamePoset.forcesMem_refl`, `IsNamePoset.forcesMem_top`, `IsNamePoset.forcesMem_trans`.
- Evaluation in any generic extension: `IsNamePoset.isZFForcingPoset_nameVal`.
- Canonical trivial (indiscrete) order `trivNameLe` and condition-gated mixing `mixNameLe`,
  which agrees with a given `leRaw` below `p₀` and defaults to the CCC/proper indiscrete order
  `Q × Q` on conditions incompatible with `p₀`.
-/

@[expose] public section

universe u

namespace ZFClass

open PaperLib.SetTheory

section NamePoset

/-- A `P`-name forcing poset `(Q, leDot, ∅)` with ground-model carrier `Q` (containing top `∅`)
and canonical order name `leDot ⊆ checkImage ∅ (Q × Q) × pSet`, specified purely by atomic
`ForcesMem` conditions. -/
def IsNamePoset (pSet leSet Q leDot : ZFSet.{u}) : Prop :=
  ∅ ∈ Q ∧
  (∀ z ∈ leDot, ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
    z = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair a b)) p) ∧
  (∀ a ∈ Q, ForcesMem pSet leSet ∅ (ZFSet.checkName ∅ (ZFSet.pair a a)) leDot) ∧
  (∀ a ∈ Q, ForcesMem pSet leSet ∅ (ZFSet.checkName ∅ (ZFSet.pair a ∅)) leDot) ∧
  (∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, ∀ p ∈ pSet,
    ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) leDot →
    ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair b d)) leDot →
    ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a d)) leDot)

@[simp]
theorem isNamePoset_iff {pSet leSet Q leDot : ZFSet.{u}} :
    IsNamePoset pSet leSet Q leDot ↔
      ∅ ∈ Q ∧
      (∀ z ∈ leDot, ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
        z = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair a b)) p) ∧
      (∀ a ∈ Q, ForcesMem pSet leSet ∅ (ZFSet.checkName ∅ (ZFSet.pair a a)) leDot) ∧
      (∀ a ∈ Q, ForcesMem pSet leSet ∅ (ZFSet.checkName ∅ (ZFSet.pair a ∅)) leDot) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, ∀ p ∈ pSet,
        ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) leDot →
        ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair b d)) leDot →
        ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a d)) leDot) := Iff.rfl

private def HasPairCheck (C : ZFClass.{u}) (a b c : ZFSet.{u}) : Prop :=
  ∃ ab ∈ C, ab = ZFSet.pair a b ∧ HasCheckName C ab c

private theorem uDef_hasPairCheck :
    UniformDef IsTransitiveClass.{u} 3
      (fun C xs ↦ HasPairCheck C (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun _ _ xs ↦ by
    simp only [HasPairCheck, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨fun ⟨ab, habC, hab, hc⟩ ↦ ⟨⟨ab, habC⟩, hab, hc⟩,
      fun ⟨ab, hab, hc⟩ ↦ ⟨ab.val, ab.property, hab, hc⟩⟩) <|
    UniformDef.ex <| (uDef_isPair.relabel ![1, 2, 0]).and (uDef_hasCheckName.relabel ![0, 3])

/-- Transitive-class version of `IsNamePoset`, uniformly definable across all transitive classes. -/
def IsClassNamePoset (C : ZFClass.{u}) (pSet leSet Q leDot : ZFSet.{u}) : Prop :=
  ∅ ∈ Q ∧
  (∀ z ∈ leDot, ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet, ∃ c ∈ C,
    (∃ ab ∈ C, ab = ZFSet.pair a b ∧ HasCheckName C ab c) ∧ z = ZFSet.pair c p) ∧
  (∀ a ∈ Q, ∀ c ∈ C, (∃ ab ∈ C, ab = ZFSet.pair a a ∧ HasCheckName C ab c) →
    HasForcesMem C pSet leSet ∅ c leDot) ∧
  (∀ a ∈ Q, ∀ c ∈ C, (∃ ab ∈ C, ab = ZFSet.pair a ∅ ∧ HasCheckName C ab c) →
    HasForcesMem C pSet leSet ∅ c leDot) ∧
  (∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, ∀ p ∈ pSet,
    ∀ cab ∈ C, (∃ ab ∈ C, ab = ZFSet.pair a b ∧ HasCheckName C ab cab) →
    ∀ cbc ∈ C, (∃ bc ∈ C, bc = ZFSet.pair b d ∧ HasCheckName C bc cbc) →
    ∀ cad ∈ C, (∃ ad ∈ C, ad = ZFSet.pair a d ∧ HasCheckName C ad cad) →
    HasForcesMem C pSet leSet p cab leDot →
    HasForcesMem C pSet leSet p cbc leDot →
    HasForcesMem C pSet leSet p cad leDot)

theorem isClassNamePoset_iff {C : ZFClass.{u}} {pSet leSet Q leDot : ZFSet.{u}} :
    IsClassNamePoset C pSet leSet Q leDot ↔
      ∅ ∈ Q ∧
      (∀ z ∈ leDot, ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet, ∃ c ∈ C,
        (∃ ab ∈ C, ab = ZFSet.pair a b ∧ HasCheckName C ab c) ∧ z = ZFSet.pair c p) ∧
      (∀ a ∈ Q, ∀ c ∈ C, (∃ ab ∈ C, ab = ZFSet.pair a a ∧ HasCheckName C ab c) →
        HasForcesMem C pSet leSet ∅ c leDot) ∧
      (∀ a ∈ Q, ∀ c ∈ C, (∃ ab ∈ C, ab = ZFSet.pair a ∅ ∧ HasCheckName C ab c) →
        HasForcesMem C pSet leSet ∅ c leDot) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, ∀ p ∈ pSet,
        ∀ cab ∈ C, (∃ ab ∈ C, ab = ZFSet.pair a b ∧ HasCheckName C ab cab) →
        ∀ cbc ∈ C, (∃ bc ∈ C, bc = ZFSet.pair b d ∧ HasCheckName C bc cbc) →
        ∀ cad ∈ C, (∃ ad ∈ C, ad = ZFSet.pair a d ∧ HasCheckName C ad cad) →
        HasForcesMem C pSet leSet p cab leDot →
        HasForcesMem C pSet leSet p cbc leDot →
        HasForcesMem C pSet leSet p cad leDot) := Iff.rfl

@[simp]
theorem not_isClassNamePoset_empty {C : ZFClass.{u}} {pSet leSet leDot : ZFSet.{u}} :
    ¬ IsClassNamePoset C pSet leSet ∅ leDot :=
  fun h ↦ ZFSet.notMem_empty _ h.1

/-- `IsClassNamePoset` is uniformly definable across all transitive classes. -/
theorem uDef_isClassNamePoset :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ IsClassNamePoset C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [isClassNamePoset_iff, HasPairCheck, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨heQ, hsub, hrefl, htop, htrans⟩
      refine ⟨⟨∅, htr.mem_of_mem (xs 2).property heQ⟩, rfl, heQ,
        fun z hz ↦ ?_,
        fun a ha c hc ↦ hrefl a.val ha c.val c.property hc,
        fun a ha c hc ↦ htop a.val ha c.val c.property hc,
        fun a b d p ha hb hd hp cab cbc cad h1 h2 h3 hf1 hf2 ↦
          htrans a.val ha b.val hb d.val hd p.val hp cab.val cab.property h1 cbc.val cbc.property
              h2 cad.val cad.property h3 hf1 hf2⟩
      obtain ⟨a, ha, b, hb, p, hp, c, hcC, hpc, hzeq⟩ := hsub z.val hz
      exact ⟨⟨a, htr.mem_of_mem (xs 2).property ha⟩, ha, ⟨b, htr.mem_of_mem (xs 2).property hb⟩, hb,
        ⟨p, htr.mem_of_mem (xs 0).property hp⟩, hp, ⟨c, hcC⟩, hpc, hzeq⟩
    · rintro ⟨e, he0, heQ, hsub, hrefl, htop, htrans⟩
      refine ⟨he0 ▸ heQ, fun z hz ↦ ?_,
        fun a ha c hcC hpc ↦ he0 ▸ hrefl ⟨a, htr.mem_of_mem (xs 2).property ha⟩ ha ⟨c, hcC⟩ hpc,
        fun a ha c hcC hpc ↦ he0 ▸ htop ⟨a, htr.mem_of_mem (xs 2).property ha⟩ ha ⟨c, hcC⟩
            (he0 ▸ hpc),
        fun a ha b hb d hd p hp cab hcabC h1 cbc hcbcC h2 cad hcadC h3 hf1 hf2 ↦
          htrans ⟨a, htr.mem_of_mem (xs 2).property ha⟩ ⟨b, htr.mem_of_mem (xs 2).property hb⟩
            ⟨d, htr.mem_of_mem (xs 2).property hd⟩ ⟨p, htr.mem_of_mem
                (xs 0).property hp⟩ ha hb hd hp
            ⟨cab, hcabC⟩ ⟨cbc, hcbcC⟩ ⟨cad, hcadC⟩ h1 h2 h3 hf1 hf2⟩
      obtain ⟨a, ha, b, hb, p, hp, c, hpc, hzeq⟩ := hsub ⟨z, htr.mem_of_mem (xs 3).property hz⟩ hz
      exact ⟨a.val, ha, b.val, hb, p.val, hp, c.val, c.property, hpc, hzeq⟩) <|
    UniformDef.ex <|
      (uDef_isEmpty.relabel ![0]).and <|
      (UniformDef.of_mem 0 3).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
        UniformDef.ex <| (UniformDef.of_mem 0 5).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 6).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 5).and <|
        UniformDef.ex <| (uDef_hasPairCheck.relabel ![3, 2, 0]).and
          (uDef_isPair.relabel ![0, 1, 4])).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
        UniformDef.all <| (uDef_hasPairCheck.relabel ![1, 1, 0]).imp <|
          uDef_hasForcesMem.relabel ![3, 4, 2, 0, 6]).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
        UniformDef.all <| (uDef_hasPairCheck.relabel ![1, 2, 0]).imp <|
          uDef_hasForcesMem.relabel ![3, 4, 2, 0, 6]).and <|
      (UniformDef.all <| UniformDef.all <| UniformDef.all <| UniformDef.all <|
        (UniformDef.of_mem 3 7).imp <|
        (UniformDef.of_mem 2 7).imp <|
        (UniformDef.of_mem 1 7).imp <|
        (UniformDef.of_mem 0 5).imp <|
        UniformDef.all <| UniformDef.all <| UniformDef.all <|
          (uDef_hasPairCheck.relabel ![6, 5, 2]).imp <|
          (uDef_hasPairCheck.relabel ![5, 4, 1]).imp <|
          (uDef_hasPairCheck.relabel ![6, 4, 0]).imp <|
          (uDef_hasForcesMem.relabel ![8, 9, 3, 2, 11]).imp <|
          (uDef_hasForcesMem.relabel ![8, 9, 3, 1, 11]).imp <|
          uDef_hasForcesMem.relabel ![8, 9, 3, 0, 11])

private lemma isClassNamePoset_iff_of_exact {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {pSet leSet Q leDot : ZFSet.{u}}
    (hQC : Q ∈ C)
    (hPair : ∀ a ∈ C, ∀ b ∈ C, ZFSet.pair a b ∈ C)
    (hCheckMem : ∀ x ∈ C, ZFSet.checkName (∅ : ZFSet.{u}) x ∈ C)
    (hCheck : ∀ x ∈ C, ∀ c, HasCheckName C x c ↔ c = ZFSet.checkName (∅ : ZFSet.{u}) x)
    (hFor : ∀ p σ, σ ∈ C → (HasForcesMem C pSet leSet p σ leDot ↔ ForcesMem pSet leSet p σ leDot)) :
    IsClassNamePoset C pSet leSet Q leDot ↔ IsNamePoset pSet leSet Q leDot := by
  have hPC : ∀ a ∈ C, ∀ b ∈ C, ∀ c,
      (∃ ab ∈ C, ab = ZFSet.pair a b ∧ HasCheckName C ab c) ↔
        c = ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair a b) :=
    fun a ha b hb c ↦ ⟨fun ⟨ab, habC, hab, hck⟩ ↦ hab ▸ (hCheck ab habC c).mp hck,
      fun hEq ↦ ⟨ZFSet.pair a b, hPair a ha b hb, rfl,
        (hCheck _ (hPair a ha b hb) c).mpr hEq⟩⟩
  have hQmem : ∀ a ∈ Q, a ∈ C := fun a ha ↦ htr.mem_of_mem hQC ha
  rw [isClassNamePoset_iff, isNamePoset_iff]
  refine and_congr_right fun heQ ↦ and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall₂_congr fun z _ ↦ ⟨fun ⟨a, ha, b, hb, p, hp, c, _, hpc, hzeq⟩ ↦
      ⟨a, ha, b, hb, p, hp, ((hPC a (hQmem a ha) b (hQmem b hb) c).mp hpc) ▸ hzeq⟩,
      fun ⟨a, ha, b, hb, p, hp, hzeq⟩ ↦
        ⟨a, ha, b, hb, p, hp, ZFSet.checkName ∅ (ZFSet.pair a b),
          hCheckMem _ (hPair a (hQmem a ha) b (hQmem b hb)),
          (hPC a (hQmem a ha) b (hQmem b hb) _).mpr rfl, hzeq⟩⟩
  · refine forall₂_congr fun a ha ↦ ?_
    have haC := hQmem a ha
    have hcC := hCheckMem _ (hPair a haC a haC)
    exact ⟨fun h ↦ (hFor ∅ _ hcC).mp (h _ hcC ((hPC a haC a haC _).mpr rfl)),
      fun h c _ hpc ↦ by
        rw [(hPC a haC a haC c).mp hpc]; exact (hFor ∅ _ hcC).mpr h⟩
  · refine forall₂_congr fun a ha ↦ ?_
    have haC := hQmem a ha; have heC := hQmem ∅ heQ
    have hcC := hCheckMem _ (hPair a haC ∅ heC)
    exact ⟨fun h ↦ (hFor ∅ _ hcC).mp (h _ hcC ((hPC a haC ∅ heC _).mpr rfl)),
      fun h c _ hpc ↦ by
        rw [(hPC a haC ∅ heC c).mp hpc]; exact (hFor ∅ _ hcC).mpr h⟩
  · refine forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦ forall₂_congr fun d hd ↦
      forall₂_congr fun p _ ↦ ?_
    have haC := hQmem a ha; have hbC := hQmem b hb; have hdC := hQmem d hd
    have h1C := hCheckMem _ (hPair a haC b hbC)
    have h2C := hCheckMem _ (hPair b hbC d hdC)
    have h3C := hCheckMem _ (hPair a haC d hdC)
    constructor
    · intro h hf1 hf2
      exact (hFor p _ h3C).mp (h _ h1C ((hPC a haC b hbC _).mpr rfl)
        _ h2C ((hPC b hbC d hdC _).mpr rfl) _ h3C ((hPC a haC d hdC _).mpr rfl)
        ((hFor p _ h1C).mpr hf1) ((hFor p _ h2C).mpr hf2))
    · intro h cab _ h1 cbc _ h2 cad _ h3 hf1 hf2
      rw [(hPC a haC b hbC cab).mp h1] at hf1
      rw [(hPC b hbC d hdC cbc).mp h2] at hf2
      rw [(hPC a haC d hdC cad).mp h3]
      exact (hFor p _ h3C).mpr (h ((hFor p _ h1C).mp hf1) ((hFor p _ h2C).mp hf2))

/-- On `M`, `IsClassNamePoset M` equals `IsNamePoset`. -/
theorem isClassNamePoset_iff_isNamePoset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet Q leDot : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hleDotM : leDot ∈ M) :
    IsClassNamePoset M pSet leSet Q leDot ↔ IsNamePoset pSet leSet Q leDot :=
  isClassNamePoset_iff_of_exact hM.isTransitiveClass hQM
    (fun _ ha _ hb ↦ hM.isRudimentaryClosed.pair_mem ha hb)
    (fun x hx ↦ by
      obtain ⟨f, hfM, _, _, hfx⟩ :=
        hM.exists_checkName_func hM.isRudimentaryClosed.empty_mem
          (hM.isRudimentaryClosed.singleton_mem hx)
      exact pfa_pairR_mem hM.isTransitiveClass
        (hM.isTransitiveClass.mem_of_mem hfM (hfx x (ZFSet.mem_singleton.mpr rfl))))
    (fun _ hx _ ↦ hasCheckName_iff_eq hM hx)
    (fun _ _ hσ ↦ hasForcesMem_iff_forcesMem hM hpM hleM hσ hleDotM)

/-- On `setClass (rankSlice M θ)` (`ω < θ` an `M`-cardinal), `IsClassNamePoset` equals
`IsNamePoset`. -/
theorem isClassNamePoset_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet leSet Q leDot : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hQθ : Q ∈ rankSlice M θ) (hleDotθ : leDot ∈ rankSlice M θ) :
    IsClassNamePoset (setClass (rankSlice M θ)) pSet leSet Q leDot ↔
      IsNamePoset pSet leSet Q leDot := by
  let hzf := hM.isZFModel
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive hzf.isTransitiveClass θ
  have hPairV : ∀ a ∈ setClass (rankSlice M θ), ∀ b ∈ setClass (rankSlice M θ),
      ZFSet.pair a b ∈ setClass (rankSlice M θ) := fun a ha b hb ↦ by
    let α := max a.rank b.rank
    have hαθ : α < θ := max_lt (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp ha).1)
      (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hb).1)
    have hlt1 : ∀ {γ : Ordinal.{u}}, γ < θ → γ + 1 < θ := fun hγ ↦
      hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ hγ
    have hlt2 : ∀ {γ : Ordinal.{u}}, γ < θ → γ + 2 < θ := fun hγ ↦ by
      have h := hlt1 (hlt1 hγ); simpa [add_assoc, one_add_one_eq_two] using h
    have hp := pair_mem_rankSlice hzf
      (mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_left _ _)),
        (mem_rankSlice_iff.mp ha).2⟩)
      (mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_right _ _)),
        (mem_rankSlice_iff.mp hb).2⟩)
    exact rankSlice_subset_of_le (hlt2 (hlt1 hαθ)).le hp
  exact isClassNamePoset_iff_of_exact hVθtr hQθ hPairV
    (fun _ hx ↦ checkName_mem_rankSlice hM hωθ hθ hx)
    (fun _ hx _ ↦ hasCheckName_rankSlice_iff hM hωθ hθ hx)
    (fun _ _ hσ ↦ hasForcesMem_rankSlice_iff hM hωθ hθ hpθ hleθ hσ hleDotθ)

end NamePoset

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section NamePoset

/-- On `setClass uc.N` (`ω < θ` an `M`-cardinal), `IsClassNamePoset` equals `IsNamePoset`. -/
theorem UltCollapse.isClassNamePoset_N_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet Q leDot : ZFSet.{u}}
    (hpN : pSet ∈ uc.N) (hleN : leSet ∈ uc.N) (hQN : Q ∈ uc.N) (hleDotN : leDot ∈ uc.N) :
    IsClassNamePoset (setClass uc.N) pSet leSet Q leDot ↔ IsNamePoset pSet leSet Q leDot :=
  isClassNamePoset_iff_of_exact uc.hNtr hQN
    (fun _ ha _ hb ↦ uc.pair_mem_N hM hU hωθ hθ ha hb)
    (fun _ hx ↦ (uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ hx).1)
    (fun _ hx ↦ (uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ hx).2)
    (fun _ _ hσ ↦ uc.hasForcesMem_N_iff hM hU hωθ hθ hpN hleN hσ hleDotN)

/-- Preservation of `IsNamePoset` by `uc.jApp` on `rankSlice M θ` (`ω < θ` an `M`-cardinal). -/
theorem UltCollapse.isNamePoset_jApp_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet Q leDot : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hQθ : Q ∈ rankSlice M θ) (hleDotθ : leDot ∈ rankSlice M θ) :
    IsNamePoset pSet leSet Q leDot ↔
      IsNamePoset (uc.jApp pSet) (uc.jApp leSet) (uc.jApp Q) (uc.jApp leDot) := by
  rw [← isClassNamePoset_rankSlice_iff hM hωθ hθ hpθ hleθ hQθ hleDotθ,
    ← uc.isClassNamePoset_N_iff hM hU hωθ hθ (uc.jApp_mem_N hpθ) (uc.jApp_mem_N hleθ)
      (uc.jApp_mem_N hQθ) (uc.jApp_mem_N hleDotθ)]
  exact uc.elementary_rankSlice hM hU hωθ hθ uDef_isClassNamePoset
    ![⟨pSet, hpθ⟩, ⟨leSet, hleθ⟩, ⟨Q, hQθ⟩, ⟨leDot, hleDotθ⟩]

end NamePoset

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

section NamePoset

/-- Reflexivity of a name poset for arbitrary `P`-names forced in `checkName ∅ Q`. -/
theorem IsNamePoset.forcesMem_refl {pSet leSet Q leDot p σ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (hQ : IsNamePoset pSet leSet Q leDot)
    (hσ : ForcesMem pSet leSet p σ (ZFSet.checkName ∅ Q)) :
    ForcesMem pSet leSet p (ZFSet.pfaPairN ∅ σ σ) leDot := by
  refine forcesMem_of_dense hP hσ.mem_pSet fun q hq hqp ↦ ?_
  obtain ⟨r, hr, hrq, a, haQ, hEq⟩ := forcesMem_checkName_left hσ q hq hqp
  refine ⟨r, hr, hrq, ForcesMem.congr_left hP
    ((forcesEq_pairName hP hEq hEq).trans hP
      (by rw [ZFSet.checkName_pair]; exact forcesEq_refl hP hr)).symm
    (ForcesMem.mono hP hr (hP.2.2.2.2 r hr) (hQ.2.2.1 a haQ))⟩

/-- Top-element law of a name poset for arbitrary `P`-names forced in `checkName ∅ Q`. -/
theorem IsNamePoset.forcesMem_top {pSet leSet Q leDot p σ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (hQ : IsNamePoset pSet leSet Q leDot)
    (hσ : ForcesMem pSet leSet p σ (ZFSet.checkName ∅ Q)) :
    ForcesMem pSet leSet p (ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ ∅)) leDot := by
  refine forcesMem_of_dense hP hσ.mem_pSet fun q hq hqp ↦ ?_
  obtain ⟨r, hr, hrq, a, haQ, hEq⟩ := forcesMem_checkName_left hσ q hq hqp
  refine ⟨r, hr, hrq, ForcesMem.congr_left hP
    ((forcesEq_pairName hP hEq (forcesEq_refl hP hr)).trans hP
      (by rw [ZFSet.checkName_pair]; exact forcesEq_refl hP hr)).symm
    (ForcesMem.mono hP hr (hP.2.2.2.2 r hr) (hQ.2.2.2.1 a haQ))⟩

/-- Transitivity of a name poset for arbitrary `P`-names forced in `checkName ∅ Q`. -/
theorem IsNamePoset.forcesMem_trans {pSet leSet Q leDot p σ τ ρ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (hQ : IsNamePoset pSet leSet Q leDot)
    (hσ : ForcesMem pSet leSet p σ (ZFSet.checkName ∅ Q))
    (hτ : ForcesMem pSet leSet p τ (ZFSet.checkName ∅ Q))
    (hρ : ForcesMem pSet leSet p ρ (ZFSet.checkName ∅ Q))
    (h1 : ForcesMem pSet leSet p (ZFSet.pfaPairN ∅ σ τ) leDot)
    (h2 : ForcesMem pSet leSet p (ZFSet.pfaPairN ∅ τ ρ) leDot) :
    ForcesMem pSet leSet p (ZFSet.pfaPairN ∅ σ ρ) leDot := by
  refine forcesMem_of_dense hP hσ.mem_pSet fun q hq hqp ↦ ?_
  obtain ⟨r₁, hr₁, hr₁q, a, haQ, hEq1⟩ := forcesMem_checkName_left hσ q hq hqp
  obtain ⟨r₂, hr₂, hr₂r₁, b, hbQ, hEq2⟩ :=
    forcesMem_checkName_left hτ r₁ hr₁ (hP.2.2.2.1 r₁ hr₁ q hq p hσ.mem_pSet hr₁q hqp)
  obtain ⟨r₃, hr₃, hr₃r₂, d, hdQ, hEq3⟩ :=
    forcesMem_checkName_left hρ r₂ hr₂
      (hP.2.2.2.1 r₂ hr₂ r₁ hr₁ p hσ.mem_pSet hr₂r₁
        (hP.2.2.2.1 r₁ hr₁ q hq p hσ.mem_pSet hr₁q hqp))
  have hr₃r₁ : ZFSet.pair r₃ r₁ ∈ leSet := hP.2.2.2.1 r₃ hr₃ r₂ hr₂ r₁ hr₁ hr₃r₂ hr₂r₁
  have hr₃q : ZFSet.pair r₃ q ∈ leSet := hP.2.2.2.1 r₃ hr₃ r₁ hr₁ q hq hr₃r₁ hr₁q
  have hr₃p : ZFSet.pair r₃ p ∈ leSet := hP.2.2.2.1 r₃ hr₃ q hq p hσ.mem_pSet hr₃q hqp
  have h1' : ForcesMem pSet leSet r₃ (ZFSet.checkName ∅ (ZFSet.pair a b)) leDot := by
    rw [ZFSet.checkName_pair]
    exact ForcesMem.congr_left hP
      (forcesEq_pairName hP (ForcesEq.mono hP hr₃ hr₃r₁ hEq1) (ForcesEq.mono hP hr₃ hr₃r₂ hEq2))
      (ForcesMem.mono hP hr₃ hr₃p h1)
  have h2' : ForcesMem pSet leSet r₃ (ZFSet.checkName ∅ (ZFSet.pair b d)) leDot := by
    rw [ZFSet.checkName_pair]
    exact ForcesMem.congr_left hP
      (forcesEq_pairName hP (ForcesEq.mono hP hr₃ hr₃r₂ hEq2) hEq3)
      (ForcesMem.mono hP hr₃ hr₃p h2)
  have h3' := hQ.2.2.2.2 a haQ b hbQ d hdQ r₃ hr₃ h1' h2'
  rw [ZFSet.checkName_pair] at h3'
  exact ⟨r₃, hr₃, hr₃q, ForcesMem.congr_left hP
    (forcesEq_pairName hP (ForcesEq.mono hP hr₃ hr₃r₁ hEq1) hEq3).symm h3'⟩

/-- In every generic extension `M[G]`, an `IsNamePoset` evaluates to a genuine
`ZFSet.IsZFForcingPoset` with carrier `Q` and top `∅`. -/
theorem IsNamePoset.isZFForcingPoset_nameVal {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet Q leDot : ZFSet.{u}} {G : Set ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hleDotM : leDot ∈ M)
    (hG : M.IsGenericFilter pSet leSet ∅ G)
    (hQ : IsNamePoset pSet leSet Q leDot) :
    ZFSet.IsZFForcingPoset Q (ZFSet.nameVal G leDot) ∅ := by
  have honeG : (∅ : ZFSet.{u}) ∈ G := hG.2.1
  have hcheckM : ∀ x ∈ M, ZFSet.checkName (∅ : ZFSet.{u}) x ∈ M := fun x hx ↦ by
    obtain ⟨f, hfM, _, _, hfx⟩ :=
      hM.exists_checkName_func hM.isRudimentaryClosed.empty_mem
        (hM.isRudimentaryClosed.singleton_mem hx)
    exact pfa_pairR_mem hM.isTransitiveClass
      (hM.isTransitiveClass.mem_of_mem hfM (hfx x (ZFSet.mem_singleton.mpr rfl)))
  have hpairM : ∀ a ∈ Q, ∀ b ∈ Q, ZFSet.checkName ∅ (ZFSet.pair a b) ∈ M := fun a ha b hb ↦
    hcheckM _ (hM.isRudimentaryClosed.pair_mem
      (hM.isTransitiveClass.mem_of_mem hQM ha) (hM.isTransitiveClass.mem_of_mem hQM hb))
  refine ⟨hQ.1, fun w hw ↦ ?_, fun a ha ↦ ?_, fun a ha b hb d hd hab hbd ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨π, p, _, hπp, rfl⟩ := ZFSet.mem_nameVal_iff.mp hw
    obtain ⟨a, ha, b, hb, p', _, hEq⟩ := hQ.2.1 _ hπp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rw [ZFSet.nameVal_checkName honeG]
    exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
  · rw [← ZFSet.nameVal_checkName honeG (x := ZFSet.pair a a)]
    exact (pfaMem_truth_iff hM hP hpM hleM hG (hpairM a ha a ha) hleDotM).mpr
      ⟨∅, honeG, hQ.2.2.1 a ha⟩
  · rw [← ZFSet.nameVal_checkName honeG (x := ZFSet.pair a b)] at hab
    rw [← ZFSet.nameVal_checkName honeG (x := ZFSet.pair b d)] at hbd
    obtain ⟨p₁, hp₁G, hf1⟩ :=
      (pfaMem_truth_iff hM hP hpM hleM hG (hpairM a ha b hb) hleDotM).mp hab
    obtain ⟨p₂, hp₂G, hf2⟩ :=
      (pfaMem_truth_iff hM hP hpM hleM hG (hpairM b hb d hd) hleDotM).mp hbd
    obtain ⟨r, hrG, hrp₁, hrp₂⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
    have hrP : r ∈ pSet := hG.1 r hrG
    rw [← ZFSet.nameVal_checkName honeG (x := ZFSet.pair a d)]
    exact (pfaMem_truth_iff hM hP hpM hleM hG (hpairM a ha d hd) hleDotM).mpr
      ⟨r, hrG, hQ.2.2.2.2 a ha b hb d hd r hrP
        (ForcesMem.mono hP hrP hrp₁ hf1) (ForcesMem.mono hP hrP hrp₂ hf2)⟩
  · rw [← ZFSet.nameVal_checkName honeG (x := ZFSet.pair a ∅)]
    exact (pfaMem_truth_iff hM hP hpM hleM hG (hpairM a ha ∅ hQ.1) hleDotM).mpr
      ⟨∅, honeG, hQ.2.2.2.1 a ha⟩

/-- The indiscrete (trivial) canonical name poset order on `Q` with top `∅`: every pair `(a, b)`
in `Q × Q` is forced by `∅`. Its generic evaluation is `Q × Q`, which is CCC and proper. -/
noncomputable def trivNameLe (Q : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun z : Q.prod Q ↦ {ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) z.val) ∅}

@[simp]
theorem mem_trivNameLe_iff {Q w : ZFSet.{u}} :
    w ∈ trivNameLe Q ↔
      ∃ a ∈ Q, ∃ b ∈ Q, w = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair a b)) ∅ := by
  simp only [trivNameLe, ZFSet.mem_iUnion, ZFSet.mem_singleton, Subtype.exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, rfl⟩

/-- `trivNameLe Q` belongs to `M` whenever `Q ∈ M`. -/
theorem IsZFModel.trivNameLe_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {Q : ZFSet.{u}}
    (hQM : Q ∈ M) : trivNameLe Q ∈ M := by
  let hrud := hM.isRudimentaryClosed
  obtain ⟨f, hfM, hFpf, hFdom, hFspec⟩ :=
    hM.exists_checkName_func hrud.empty_mem (hrud.prod_mem hQM hQM)
  have hEq : trivNameLe Q = (ZFSet.pfaRn f).prod {∅} := by
    ext w
    rw [mem_trivNameLe_iff, ZFSet.mem_prod]
    simp only [ZFSet.pfa_mem_ran_i, ZFSet.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨_, ⟨ZFSet.pair a b, hFspec _ (ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)⟩, ∅, rfl, rfl⟩
    · rintro ⟨c, ⟨z, hzc⟩, q, rfl, rfl⟩
      have hz := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨c, hzc⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
      have hcEq : c = ZFSet.checkName ∅ (ZFSet.pair a b) := hFpf.2 _ c _ hzc (hFspec _ hz)
      exact ⟨a, ha, b, hb, by rw [hcEq]⟩
  rw [hEq]
  exact hrud.prod_mem (hM.zfRan_mem hfM) (hrud.singleton_mem hrud.empty_mem)

/-- `trivNameLe Q` is always a valid `IsNamePoset` whenever `∅ ∈ Q`. -/
theorem isNamePoset_trivNameLe {pSet leSet Q : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (heQ : (∅ : ZFSet.{u}) ∈ Q) :
    IsNamePoset pSet leSet Q (trivNameLe Q) := by
  have hall : ∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet,
      ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) (trivNameLe Q) :=
    fun a ha b hb p hp ↦
      forcesMem_of_pair_mem hP hp hP.1 (hP.2.2.2.2 p hp)
        (mem_trivNameLe_iff.mpr ⟨a, ha, b, hb, rfl⟩)
  exact ⟨heQ,
    fun z hz ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_trivNameLe_iff.mp hz
      exact ⟨a, ha, b, hb, ∅, hP.1, rfl⟩,
    fun a ha ↦ hall a ha a ha ∅ hP.1,
    fun a ha ↦ hall a ha ∅ heQ ∅ hP.1,
    fun a ha _ _ d hd p hp _ _ ↦ hall a ha d hd p hp⟩

/-- Mix a raw order name `leRaw` below `p₀` with the indiscrete order `Q × Q` on conditions
incompatible with `p₀`. -/
noncomputable def mixNameLe (pSet leSet Q p₀ leRaw : ZFSet.{u}) : ZFSet.{u} :=
  ((ZFSet.iUnion fun z : Q.prod Q ↦ {ZFSet.checkName (∅ : ZFSet.{u}) z.val}).prod pSet).sep fun w ↦
    ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
      w = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair a b)) p ∧
      ((ZFSet.pair p p₀ ∈ leSet ∧
        ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) leRaw) ∨
       ¬ IsModelCompat pSet leSet p p₀)

@[simp]
theorem mem_mixNameLe_iff {pSet leSet Q p₀ leRaw w : ZFSet.{u}} :
    w ∈ mixNameLe pSet leSet Q p₀ leRaw ↔
      ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
        w = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair a b)) p ∧
        ((ZFSet.pair p p₀ ∈ leSet ∧
          ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) leRaw) ∨
         ¬ IsModelCompat pSet leSet p p₀) := by
  simp only [mixNameLe, ZFSet.mem_sep, ZFSet.mem_prod, ZFSet.mem_iUnion, ZFSet.mem_singleton,
    Subtype.exists, and_iff_right_iff_imp]
  rintro ⟨a, ha, b, hb, p, hp, rfl, _⟩
  exact ⟨_, ⟨ZFSet.pair a b, ⟨a, ha, b, hb, rfl⟩, rfl⟩, p, hp, rfl⟩

/-- `mixNameLe pSet leSet Q p₀ leRaw` belongs to `M`. -/
theorem IsZFModel.mixNameLe_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet Q p₀ leRaw : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hp₀M : p₀ ∈ M) (hleRawM : leRaw ∈ M) :
    mixNameLe pSet leSet Q p₀ leRaw ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨f, hfM, hFpf, hFdom, hFspec⟩ :=
    hM.exists_checkName_func hrud.empty_mem (hrud.prod_mem hQM hQM)
  have hBaseM : (ZFSet.pfaRn f).prod pSet ∈ M := hrud.prod_mem (hM.zfRan_mem hfM) hpM
  let P : ZFSet.{u} → Prop := fun w ↦
    ∃ c p : M, w = ZFSet.pair c.val p.val ∧
      ((ZFSet.pair p.val p₀ ∈ leSet ∧ ForcesMem pSet leSet p.val c.val leRaw) ∨
       ¬ IsModelCompat pSet leSet p.val p₀)
  have hDef : ModelDef M 1 fun xs ↦ P (xs 0).val := by
    have hU : UniformDef IsZFModel.{u} 5 fun C xs ↦
        ∃ c p : C, (xs 0).val = ZFSet.pair c.val p.val ∧
          ((ZFSet.pair p.val (xs 3).val ∈ (xs 2).val ∧
            ForcesMem (xs 1).val (xs 2).val p.val c.val (xs 4).val) ∨
           ¬ IsModelCompat (xs 1).val (xs 2).val p.val (xs 3).val) :=
      UniformDef.ex <| UniformDef.ex <|
        ((uDef_isPair.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 0, 2]).and <|
        (((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![0, 5, 4]).and
          (uDef_forcesMem.relabel ![3, 4, 0, 1, 6])).or
          ((uDef_isModelCompat.mono fun _ h ↦ h.isTransitiveClass).relabel ![3, 4, 0, 5]).not
    refine ModelDef.congr (fun xs ↦ ?_)
      ((((hU.toModelDef hM).relabel ![4, 0, 1, 2, 3]).fix ⟨pSet, hpM⟩
        |>.fix ⟨leSet, hleM⟩ |>.fix ⟨p₀, hp₀M⟩ |>.fix ⟨leRaw, hleRawM⟩))
    simp only [P, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hSep := hDef.sep_mem htr hM.satisfiesComprehension hBaseM
  convert hSep using 1
  ext w
  rw [mem_mixNameLe_iff, ZFSet.mem_sep]
  constructor
  · rintro ⟨a, ha, b, hb, p, hp, rfl, hcond⟩
    have hc : ZFSet.checkName ∅ (ZFSet.pair a b) ∈ ZFSet.pfaRn f :=
      ZFSet.pfa_mem_ran_i.mpr ⟨ZFSet.pair a b, hFspec _ (ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)⟩
    have hwB : ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair a b)) p ∈ (ZFSet.pfaRn f).prod pSet :=
      ZFSet.pair_mem_prod.mpr ⟨hc, hp⟩
    refine ⟨hwB, ⟨ZFSet.checkName ∅ (ZFSet.pair a b), htr.mem_of_mem (hM.zfRan_mem hfM) hc⟩,
      ⟨p, htr.mem_of_mem hpM hp⟩, rfl, hcond⟩
  · rintro ⟨hwB, c, p, rfl, hcond⟩
    obtain ⟨hcR, hpP⟩ := ZFSet.pair_mem_prod.mp hwB
    obtain ⟨z, hzc⟩ := ZFSet.pfa_mem_ran_i.mp hcR
    have hz := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨c.val, hzc⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
    have hcEq : c.val = ZFSet.checkName ∅ (ZFSet.pair a b) := hFpf.2 _ c.val _ hzc (hFspec _ hz)
    exact ⟨a, ha, b, hb, p.val, hpP, by rw [hcEq], hcEq ▸ hcond⟩

/-- `mixNameLe` produces a globally valid `IsNamePoset` that agrees with `leRaw` below `p₀` and is
indiscrete (`Q × Q`) on conditions incompatible with `p₀`. -/
theorem isNamePoset_mixNameLe {pSet leSet Q p₀ leRaw : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (hp₀ : p₀ ∈ pSet) (heQ : (∅ : ZFSet.{u}) ∈ Q)
    (hrefl : ∀ a ∈ Q, ForcesMem pSet leSet p₀ (ZFSet.checkName ∅ (ZFSet.pair a a)) leRaw)
    (htop : ∀ a ∈ Q, ForcesMem pSet leSet p₀ (ZFSet.checkName ∅ (ZFSet.pair a ∅)) leRaw)
    (htrans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, ∀ p ∈ pSet, ZFSet.pair p p₀ ∈ leSet →
      ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) leRaw →
      ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair b d)) leRaw →
      ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a d)) leRaw) :
    IsNamePoset pSet leSet Q (mixNameLe pSet leSet Q p₀ leRaw) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet, ZFSet.pair p p₀ ∈ leSet →
        (ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b))
          (mixNameLe pSet leSet Q p₀ leRaw) ↔
         ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) leRaw)) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet, ¬ IsModelCompat pSet leSet p p₀ →
        ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b))
          (mixNameLe pSet leSet Q p₀ leRaw)) := by
  let mix := mixNameLe pSet leSet Q p₀ leRaw
  have hIncompat : ∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet, ¬ IsModelCompat pSet leSet p p₀ →
      ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) mix :=
    fun a ha b hb p hp hinc ↦
      forcesMem_of_pair_mem hP hp hp (hP.2.2.1 p hp)
        (mem_mixNameLe_iff.mpr ⟨a, ha, b, hb, p, hp, rfl, .inr hinc⟩)
  have hBelow : ∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet, ZFSet.pair p p₀ ∈ leSet →
      (ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) mix ↔
       ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b)) leRaw) := by
    intro a ha b hb p hp hpp₀
    constructor
    · intro hfm
      refine forcesMem_of_dense hP hp fun q hq hqp ↦ ?_
      obtain ⟨r, hr, hrq, π', s', hπ's', _, hrs', hEq⟩ := forcesMem_iff.mp hfm |>.2 q hq hqp
      obtain ⟨a', _, b', _, s'', hs'', hEqP, hcond⟩ := mem_mixNameLe_iff.mp hπ's'
      obtain ⟨hπ', hs'⟩ := ZFSet.pair_injective hEqP
      rw [hπ'] at hEq; rw [hs'] at hrs'
      have hrp₀ : ZFSet.pair r p₀ ∈ leSet :=
        hP.2.2.2.1 r hr q hq p₀ hp₀ hrq (hP.2.2.2.1 q hq p hp p₀ hp₀ hqp hpp₀)
      have hcomp : IsModelCompat pSet leSet s'' p₀ := ⟨hs'', hp₀, r, hr, hrs', hrp₀⟩
      rcases hcond with ⟨_, hraw⟩ | hinc
      · have hEqab : ZFSet.pair a b = ZFSet.pair a' b' :=
          (forcesEq_checkName_iff hP hr).mp hEq
        exact ⟨r, hr, hrq, hEqab ▸ ForcesMem.mono hP hr hrs' hraw⟩
      · exact (hinc hcomp).elim
    · intro hraw
      exact forcesMem_of_pair_mem hP hp hp (hP.2.2.1 p hp)
        (mem_mixNameLe_iff.mpr ⟨a, ha, b, hb, p, hp, rfl, .inl ⟨hpp₀, hraw⟩⟩)
  refine ⟨⟨heQ, fun z hz ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_,
      fun a ha b hb d hd p hp h1 h2 ↦ ?_⟩, hBelow, hIncompat⟩
  · obtain ⟨a, ha, b, hb, p, hp, rfl, _⟩ := mem_mixNameLe_iff.mp hz
    exact ⟨a, ha, b, hb, p, hp, rfl⟩
  · refine forcesMem_of_dense hP hP.1 fun q hq _ ↦ ?_
    by_cases hcomp : IsModelCompat pSet leSet q p₀
    · obtain ⟨_, _, r, hr, hrq, hrp₀⟩ := hcomp
      exact ⟨r, hr, hrq, (hBelow a ha a ha r hr hrp₀).mpr (ForcesMem.mono hP hr hrp₀ (hrefl a ha))⟩
    · exact ⟨q, hq, hP.2.2.1 q hq, hIncompat a ha a ha q hq hcomp⟩
  · refine forcesMem_of_dense hP hP.1 fun q hq _ ↦ ?_
    by_cases hcomp : IsModelCompat pSet leSet q p₀
    · obtain ⟨_, _, r, hr, hrq, hrp₀⟩ := hcomp
      exact ⟨r, hr, hrq, (hBelow a ha ∅ heQ r hr hrp₀).mpr (ForcesMem.mono hP hr hrp₀ (htop a ha))⟩
    · exact ⟨q, hq, hP.2.2.1 q hq, hIncompat a ha ∅ heQ q hq hcomp⟩
  · refine forcesMem_of_dense hP hp fun q hq hqp ↦ ?_
    by_cases hcomp : IsModelCompat pSet leSet q p₀
    · obtain ⟨_, _, r, hr, hrq, hrp₀⟩ := hcomp
      have hrp : ZFSet.pair r p ∈ leSet := hP.2.2.2.1 r hr q hq p hp hrq hqp
      exact ⟨r, hr, hrq, (hBelow a ha d hd r hr hrp₀).mpr <|
        htrans a ha b hb d hd r hr hrp₀
          ((hBelow a ha b hb r hr hrp₀).mp (ForcesMem.mono hP hr hrp h1))
          ((hBelow b hb d hd r hr hrp₀).mp (ForcesMem.mono hP hr hrp h2))⟩
    · exact ⟨q, hq, hP.2.2.1 q hq, hIncompat a ha d hd q hq hcomp⟩

end NamePoset

end ZFClass
