module

public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Basic
public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Stage

import PaperLib.SetTheory.IteratedProperForcing.IterationLemma

/-!
# Shelah's Fundamental Countable-Support Iteration Theorem

This module deduces Shelah's Fundamental Countable-Support Iteration Theorem over any well-ordered
index type `(α, <)` (`[LinearOrder α] [WellFoundedLT α]`, with no endpoint assumptions on `α`) by
adjoining synthetic bottom and top stages around `α` and invoking
`Forcing.CountableSupportIter.isProper_initialLt_top`: whenever
`I : Forcing.CountableSupportIter α Q`
satisfies stagewise antichain mixing and every stage `a : α` is proper over `I.InitialLt a`, every
open initial segment `I.InitialLt b` (`P_{< b}`), every closed initial segment `I.InitialLe b`
(`P_{≤ b}`), and the full countable-support iteration `Forcing.CountableSupportPoset I` (`CS(I)`)
are proper forcing preorders, hence preserve all stationary subsets of `[X]^{≤ω}` and do not
collapse `ℵ₁`.

## Main declarations

- `Forcing.CountableSupportIter.isProper_poset`: Shelah's Fundamental Countable-Support Iteration
  Theorem (`IsProper (CountableSupportPoset I)`).
- `Forcing.CountableSupportIter.isProper_initialLt`,
  `Forcing.CountableSupportIter.isProper_initialLe`: properness of every open (`P_{< b}`) and
  closed (`P_{≤ b}`) initial segment of a proper countable-support iteration.
- `Forcing.CountableSupportIter.preserves_stationary`: stationary preservation on `[X]^{≤ω}` for
  countable-support proper iterations.
- `Forcing.CountableSupportIter.exists_not_rel_of_uncountable`: non-collapse of `ℵ₁` for
  countable-support proper iterations.
- `Forcing.CountableSupportIter.isProperStage_of_countable`: countable-carrier stage properness
  criterion.
- `Forcing.nontrivial_isProper_and_not_isProper_countableSupportPoset`: `[Nontrivial]` positive and
  negative witnesses.
-/

@[expose] public section

open Function

universe u v w

namespace Forcing

section AdjoinBotTop

private abbrev embedBotTop {α : Type u} (a : α) : WithBot (WithTop α) :=
  ((a : WithTop α) : WithBot (WithTop α))

private abbrev BotTopFiber {α : Type u} (Q : α → Type v) : WithBot (WithTop α) → Type v
  | none => PUnit.{v + 1}
  | some none => PUnit.{v + 1}
  | some (some a) => Q a

private instance instTopBotTopFiber {α : Type u} {Q : α → Type v} [∀ a, Top (Q a)]
    (x : WithBot (WithTop α)) : Top (BotTopFiber Q x) :=
  match x with
  | none => ⟨PUnit.unit⟩
  | some none => ⟨PUnit.unit⟩
  | some (some a) => ‹∀ a, Top (Q a)› a

private noncomputable def pullInitialSeg {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (a : α) (r : InitialSegCond (BotTopFiber Q) (embedBotTop a)) :
    InitialSegCond Q a :=
  ⟨⟨fun c ↦ r.val (embedBotTop c),
      (r.val.countable_support'.preimage
        (WithBot.coe_injective.comp WithTop.coe_injective)).mono fun _ h ↦ h⟩,
    fun c hac ↦ r.property (embedBotTop c) ((WithBot.coe_le_coe.trans WithTop.coe_le_coe).mpr hac)⟩

private noncomputable def liftBotTopIter {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (I : CountableSupportIter α Q) :
    CountableSupportIter (WithBot (WithTop α)) (BotTopFiber Q) where
  stagePreorder x r := match x, r with
    | none, _ => inferInstanceAs (Preorder PUnit)
    | some none, _ => inferInstanceAs (Preorder PUnit)
    | some (some a), r => I.stagePreorder a (pullInitialSeg a r)
  stage_le_top x r y := match x, r, y with
    | none, _, _ => le_rfl
    | some none, _, _ => le_rfl
    | some (some a), r, y => I.stage_le_top a (pullInitialSeg a r) y
  stage_le_mono {x r' r} hr {y₁ y₂} hy := match x, r', r, hr, y₁, y₂, hy with
    | none, _, _, _, _, _, _ => le_rfl
    | some none, _, _, _, _, _, _ => le_rfl
    | some (some a), r', r, hr, _, _, hy =>
      I.stage_le_mono (fun b hba ↦ by
        have hrb := hr (embedBotTop b) ((WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).mpr hba)
        have hseg : pullInitialSeg b (r'.val.truncSeg (embedBotTop b)) =
            (pullInitialSeg a r').val.truncSeg b := by
          refine Subtype.ext (CountableSupportCond.ext fun c ↦ ?_)
          rw [CountableSupportCond.coe_truncSeg]
          change (r'.val.trunc (embedBotTop b)) (embedBotTop c) =
            ((pullInitialSeg a r').val.trunc b) c
          by_cases hcb : c < b
          · rw [CountableSupportCond.trunc_apply_of_lt
                ((WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).mpr hcb),
              CountableSupportCond.trunc_apply_of_lt hcb]
            rfl
          · have hbc : b ≤ c := le_of_not_gt hcb
            rw [CountableSupportCond.trunc_apply_of_ge
                ((WithBot.coe_le_coe.trans WithTop.coe_le_coe).mpr hbc),
              CountableSupportCond.trunc_apply_of_ge hbc]
        exact hseg ▸ hrb) hy

private noncomputable def pushBotTopPoset {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (I : CountableSupportIter α Q) (p : CountableSupportPoset I) :
    CountableSupportPoset (liftBotTopIter I) where
  toCond :=
    { toFun := fun
        | none => PUnit.unit
        | some none => PUnit.unit
        | some (some a) => p a
      countable_support' := (p.toCond.countable_support'.image embedBotTop).mono fun x hx ↦ by
        rcases x with _ | (_ | a)
        · exact False.elim (hx rfl)
        · exact False.elim (hx rfl)
        · exact ⟨a, hx, rfl⟩ }

private noncomputable def pullBotTopPoset {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (I : CountableSupportIter α Q)
    (q : CountableSupportPoset (liftBotTopIter I)) : CountableSupportPoset I where
  toCond :=
    { toFun := fun a ↦ q (embedBotTop a)
      countable_support' :=
        (q.toCond.countable_support'.preimage
          (WithBot.coe_injective.comp WithTop.coe_injective)).mono fun _ h ↦ h }

private lemma pullInitialSeg_truncSeg {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
    (I : CountableSupportIter α Q) (q : CountableSupportPoset (liftBotTopIter I)) (a : α) :
    pullInitialSeg a (q.toCond.truncSeg (embedBotTop a)) =
      (pullBotTopPoset I q).toCond.truncSeg a := by
  refine Subtype.ext (CountableSupportCond.ext fun c ↦ ?_)
  rw [CountableSupportCond.coe_truncSeg]
  change (q.toCond.trunc (embedBotTop a)) (embedBotTop c) = ((pullBotTopPoset I q).toCond.trunc a) c
  by_cases hca : c < a
  · rw [CountableSupportCond.trunc_apply_of_lt
        ((WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).mpr hca),
      CountableSupportCond.trunc_apply_of_lt hca]
    rfl
  · have hac : a ≤ c := le_of_not_gt hca
    rw [CountableSupportCond.trunc_apply_of_ge
        ((WithBot.coe_le_coe.trans WithTop.coe_le_coe).mpr hac),
      CountableSupportCond.trunc_apply_of_ge hac]

private noncomputable def posetIsoLiftInitialLtTop {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (I : CountableSupportIter α Q) :
    CountableSupportPoset I ≃o (liftBotTopIter I).InitialLt ⊤ where
  toFun p := ⟨pushBotTopPoset I p, fun c hc ↦ by
    rcases top_unique hc with rfl
    rfl⟩
  invFun q := pullBotTopPoset I q.val
  left_inv _ := CountableSupportPoset.ext fun _ ↦ rfl
  right_inv q := Subtype.ext (CountableSupportPoset.ext fun x ↦ by
    rcases x with _ | (_ | _)
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · rfl)
  map_rel_iff' {p₁ p₂} := by
    refine ⟨fun h a ↦ ?_, fun h ↦ Subtype.mk_le_mk.mpr fun x ↦ ?_⟩
    · have ha := Subtype.coe_le_coe.mpr h (embedBotTop a)
      change I.StageLe a
        (pullInitialSeg a ((pushBotTopPoset I p₁).toCond.truncSeg (embedBotTop a)))
        (p₁ a) (p₂ a) at ha
      rwa [pullInitialSeg_truncSeg] at ha
    · rcases x with _ | (_ | a)
      · exact le_rfl
      · exact le_rfl
      · change I.StageLe a
          (pullInitialSeg a ((pushBotTopPoset I p₁).toCond.truncSeg (embedBotTop a)))
          (p₁ a) (p₂ a)
        rw [pullInitialSeg_truncSeg]; exact h a

private noncomputable def initialLtIsoLift {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (I : CountableSupportIter α Q) (a : α) :
    I.InitialLt a ≃o (liftBotTopIter I).InitialLt (embedBotTop a) where
  toFun u := ⟨pushBotTopPoset I u.val, fun c hc ↦ by
    rcases c with _ | (_ | b)
    · exact False.elim (WithBot.not_coe_le_bot (a : WithTop α) hc)
    · rfl
    · exact u.property b ((WithBot.coe_le_coe.trans WithTop.coe_le_coe).mp hc)⟩
  invFun v := ⟨pullBotTopPoset I v.val, fun b hb ↦
    v.property (embedBotTop b) ((WithBot.coe_le_coe.trans WithTop.coe_le_coe).mpr hb)⟩
  left_inv _ := Subtype.ext (CountableSupportPoset.ext fun _ ↦ rfl)
  right_inv v := Subtype.ext (CountableSupportPoset.ext fun x ↦ by
    rcases x with _ | (_ | _)
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · rfl)
  map_rel_iff' {u₁ u₂} := (posetIsoLiftInitialLtTop I).map_rel_iff' (a := u₁.val) (b := u₂.val)

private noncomputable def initialLeIsoLift {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (I : CountableSupportIter α Q) (a : α) :
    I.InitialLe a ≃o (liftBotTopIter I).InitialLe (embedBotTop a) where
  toFun u := ⟨pushBotTopPoset I u.val, fun c hc ↦ by
    rcases c with _ | (_ | b)
    · exact False.elim (not_lt_bot hc)
    · rfl
    · exact u.property b ((WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).mp hc)⟩
  invFun v := ⟨pullBotTopPoset I v.val, fun b hb ↦
    v.property (embedBotTop b) ((WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).mpr hb)⟩
  left_inv _ := Subtype.ext (CountableSupportPoset.ext fun _ ↦ rfl)
  right_inv v := Subtype.ext (CountableSupportPoset.ext fun x ↦ by
    rcases x with _ | (_ | _)
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · rfl)
  map_rel_iff' {u₁ u₂} := (posetIsoLiftInitialLtTop I).map_rel_iff' (a := u₁.val) (b := u₂.val)

private lemma stageLeLt_lift_coe {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
    (I : CountableSupportIter α Q) (a : α) (r : (liftBotTopIter I).InitialLt (embedBotTop a))
    (y x : Q a) :
    (liftBotTopIter I).StageLeLt (embedBotTop a) r y x ↔
      I.StageLeLt a ((initialLtIsoLift I a).symm r) y x := Iff.rfl

private lemma hasStageAntichainMixing_liftBotTopIter {α : Type u} [LinearOrder α]
    {Q : α → Type v} [∀ a, Top (Q a)] {I : CountableSupportIter α Q}
    (hmix : I.HasStageAntichainMixing) : (liftBotTopIter I).HasStageAntichainMixing := by
  intro x
  cases x with
  | bot => intro _ _ _ _ _; exact ⟨PUnit.unit, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  | coe x =>
    cases x with
    | top => intro _ _ _ _ _; exact ⟨PUnit.unit, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
    | coe a =>
      intro x A hanti y hy
      let e := initialLtIsoLift I a
      let A₀ : Set (I.InitialLt a) := e ⁻¹' A
      have hanti₀ : IsAntichain Compat A₀ := by
        rw [isAntichain_compat_iff]
        intro u₁ hu₁ u₂ hu₂ hne ⟨z, hz₁, hz₂⟩
        exact isAntichain_compat_iff.mp hanti hu₁ hu₂ (fun h ↦ hne (e.injective h))
          (compat_iff.mpr ⟨e z, e.monotone hz₁, e.monotone hz₂⟩)
      obtain ⟨yTilde, hy_le, hy_eq⟩ :=
          hmix a x A₀ hanti₀ (fun u ↦ y ⟨e u.val, u.property⟩) fun u ↦ by
        have h := (stageLeLt_lift_coe I a (e u.val) (y ⟨e u.val, u.property⟩) x).mp
            (hy ⟨e u.val, u.property⟩)
        rwa [e.symm_apply_apply] at h
      refine ⟨yTilde, fun r ↦ hy_le (e.symm r), fun v ↦ ?_⟩
      have hv₀ : e.symm v.val ∈ A₀ := by
        change e (e.symm v.val) ∈ A; rw [e.apply_symm_apply]; exact v.property
      have h := hy_eq ⟨e.symm v.val, hv₀⟩
      have hev : (⟨e (e.symm v.val), hv₀⟩ : A) = v := Subtype.ext (e.apply_symm_apply v.val)
      rw [hev] at h
      exact h

private def pullDenseOpen {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] (e : P₁ ≃o P₂)
    (E : DenseOpenSet P₂) : DenseOpenSet P₁ :=
  ⟨e ⁻¹' E.val,
    isDense_iff.mpr fun p ↦ by
      obtain ⟨q, hq, hqE⟩ := isDense_iff.mp E.property.1 (e p)
      exact ⟨e.symm q, (e.map_rel_iff'.mp ((e.apply_symm_apply q).le.trans hq)),
        by change e (e.symm q) ∈ E.val; rwa [e.apply_symm_apply]⟩,
    fun _ _ hle hmem ↦ E.property.2 (e.monotone hle) hmem⟩

private lemma isProperStage_liftBotTopIter {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] {I : CountableSupportIter α Q} (hprop : ∀ a : α, I.IsProperStage a) :
    ∀ x : WithBot (WithTop α), x < ⊤ → (liftBotTopIter I).IsProperStage x := by
  intro x hx
  cases x with
  | bot =>
    intro _
    refine ⟨⟨fun _ _ _ ↦ Set.CountableSubset.singleton PUnit.unit⟩, fun E ↦
      ⟨PUnit.unit, le_rfl, fun k t _ ↦ ?_⟩⟩
    obtain ⟨t', ht't, ht'E⟩ := isDense_iff.mp (E k).property.1 t
    refine ⟨t', ht't, PUnit.unit,
      Set.mem_iUnion₂.mpr ⟨k, le_rfl, Set.CountableSubset.mem_singleton_iff.mpr rfl⟩,
      le_rfl, ?_⟩
    have hupd_eq : (liftBotTopIter I).upd (a := (⊥ : WithBot (WithTop α)))
        (t'.val.truncLt ⊥) PUnit.unit = t' := by
      have h := (liftBotTopIter I).upd_truncLt_self t'
      rwa [Subsingleton.elim (t'.val ⊥) PUnit.unit] at h
    rwa [hupd_eq]
  | coe x =>
    cases x with
    | top => exact False.elim (lt_irrefl (⊤ : WithBot (WithTop α)) hx)
    | coe a =>
      intro x₀
      obtain ⟨σ, hσ⟩ := hprop a x₀
      let eLe := initialLeIsoLift I a
      let eLt := initialLtIsoLift I a
      have htrunc_comm : ∀ t : (liftBotTopIter I).InitialLe (embedBotTop a),
          eLt.symm (t.val.truncLt (embedBotTop a)) = (eLe.symm t).val.truncLt a := fun t ↦ by
        refine Subtype.ext (CountableSupportPoset.ext fun c ↦ ?_)
        by_cases hca : c < a
        · change (t.val.trunc (embedBotTop a)) (embedBotTop c) = ((eLe.symm t).val.trunc a) c
          rw [CountableSupportPoset.trunc_apply_of_lt
                ((WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).mpr hca),
            CountableSupportPoset.trunc_apply_of_lt hca]
          rfl
        · have hac : a ≤ c := le_of_not_gt hca
          change (t.val.trunc (embedBotTop a)) (embedBotTop c) = ((eLe.symm t).val.trunc a) c
          rw [CountableSupportPoset.trunc_apply_of_ge
                ((WithBot.coe_le_coe.trans WithTop.coe_le_coe).mpr hac),
            CountableSupportPoset.trunc_apply_of_ge hac]
      have hupd_comm : ∀ (r : I.InitialLt a) (b : Q a),
          eLe (I.upd r b) = (liftBotTopIter I).upd (a := embedBotTop a) (eLt r) b := fun r b ↦ by
        refine Subtype.ext (CountableSupportPoset.ext fun x ↦ ?_)
        rcases x with _ | (_ | c)
        · exact Subsingleton.elim _ _
        · exact Subsingleton.elim _ _
        · rcases lt_trichotomy c a with hca | rfl | hac
          · change (I.upd r b).val c =
              ((liftBotTopIter I).upd (a := embedBotTop a) (eLt r) b).val (embedBotTop c)
            rw [I.upd_apply_of_lt hca,
              (liftBotTopIter I).upd_apply_of_lt
                ((WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).mpr hca)]
            rfl
          · change (I.upd r b).val c =
              ((liftBotTopIter I).upd (a := embedBotTop c) (eLt r) b).val (embedBotTop c)
            rw [I.upd_apply_self, (liftBotTopIter I).upd_apply_self]
          · change (I.upd r b).val c =
              ((liftBotTopIter I).upd (a := embedBotTop a) (eLt r) b).val (embedBotTop c)
            rw [I.upd_apply_of_gt hac,
              (liftBotTopIter I).upd_apply_of_gt
                ((WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).mpr hac)]
      refine ⟨⟨fun n hist k ↦ σ.move n (fun j ↦ pullDenseOpen eLe (hist j)) k⟩, fun E ↦ ?_⟩
      obtain ⟨yStar, hyStar_top, hyStar_win⟩ := hσ (fun m ↦ pullDenseOpen eLe (E m))
      have hyStar_top' : (liftBotTopIter I).StageLeLt (embedBotTop a) ⊤ yStar x₀ :=
        (stageLeLt_lift_coe I a ⊤ yStar x₀).mpr (I.stageLeLt_mono le_top hyStar_top)
      refine ⟨yStar, hyStar_top', fun k t ht ↦ ?_⟩
      have ht₀ : I.StageLeLt a ((eLe.symm t).val.truncLt a) ((eLe.symm t).val a) yStar := by
        have h :=
          (stageLeLt_lift_coe I a (t.val.truncLt (embedBotTop a)) (t.val
              (embedBotTop a)) yStar).mp ht
        rwa [show (initialLtIsoLift I a).symm (t.val.truncLt (embedBotTop a)) =
            (eLe.symm t).val.truncLt a from htrunc_comm t] at h
      obtain ⟨t₀', ht₀'t, b, hbU, ht₀'_b, hupd_Ek⟩ := hyStar_win k (eLe.symm t) ht₀
      refine ⟨eLe t₀', (eLe.monotone ht₀'t).trans_eq (eLe.apply_symm_apply t), b, hbU, ?_, ?_⟩
      · refine (stageLeLt_lift_coe I a ((eLe t₀').val.truncLt (embedBotTop a))
          ((eLe t₀').val (embedBotTop a)) b).mpr ?_
        rw [show (initialLtIsoLift I a).symm ((eLe t₀').val.truncLt (embedBotTop a)) =
          (eLe.symm (eLe t₀')).val.truncLt a from htrunc_comm (eLe t₀'), eLe.symm_apply_apply]
        exact ht₀'_b
      · have htr : (eLe t₀').val.truncLt (embedBotTop a) = eLt (t₀'.val.truncLt a) := by
          apply eLt.symm.injective
          rw [htrunc_comm, eLe.symm_apply_apply, eLt.symm_apply_apply]
        change (liftBotTopIter I).upd (a :=
            embedBotTop a) ((eLe t₀').val.truncLt (embedBotTop a)) b ∈
          (E k).val
        rw [htr, ← hupd_comm]
        exact hupd_Ek

namespace CountableSupportIter

section MainTheorem

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

/-- **Shelah's Fundamental Countable-Support Iteration Theorem**: if `I` satisfies stagewise
antichain mixing and every stage `a : α` is proper over `I.InitialLt a`, then the full
countable-support iteration `CountableSupportPoset I` is proper. -/
theorem isProper_poset (hmix : I.HasStageAntichainMixing) (hprop : ∀ a : α, I.IsProperStage a) :
    IsProper (CountableSupportPoset I) :=
  (isDenseEmbedding_of_orderIso (posetIsoLiftInitialLtTop I)).isProper_iff.mpr
    ((liftBotTopIter I).isProper_initialLt_top
      (hasStageAntichainMixing_liftBotTopIter hmix) (isProperStage_liftBotTopIter hprop))

/-- Every open initial segment `I.InitialLt b` (`P_{< b}`) of a proper countable-support iteration
is proper. -/
theorem isProper_initialLt (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ a : α, I.IsProperStage a) (b : α) : IsProper (I.InitialLt b) :=
  have := I.isProper_poset hmix hprop
  (I.isCompleteEmbedding_inlLt b).isProper

/-- Every closed initial segment `I.InitialLe b` (`P_{≤ b}`) of a proper countable-support iteration
is proper. -/
theorem isProper_initialLe (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ a : α, I.IsProperStage a) (b : α) : IsProper (I.InitialLe b) :=
  have := I.isProper_poset hmix hprop
  (I.isCompleteEmbedding_inlLe b).isProper

/-- Every countable-support iteration satisfying stagewise antichain mixing and stage properness
preserves all stationary subsets `𝒮 ⊆ [X]^{≤ω}` (`Set.CountableSubset X`). -/
theorem preserves_stationary (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ a : α, I.IsProperStage a) (X : Type w) (𝒮 : Set (Set.CountableSubset X))
    (h𝒮 : Set.CountableSubset.IsStationary 𝒮)
    (Φ : (X → RegularOpenAlgebra (CountableSupportPoset I)) →
      RegularOpenAlgebra (CountableSupportPoset I))
    (hΦ : IsBooleanClub Φ) (p : CountableSupportPoset I) :
    ∃ q ≤ p, ∃ a ∈ 𝒮,
      toRegularOpen q ≤ Φ (bvCheckSet (RegularOpenAlgebra (CountableSupportPoset I)) (a : Set X)) :=
  have := I.isProper_poset hmix hprop
  IsProper.preserves_stationary_univ X 𝒮 h𝒮 Φ hΦ p

/-- Every countable-support iteration satisfying stagewise antichain mixing and stage properness
does not collapse `ℵ₁` (no single-valued densely deciding relation forces a surjection from `ℕ`
onto an uncountable type `X`). -/
theorem exists_not_rel_of_uncountable (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ a : α, I.IsProperStage a) {X : Type w} [Uncountable X]
    (R : CountableSupportPoset I → ℕ → X → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : CountableSupportPoset I⦄ ⦃n : ℕ⦄ ⦃x₁ x₂ : X⦄,
      R p₁ n x₁ → R p₂ n x₂ → x₁ ≠ x₂ → ¬ Compat p₁ p₂)
    (hdense : ∀ (n : ℕ) (p : CountableSupportPoset I), ∃ q ≤ p, ∃ x : X, R q n x)
    (p : CountableSupportPoset I) :
    ∃ q ≤ p, ∃ xStar : X, ∀ (r : CountableSupportPoset I), r ≤ q → ∀ (n : ℕ), ¬ R r n xStar :=
  have := I.isProper_poset hmix hprop
  IsProper.exists_not_rel_of_uncountable R hsingle hdense p

end MainTheorem

end CountableSupportIter

end AdjoinBotTop

/-! ### Countable-carrier stage properness and `[Nontrivial]` witnesses -/

namespace CountableSupportIter

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

/-- Countable-carrier stage properness criterion: if `Q a` is countable (`[Countable (Q a)]`),
then stage `a` is proper over `I.InitialLt a` (playing `Set.univ` at every turn). -/
theorem isProperStage_of_countable (a : α) [Countable (Q a)] : I.IsProperStage a := fun x₀ ↦
  ⟨⟨fun _ _ _ ↦ ⟨Set.univ, Set.countable_univ⟩⟩, fun E ↦
    ⟨x₀, I.stageLeLt_refl a ⊤ x₀, fun k t _ ↦ by
      obtain ⟨t', ht't, ht'E⟩ := isDense_iff.mp (E k).property.1 t
      exact ⟨t', ht't, t'.val a, Set.mem_iUnion₂.mpr ⟨k, le_rfl, trivial⟩,
        I.stageLeLt_refl a (t'.val.truncLt a) (t'.val a),
        by rwa [I.upd_truncLt_self t']⟩⟩⟩

end CountableSupportIter

section Witnesses

private abbrev NatZeroOnlyFiber (R : Type) : ℕ → Type
  | 0 => R
  | _ + 1 => PUnit

private instance instTopNatZeroOnlyFiber (R : Type) [Top R] (n : ℕ) :
    Top (NatZeroOnlyFiber R n) :=
  match n with
  | 0 => ‹Top R›
  | _ + 1 => ⟨PUnit.unit⟩

private def natZeroOnlyIter (R : Type) [Preorder R] [OrderTop R] :
    CountableSupportIter ℕ (NatZeroOnlyFiber R) where
  stagePreorder n r := match n, r with
    | 0, _ => inferInstanceAs (Preorder R)
    | _ + 1, _ => inferInstanceAs (Preorder PUnit)
  stage_le_top n r x := match n, r, x with
    | 0, _, _ => le_top
    | _ + 1, _, _ => le_rfl
  stage_le_mono {n r' r} hr {y₁ y₂} hyx := match n, r', r, hr, y₁, y₂, hyx with
    | 0, _, _, _, _, _, hyx => hyx
    | _ + 1, _, _, _, _, _, hyx => hyx

/-- `[Nontrivial]` positive and negative witnesses for `CountableSupportIter.isProper_poset` over
the unbounded index order `ℕ`: there exist countable-support iterations over `ℕ` whose
`CountableSupportPoset`s are `[Nontrivial]` and respectively satisfy and fail `IsProper`. -/
theorem nontrivial_isProper_and_not_isProper_countableSupportPoset :
    (∃ (Q : ℕ → Type) (inst : ∀ n, Top (Q n)) (I : @CountableSupportIter ℕ _ Q inst),
      Nontrivial (CountableSupportPoset I) ∧ IsProper (CountableSupportPoset I)) ∧
    (∃ (Q : ℕ → Type) (inst : ∀ n, Top (Q n)) (J : @CountableSupportIter ℕ _ Q inst),
      Nontrivial (CountableSupportPoset J) ∧ ¬ IsProper (CountableSupportPoset J)) := by
  let I := natZeroOnlyIter BinaryTreeCond
  have hImix : I.HasStageAntichainMixing := by
    rintro (_ | n)
    · exact I.hasStageAntichainMixingAt_of_isBot Nat.zero_le
    · intro _ _ _ _ _; exact ⟨PUnit.unit, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hIprop : ∀ n : ℕ, I.IsProperStage n := by
    rintro (_ | n) <;> exact I.isProperStage_of_countable _
  let mkCondI (t : BinaryTreeCond) : CountableSupportPoset I :=
    ⟨⟨fun n ↦ match n with | 0 => t | _ + 1 => PUnit.unit, Set.to_countable _⟩⟩
  have hInontriv : Nontrivial (CountableSupportPoset I) :=
    ⟨mkCondI ⟨[false]⟩, mkCondI ⟨[true]⟩, fun h ↦ by
      have hf : (⟨[false]⟩ : BinaryTreeCond) = ⟨[true]⟩ :=
        congrArg (fun c : CountableSupportPoset I ↦ c 0) h
      have hl : ([false] : List Bool) = [true] := congrArg BinaryTreeCond.val hf
      cases hl⟩
  let J := natZeroOnlyIter (LevyCollapse (Set ℕ))
  let mkCondJ (p : LevyCollapse (Set ℕ)) : CountableSupportPoset J :=
    ⟨⟨fun n ↦ match n with | 0 => p | _ + 1 => PUnit.unit, Set.to_countable _⟩⟩
  obtain ⟨⟨p₁, p₂, hne⟩, hnotP⟩ := nontrivial_not_isProper_levyCollapse_set_nat
  have hJnontriv : Nontrivial (CountableSupportPoset J) :=
    ⟨mkCondJ p₁, mkCondJ p₂, fun h ↦ hne (congrArg (fun c : CountableSupportPoset J ↦ c 0) h)⟩
  have hJnot : ¬ IsProper (CountableSupportPoset J) := fun hP ↦ by
    let e : LevyCollapse (Set ℕ) ≃o CountableSupportPoset J :=
      { toFun := mkCondJ
        invFun := fun c ↦ c 0
        left_inv := fun _ ↦ rfl
        right_inv := fun c ↦ CountableSupportPoset.ext fun n ↦ by
          cases n <;> [rfl; exact Subsingleton.elim _ _]
        map_rel_iff' := ⟨fun h ↦ h 0, fun h n ↦ by cases n <;> [exact h; exact le_rfl]⟩ }
    exact hnotP ((isDenseEmbedding_of_orderIso e).isProper_iff.mpr hP)
  exact ⟨⟨NatZeroOnlyFiber BinaryTreeCond, inferInstance, I, hInontriv,
      I.isProper_poset hImix hIprop⟩,
    ⟨NatZeroOnlyFiber (LevyCollapse (Set ℕ)), inferInstance, J, hJnontriv, hJnot⟩⟩

end Witnesses

end Forcing
