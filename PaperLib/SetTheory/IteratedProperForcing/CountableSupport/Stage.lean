module

public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Basic

/-!
# Countable-Support Initial-Segment Posets, Complete Embeddings, and Stage Properness

This module develops the initial-segment forcing posets, complete embeddings, coordinate updates,
stagewise antichain mixing, Player II stage-properness strategies, and dense-open decision and
projection sets for countable-support transfinite iterations `Forcing.CountableSupportIter α Q`
and `Forcing.CountableSupportPoset I`.

## Main declarations

- `Forcing.CountableSupportIter.InitialLt`, `Forcing.CountableSupportIter.InitialLe`,
  `Forcing.CountableSupportIter.instOrderTopInitialLt`,
  `Forcing.CountableSupportIter.instOrderTopInitialLe`,
  `Forcing.CountableSupportIter.InitialLt.toInitialSegCond`,
  `Forcing.CountableSupportIter.StageLeLt`, `Forcing.CountableSupportIter.stageLeLt_mono`: open
  and closed initial-segment posets `P_{< b}` and `P_{≤ b}` and stagewise order over `P_{< a}`.
- `Forcing.CountableSupportPoset.truncLt`, `Forcing.CountableSupportPoset.truncLeSeg`,
  `Forcing.CountableSupportPoset.truncLt_mono`, `Forcing.CountableSupportPoset.truncLeSeg_mono`,
  `Forcing.CountableSupportPoset.splice_mono_left`,
  `Forcing.CountableSupportPoset.splice_mono_right_of_le`,
  `Forcing.CountableSupportPoset.splice_le_splice_of_le_left`,
  `Forcing.CountableSupportPoset.le_splice_of_le_splice`: bundled initial-segment truncations and
  splicing monotonicity lemmas.
- `Forcing.CountableSupportIter.spliceLt`, `Forcing.CountableSupportIter.spliceLe`,
  `Forcing.CountableSupportIter.inlLt`, `Forcing.CountableSupportIter.isReduct_inlLt_truncLt`,
  `Forcing.CountableSupportIter.isCompleteEmbedding_inlLt`,
  `Forcing.CountableSupportIter.inlLtOfLe`,
  `Forcing.CountableSupportIter.isCompleteEmbedding_inlLtOfLe`,
  `Forcing.CountableSupportIter.inlLe`, `Forcing.CountableSupportIter.isReduct_inlLe_truncLeSeg`,
  `Forcing.CountableSupportIter.isCompleteEmbedding_inlLe`,
  `Forcing.CountableSupportIter.upd`, `Forcing.CountableSupportIter.upd_le_upd`,
  `Forcing.CountableSupportIter.upd_mono_left`: complete initial-segment embeddings and coordinate
  updates.
- `Forcing.CountableSupportIter.HasStageAntichainMixingAt`,
  `Forcing.CountableSupportIter.HasStageAntichainMixing`,
  `Forcing.CountableSupportIter.hasStageAntichainMixingAt_of_isBot`,
  `Forcing.CountableSupportIter.StageProperStrategy`,
  `Forcing.CountableSupportIter.StageProperStrategy.IsWinningFrom`,
  `Forcing.CountableSupportIter.IsProperStage`: stagewise antichain mixing and stage properness.
- `Forcing.CountableSupportIter.updDecisionDenseOpen`,
  `Forcing.CountableSupportIter.projDenseLe`, `Forcing.CountableSupportIter.sliceDenseLt`:
  dense-open decision and projection sets along countable-support stages.
- `Forcing.nontrivial_countableSupportPoset_constIter_nat_binaryTreeCond`,
  `Forcing.hasStageAntichainMixingAt_zero_and_not_one_constIter_nat_binaryTreeCond`: `[Nontrivial]`
  positive and negative witnesses.
-/

@[expose] public section

open Function

universe u v

namespace Forcing

namespace CountableSupportIter

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

/-- Open initial-segment forcing poset `P_{< b} = {p ∈ CS(I) // ∀ c, b ≤ c → p c = ⊤}`. -/
abbrev InitialLt (b : α) : Type (max u v) :=
  {p : CountableSupportPoset I // ∀ c, b ≤ c → p c = ⊤}

/-- Closed initial-segment forcing poset `P_{≤ b} = {p ∈ CS(I) // ∀ c, b < c → p c = ⊤}`. -/
abbrev InitialLe (b : α) : Type (max u v) :=
  {p : CountableSupportPoset I // ∀ c, b < c → p c = ⊤}

/-- Greatest element `⊤` of `I.InitialLt b`. -/
instance instOrderTopInitialLt (b : α) : OrderTop (I.InitialLt b) where
  top := ⟨⊤, fun _ _ ↦ rfl⟩
  le_top _ := Subtype.mk_le_mk.mpr le_top

/-- Greatest element `⊤` of `I.InitialLe b`. -/
instance instOrderTopInitialLe (b : α) : OrderTop (I.InitialLe b) where
  top := ⟨⊤, fun _ _ ↦ rfl⟩
  le_top _ := Subtype.mk_le_mk.mpr le_top

@[simp]
theorem coe_top_initialLt (b : α) : ((⊤ : I.InitialLt b).val : CountableSupportPoset I) = ⊤ := rfl

@[simp]
theorem coe_top_initialLe (b : α) : ((⊤ : I.InitialLe b).val : CountableSupportPoset I) = ⊤ := rfl

/-- Underlying `InitialSegCond Q a` of `r : I.InitialLt a`. -/
def InitialLt.toInitialSegCond {I : CountableSupportIter α Q} {a : α} (r : I.InitialLt a) :
    InitialSegCond Q a := ⟨r.val.toCond, r.property⟩

theorem InitialLt.toInitialSegCond_def {I : CountableSupportIter α Q} {a : α} (r : I.InitialLt a) :
    r.toInitialSegCond = ⟨r.val.toCond, r.property⟩ := rfl

/-- Stagewise inequality `y ≤_{a, r} x` in `Q a` over `r : I.InitialLt a`. -/
def StageLeLt (a : α) (r : I.InitialLt a) (y x : Q a) : Prop := I.StageLe a r.toInitialSegCond y x

theorem stageLeLt_def (a : α) (r : I.InitialLt a) (y x : Q a) :
    I.StageLeLt a r y x = I.StageLe a r.toInitialSegCond y x := rfl

/-- Reflexivity of `I.StageLeLt a r`. -/
theorem stageLeLt_refl (a : α) (r : I.InitialLt a) (x : Q a) : I.StageLeLt a r x x :=
  I.stageLe_refl a r.toInitialSegCond x

/-- Transitivity of `I.StageLeLt a r`. -/
theorem stageLeLt_trans {a : α} {r : I.InitialLt a} {z y x : Q a}
    (hzy : I.StageLeLt a r z y) (hyx : I.StageLeLt a r y x) : I.StageLeLt a r z x :=
  I.stageLe_trans hzy hyx

@[simp]
theorem stageLeLt_top (a : α) (r : I.InitialLt a) (x : Q a) : I.StageLeLt a r x ⊤ :=
  I.stageLe_top a r.toInitialSegCond x

/-- Contravariant monotonicity of `I.StageLeLt a r` along `r' ≤ r` in `I.InitialLt a`. -/
theorem stageLeLt_mono {a : α} {r' r : I.InitialLt a} (hr : r' ≤ r) {y x : Q a}
    (hyx : I.StageLeLt a r y x) : I.StageLeLt a r' y x :=
  I.stageLe_mono (fun b _ ↦ Subtype.coe_le_coe.mpr hr b) hyx

end CountableSupportIter

namespace CountableSupportPoset

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  {I : CountableSupportIter α Q}

/-- Open truncation `p ↾ b` bundled in `I.InitialLt b`. -/
noncomputable def truncLt (b : α) (p : CountableSupportPoset I) : I.InitialLt b :=
  ⟨p.trunc b, fun _ hbc ↦ p.trunc_apply_of_ge hbc⟩

theorem truncLt_def (b : α) (p : CountableSupportPoset I) :
    p.truncLt b = ⟨p.trunc b, fun _ hbc ↦ p.trunc_apply_of_ge hbc⟩ := rfl

@[simp]
theorem coe_truncLt (b : α) (p : CountableSupportPoset I) : (p.truncLt b).val = p.trunc b := rfl

@[simp]
theorem toInitialSegCond_truncLt (b : α) (p : CountableSupportPoset I) :
    CountableSupportIter.InitialLt.toInitialSegCond (p.truncLt b) = p.toCond.truncSeg b := rfl

@[simp]
theorem trunc_eq_self_of_initialLt {b : α} (u : I.InitialLt b) : u.val.trunc b = u.val := by
  ext c; by_cases hc : c < b <;>
    [simp [hc]; rw [trunc_apply_of_ge (le_of_not_gt hc), u.property c (le_of_not_gt hc)]]

@[simp]
theorem truncLt_coe_self {b : α} (u : I.InitialLt b) : u.val.truncLt b = u :=
  Subtype.ext (trunc_eq_self_of_initialLt u)

/-- Closed truncation `p ↾ (≤ b)` bundled in `I.InitialLe b`. -/
noncomputable def truncLeSeg (b : α) (p : CountableSupportPoset I) : I.InitialLe b :=
  ⟨p.truncLe b, fun _ hbc ↦ p.truncLe_apply_of_gt hbc⟩

theorem truncLeSeg_def (b : α) (p : CountableSupportPoset I) :
    p.truncLeSeg b = ⟨p.truncLe b, fun _ hbc ↦ p.truncLe_apply_of_gt hbc⟩ := rfl

@[simp]
theorem coe_truncLeSeg (b : α) (p : CountableSupportPoset I) : (p.truncLeSeg b).val = p.truncLe b :=
  rfl

@[simp]
theorem truncLe_eq_self_of_initialLe {b : α} (u : I.InitialLe b) : u.val.truncLe b = u.val := by
  ext c; by_cases hc : c ≤ b <;> [exact u.val.truncLe_apply_of_le hc;
    exact (u.val.truncLe_apply_of_gt (lt_of_not_ge hc)).trans (u.property c (lt_of_not_ge hc)).symm]

@[simp]
theorem truncLeSeg_coe_self {b : α} (u : I.InitialLe b) : u.val.truncLeSeg b = u :=
  Subtype.ext (truncLe_eq_self_of_initialLe u)

/-- Monotonicity of `p ↦ p.truncLt b`. -/
theorem truncLt_mono (b : α) : Monotone (truncLt (I := I) b) :=
  fun _ _ hqp ↦ Subtype.mk_le_mk.mpr (trunc_mono b hqp)

/-- Monotonicity of `p ↦ p.truncLeSeg b`. -/
theorem truncLeSeg_mono (b : α) : Monotone (truncLeSeg (I := I) b) :=
  fun _ _ hqp ↦ Subtype.mk_le_mk.mpr (truncLe_mono b hqp)

/-- Contravariant monotonicity of `I.StageLe a` along `z₁.trunc a ≤ z₂.trunc a`. -/
theorem stageLe_mono_of_trunc_le {a : α} {z₁ z₂ : CountableSupportPoset I}
    (hz : z₁.trunc a ≤ z₂.trunc a) {y x : Q a}
    (hyx : I.StageLe a (z₂.toCond.truncSeg a) y x) : I.StageLe a (z₁.toCond.truncSeg a) y x :=
  I.stageLeLt_mono (r' := z₁.truncLt a) (r := z₂.truncLt a) (Subtype.coe_le_coe.mp hz) hyx

/-- Left monotonicity of `splice b u p` along `u'.trunc b ≤ u.trunc b`. -/
theorem splice_mono_left {b : α} {u' u : CountableSupportPoset I} (hu : u'.trunc b ≤ u.trunc b)
    (p : CountableSupportPoset I) : splice b u' p ≤ splice b u p := fun a ↦ by
  by_cases hab : a < b
  · rw [CountableSupportCond.truncSeg_eq_of_forall_lt fun c hca ↦
      (splice_apply_of_lt (hca.trans hab) u' p).trans (trunc_apply_of_lt (hca.trans hab) u').symm,
      splice_apply_of_lt hab, splice_apply_of_lt hab]
    have h := hu a; rwa [trunc_apply_of_lt hab, trunc_apply_of_lt hab] at h
  · rw [splice_apply_of_ge (le_of_not_gt hab), splice_apply_of_ge (le_of_not_gt hab)]
    exact I.stageLe_refl a _ (p a)

/-- Right monotonicity of `splice b u p` along `p₁ ≤ p₂` when `u.trunc b ≤ p₁.trunc b`. -/
theorem splice_mono_right_of_le {b : α} {u p₁ p₂ : CountableSupportPoset I}
    (hu : u.trunc b ≤ p₁.trunc b) (hp : p₁ ≤ p₂) : splice b u p₁ ≤ splice b u p₂ := fun a ↦ by
  by_cases hab : a < b
  · rw [splice_apply_of_lt hab, splice_apply_of_lt hab]; exact I.stageLe_refl a _ (u a)
  · rw [splice_apply_of_ge (le_of_not_gt hab), splice_apply_of_ge (le_of_not_gt hab)]
    exact stageLe_mono_of_trunc_le (trunc_mono a (splice_le_right hu)) (hp a)

/-- Strengthening `u'.trunc b ≤ u.trunc b` preserves `splice b u p₁ ≤ splice b u p₂`. -/
theorem splice_le_splice_of_le_left {b : α} {u' u p₁ p₂ : CountableSupportPoset I}
    (hu : u'.trunc b ≤ u.trunc b) (hp : splice b u p₁ ≤ splice b u p₂) :
    splice b u' p₁ ≤ splice b u' p₂ := fun a ↦ by
  by_cases hab : a < b
  · rw [splice_apply_of_lt hab, splice_apply_of_lt hab]; exact I.stageLe_refl a _ (u' a)
  · rw [splice_apply_of_ge (le_of_not_gt hab), splice_apply_of_ge (le_of_not_gt hab)]
    have htop := hp a
    rw [splice_apply_of_ge (le_of_not_gt hab), splice_apply_of_ge (le_of_not_gt hab)] at htop
    exact stageLe_mono_of_trunc_le (trunc_mono a (splice_mono_left hu p₁)) htop

/-- Replacing the prefix `u` of `splice b u p` by `w` preserves `z ≤ splice b w p` whenever
`z.trunc b ≤ w.trunc b`. -/
theorem le_splice_of_le_splice {b : α} {z u w p : CountableSupportPoset I}
    (hz : z ≤ splice b u p) (hzw : z.trunc b ≤ w.trunc b) : z ≤ splice b w p := fun a ↦ by
  by_cases hab : a < b
  · rw [splice_apply_of_lt hab]; have h := hzw a
    rwa [show (z.trunc b).toCond.truncSeg a = z.toCond.truncSeg a from
      Subtype.ext (z.toCond.trunc_trunc_of_le hab.le),
      trunc_apply_of_lt hab, trunc_apply_of_lt hab] at h
  · rw [splice_apply_of_ge (le_of_not_gt hab)]; have h := hz a
    rwa [splice_apply_of_ge (le_of_not_gt hab)] at h

end CountableSupportPoset

namespace CountableSupportIter

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

/-- Bundled open-initial-segment splice `spliceLt hb u p ∈ I.InitialLt β` (`b ≤ β`). -/
noncomputable def spliceLt {b β : α} (hb : b ≤ β) (u : I.InitialLt b) (p : I.InitialLt β) :
    I.InitialLt β :=
  ⟨CountableSupportPoset.splice b u.val p.val, fun c hc ↦ by
    rw [CountableSupportPoset.splice_apply_of_ge (hb.trans hc), p.property c hc]⟩

@[simp, grind =]
theorem coe_spliceLt {b β : α} (hb : b ≤ β) (u : I.InitialLt b) (p : I.InitialLt β) :
    (I.spliceLt hb u p).val = CountableSupportPoset.splice b u.val p.val := rfl

/-- Truncating `I.spliceLt hb u p` below `b` recovers `u`. -/
theorem truncLt_spliceLt {b β : α} (hb : b ≤ β) (u : I.InitialLt b) (p : I.InitialLt β) :
    (I.spliceLt hb u p).val.truncLt b = u := Subtype.ext <| by
  rw [CountableSupportPoset.coe_truncLt, coe_spliceLt,
    CountableSupportPoset.trunc_splice_of_le le_rfl,
    CountableSupportPoset.trunc_eq_self_of_initialLt]

/-- Bundled closed-initial-segment splice `spliceLe u t ∈ I.InitialLe a` agreeing with
`u : I.InitialLt a` below `a` and `t : I.InitialLe a` at `a`. -/
noncomputable def spliceLe {a : α} (u : I.InitialLt a) (t : I.InitialLe a) : I.InitialLe a :=
  ⟨CountableSupportPoset.splice a u.val t.val, fun c hc ↦ by
    rw [CountableSupportPoset.splice_apply_of_ge hc.le, t.property c hc]⟩

@[simp, grind =]
theorem coe_spliceLe {a : α} (u : I.InitialLt a) (t : I.InitialLe a) :
    (I.spliceLe u t).val = CountableSupportPoset.splice a u.val t.val := rfl

/-- Truncating `I.spliceLe u t` strictly below `a` recovers `u`. -/
theorem truncLt_spliceLe {a : α} (u : I.InitialLt a) (t : I.InitialLe a) :
    (I.spliceLe u t).val.truncLt a = u := Subtype.ext <| by
  change (CountableSupportPoset.splice a u.val t.val).trunc a = u.val
  rw [CountableSupportPoset.trunc_splice_of_le le_rfl,
    CountableSupportPoset.trunc_eq_self_of_initialLt]

/-- Evaluating `I.spliceLe u t` at stage `a` yields `t.1 a`. -/
theorem spliceLe_apply_self {a : α} (u : I.InitialLt a) (t : I.InitialLe a) :
    (I.spliceLe u t).val a = t.val a := CountableSupportPoset.splice_apply_of_ge le_rfl u.val t.val

/-- Canonical order embedding `I.InitialLt b ↪o CountableSupportPoset I`. -/
def inlLt (b : α) : I.InitialLt b ↪o CountableSupportPoset I := OrderEmbedding.subtype _

theorem inlLt_def (b : α) : I.inlLt b = OrderEmbedding.subtype _ := rfl

@[simp, grind =]
theorem inlLt_apply (b : α) (u : I.InitialLt b) : I.inlLt b u = u.val := rfl

/-- For every `q : CountableSupportPoset I`, `q.truncLt b` is an `(I.inlLt b)`-reduct of `q`. -/
theorem isReduct_inlLt_truncLt (b : α) (q : CountableSupportPoset I) :
    IsReduct (I.inlLt b) q (q.truncLt b) :=
  isReduct_iff.mpr fun u hu ↦ compat_iff.mpr ⟨CountableSupportPoset.splice b u.val q,
    CountableSupportPoset.splice_le_left u.property q, CountableSupportPoset.splice_le_right
      ((CountableSupportPoset.trunc_eq_self_of_initialLt u).trans_le (Subtype.coe_le_coe.mpr hu))⟩

/-- Inclusion `I.inlLt b : I.InitialLt b → CountableSupportPoset I` is a complete embedding. -/
theorem isCompleteEmbedding_inlLt (b : α) : IsCompleteEmbedding (I.inlLt b) :=
  ⟨(I.inlLt b).monotone, fun u₁ u₂ ⟨z, hz₁, hz₂⟩ ↦ compat_iff.mpr ⟨z.truncLt b,
    Subtype.coe_le_coe.mp ((CountableSupportPoset.trunc_mono b hz₁).trans_eq
      (CountableSupportPoset.trunc_eq_self_of_initialLt u₁)),
    Subtype.coe_le_coe.mp ((CountableSupportPoset.trunc_mono b hz₂).trans_eq
      (CountableSupportPoset.trunc_eq_self_of_initialLt u₂))⟩,
    fun q ↦ ⟨q.truncLt b, I.isReduct_inlLt_truncLt b q⟩⟩

/-- Canonical order embedding `I.InitialLt b₁ ↪o I.InitialLt b₂` for `b₁ ≤ b₂`. -/
def inlLtOfLe {b₁ b₂ : α} (h : b₁ ≤ b₂) : I.InitialLt b₁ ↪o I.InitialLt b₂ where
  toFun u := ⟨u.val, fun c hc ↦ u.property c (h.trans hc)⟩
  inj' _ _ heq := Subtype.ext (congrArg (fun z : I.InitialLt b₂ ↦ z.val) heq)
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem coe_inlLtOfLe {b₁ b₂ : α} (h : b₁ ≤ b₂) (u : I.InitialLt b₁) :
    (I.inlLtOfLe h u).val = u.val := rfl

/-- For `b₁ ≤ b₂`, `I.inlLtOfLe h : I.InitialLt b₁ → I.InitialLt b₂` is a complete embedding. -/
theorem isCompleteEmbedding_inlLtOfLe {b₁ b₂ : α} (h : b₁ ≤ b₂) :
    IsCompleteEmbedding (I.inlLtOfLe h) :=
  ⟨(I.inlLtOfLe h).monotone,
    fun _ _ ⟨z, hz₁, hz₂⟩ ↦ (I.isCompleteEmbedding_inlLt b₁).compat_of_compat
      (compat_iff.mpr ⟨z.val, Subtype.coe_le_coe.mpr hz₁, Subtype.coe_le_coe.mpr hz₂⟩),
    fun q ↦ ⟨q.val.truncLt b₁, isReduct_iff.mpr fun u hu ↦
      compat_iff.mpr ⟨⟨CountableSupportPoset.splice b₁ u.val q.val, fun c hc ↦ by
          rw [CountableSupportPoset.splice_apply_of_ge (h.trans hc), q.property c hc]⟩,
        Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_left u.property q.val),
        Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_right
          ((CountableSupportPoset.trunc_eq_self_of_initialLt u).trans_le
            (Subtype.coe_le_coe.mpr hu)))⟩⟩⟩

/-- Canonical order embedding `I.InitialLe b ↪o CountableSupportPoset I`. -/
def inlLe (b : α) : I.InitialLe b ↪o CountableSupportPoset I := OrderEmbedding.subtype _

theorem inlLe_def (b : α) : I.inlLe b = OrderEmbedding.subtype _ := rfl

@[simp, grind =]
theorem inlLe_apply (b : α) (u : I.InitialLe b) : I.inlLe b u = u.val := rfl

/-- For every `q : CountableSupportPoset I`, `q.truncLeSeg b` is an `(I.inlLe b)`-reduct of `q`. -/
theorem isReduct_inlLe_truncLeSeg (b : α) (q : CountableSupportPoset I) :
    IsReduct (I.inlLe b) q (q.truncLeSeg b) :=
  isReduct_iff.mpr fun u hu ↦ compat_iff.mpr ⟨CountableSupportPoset.spliceAfter b u.val q,
    CountableSupportPoset.spliceAfter_le_left u.property q,
    CountableSupportPoset.spliceAfter_le_right
      ((CountableSupportPoset.truncLe_eq_self_of_initialLe u).trans_le
        (Subtype.coe_le_coe.mpr hu))⟩

/-- Inclusion `I.inlLe b : I.InitialLe b → CountableSupportPoset I` is a complete embedding. -/
theorem isCompleteEmbedding_inlLe (b : α) : IsCompleteEmbedding (I.inlLe b) :=
  ⟨(I.inlLe b).monotone, fun u₁ u₂ ⟨z, hz₁, hz₂⟩ ↦ compat_iff.mpr ⟨z.truncLeSeg b,
    Subtype.coe_le_coe.mp ((CountableSupportPoset.truncLe_mono b hz₁).trans_eq
      (CountableSupportPoset.truncLe_eq_self_of_initialLe u₁)),
    Subtype.coe_le_coe.mp ((CountableSupportPoset.truncLe_mono b hz₂).trans_eq
      (CountableSupportPoset.truncLe_eq_self_of_initialLe u₂))⟩,
    fun q ↦ ⟨q.truncLeSeg b, I.isReduct_inlLe_truncLeSeg b q⟩⟩

/-- Coordinate update `upd r y ∈ I.InitialLe a` extending `r : I.InitialLt a` by `y : Q a` at `a`.
-/
noncomputable def upd {a : α} (r : I.InitialLt a) (y : Q a) : I.InitialLe a :=
  ⟨⟨⟨fun c ↦ if c < a then r.val c else if h : c = a then h ▸ y else ⊤,
      (r.val.toCond.countable_support'.insert a).mono fun c hc ↦ by
        rcases lt_trichotomy c a with hca | rfl | hac
        · exact Set.mem_insert_of_mem a (by simpa [mem_support_iff, hca] using hc)
        · exact Set.mem_insert c _
        · exact False.elim (hc (by simp [not_lt.mpr hac.le, hac.ne']))⟩⟩,
    fun c hac ↦ by simp [not_lt.mpr hac.le, hac.ne']⟩

theorem upd_def {a : α} (r : I.InitialLt a) (y : Q a) (c : α) :
    (I.upd r y).val c = if c < a then r.val c else if h : c = a then h ▸ y else ⊤ := rfl

@[simp, grind =]
theorem upd_apply_of_lt {a c : α} (h : c < a) (r : I.InitialLt a) (y : Q a) :
    (I.upd r y).val c = r.val c := ite_eq_left h

@[simp, grind =]
theorem upd_apply_self {a : α} (r : I.InitialLt a) (y : Q a) :
    (I.upd r y).val a = y := by simp [upd_def]

@[simp, grind =]
theorem upd_apply_of_gt {a c : α} (h : a < c) (r : I.InitialLt a) (y : Q a) :
    (I.upd r y).val c = ⊤ := (I.upd r y).property c h

@[simp]
theorem truncLt_upd {a : α} (r : I.InitialLt a) (y : Q a) : (I.upd r y).val.truncLt a = r :=
  Subtype.ext (CountableSupportPoset.ext fun c ↦ by
    by_cases hc : c < a <;> [simp [hc]; rw [CountableSupportPoset.coe_truncLt,
      CountableSupportPoset.trunc_apply_of_ge (le_of_not_gt hc), r.property c (le_of_not_gt hc)]])

@[simp]
theorem upd_truncLt_self {a : α} (t : I.InitialLe a) :
    I.upd (t.val.truncLt a) (t.val a) = t :=
  Subtype.ext (CountableSupportPoset.ext fun c ↦ by
    rcases lt_trichotomy c a with hlt | rfl | hgt <;>
      [simp [hlt]; simp; rw [upd_apply_of_gt I hgt, t.property c hgt]])

/-- Monotonicity of `I.upd r y` in `r : I.InitialLt a` and `y : Q a`. -/
theorem upd_le_upd {a : α} {r' r : I.InitialLt a} {y' y : Q a} (hr : r' ≤ r)
    (hy : I.StageLeLt a r' y' y) : I.upd r' y' ≤ I.upd r y :=
  Subtype.coe_le_coe.mp (CountableSupportPoset.le_iff.mpr fun c ↦ by
    rcases lt_trichotomy c a with hlt | rfl | hgt
    · rw [CountableSupportCond.truncSeg_eq_of_forall_lt
        fun d hdc ↦ upd_apply_of_lt I (hdc.trans hlt) r' y',
        upd_apply_of_lt I hlt, upd_apply_of_lt I hlt]
      exact Subtype.coe_le_coe.mpr hr c
    · rw [← CountableSupportPoset.toInitialSegCond_truncLt, I.truncLt_upd,
        upd_apply_self, upd_apply_self]; exact hy
    · rw [upd_apply_of_gt I hgt r y]; exact I.stageLe_top c _ _)

/-- Strengthening `r' ≤ r` in `I.InitialLt a` strengthens `I.upd r' b ≤ I.upd r b`. -/
theorem upd_mono_left {a : α} {r' r : I.InitialLt a} (hr : r' ≤ r) (b : Q a) :
    I.upd r' b ≤ I.upd r b := I.upd_le_upd hr (I.stageLeLt_refl a r' b)

/-! ### Stagewise antichain mixing and stage properness -/

/-- Stagewise antichain mixing at stage `a : α`. -/
def HasStageAntichainMixingAt (a : α) : Prop :=
  ∀ (x : Q a) (A : Set (I.InitialLt a)), IsAntichain Compat A →
    ∀ y : A → Q a, (∀ u : A, I.StageLeLt a u.val (y u) x) →
      ∃ yTilde : Q a, (∀ r : I.InitialLt a, I.StageLeLt a r yTilde x) ∧
        ∀ u : A, I.StageLeLt a u.val yTilde (y u) ∧ I.StageLeLt a u.val (y u) yTilde

theorem hasStageAntichainMixingAt_def (a : α) : I.HasStageAntichainMixingAt a =
    ∀ (x : Q a) (A : Set (I.InitialLt a)), IsAntichain Compat A →
      ∀ y : A → Q a, (∀ u : A, I.StageLeLt a u.val (y u) x) →
        ∃ yTilde : Q a, (∀ r : I.InitialLt a, I.StageLeLt a r yTilde x) ∧
          ∀ u : A, I.StageLeLt a u.val yTilde (y u) ∧ I.StageLeLt a u.val (y u) yTilde := rfl

@[simp, grind =]
theorem hasStageAntichainMixingAt_iff {a : α} : I.HasStageAntichainMixingAt a ↔
    ∀ (x : Q a) (A : Set (I.InitialLt a)), IsAntichain Compat A →
      ∀ y : A → Q a, (∀ u : A, I.StageLeLt a u.val (y u) x) →
        ∃ yTilde : Q a, (∀ r : I.InitialLt a, I.StageLeLt a r yTilde x) ∧
          ∀ u : A, I.StageLeLt a u.val yTilde (y u) ∧ I.StageLeLt a u.val (y u) yTilde := Iff.rfl

/-- Global stagewise antichain mixing across all stages `a : α` of `I`. -/
def HasStageAntichainMixing : Prop := ∀ a : α, I.HasStageAntichainMixingAt a

theorem hasStageAntichainMixing_def :
    I.HasStageAntichainMixing = ∀ a : α, I.HasStageAntichainMixingAt a := rfl

@[simp, grind =]
theorem hasStageAntichainMixing_iff : I.HasStageAntichainMixing ↔
    ∀ (a : α) (x : Q a) (A : Set (I.InitialLt a)), IsAntichain Compat A →
      ∀ y : A → Q a, (∀ u : A, I.StageLeLt a u.val (y u) x) →
        ∃ yTilde : Q a, (∀ r : I.InitialLt a, I.StageLeLt a r yTilde x) ∧
          ∀ u : A, I.StageLeLt a u.val yTilde (y u) ∧ I.StageLeLt a u.val (y u) yTilde := Iff.rfl

/-- Every iteration satisfies `HasStageAntichainMixingAt a` at a least stage `IsBot a`, where
`I.InitialLt a` is a subsingleton. -/
theorem hasStageAntichainMixingAt_of_isBot {a : α} (ha : IsBot a) :
    I.HasStageAntichainMixingAt a := by
  intro x A _ y hy
  have hsub : ∀ u v : I.InitialLt a, u = v := fun u v ↦
    Subtype.ext (CountableSupportPoset.ext fun c ↦ (u.property c (ha c)).trans (v.property c
        (ha c)).symm)
  rcases A.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨x, fun r ↦ I.stageLeLt_refl a r x, fun u ↦ False.elim u.property⟩
  · refine ⟨y ⟨u₀, hu₀⟩, fun r ↦ hsub r u₀ ▸ hy ⟨u₀, hu₀⟩, fun u ↦ ?_⟩
    have heq : u = ⟨u₀, hu₀⟩ := Subtype.ext (hsub u.val u₀)
    subst heq
    exact ⟨I.stageLeLt_refl a u₀ _, I.stageLeLt_refl a u₀ _⟩

/-- Bundled Player II fiber strategy at stage `a : α`. -/
structure StageProperStrategy (a : α) : Type (max u v) where
  /-- Countable fiber response subset `B_{n, k}(E_0, …, E_n) ∈ [Q a]^{≤ω}` at turn `n`. -/
  move : ∀ (n : ℕ), (Fin (n + 1) → DenseOpenSet (I.InitialLe a)) → Fin (n + 1) →
    Set.CountableSubset (Q a)

/-- Two stage properness strategies are equal iff their move assignments agree everywhere. -/
@[ext]
theorem StageProperStrategy.ext {I : CountableSupportIter α Q} {a : α}
    {σ τ : I.StageProperStrategy a} (h : ∀ n hist k, σ.move n hist k = τ.move n hist k) :
    σ = τ := by
  cases σ; cases τ
  have hmove : _ = _ := funext fun n ↦ funext fun hist ↦ funext fun k ↦ h n hist k
  subst hmove; rfl

/-- Winning predicate for `σ : I.StageProperStrategy a` from `x₀ : Q a`. -/
def StageProperStrategy.IsWinningFrom {I : CountableSupportIter α Q} {a : α}
    (σ : I.StageProperStrategy a) (x₀ : Q a) : Prop :=
  ∀ E : ℕ → DenseOpenSet (I.InitialLe a), ∃ yStar : Q a, I.StageLeLt a ⊤ yStar x₀ ∧
    ∀ (k : ℕ) (t : I.InitialLe a), I.StageLeLt a (t.val.truncLt a) (t.val a) yStar →
      ∃ t' ≤ t, ∃ b ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
        (σ.move n (fun j : Fin (n + 1) ↦ E j.val) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q a)),
        I.StageLeLt a (t'.val.truncLt a) (t'.val a) b ∧ I.upd (t'.val.truncLt a) b ∈ (E k).val

theorem StageProperStrategy.isWinningFrom_def {I : CountableSupportIter α Q} {a : α}
    (σ : I.StageProperStrategy a) (x₀ : Q a) : σ.IsWinningFrom x₀ =
    ∀ E : ℕ → DenseOpenSet (I.InitialLe a), ∃ yStar : Q a, I.StageLeLt a ⊤ yStar x₀ ∧
      ∀ (k : ℕ) (t : I.InitialLe a), I.StageLeLt a (t.val.truncLt a) (t.val a) yStar →
        ∃ t' ≤ t, ∃ b ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
          (σ.move n (fun j : Fin (n + 1) ↦ E j.val) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q a)),
          I.StageLeLt a (t'.val.truncLt a) (t'.val a) b ∧
              I.upd (t'.val.truncLt a) b ∈ (E k).val := rfl

@[simp, grind =]
theorem StageProperStrategy.isWinningFrom_iff {I : CountableSupportIter α Q}
    {a : α} {σ : I.StageProperStrategy a} {x₀ : Q a} : σ.IsWinningFrom x₀ ↔
    ∀ E : ℕ → DenseOpenSet (I.InitialLe a), ∃ yStar : Q a, I.StageLeLt a ⊤ yStar x₀ ∧
      ∀ (k : ℕ) (t : I.InitialLe a), I.StageLeLt a (t.val.truncLt a) (t.val a) yStar →
        ∃ t' ≤ t, ∃ b ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
          (σ.move n (fun j : Fin (n + 1) ↦ E j.val) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q a)),
          I.StageLeLt a (t'.val.truncLt a) (t'.val a) b ∧
              I.upd (t'.val.truncLt a) b ∈ (E k).val := Iff.rfl

/-- Stage `a : α` is proper over `I.InitialLt a` if every `x₀ : Q a` admits a winning Player II
fiber strategy `σ : I.StageProperStrategy a`. -/
def IsProperStage (a : α) : Prop := ∀ x₀ : Q a, ∃ σ : I.StageProperStrategy a, σ.IsWinningFrom x₀

theorem isProperStage_def (a : α) :
    I.IsProperStage a = ∀ x₀ : Q a, ∃ σ : I.StageProperStrategy a, σ.IsWinningFrom x₀ := rfl

@[simp, grind =]
theorem isProperStage_iff {a : α} :
    I.IsProperStage a ↔ ∀ x₀ : Q a, ∃ σ : I.StageProperStrategy a, σ.IsWinningFrom x₀ := Iff.rfl

end CountableSupportIter

/-! ### Dense-open decision and projection sets along countable-support stages -/

namespace CountableSupportIter

section DenseProjections

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

/-- Decision dense-open set `{u ∈ P_{< a} | upd u b ∈ E ∨ ∀ v ≤ u, upd v b ∉ E}` in
`I.InitialLt a` associated with `E : DenseOpenSet (I.InitialLe a)` and `b : Q a`. -/
def updDecisionDenseOpen {a : α} (E : DenseOpenSet (I.InitialLe a)) (b : Q a) :
    DenseOpenSet (I.InitialLt a) :=
  ⟨{u | I.upd u b ∈ E.val ∨ ∀ v ≤ u, I.upd v b ∉ E.val},
    isDense_iff.mpr fun u₀ ↦ by
      by_cases h : ∃ v ≤ u₀, I.upd v b ∈ E.val
      · obtain ⟨v, hvu₀, hvE⟩ := h; exact ⟨v, hvu₀, Or.inl hvE⟩
      · push Not at h; exact ⟨u₀, le_rfl, Or.inr h⟩,
    fun _ _ hu'u hu ↦ hu.imp (fun hE ↦ E.property.2 (I.upd_mono_left hu'u b) hE)
      (fun hno v hvu' ↦ hno v (hvu'.trans hu'u))⟩

@[simp, grind =]
theorem mem_updDecisionDenseOpen_iff {a : α} {E : DenseOpenSet (I.InitialLe a)} {b : Q a}
    {u : I.InitialLt a} :
    u ∈ (I.updDecisionDenseOpen E b).val ↔ I.upd u b ∈ E.val ∨ ∀ v ≤ u, I.upd v b ∉ E.val := Iff.rfl

/-- Projection `{t ∈ P_{≤ γ} | ∃ d ∈ D, d ↾ (≤ γ) = t}` of a dense open set
`D : DenseOpenSet (I.InitialLt β)` down to `I.InitialLe γ` for `γ < β`. -/
def projDenseLe {γ β : α} (hγβ : γ < β) (D : DenseOpenSet (I.InitialLt β)) :
    DenseOpenSet (I.InitialLe γ) :=
  ⟨{t | ∃ d ∈ D.val, d.val.truncLeSeg γ = t},
    isDense_iff.mpr fun t₀ ↦ by
      obtain ⟨d, hdt₀, hdD⟩ :=
          isDense_iff.mp D.property.1 ⟨t₀.val, fun c hc ↦ t₀.property c (hγβ.trans_le hc)⟩
      exact ⟨d.val.truncLeSeg γ, (CountableSupportPoset.truncLeSeg_mono γ
        (Subtype.coe_le_coe.mpr hdt₀)).trans_eq (CountableSupportPoset.truncLeSeg_coe_self t₀),
        d, hdD, rfl⟩,
    fun _ t' ht't ⟨d, hdD, hdt⟩ ↦ by
      subst hdt
      let d' : I.InitialLt β := ⟨CountableSupportPoset.spliceAfter γ t'.val d.val, fun c hc ↦ by
        rw [CountableSupportPoset.spliceAfter_apply_of_gt (hγβ.trans_le hc), d.property c hc]⟩
      have hd'd : d' ≤ d := Subtype.mk_le_mk.mpr (CountableSupportPoset.spliceAfter_le_right
        ((CountableSupportPoset.truncLe_eq_self_of_initialLe t').trans_le
          (Subtype.coe_le_coe.mpr ht't)))
      refine ⟨d', D.property.2 hd'd hdD, Subtype.ext (CountableSupportPoset.ext fun c ↦ ?_)⟩
      change d'.val.truncLe γ c = t'.val c
      by_cases hcγ : c ≤ γ
      · exact (d'.val.truncLe_apply_of_le hcγ).trans
          (CountableSupportPoset.spliceAfter_apply_of_le hcγ t'.val d.val)
      · exact (d'.val.truncLe_apply_of_gt (lt_of_not_ge hcγ)).trans
          (t'.property c (lt_of_not_ge hcγ)).symm⟩

@[simp, grind =]
theorem mem_projDenseLe_iff {γ β : α} {hγβ : γ < β} {D : DenseOpenSet (I.InitialLt β)}
    {t : I.InitialLe γ} :
    t ∈ (I.projDenseLe hγβ D).val ↔ ∃ d ∈ D.val, d.val.truncLeSeg γ = t := Iff.rfl

/-- Spliced decision dense-open set in `I.InitialLt b` (`b < β`) associated with
`D : DenseOpenSet (I.InitialLt β)` and `p : I.InitialLt β`. -/
def sliceDenseLt {b β : α} (hb : b < β) (D : DenseOpenSet (I.InitialLt β))
    (p : I.InitialLt β) : DenseOpenSet (I.InitialLt b) :=
  ⟨{s | (∃ d ∈ D.val, d ≤ I.spliceLt hb.le s p ∧
      d.val.truncLt b = s) ∨ ¬ Compat s (p.val.truncLt b)},
    isDense_iff.mpr fun s₀ ↦ by
      by_cases hc : Compat s₀ (p.val.truncLt b)
      · obtain ⟨s₁, hs₁₀, _⟩ := compat_iff.mp hc
        obtain ⟨d, hdm, hdD⟩ := isDense_iff.mp D.property.1 (I.spliceLt hb.le s₁ p)
        let s : I.InitialLt b := d.val.truncLt b
        have hss₁ : s ≤ s₁ := (CountableSupportPoset.truncLt_mono b
          (Subtype.coe_le_coe.mpr hdm)).trans_eq (I.truncLt_spliceLt hb.le s₁ p)
        exact ⟨s, hss₁.trans hs₁₀, Or.inl ⟨d, hdD,
          Subtype.mk_le_mk.mpr (CountableSupportPoset.le_splice_of_le_splice
            (Subtype.coe_le_coe.mpr hdm)
            (by rw [CountableSupportPoset.trunc_eq_self_of_initialLt s]; rfl)), rfl⟩⟩
      · exact ⟨s₀, le_rfl, Or.inr hc⟩,
    fun _ s' hs's hs ↦ hs.imp
      (fun ⟨d, hdD, hd_sp, hds⟩ ↦ by
        subst hds
        let d' : I.InitialLt β := I.spliceLt hb.le s' d
        have hd'd : d' ≤ d := Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_right
          ((CountableSupportPoset.trunc_eq_self_of_initialLt s').trans_le
            (Subtype.coe_le_coe.mpr hs's)))
        refine ⟨d', D.property.2 hd'd hdD, Subtype.mk_le_mk.mpr fun a ↦ ?_, I.truncLt_spliceLt
            hb.le s' d⟩
        by_cases hab : a < b
        · rw [CountableSupportPoset.splice_apply_of_lt hab,
            CountableSupportPoset.splice_apply_of_lt hab]
          exact I.stageLe_refl a _ _
        · have hba : b ≤ a := le_of_not_gt hab
          change I.StageLe a _ (d'.val a) (CountableSupportPoset.splice b s'.val p.val a)
          rw [coe_spliceLt, CountableSupportPoset.splice_apply_of_ge hba,
            CountableSupportPoset.splice_apply_of_ge hba]
          have hda := Subtype.coe_le_coe.mpr hd_sp a
          rw [coe_spliceLt, CountableSupportPoset.splice_apply_of_ge hba] at hda
          exact CountableSupportPoset.stageLe_mono_of_trunc_le
            (CountableSupportPoset.trunc_mono a (Subtype.coe_le_coe.mpr hd'd)) hda)
      (fun hnc hc ↦ hnc (hc.of_le_left hs's))⟩

@[simp, grind =]
theorem mem_sliceDenseLt_iff {b β : α} {hb : b < β} {D : DenseOpenSet (I.InitialLt β)}
    {p : I.InitialLt β} {s : I.InitialLt b} :
    s ∈ (I.sliceDenseLt hb D p).val ↔
      (∃ d ∈ D.val, d ≤ I.spliceLt hb.le s p ∧
          d.val.truncLt b = s) ∨ ¬ Compat s (p.val.truncLt b) :=
  Iff.rfl

end DenseProjections

end CountableSupportIter

/-! ### `[Nontrivial]` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- `[Nontrivial]` witness for `CountableSupportPoset` and `InitialLt` on the infinite index order
`ℕ` with `BinaryTreeCond` fibers. -/
theorem nontrivial_countableSupportPoset_constIter_nat_binaryTreeCond :
    Nontrivial (CountableSupportPoset (CountableSupportIter.constIter ℕ BinaryTreeCond)) ∧
      Nontrivial ((CountableSupportIter.constIter ℕ BinaryTreeCond).InitialLt 1) := by
  let I₀ := CountableSupportIter.constIter ℕ BinaryTreeCond
  let u₀ : I₀.InitialLt 1 :=
    ⟨⟨⟨fun n ↦ if n = 0 then ⟨[false]⟩ else ⊤, Set.to_countable _⟩⟩,
      fun c hc ↦ ite_eq_right (Nat.ne_of_gt hc)⟩
  let u₁ : I₀.InitialLt 1 :=
    ⟨⟨⟨fun n ↦ if n = 0 then ⟨[true]⟩ else ⊤, Set.to_countable _⟩⟩,
      fun c hc ↦ ite_eq_right (Nat.ne_of_gt hc)⟩
  have hne : u₀.val ≠ u₁.val := fun h ↦ by
    have h0 : u₀.val 0 = u₁.val 0 := congrArg (fun p : CountableSupportPoset I₀ ↦ p 0) h
    have hlist : ([false] : List Bool) = [true] := congrArg BinaryTreeCond.val h0
    cases hlist
  exact ⟨⟨u₀.val, u₁.val, hne⟩, ⟨u₀, u₁, fun h ↦ hne (congrArg Subtype.val h)⟩⟩

/-- `[Nontrivial]` positive and negative witnesses for `HasStageAntichainMixingAt` on
`constIter ℕ BinaryTreeCond`: stage `0` satisfies `HasStageAntichainMixingAt 0`, whereas the
un-named constant stage `1` fails `HasStageAntichainMixingAt 1`. -/
theorem hasStageAntichainMixingAt_zero_and_not_one_constIter_nat_binaryTreeCond :
    (CountableSupportIter.constIter ℕ BinaryTreeCond).HasStageAntichainMixingAt 0 ∧
      ¬ (CountableSupportIter.constIter ℕ BinaryTreeCond).HasStageAntichainMixingAt 1 := by
  let I₀ := CountableSupportIter.constIter ℕ BinaryTreeCond
  refine ⟨I₀.hasStageAntichainMixingAt_of_isBot Nat.zero_le, fun hmix ↦ ?_⟩
  let u₀ : I₀.InitialLt 1 :=
    ⟨⟨⟨fun n ↦ if n = 0 then ⟨[false]⟩ else ⊤, Set.to_countable _⟩⟩,
      fun c hc ↦ ite_eq_right (Nat.ne_of_gt hc)⟩
  let u₁ : I₀.InitialLt 1 :=
    ⟨⟨⟨fun n ↦ if n = 0 then ⟨[true]⟩ else ⊤, Set.to_countable _⟩⟩,
      fun c hc ↦ ite_eq_right (Nat.ne_of_gt hc)⟩
  have hnot_ft : ¬ Compat (⟨[false]⟩ : BinaryTreeCond) ⟨[true]⟩ := by
    rw [compat_binaryTreeCond_iff]; simp
  have hinc : ¬ Compat u₀ u₁ := fun ⟨z, hz₀, hz₁⟩ ↦ by
    have h0 : z.val 0 ≤ ⟨[false]⟩ := Subtype.coe_le_coe.mpr hz₀ 0
    have h1 : z.val 0 ≤ ⟨[true]⟩ := Subtype.coe_le_coe.mpr hz₁ 0
    exact hnot_ft (compat_iff.mpr ⟨z.val 0, h0, h1⟩)
  let A : Set (I₀.InitialLt 1) := {u₀, u₁}
  have hanti : IsAntichain Compat A := isAntichain_compat_iff.mpr fun a ha b hb hne hc ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne rfl
    · exact hinc hc
    · exact hinc hc.symm
    · exact hne rfl
  classical
  let y : A → BinaryTreeCond := fun u ↦ if u.val = u₀ then ⟨[false]⟩ else ⟨[true]⟩
  obtain ⟨yTilde, -, hy_eq⟩ := hmix ⊤ A hanti y fun u ↦ I₀.stageLeLt_top 1 u.val (y u)
  have h₀ : yTilde ≤ y ⟨u₀, Or.inl rfl⟩ := (hy_eq ⟨u₀, Or.inl rfl⟩).1
  have h₁ : yTilde ≤ y ⟨u₁, Or.inr rfl⟩ := (hy_eq ⟨u₁, Or.inr rfl⟩).1
  have hu₁_ne : u₁ ≠ u₀ := fun h ↦ hinc (compat_iff.mpr ⟨u₀, le_rfl, h.symm.le⟩)
  have hy₀ : y ⟨u₀, Or.inl rfl⟩ = ⟨[false]⟩ := ite_eq_left rfl
  have hy₁ : y ⟨u₁, Or.inr rfl⟩ = ⟨[true]⟩ := ite_eq_right hu₁_ne
  rw [hy₀] at h₀
  rw [hy₁] at h₁
  exact hnot_ft (compat_iff.mpr ⟨yTilde, h₀, h₁⟩)

end Witnesses

end Forcing
