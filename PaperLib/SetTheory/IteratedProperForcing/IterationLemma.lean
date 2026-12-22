module

public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Basic
public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Stage

/-!
# Shelah's Bounded Iteration Lemma on Countable-Support Iterations

This module establishes Shelah's Transfinite Iteration Lemma for countable-support iterations over a
bounded well-ordered index type `(α, <, ⊥, ⊤)` (`[LinearOrder α] [WellFoundedLT α] [OrderBot α]
[OrderTop α]`): whenever `I : Forcing.CountableSupportIter α Q` satisfies stagewise antichain mixing
and every non-terminal stage `a < ⊤` is proper over `I.InitialLt a`, the initial-segment forcing
poset `I.InitialLt ⊤` is proper (`Forcing.CountableSupportIter.isProper_initialLt_top`).

The proof proceeds by well-founded transfinite induction on `β ∈ α` across countable Skolem
envelopes closed under supports, truncations, updates, dense-open projections and decision sets, and
Player II fiber strategies, splitting into the greatest-stage step (`shelah_case_greatest`) and the
cofinal-ω-limit transfinite antichain-gluing step (`glueAntichainAbove`, `shelah_case_limit`).

## Main declarations

- `Forcing.CountableSupportIter.isProper_initialLt_top`: Shelah's Bounded Iteration Theorem proving
  `IsProper (I.InitialLt ⊤)` from `I.HasStageAntichainMixing` and `∀ a < ⊤, I.IsProperStage a`.
- `Forcing.nontrivial_isProper_and_not_isProper_initialLt_top_bool`: `[Nontrivial]` positive and
  negative witnesses on `Bool` (`⊥ = false < true = ⊤`).
-/

@[expose] public section

open Function

universe u v

namespace Forcing

section ShelahIteration
private lemma exists_strictMono_cofinal {α : Type*} [LinearOrder α] {S : Set α} {β₀ : α}
    (hβ₀ : β₀ ∈ S) (hcnt : S.Countable) (hno_max : ∀ a ∈ S, ∃ a' ∈ S, a < a') :
    ∃ f : ℕ → α, f 0 = β₀ ∧ StrictMono f ∧ (∀ n, f n ∈ S) ∧ ∀ a ∈ S, ∃ n, a < f n := by
  obtain ⟨enumS, henum⟩ := hcnt.exists_eq_range ⟨β₀, hβ₀⟩
  have henum_mem : ∀ n, enumS n ∈ S := fun n ↦ henum ▸ Set.mem_range_self n
  choose nextS hnext_mem hnext_lt using hno_max
  let g : ℕ → S := Nat.rec ⟨β₀, hβ₀⟩ fun n cur ↦
    let m : S := max cur ⟨enumS n, henum_mem n⟩; ⟨nextS m.val m.property, hnext_mem m.val
        m.property⟩
  refine ⟨fun n ↦ (g n).val, rfl, strictMono_nat_of_lt_succ fun n ↦
      (Subtype.coe_le_coe.mpr (le_max_left (g n) ⟨enumS n, henum_mem n⟩)).trans_lt (hnext_lt _ _),
    fun n ↦ (g n).property, fun a ha ↦ ?_⟩
  obtain ⟨n, rfl⟩ : a ∈ Set.range enumS := henum.symm ▸ ha
  exact ⟨n + 1,
    (Subtype.coe_le_coe.mpr (le_max_right (g n) ⟨enumS n, henum_mem n⟩)).trans_lt (hnext_lt _ _)⟩


namespace CountableSupportIter
section Helpers
variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

private def univDenseOpen (P : Type*) [Preorder P] : DenseOpenSet P :=
  ⟨Set.univ, isDense_univ, isLowerSet_univ⟩

private def IsLocallyInBelow (M : Set (CountableSupportPoset I)) {β₀ β : α} (hβ₀ : β₀ ≤ β)
    (q₀ : I.InitialLt β₀) (pStar : I.InitialLt β) : Prop :=
  IsDenseBelow q₀ {u : I.InitialLt β₀ | u ≤ q₀ ∧
    ∃ p : I.InitialLt β, p.val ∈ M ∧ u ≤ p.val.truncLt β₀ ∧
      AntisymmRel (· ≤ ·) (I.spliceLt hβ₀ u pStar) (I.spliceLt hβ₀ u p)}

private lemma isLocallyInBelow_trunc {M : Set (CountableSupportPoset I)} {β₀ γ β : α}
    (hβ₀γ : β₀ ≤ γ) (hγβ : γ ≤ β) (hM_trunc : ∀ p ∈ M, p.trunc γ ∈ M)
    {q₀ : I.InitialLt β₀} {pStar : I.InitialLt β}
    (hloc : I.IsLocallyInBelow M (hβ₀γ.trans hγβ) q₀ pStar) :
    I.IsLocallyInBelow M hβ₀γ q₀ (pStar.val.truncLt γ) :=
  isDenseBelow_iff.mpr fun v hvq₀ ↦ by
    obtain ⟨u, huv, huq₀, p, hpM, hup, heq⟩ := isDenseBelow_iff.mp hloc v hvq₀
    refine ⟨u, huv, huq₀, p.val.truncLt γ, hM_trunc p.val hpM,
      hup.trans_eq (Subtype.ext (p.val.trunc_trunc_of_le hβ₀γ).symm), ?_⟩
    have hsp_eq : ∀ z : I.InitialLt β,
        I.spliceLt hβ₀γ u (z.val.truncLt γ) = (I.spliceLt (hβ₀γ.trans hγβ) u z).val.truncLt γ :=
      fun z ↦ Subtype.ext (CountableSupportPoset.ext fun c ↦ by
        rw [coe_spliceLt, CountableSupportPoset.coe_truncLt, coe_spliceLt]
        by_cases hcγ : c < γ
        · by_cases hcβ₀ : c < β₀ <;> [simp [hcγ, hcβ₀]; simp [hcγ, le_of_not_gt hcβ₀]]
        · simp [le_of_not_gt hcγ, hβ₀γ.trans (le_of_not_gt hcγ)])
    rw [hsp_eq pStar, hsp_eq p]
    exact ⟨CountableSupportPoset.truncLt_mono γ (Subtype.coe_le_coe.mpr heq.1),
      CountableSupportPoset.truncLt_mono γ (Subtype.coe_le_coe.mpr heq.2)⟩

private lemma isLocallyInBelow_step {M : Set (CountableSupportPoset I)} {β₀ γ β : α}
    (hβ₀γ : β₀ ≤ γ) (hγβ : γ ≤ β) {q₀ : I.InitialLt β₀} {qγ : I.InitialLt γ}
    {pStar : I.InitialLt β} (hqγ_tr : qγ.val.truncLt β₀ = q₀)
    (hqγ_le : qγ ≤ I.spliceLt hβ₀γ q₀ (pStar.val.truncLt γ))
    (hloc : I.IsLocallyInBelow M (hβ₀γ.trans hγβ) q₀ pStar) :
    I.IsLocallyInBelow M hγβ qγ pStar :=
  isDenseBelow_iff.mpr fun v hvqγ ↦ by
    obtain ⟨u, huv, _, p, hpM, hup, heq⟩ := isDenseBelow_iff.mp hloc (v.val.truncLt β₀)
      ((CountableSupportPoset.truncLt_mono β₀ (Subtype.coe_le_coe.mpr hvqγ)).trans_eq hqγ_tr)
    let w : I.InitialLt γ := I.spliceLt hβ₀γ u v
    have hwv : w ≤ v := Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_right
      ((CountableSupportPoset.trunc_eq_self_of_initialLt u).trans_le (Subtype.coe_le_coe.mpr huv)))
    have hw_sp_pStar : w ≤ (I.spliceLt (hβ₀γ.trans hγβ) u pStar).val.truncLt γ := by
      have hw_u : w ≤ I.spliceLt hβ₀γ u (pStar.val.truncLt γ) :=
        Subtype.mk_le_mk.mpr (CountableSupportPoset.le_splice_of_le_splice
          (Subtype.coe_le_coe.mpr ((hwv.trans hvqγ).trans hqγ_le))
          ((CountableSupportPoset.trunc_eq_self_of_initialLt u).symm ▸
            Subtype.coe_le_coe.mpr (I.truncLt_spliceLt hβ₀γ u v).le))
      refine hw_u.trans_eq (Subtype.ext (CountableSupportPoset.ext fun c ↦ ?_))
      rw [coe_spliceLt, CountableSupportPoset.coe_truncLt, coe_spliceLt]
      by_cases hcγ : c < γ
      · by_cases hcβ₀ : c < β₀ <;> [simp [hcγ, hcβ₀]; simp [hcγ, le_of_not_gt hcβ₀]]
      · simp [le_of_not_gt hcγ, hβ₀γ.trans (le_of_not_gt hcγ)]
    have hw_sp_p : w ≤ (I.spliceLt (hβ₀γ.trans hγβ) u p).val.truncLt γ :=
      hw_sp_pStar.trans (CountableSupportPoset.truncLt_mono γ (Subtype.coe_le_coe.mpr heq.1))
    have hsp_p_le : (I.spliceLt (hβ₀γ.trans hγβ) u p).val.truncLt γ ≤ p.val.truncLt γ :=
      CountableSupportPoset.truncLt_mono γ (CountableSupportPoset.splice_le_right
        ((CountableSupportPoset.trunc_eq_self_of_initialLt u).trans_le
          (Subtype.coe_le_coe.mpr hup)))
    have hsp_eq : ∀ z : I.InitialLt β, CountableSupportPoset.splice γ w.val z.val =
        CountableSupportPoset.splice γ w.val (CountableSupportPoset.splice β₀ u.val z.val) :=
            fun z ↦ by
      ext c; by_cases hcγ : c < γ <;> [simp [hcγ];
        simp [le_of_not_gt hcγ, hβ₀γ.trans (le_of_not_gt hcγ)]]
    refine ⟨w, hwv, hwv.trans hvqγ, p, hpM, hw_sp_p.trans hsp_p_le, ?_, ?_⟩
    · refine Subtype.coe_le_coe.mp ?_
      change CountableSupportPoset.splice γ w.val pStar.val ≤
          CountableSupportPoset.splice γ w.val p.val
      rw [hsp_eq pStar, hsp_eq p]
      exact CountableSupportPoset.splice_mono_right_of_le
        ((CountableSupportPoset.trunc_eq_self_of_initialLt w).trans_le
          (Subtype.coe_le_coe.mpr hw_sp_pStar)) (Subtype.coe_le_coe.mpr heq.1)
    · refine Subtype.coe_le_coe.mp ?_
      change CountableSupportPoset.splice γ w.val p.val ≤
          CountableSupportPoset.splice γ w.val pStar.val
      rw [hsp_eq p, hsp_eq pStar]
      exact CountableSupportPoset.splice_mono_right_of_le
        ((CountableSupportPoset.trunc_eq_self_of_initialLt w).trans_le
          (Subtype.coe_le_coe.mpr hw_sp_p)) (Subtype.coe_le_coe.mpr heq.2)

private inductive EnvItem (Idx : Type (max u v)) : Type (max u v)
  | idx : Idx → EnvItem Idx
  | stage : α → EnvItem Idx
  | cond : CountableSupportPoset I → EnvItem Idx
  | fiber : (Σ a : α, Q a) → EnvItem Idx
  | denseLt : (Σ b : α, DenseOpenSet (I.InitialLt b)) → EnvItem Idx
  | denseLe : (Σ a : α, DenseOpenSet (I.InitialLe a)) → EnvItem Idx

private lemma envItem_idx_inj {Idx : Type (max u v)} :
    Function.Injective (EnvItem.idx (I := I) (Idx := Idx)) := fun _ _ h ↦ by cases h; rfl

private lemma envItem_cond_inj {Idx : Type (max u v)} :
    Function.Injective (EnvItem.cond (I := I) (Idx := Idx)) := fun _ _ h ↦ by cases h; rfl

private lemma envItem_stage_inj {Idx : Type (max u v)} :
    Function.Injective (EnvItem.stage (I := I) (Idx := Idx)) := fun _ _ h ↦ by cases h; rfl

private lemma envItem_denseLt_inj {Idx : Type (max u v)} (b : α) :
    Function.Injective (fun D ↦ EnvItem.denseLt (I := I) (Idx := Idx) ⟨b, D⟩) :=
  fun _ _ h ↦ by cases h; rfl

private lemma envItem_denseLe_inj {Idx : Type (max u v)} (a : α) :
    Function.Injective (fun E ↦ EnvItem.denseLe (I := I) (Idx := Idx) ⟨a, E⟩) :=
  fun _ _ h ↦ by cases h; rfl

private noncomputable def extractDenseLeList {Idx : Type (max u v)} (a : α) :
    List (EnvItem I Idx) → List (DenseOpenSet (I.InitialLe a))
  | [] => []
  | EnvItem.denseLe ⟨a', E⟩ :: xs => (if h : a' = a then [h ▸ E] else []) ++ extractDenseLeList a xs
  | _ :: xs => extractDenseLeList a xs

private lemma extractDenseLeList_map_range (Idx : Type (max u v)) (a : α)
    (E : ℕ → DenseOpenSet (I.InitialLe a)) :
    ∀ m : ℕ, extractDenseLeList (Idx := Idx) I a
      ((List.range m).map fun j ↦ EnvItem.denseLe (Idx := Idx) ⟨a, E j⟩) = (List.range m).map E
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_append]
    have hcons : ∀ L : List (EnvItem I Idx),
        extractDenseLeList I a (L ++ [EnvItem.denseLe ⟨a, E m⟩]) =
          extractDenseLeList I a L ++ [E m] := fun L ↦ by
      induction L with
      | nil => dsimp only [List.nil_append, extractDenseLeList]; rw [dite_eq_left rfl]; rfl
      | cons hd tl ihtl =>
        cases hd with
        | denseLe _ =>
          change _ ++ extractDenseLeList I a (tl ++ _) = (_ ++ extractDenseLeList I a tl) ++ [E m]
          rw [ihtl, List.append_assoc]
        | _ => exact ihtl
    change extractDenseLeList I a (_ ++ [EnvItem.denseLe ⟨a, E m⟩]) = _ ++ [E m]
    rw [hcons, extractDenseLeList_map_range Idx a E m]

private lemma masterLt_of_masterLe {M : Set (CountableSupportPoset I)} {Zα : Set α}
    {γ β : α} (hγβ : γ < β)
    {𝒟Lt : Set (DenseOpenSet (I.InitialLt β))} {𝒟Le : Set (DenseOpenSet (I.InitialLe γ))}
    (hsupp : ∀ p ∈ M, support (p : ∀ a, Q a) ⊆ Zα) (hgap : ∀ a, γ < a → a < β → a ∉ Zα)
    (hproj_mem : ∀ D ∈ 𝒟Lt, I.projDenseLe hγβ D ∈ 𝒟Le)
    (hproj_wit : ∀ D ∈ 𝒟Lt, ∀ t : I.InitialLe γ, t.val ∈ M → t ∈ (I.projDenseLe hγβ D).val →
      ∃ d ∈ D.val, d.val ∈ M ∧ d.val.truncLeSeg γ = t)
    {qLe : I.InitialLe γ}
    (hmasterLe : IsMasterCondition {t : I.InitialLe γ | t.val ∈ M} (Subtype.val '' 𝒟Le) qLe) :
    IsMasterCondition {p : I.InitialLt β | p.val ∈ M} (Subtype.val '' 𝒟Lt)
      ⟨qLe.val, fun c hc ↦ qLe.property c (hγβ.trans_le hc)⟩ := by
  rw [isMasterCondition_iff]
  rintro _ ⟨D, hD, rfl⟩ r hrq
  have hr₀ : r.val.truncLeSeg γ ≤ qLe :=
    (CountableSupportPoset.truncLeSeg_mono γ (Subtype.coe_le_coe.mpr hrq)).trans_eq
      (CountableSupportPoset.truncLeSeg_coe_self qLe)
  obtain ⟨t, ⟨htE, htM⟩, s₀, hs₀r, hs₀t⟩ := isMasterCondition_iff.mp hmasterLe
    (I.projDenseLe hγβ D).val ⟨I.projDenseLe hγβ D, hproj_mem D hD, rfl⟩ (r.val.truncLeSeg γ) hr₀
  obtain ⟨d, hdD, hdM, hdt⟩ := hproj_wit D hD t htM htE
  have hd_eq_t : d.val = t.val := by
    rw [← hdt]; ext c; change d.val c = d.val.truncLe γ c
    by_cases hcγ : c ≤ γ
    · exact (d.val.truncLe_apply_of_le hcγ).symm
    · rw [d.val.truncLe_apply_of_gt (lt_of_not_ge hcγ)]
      by_cases hcβ : c < β
      · by_contra hne; exact hgap c (lt_of_not_ge hcγ) hcβ (hsupp d.val hdM hne)
      · exact d.property c (le_of_not_gt hcβ)
  let w : I.InitialLt β := ⟨CountableSupportPoset.spliceAfter γ s₀.val r.val, fun c hc ↦ by
    rw [CountableSupportPoset.spliceAfter_apply_of_gt (hγβ.trans_le hc), r.property c hc]⟩
  exact ⟨d, ⟨hdD, hdM⟩, compat_iff.mpr ⟨w,
    Subtype.mk_le_mk.mpr (CountableSupportPoset.spliceAfter_le_right
      ((CountableSupportPoset.truncLe_eq_self_of_initialLe s₀).trans_le
        (Subtype.coe_le_coe.mpr hs₀r))),
    Subtype.mk_le_mk.mpr (((CountableSupportPoset.spliceAfter_le_left s₀.property r.val).trans
      (Subtype.coe_le_coe.mpr hs₀t)).trans_eq hd_eq_t.symm)⟩⟩

private lemma shelah_greatest_le {Zα : Set α} {β₀ γ β : α} (hβ₀γ : β₀ ≤ γ) (hγβ : γ < β)
    (hgap : ∀ a, γ < a → a < β → a ∉ Zα) {q₀ : I.InitialLt β₀} {qγ : I.InitialLt γ}
    {pStar : I.InitialLt β} {yStar : Q γ} (hpStar_supp : support (pStar.val : ∀ a, Q a) ⊆ Zα)
    (hqγ_le : qγ ≤ I.spliceLt hβ₀γ q₀ (pStar.val.truncLt γ))
    (hyStar_le : I.StageLeLt γ qγ yStar (pStar.val γ)) :
    (⟨(I.upd qγ yStar).val, fun c hc ↦ (I.upd qγ yStar).property c
        (hγβ.trans_le hc)⟩ : I.InitialLt β) ≤
      I.spliceLt (hβ₀γ.trans hγβ.le) q₀ pStar :=
  Subtype.mk_le_mk.mpr fun a ↦ by
    rcases lt_trichotomy a γ with haγ | rfl | hγa
    · rw [CountableSupportCond.truncSeg_eq_of_forall_lt
          fun c hca ↦ I.upd_apply_of_lt (hca.trans haγ) qγ yStar,
        I.upd_apply_of_lt haγ]
      have hqa := Subtype.coe_le_coe.mpr hqγ_le a; rw [coe_spliceLt] at hqa
      by_cases haβ₀ : a < β₀
      · rw [CountableSupportPoset.splice_apply_of_lt haβ₀] at hqa
        rwa [CountableSupportPoset.splice_apply_of_lt haβ₀]
      · rw [CountableSupportPoset.splice_apply_of_ge (le_of_not_gt haβ₀),
          CountableSupportPoset.coe_truncLt, CountableSupportPoset.trunc_apply_of_lt haγ] at hqa
        rwa [CountableSupportPoset.splice_apply_of_ge (le_of_not_gt haβ₀)]
    · rw [← CountableSupportPoset.toInitialSegCond_truncLt, I.truncLt_upd, I.upd_apply_self,
        CountableSupportPoset.splice_apply_of_ge hβ₀γ]
      exact hyStar_le
    · have hp_top : pStar.val a = ⊤ := by
        by_cases haβ : a < β <;> [by_contra hne; exact pStar.property a (le_of_not_gt haβ)]
        exact hgap a hγa haβ (hpStar_supp hne)
      rw [CountableSupportPoset.splice_apply_of_ge (hβ₀γ.trans hγa.le), hp_top]
      exact I.stageLe_top a _ _

private lemma shelah_case_greatest (hmix : I.HasStageAntichainMixing)
    {M : Set (CountableSupportPoset I)} {Zα : Set α} {ZQ : ∀ a, Set (Q a)}
    {𝒟Lt : ∀ b, Set (DenseOpenSet (I.InitialLt b))}
    {𝒟Le : ∀ a, Set (DenseOpenSet (I.InitialLe a))}
    {β₀ γ β : α} (hβ₀γ : β₀ ≤ γ) (hγβ : γ < β)
    (σγ : Q γ → I.StageProperStrategy γ) (hσγ : ∀ x₀, (σγ x₀).IsWinningFrom x₀)
    (h𝒟Le_cnt : (𝒟Le γ).Countable) (h𝒟Le_ne : (𝒟Le γ).Nonempty)
    (hsupp : ∀ p ∈ M, support (p : ∀ a, Q a) ⊆ Zα) (hfiber : ∀ p ∈ M, p γ ∈ ZQ γ)
    (hM_upd : ∀ (r : I.InitialLt γ), r.val ∈ M → ∀ b ∈ ZQ γ, (I.upd r b).val ∈ M)
    (hgap : ∀ a, γ < a → a < β → a ∉ Zα)
    (hproj_mem : ∀ D ∈ 𝒟Lt β, I.projDenseLe hγβ D ∈ 𝒟Le γ)
    (hproj_wit : ∀ D ∈ 𝒟Lt β, ∀ t : I.InitialLe γ, t.val ∈ M → t ∈ (I.projDenseLe hγβ D).val →
      ∃ d ∈ D.val, d.val ∈ M ∧ d.val.truncLeSeg γ = t)
    (hdec_mem : ∀ E ∈ 𝒟Le γ, ∀ b ∈ ZQ γ, I.updDecisionDenseOpen E b ∈ 𝒟Lt γ)
    (hstrat_sub : ∀ x₀ ∈ ZQ γ, ∀ E : ℕ → DenseOpenSet (I.InitialLe γ), (∀ m, E m ∈ 𝒟Le γ) →
      ∀ n (k : Fin (n + 1)), ((σγ x₀).move n (fun j ↦ E j.val) k : Set (Q γ)) ⊆ ZQ γ)
    {q₀ : I.InitialLt β₀} {qγ : I.InitialLt γ} {pStar : I.InitialLt β}
    (hpStar_supp : support (pStar.val : ∀ a, Q a) ⊆ Zα)
    (hqγ_master : IsMasterCondition {u : I.InitialLt γ | u.val ∈ M} (Subtype.val '' 𝒟Lt γ) qγ)
    (hqγ_tr : qγ.val.truncLt β₀ = q₀)
    (hqγ_le : qγ ≤ I.spliceLt hβ₀γ q₀ (pStar.val.truncLt γ))
    (hloc : I.IsLocallyInBelow M (hβ₀γ.trans hγβ.le) q₀ pStar) :
    ∃ q : I.InitialLt β,
      IsMasterCondition {p : I.InitialLt β | p.val ∈ M} (Subtype.val '' 𝒟Lt β) q ∧
      q.val.truncLt β₀ = q₀ ∧ q ≤ I.spliceLt (hβ₀γ.trans hγβ.le) q₀ pStar := by
  obtain ⟨A, hAL, hA_anti, hA_pre⟩ := IsDenseBelow.exists_antichain_isPredenseBelow
    (I.isLocallyInBelow_step hβ₀γ hγβ.le hqγ_tr hqγ_le hloc)
  choose pWit hpWit_M _ hpWit_eq using fun w : A ↦ (hAL w.property).2
  obtain ⟨E, hE_range⟩ := h𝒟Le_cnt.exists_eq_range h𝒟Le_ne
  have hE_mem : ∀ m, E m ∈ 𝒟Le γ := fun m ↦ hE_range ▸ Set.mem_range_self m
  let xWit : A → Q γ := fun w ↦ (pWit w).val γ
  choose yWit hyWit_top hyWit_win using fun w : A ↦ (hσγ (xWit w)) E
  have hyWit_le_pStar : ∀ w : A, I.StageLeLt γ w.val (yWit w) (pStar.val γ) := fun w ↦ by
    have h2_raw := Subtype.coe_le_coe.mpr (hpWit_eq w).2 γ
    rw [coe_spliceLt, coe_spliceLt, CountableSupportPoset.splice_apply_of_ge le_rfl,
      CountableSupportPoset.splice_apply_of_ge le_rfl,
      show (CountableSupportPoset.splice γ w.val.val (pWit w).val).toCond.truncSeg γ =
        w.val.toInitialSegCond by
        rw [← CountableSupportPoset.toInitialSegCond_truncLt]
        exact congrArg InitialLt.toInitialSegCond
          (I.truncLt_spliceLt hγβ.le w.val (pWit w))] at h2_raw
    exact I.stageLeLt_trans (I.stageLeLt_mono le_top (hyWit_top w)) h2_raw
  obtain ⟨yStar, hyStar_le, hyStar_eq⟩ := hmix γ (pStar.val γ) A hA_anti yWit hyWit_le_pStar
  let qLe : I.InitialLe γ := I.upd qγ yStar
  have hq_tr_β₀ : qLe.val.truncLt β₀ = q₀ := by
    have h1 := congrArg (fun z : I.InitialLt γ ↦ z.val.trunc β₀) (I.truncLt_upd qγ yStar)
    change (qLe.val.trunc γ).trunc β₀ = qγ.val.trunc β₀ at h1
    rw [qLe.val.trunc_trunc_of_le hβ₀γ] at h1; exact (Subtype.ext h1).trans hqγ_tr
  have hqLe_master :
      IsMasterCondition {t : I.InitialLe γ | t.val ∈ M} (Subtype.val '' 𝒟Le γ) qLe := by
    rw [isMasterCondition_iff]
    rintro _ ⟨E₀, hE₀, rfl⟩ t htq
    obtain ⟨k, rfl⟩ : E₀ ∈ Set.range E := hE_range ▸ hE₀
    have ht_tr : t.val.truncLt γ ≤ qγ :=
      (CountableSupportPoset.truncLt_mono γ (Subtype.coe_le_coe.mpr htq)).trans_eq
        (I.truncLt_upd qγ yStar)
    obtain ⟨w, hwA, t₁, ht₁t, ht₁w⟩ := isPredenseBelow_iff.mp hA_pre (t.val.truncLt γ) ht_tr
    let s₁ : I.InitialLe γ := I.spliceLe t₁ t
    have hs₁t : s₁ ≤ t := Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_right
      ((CountableSupportPoset.trunc_eq_self_of_initialLt t₁).trans_le
        (Subtype.coe_le_coe.mpr ht₁t)))
    have hs₁_yWit : I.StageLeLt γ (s₁.val.truncLt γ) (s₁.val γ) (yWit ⟨w, hwA⟩) := by
      rw [I.truncLt_spliceLe, I.spliceLe_apply_self]
      have ht_yStar : I.StageLeLt γ (t.val.truncLt γ) (t.val γ) yStar := by
        have h := Subtype.coe_le_coe.mpr htq γ; rwa [I.upd_apply_self] at h
      exact I.stageLeLt_trans (I.stageLeLt_mono ht₁t ht_yStar)
        (I.stageLeLt_mono ht₁w (hyStar_eq ⟨w, hwA⟩).1)
    obtain ⟨t', ht's₁, b, hbU, ht'_b, hupd_Ek⟩ := hyWit_win ⟨w, hwA⟩ k s₁ hs₁_yWit
    obtain ⟨n, hkn, hb_move⟩ := Set.mem_iUnion₂.mp hbU
    have hbZ : b ∈ ZQ γ :=
        hstrat_sub (xWit ⟨w, hwA⟩) (hfiber (pWit ⟨w, hwA⟩).val (hpWit_M ⟨w, hwA⟩))
      E hE_mem n ⟨k, Nat.lt_succ_of_le hkn⟩ hb_move
    obtain ⟨u, ⟨huH, huM⟩, t'', ht''t', ht''u⟩ := isMasterCondition_iff.mp hqγ_master
      (I.updDecisionDenseOpen (E k) b).val
      ⟨I.updDecisionDenseOpen (E k) b, hdec_mem (E k) (hE_mem k) b hbZ, rfl⟩ (t'.val.truncLt γ)
      ((CountableSupportPoset.truncLt_mono γ (Subtype.coe_le_coe.mpr (ht's₁.trans hs₁t))).trans
        ht_tr)
    have hupd_u : I.upd u b ∈ (E k).val :=
      huH.resolve_right fun hno ↦ hno t'' ht''u ((E k).property.2
          (I.upd_mono_left ht''t' b) hupd_Ek)
    exact ⟨I.upd u b, ⟨hupd_u, hM_upd u huM b hbZ⟩,
      compat_iff.mpr ⟨I.upd t'' (t'.val γ),
        ((I.upd_mono_left ht''t' (t'.val γ)).trans_eq (I.upd_truncLt_self t')).trans
          (ht's₁.trans hs₁t),
        I.upd_le_upd ht''u (I.stageLeLt_mono ht''t' ht'_b)⟩⟩
  exact ⟨⟨qLe.val, fun c hc ↦ qLe.property c (hγβ.trans_le hc)⟩,
    masterLt_of_masterLe I hγβ hsupp hgap hproj_mem hproj_wit hqLe_master, hq_tr_β₀,
    I.shelah_greatest_le hβ₀γ hγβ hgap hpStar_supp hqγ_le (hyStar_le qγ)⟩

private lemma isAntichain_range_spliceLt {b a : α} (hba : b ≤ a) {A : Set (I.InitialLt b)}
    (hanti : IsAntichain Compat A) (cur : I.InitialLt a) :
    IsAntichain Compat (Set.range fun w : A ↦ I.spliceLt hba w.val cur) := by
  rw [isAntichain_compat_iff]
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne ⟨z, hz₁, hz₂⟩
  exact isAntichain_compat_iff.mp hanti w₁.property w₂.property
    (fun h ↦ hne (congrArg (fun w : A ↦ I.spliceLt hba w.val cur) (Subtype.ext h)))
    (compat_iff.mpr ⟨z.val.truncLt b,
      (CountableSupportPoset.truncLt_mono b (Subtype.coe_le_coe.mpr hz₁)).trans_eq
        (I.truncLt_spliceLt hba w₁.val cur),
      (CountableSupportPoset.truncLt_mono b (Subtype.coe_le_coe.mpr hz₂)).trans_eq
        (I.truncLt_spliceLt hba w₂.val cur)⟩)

private lemma shelah_limit_denseBelow {M : Set (CountableSupportPoset I)}
    {𝒟Lt : ∀ b, Set (DenseOpenSet (I.InitialLt b))} {b β : α} (hbβ : b < β)
    {D : DenseOpenSet (I.InitialLt β)}
    (hslice_mem : ∀ p : I.InitialLt β, p.val ∈ M → I.sliceDenseLt hbβ D p ∈ 𝒟Lt b)
    (hslice_wit : ∀ p : I.InitialLt β, p.val ∈ M → ∀ s : I.InitialLt b, s.val ∈ M →
      (∃ d ∈ D.val, d ≤ I.spliceLt hbβ.le s p ∧ d.val.truncLt b = s) →
      ∃ d ∈ D.val, d.val ∈ M ∧ d ≤ I.spliceLt hbβ.le s p ∧ d.val.truncLt b = s)
    {qn : I.InitialLt b} {pn : I.InitialLt β}
    (hqn_master : IsMasterCondition {u : I.InitialLt b | u.val ∈ M} (Subtype.val '' 𝒟Lt b) qn)
    (hloc : I.IsLocallyInBelow M hbβ.le qn pn) :
    IsDenseBelow qn {w : I.InitialLt b | w ≤ qn ∧
      ∃ d : I.InitialLt β, d ∈ D.val ∧ d.val ∈ M ∧ w ≤ d.val.truncLt b ∧
        I.spliceLt hbβ.le w d ≤ I.spliceLt hbβ.le w pn} :=
  isDenseBelow_iff.mpr fun v hvqn ↦ by
    obtain ⟨u, huv, huqn, p, hpM, hup, heq⟩ := isDenseBelow_iff.mp hloc v hvqn
    obtain ⟨s, ⟨hsE, hsM⟩, w, hwu, hws⟩ := isMasterCondition_iff.mp hqn_master
      (I.sliceDenseLt hbβ D p).val ⟨I.sliceDenseLt hbβ D p, hslice_mem p hpM, rfl⟩ u huqn
    have hsp : Compat s (p.val.truncLt b) := compat_iff.mpr ⟨w, hws, hwu.trans hup⟩
    obtain ⟨d, hdD, hdM, hd_le, hd_tr⟩ := hslice_wit p hpM s hsM
      (hsE.resolve_right (not_not.mpr hsp))
    have hw_tr_s : w.val.trunc b ≤ s.val.trunc b := by
      rw [CountableSupportPoset.trunc_eq_self_of_initialLt w,
        CountableSupportPoset.trunc_eq_self_of_initialLt s]; exact Subtype.coe_le_coe.mpr hws
    have hw_tr_u : w.val.trunc b ≤ u.val.trunc b := by
      rw [CountableSupportPoset.trunc_eq_self_of_initialLt w,
        CountableSupportPoset.trunc_eq_self_of_initialLt u]; exact Subtype.coe_le_coe.mpr hwu
    have hsd : I.spliceLt hbβ.le s d = d := Subtype.ext (CountableSupportPoset.ext fun c ↦ by
      by_cases hcb : c < b
      · rw [coe_spliceLt, CountableSupportPoset.splice_apply_of_lt hcb, ← hd_tr,
          CountableSupportPoset.coe_truncLt, CountableSupportPoset.trunc_apply_of_lt hcb]
      · exact CountableSupportPoset.splice_apply_of_ge (le_of_not_gt hcb) s.val d.val)
    have h1 : I.spliceLt hbβ.le w d ≤ I.spliceLt hbβ.le w p :=
      Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_splice_of_le_left hw_tr_s
        (Subtype.coe_le_coe.mpr (hsd.trans_le hd_le)))
    have h2 : I.spliceLt hbβ.le w p ≤ I.spliceLt hbβ.le w pn :=
      Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_splice_of_le_left hw_tr_u
        (Subtype.coe_le_coe.mpr heq.2))
    exact ⟨w, hwu.trans huv, (hwu.trans huv).trans hvqn, d, hdD, hdM, hws.trans_eq hd_tr.symm,
      h1.trans h2⟩

private lemma trunc_le_trunc_of_forall_lt {a : α} {x y : CountableSupportPoset I}
    (h : ∀ c < a, I.StageLe c (x.toCond.truncSeg c) (x c) (y c)) :
    x.trunc a ≤ y.trunc a := fun c ↦ by
  by_cases hca : c < a
  · rw [show (x.trunc a).toCond.truncSeg c = x.toCond.truncSeg c from
      Subtype.ext (x.toCond.trunc_trunc_of_le hca.le),
      CountableSupportPoset.trunc_apply_of_lt hca, CountableSupportPoset.trunc_apply_of_lt hca]
    exact h c hca
  · rw [CountableSupportPoset.trunc_apply_of_ge (le_of_not_gt hca) y]
    exact I.stageLe_top c _ _

private lemma exists_cofinal_limit_cond {Zα : Set α} {β : α}
    {f : ℕ → α} (hf_mono : StrictMono f) (hf_lt : ∀ n, f n < β)
    (hf_cof : ∀ a ∈ Zα, f 0 ≤ a → a < β → ∃ n, a < f n)
    (qSeq : ∀ n : ℕ, I.InitialLt (f n)) (pSeq : ℕ → I.InitialLt β)
    (hpSeq_supp : ∀ n, support ((pSeq (n + 1)).val : ∀ a, Q a) ⊆ Zα)
    (hq_step_tr : ∀ k, (qSeq (k + 1)).val.truncLt (f k) = qSeq k)
    (hq_step_le : ∀ k, qSeq (k + 1) ≤
      I.spliceLt (hf_mono (Nat.lt_succ_self k)).le (qSeq k) ((pSeq (k + 1)).val.truncLt (f (k +
          1))))
    (hp_step_le : ∀ k (qb : I.InitialLt (f k)),
      I.spliceLt (hf_lt k).le qb (pSeq (k + 1)) ≤ I.spliceLt (hf_lt k).le qb (pSeq k)) :
    ∃ q : I.InitialLt β, (∀ n, q.val.truncLt (f n) = qSeq n) ∧
      ∀ n, q ≤ I.spliceLt (hf_lt n).le (qSeq n) (pSeq (n + 1)) := by
  classical
  have hqSeq_coherent : ∀ {m n : ℕ}, m ≤ n → (qSeq n).val.truncLt (f m) = qSeq m := by
    intro m n hmn; induction hmn with
    | refl => exact CountableSupportPoset.truncLt_coe_self (qSeq m)
    | @step k hmk ihk =>
      have h1 := congrArg (fun z : I.InitialLt (f k) ↦ z.val.truncLt (f m)) (hq_step_tr k)
      change ((qSeq (k + 1)).val.trunc (f k)).truncLt (f m) = (qSeq k).val.truncLt (f m) at h1
      exact (Subtype.ext ((qSeq (k + 1)).val.trunc_trunc_of_le (hf_mono.monotone hmk)).symm).trans
        (h1.trans ihk)
  let qFun : ∀ a : α, Q a := fun a ↦
    if ha : ∃ n : ℕ, a < f n then (qSeq (Classical.choose ha)).val a else ⊤
  have hqFun_lt : ∀ {n : ℕ} {a : α}, a < f n → qFun a = (qSeq n).val a := fun {n a} ha ↦ by
    have hex : ∃ m : ℕ, a < f m := ⟨n, ha⟩
    change dite (∃ m : ℕ, a < f m) _ _ = _; rw [dite_eq_left hex]
    let m := Classical.choose hex
    have ham : a < f m := Classical.choose_spec hex
    rcases le_total m n with hmn | hnm <;>
      [simpa [ham] using (congrArg (fun z : I.InitialLt (f m) ↦ z.val a) (hqSeq_coherent hmn)).symm;
       simpa [ha] using congrArg (fun z : I.InitialLt (f n) ↦ z.val a) (hqSeq_coherent hnm)]
  have hqFun_cnt : (support qFun).Countable :=
    (Set.countable_iUnion fun n ↦ (qSeq n).val.toCond.countable_support').mono fun a ha ↦ by
      by_cases hex : ∃ n : ℕ, a < f n <;>
        [exact let ⟨n, han⟩ := hex;
          Set.mem_iUnion.mpr ⟨n, fun htop ↦ ha ((hqFun_lt han).trans htop)⟩;
         exact False.elim (ha (dite_eq_right hex))]
  let q : I.InitialLt β := ⟨⟨⟨qFun, hqFun_cnt⟩⟩, fun _ hc ↦
    dite_eq_right (fun ⟨n, hcn⟩ ↦ not_lt.mpr hc (hcn.trans (hf_lt n)))⟩
  have hq_trunc : ∀ n : ℕ, q.val.truncLt (f n) = qSeq n := fun n ↦
    Subtype.ext (CountableSupportPoset.ext fun a ↦ by
      by_cases han : a < f n
      · rw [CountableSupportPoset.coe_truncLt, CountableSupportPoset.trunc_apply_of_lt han]
        exact hqFun_lt han
      · rw [CountableSupportPoset.coe_truncLt,
          CountableSupportPoset.trunc_apply_of_ge (le_of_not_gt han),
          (qSeq n).property a (le_of_not_gt han)])
  refine ⟨q, hq_trunc, fun n ↦ ?_⟩
  have hsp_step : ∀ k : ℕ,
      I.spliceLt (hf_lt (n + k + 1)).le (qSeq (n + k + 1)) (pSeq (n + k + 1)) ≤
        I.spliceLt (hf_lt (n + k)).le (qSeq (n + k)) (pSeq (n + k + 1)) := fun k ↦
    Subtype.mk_le_mk.mpr fun a ↦ by
      by_cases ha1 : a < f (n + k + 1)
      · rw [CountableSupportCond.truncSeg_eq_of_forall_lt fun c hca ↦
            CountableSupportPoset.splice_apply_of_lt (hca.trans ha1) _ _,
          CountableSupportPoset.splice_apply_of_lt ha1]
        have h := Subtype.coe_le_coe.mpr (hq_step_le (n + k)) a; rw [coe_spliceLt] at h
        by_cases ha0 : a < f (n + k)
        · rw [CountableSupportPoset.splice_apply_of_lt ha0] at h
          rwa [CountableSupportPoset.splice_apply_of_lt ha0]
        · rw [CountableSupportPoset.splice_apply_of_ge (le_of_not_gt ha0),
            CountableSupportPoset.coe_truncLt, CountableSupportPoset.trunc_apply_of_lt ha1] at h
          rwa [CountableSupportPoset.splice_apply_of_ge (le_of_not_gt ha0)]
      · rw [CountableSupportPoset.splice_apply_of_ge (le_of_not_gt ha1),
          CountableSupportPoset.splice_apply_of_ge
            ((hf_mono (Nat.lt_succ_self (n + k))).le.trans (le_of_not_gt ha1))]
        exact I.stageLe_refl a _ _
  have hchain : ∀ k : ℕ, I.spliceLt (hf_lt (n + k)).le (qSeq (n + k)) (pSeq (n + k + 1)) ≤
      I.spliceLt (hf_lt n).le (qSeq n) (pSeq (n + 1)) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ihk =>
      exact ((hp_step_le (n + k + 1) (qSeq (n + k + 1))).trans (hsp_step k)).trans ihk
  refine Subtype.mk_le_mk.mpr fun a ↦ ?_
  by_cases han : a < f n
  · rw [CountableSupportCond.truncSeg_eq_of_forall_lt
        (q := (CountableSupportPoset.splice (f n) (qSeq n).val (pSeq (n + 1)).val).toCond)
        fun c hca ↦ (hqFun_lt (hca.trans han)).trans
          (CountableSupportPoset.splice_apply_of_lt (hca.trans han) _ _).symm,
      show q.val a = (qSeq n).val a from hqFun_lt han, CountableSupportPoset.splice_apply_of_lt han]
    exact I.stageLe_refl a _ _
  · by_cases haZ : a ∈ Zα ∧ a < β
    · obtain ⟨m, ham⟩ := hf_cof a haZ.1
        ((hf_mono.monotone (Nat.zero_le n)).trans (le_of_not_gt han)) haZ.2
      let k := max m n - n
      have hak : a < f (n + k) := ham.trans_le (hf_mono.monotone (by omega))
      have hch := Subtype.coe_le_coe.mpr (hchain k) a
      rw [coe_spliceLt, coe_spliceLt, CountableSupportPoset.splice_apply_of_lt hak] at hch
      rw [CountableSupportCond.truncSeg_eq_of_forall_lt
          (q := (CountableSupportPoset.splice (f (n + k)) (qSeq (n + k)).val
            (pSeq (n + k + 1)).val).toCond) fun c hca ↦ (hqFun_lt (hca.trans hak)).trans
            (CountableSupportPoset.splice_apply_of_lt (hca.trans hak) _ _).symm,
        show q.val a = (qSeq (n + k)).val a from hqFun_lt hak]
      exact hch
    · have hp_top : (pSeq (n + 1)).val a = ⊤ := by
        by_cases haβ : a < β <;> [by_contra hne; exact (pSeq (n + 1)).property a (le_of_not_gt haβ)]
        exact haZ ⟨hpSeq_supp n hne, haβ⟩
      rw [CountableSupportPoset.splice_apply_of_ge (le_of_not_gt han), hp_top]
      exact I.stageLe_top a _ _

end Helpers

section TransfiniteGlue
variable {α : Type u} [LinearOrder α] [WellFoundedLT α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

private noncomputable def glueCoord (hmix : I.HasStageAntichainMixing) (Zα : Set α)
    {b β : α} (p₀ : I.InitialLt β) {A : Set (I.InitialLt b)} (hanti : IsAntichain Compat A)
    (dExt : I.InitialLt b → I.InitialLt β) (a : α) (prev : ∀ c < a, Q c) : Q a := by
  classical
  let curFun : ∀ c : α, Q c := fun c ↦ if hc : c < a then prev c hc else ⊤
  exact if hcond : (a ∈ Zα ∧ b ≤ a ∧ a < β) ∧ (support curFun).Countable then
    let cur : I.InitialLt a := ⟨⟨⟨curFun, hcond.2⟩⟩, fun _ hca ↦ dite_eq_right (not_lt.mpr hca)⟩
    let uMap : A → I.InitialLt a := fun w ↦ I.spliceLt hcond.1.2.1 w.val cur
    have hanti' : IsAntichain Compat (Set.range uMap) :=
      I.isAntichain_range_spliceLt hcond.1.2.1 hanti cur
    let yFam : Set.range uMap → Q a := fun v ↦ (dExt (v.val.val.truncLt b)).val a
    if hmix_hyp : ∀ v : Set.range uMap, I.StageLeLt a v.val (yFam v) (p₀.val a) then
      Classical.choose (hmix a (p₀.val a) (Set.range uMap) hanti' yFam hmix_hyp)
    else ⊤
  else ⊤

private lemma glueAntichainAbove (hmix : I.HasStageAntichainMixing) {Zα : Set α}
    (hZα_cnt : Zα.Countable) {b β : α} (hbβ : b < β) (p₀ : I.InitialLt β)
    (hp₀_supp : support (p₀.val : ∀ a, Q a) ⊆ Zα) {A : Set (I.InitialLt b)}
    (hanti : IsAntichain Compat A) (d : A → I.InitialLt β)
    (hd_supp : ∀ w : A, support ((d w).val : ∀ a, Q a) ⊆ Zα)
    (hd_le : ∀ w : A, I.spliceLt hbβ.le w.val (d w) ≤ I.spliceLt hbβ.le w.val p₀) :
    ∃ p₁ : I.InitialLt β, support (p₁.val : ∀ a, Q a) ⊆ Zα ∧
      (∀ q_b : I.InitialLt b, I.spliceLt hbβ.le q_b p₁ ≤ I.spliceLt hbβ.le q_b p₀) ∧
      ∀ w : A, AntisymmRel (· ≤
          ·) (I.spliceLt hbβ.le w.val p₁) (I.spliceLt hbβ.le w.val (d w)) := by
  classical
  let dExt : I.InitialLt b → I.InitialLt β := fun s ↦ if hs : s ∈ A then d ⟨s, hs⟩ else p₀
  have hdExt_mem : ∀ w : A, dExt w.val = d w := fun w ↦ dite_eq_left w.property
  let g : ∀ a : α, Q a := (wellFounded_lt (α := α)).fix (I.glueCoord hmix Zα p₀ hanti dExt)
  have hg_eq : ∀ a : α, g a = I.glueCoord hmix Zα p₀ hanti dExt a (fun c _ ↦ g c) :=
    (wellFounded_lt (α := α)).fix_eq _
  have hg_out : ∀ a : α, ¬ (a ∈ Zα ∧ b ≤ a ∧ a < β) → g a = ⊤ := fun a hnot ↦ by
    rw [hg_eq a]; exact dite_eq_right (fun h ↦ hnot h.1)
  have hg_supp : support g ⊆ Zα := fun a ha ↦ by by_contra haZ; exact ha (hg_out a fun h ↦ haZ h.1)
  let p₁ : I.InitialLt β := ⟨⟨⟨g, hZα_cnt.mono hg_supp⟩⟩,
    fun c hc ↦ hg_out c fun h ↦ not_lt.mpr hc h.2.2⟩
  have hmain : ∀ a : α, (b ≤ a → ∀ r : I.InitialLt a, I.StageLeLt a r (p₁.val a) (p₀.val a)) ∧
      ∀ w : A,
        I.StageLe a ((CountableSupportPoset.splice b w.val.val p₁.val).toCond.truncSeg a)
          (CountableSupportPoset.splice b w.val.val p₁.val a)
          (CountableSupportPoset.splice b w.val.val (d w).val a) ∧
        I.StageLe a ((CountableSupportPoset.splice b w.val.val (d w).val).toCond.truncSeg a)
          (CountableSupportPoset.splice b w.val.val (d w).val a)
          (CountableSupportPoset.splice b w.val.val p₁.val a) := fun a ↦ by
    induction a using (wellFounded_lt (α := α)).induction with
    | h a ih =>
      by_cases hab : a < b
      · refine ⟨fun hba ↦ False.elim (not_le_of_gt hab hba), fun w ↦ ?_⟩
        rw [CountableSupportPoset.splice_apply_of_lt hab,
          CountableSupportPoset.splice_apply_of_lt hab]
        exact ⟨I.stageLe_refl a _ _, I.stageLe_refl a _ _⟩
      · have hba : b ≤ a := le_of_not_gt hab
        by_cases hdom : a ∈ Zα ∧ a < β
        · let curFun : ∀ c : α, Q c := fun c ↦ if hc : c < a then g c else ⊤
          have hcond : (a ∈ Zα ∧ b ≤ a ∧ a < β) ∧ (support curFun).Countable :=
            ⟨⟨hdom.1, hba, hdom.2⟩, (hZα_cnt.mono hg_supp).mono fun c hc ↦ by
              by_cases hca : c < a
              · have hval : curFun c = g c := dite_eq_left hca
                simpa [mem_support_iff, hval] using hc
              · exact False.elim (hc (dite_eq_right hca))⟩
          let cur : I.InitialLt a := ⟨⟨⟨curFun, hcond.2⟩⟩,
            fun _ hca ↦ dite_eq_right (not_lt.mpr hca)⟩
          have hcur_eq : cur = p₁.val.truncLt a := Subtype.ext (CountableSupportPoset.ext fun c ↦ by
            by_cases hca : c < a
            · rw [CountableSupportPoset.coe_truncLt, CountableSupportPoset.trunc_apply_of_lt hca]
              exact dite_eq_left hca
            · rw [CountableSupportPoset.coe_truncLt,
                CountableSupportPoset.trunc_apply_of_ge (le_of_not_gt hca)]
              exact dite_eq_right hca)
          let uMap : A → I.InitialLt a := fun w ↦ I.spliceLt hba w.val cur
          have hu_eq : ∀ w : A, (uMap w).val =
              (CountableSupportPoset.splice b w.val.val p₁.val).trunc a :=
            fun w ↦ by
              rw [show uMap w = I.spliceLt hba w.val (p₁.val.truncLt a) from hcur_eq ▸ rfl]
              ext c; change CountableSupportPoset.splice b w.val.val (p₁.val.trunc a) c = _
              by_cases hca : c < a
              · by_cases hcb : c < b <;> [simp [hca, hcb]; simp [hca, le_of_not_gt hcb]]
              · simp [le_of_not_gt hca, hba.trans (le_of_not_gt hca)]
          have huMap_le_dw : ∀ w : A,
              (uMap w).val ≤ (CountableSupportPoset.splice b w.val.val (d w).val).trunc a ∧
              (CountableSupportPoset.splice b w.val.val (d w).val).trunc a ≤ (uMap w).val :=
                  fun w ↦ by
            rw [hu_eq w]
            exact ⟨I.trunc_le_trunc_of_forall_lt fun c hca ↦ ((ih c hca).2 w).1,
              I.trunc_le_trunc_of_forall_lt fun c hca ↦ ((ih c hca).2 w).2⟩
          have hu_seg2 : ∀ w : A, (uMap w).toInitialSegCond = (uMap w).val.toCond.truncSeg a :=
            fun w ↦ Subtype.ext <| by
              rw [CountableSupportCond.coe_truncSeg, ← CountableSupportPoset.toCond_trunc,
                CountableSupportPoset.trunc_eq_self_of_initialLt (uMap w)]; rfl
          let yFam : Set.range uMap → Q a := fun v ↦ (dExt (v.val.val.truncLt b)).val a
          have hmix_hyp : ∀ v : Set.range uMap, I.StageLeLt a v.val (yFam v) (p₀.val a) := by
            rintro ⟨_, ⟨w, rfl⟩⟩
            change I.StageLeLt a (uMap w) ((dExt ((uMap w).val.truncLt b)).val a) (p₀.val a)
            rw [I.truncLt_spliceLt hba w.val cur, hdExt_mem w]
            have hdw_p₀ := Subtype.coe_le_coe.mpr (hd_le w) a
            rw [coe_spliceLt, coe_spliceLt, CountableSupportPoset.splice_apply_of_ge hba,
              CountableSupportPoset.splice_apply_of_ge hba] at hdw_p₀
            have htr : (uMap w).val.trunc a ≤
                (CountableSupportPoset.splice b w.val.val (d w).val).trunc a :=
              (CountableSupportPoset.trunc_eq_self_of_initialLt (uMap w)).trans_le
                (huMap_le_dw w).1
            have hmono := CountableSupportPoset.stageLe_mono_of_trunc_le htr hdw_p₀
            rwa [← hu_seg2 w] at hmono
          have hanti' : IsAntichain Compat (Set.range uMap) :=
            I.isAntichain_range_spliceLt hba hanti cur
          have hga_spec : (∀ r : I.InitialLt a, I.StageLeLt a r (p₁.val a) (p₀.val a)) ∧
              ∀ v : Set.range uMap,
                I.StageLeLt a v.val (p₁.val a) (yFam v) ∧
                    I.StageLeLt a v.val (yFam v) (p₁.val a) := by
            have hga : p₁.val a = Classical.choose
                (hmix a (p₀.val a) (Set.range uMap) hanti' yFam hmix_hyp) := by
              change g a = _; rw [hg_eq a]; dsimp only [glueCoord]
              rw [dite_eq_left hcond, dite_eq_left hmix_hyp]
            rw [hga]
            exact Classical.choose_spec (hmix a (p₀.val a) (Set.range uMap) hanti' yFam hmix_hyp)
          refine ⟨fun _ ↦ hga_spec.1, fun w ↦ ?_⟩
          rw [CountableSupportPoset.splice_apply_of_ge hba,
            CountableSupportPoset.splice_apply_of_ge hba]
          have hv_spec := hga_spec.2 ⟨uMap w, w, rfl⟩
          change I.StageLeLt a (uMap w) (p₁.val a) ((dExt ((uMap w).val.truncLt b)).val a) ∧
            I.StageLeLt a (uMap w) ((dExt ((uMap w).val.truncLt b)).val a) (p₁.val a) at hv_spec
          rw [I.truncLt_spliceLt hba w.val cur, hdExt_mem w] at hv_spec
          have hu_seg : (uMap w).toInitialSegCond =
              (CountableSupportPoset.splice b w.val.val p₁.val).toCond.truncSeg a :=
            (hu_seg2 w).trans (by
              rw [hu_eq w]
              exact Subtype.ext
                ((CountableSupportPoset.splice b w.val.val p₁.val).toCond.trunc_trunc_of_le
                le_rfl))
          have htr2 : (CountableSupportPoset.splice b w.val.val (d w).val).trunc a ≤
              (uMap w).val.trunc a :=
            (huMap_le_dw w).2.trans_eq
              (CountableSupportPoset.trunc_eq_self_of_initialLt (uMap w)).symm
          exact ⟨hu_seg ▸ hv_spec.1,
            CountableSupportPoset.stageLe_mono_of_trunc_le htr2 ((hu_seg2 w) ▸ hv_spec.2)⟩
        · have hp₁_top : p₁.val a = ⊤ := hg_out a fun h ↦ hdom ⟨h.1, h.2.2⟩
          have hp₀_top : p₀.val a = ⊤ := by
            by_cases haβ : a < β <;> [by_contra hne; exact p₀.property a (le_of_not_gt haβ)]
            exact hdom ⟨hp₀_supp hne, haβ⟩
          refine ⟨fun _ _ ↦ by rw [hp₀_top]; exact I.stageLe_top a _ _, fun w ↦ ?_⟩
          have hdw_top : (d w).val a = ⊤ := by
            by_cases haβ : a < β <;> [by_contra hne; exact (d w).property a (le_of_not_gt haβ)]
            exact hdom ⟨hd_supp w hne, haβ⟩
          rw [CountableSupportPoset.splice_apply_of_ge hba,
            CountableSupportPoset.splice_apply_of_ge hba, hp₁_top, hdw_top]
          exact ⟨I.stageLe_top a _ _, I.stageLe_top a _ _⟩
  refine ⟨p₁, hg_supp, fun q_b ↦ Subtype.mk_le_mk.mpr fun a ↦ ?_,
    fun w ↦ ⟨Subtype.mk_le_mk.mpr fun a ↦ ((hmain a).2 w).1,
      Subtype.mk_le_mk.mpr fun a ↦ ((hmain a).2 w).2⟩⟩
  by_cases hab : a < b
  · rw [CountableSupportPoset.splice_apply_of_lt hab,
      CountableSupportPoset.splice_apply_of_lt hab]
    exact I.stageLe_refl a _ _
  · rw [CountableSupportPoset.splice_apply_of_ge (le_of_not_gt hab),
      CountableSupportPoset.splice_apply_of_ge (le_of_not_gt hab)]
    exact (hmain a).1 (le_of_not_gt hab) ((I.spliceLt hbβ.le q_b p₁).val.truncLt a)

private lemma shelah_case_limit (hmix : I.HasStageAntichainMixing)
    {M : Set (CountableSupportPoset I)} {Zα : Set α}
    {𝒟Lt : ∀ b, Set (DenseOpenSet (I.InitialLt b))} (hZα_cnt : Zα.Countable)
    {β₀ β : α} (hβ₀β : β₀ < β) (h𝒟_cnt : (𝒟Lt β).Countable) (h𝒟_ne : (𝒟Lt β).Nonempty)
    (hsupp : ∀ p ∈ M, support (p : ∀ a, Q a) ⊆ Zα)
    (hslice_mem : ∀ b ∈ Zα, ∀ (hb : b < β), ∀ D ∈ 𝒟Lt β, ∀ p : I.InitialLt β, p.val ∈ M →
      I.sliceDenseLt hb D p ∈ 𝒟Lt b)
    (hslice_wit : ∀ b ∈ Zα, ∀ (hb : b < β), ∀ D ∈ 𝒟Lt β, ∀ p : I.InitialLt β, p.val ∈ M →
      ∀ s : I.InitialLt b, s.val ∈ M →
        (∃ d ∈ D.val, d ≤ I.spliceLt hb.le s p ∧ d.val.truncLt b = s) →
        ∃ d ∈ D.val, d.val ∈ M ∧ d ≤ I.spliceLt hb.le s p ∧ d.val.truncLt b = s)
    (f : ℕ → α) (hf0 : f 0 = β₀) (hf_mono : StrictMono f)
    (hf_Z : ∀ n, f n ∈ Zα) (hf_lt : ∀ n, f n < β)
    (hf_cof : ∀ a ∈ Zα, β₀ ≤ a → a < β → ∃ n, a < f n)
    (ih : ∀ n (q_n : I.InitialLt (f n)) (p_n : I.InitialLt β),
      support (p_n.val : ∀ a, Q a) ⊆ Zα →
      IsMasterCondition {u : I.InitialLt (f n) | u.val ∈ M} (Subtype.val '' 𝒟Lt (f n)) q_n →
      I.IsLocallyInBelow M (hf_lt n).le q_n p_n →
      ∃ q_next : I.InitialLt (f (n + 1)),
        IsMasterCondition {u : I.InitialLt (f (n + 1)) | u.val ∈ M}
          (Subtype.val '' 𝒟Lt (f (n + 1))) q_next ∧
        q_next.val.truncLt (f n) = q_n ∧
        q_next ≤ I.spliceLt (hf_mono (Nat.lt_succ_self n)).le q_n (p_n.val.truncLt (f (n + 1))))
    {q₀ : I.InitialLt β₀} {pStar : I.InitialLt β}
    (hpStar_supp : support (pStar.val : ∀ a, Q a) ⊆ Zα)
    (hq₀_master : IsMasterCondition {u : I.InitialLt β₀ | u.val ∈ M} (Subtype.val '' 𝒟Lt β₀) q₀)
    (hloc : I.IsLocallyInBelow M hβ₀β.le q₀ pStar) :
    ∃ q : I.InitialLt β,
      IsMasterCondition {p : I.InitialLt β | p.val ∈ M} (Subtype.val '' 𝒟Lt β) q ∧
      q.val.truncLt β₀ = q₀ ∧ q ≤ I.spliceLt hβ₀β.le q₀ pStar := by
  subst hf0; classical
  obtain ⟨Dseq, hDseq_range⟩ := h𝒟_cnt.exists_eq_range h𝒟_ne
  have hDseq_mem : ∀ n, Dseq n ∈ 𝒟Lt β := fun n ↦ hDseq_range ▸ Set.mem_range_self n
  let State : ℕ → Type (max u v) := fun n ↦
    {st : I.InitialLt (f n) × I.InitialLt β //
      support (st.2.val : ∀ a, Q a) ⊆ Zα ∧
      IsMasterCondition {u : I.InitialLt (f n) | u.val ∈ M} (Subtype.val '' 𝒟Lt (f n)) st.1 ∧
      I.IsLocallyInBelow M (hf_lt n).le st.1 st.2}
  have hex_next : ∀ (n : ℕ) (st : State n),
      ∃ ns : State (n + 1) × Set (I.InitialLt (f n)) × (I.InitialLt (f n) → I.InitialLt β),
        IsAntichain Compat ns.2.1 ∧ IsPredenseBelow st.val.1 ns.2.1 ∧
        ns.1.val.1.val.truncLt (f n) = st.val.1 ∧
        ns.1.val.1 ≤ I.spliceLt (hf_mono (Nat.lt_succ_self n)).le st.val.1
          (ns.1.val.2.val.truncLt (f (n + 1))) ∧
        (∀ qb : I.InitialLt (f n),
          I.spliceLt (hf_lt n).le qb ns.1.val.2 ≤ I.spliceLt (hf_lt n).le qb st.val.2) ∧
        ∀ w ∈ ns.2.1, ns.2.2 w ∈ (Dseq n).val ∧ (ns.2.2 w).val ∈ M ∧
          I.spliceLt (hf_lt n).le w ns.1.val.2 ≤ I.spliceLt (hf_lt n).le w (ns.2.2 w) ∧
          w ≤ (ns.2.2 w).val.truncLt (f n) := fun n st ↦ by
    obtain ⟨A, hAW, hA_anti, hA_pre⟩ := IsDenseBelow.exists_antichain_isPredenseBelow
      (I.shelah_limit_denseBelow (hf_lt n)
        (hslice_mem (f n) (hf_Z n) (hf_lt n) (Dseq n) (hDseq_mem n))
        (hslice_wit (f n) (hf_Z n) (hf_lt n) (Dseq n)
            (hDseq_mem n)) st.property.2.1 st.property.2.2)
    choose dWit hdWit_D hdWit_M hdWit_tr hdWit_le using fun w : A ↦ (hAW w.property).2
    let dMap : I.InitialLt (f n) → I.InitialLt β := fun w ↦ if hw : w ∈ A then dWit ⟨w, hw⟩ else ⊤
    obtain ⟨pNext, hpNext_supp, hpNext_le, hpNext_eq⟩ := I.glueAntichainAbove hmix hZα_cnt
      (hf_lt n) st.val.2 st.property.1 hA_anti dWit (fun w ↦ hsupp (dWit w).val
          (hdWit_M w)) hdWit_le
    have hpNext_loc_qn : I.IsLocallyInBelow M (hf_lt n).le st.val.1 pNext :=
      isDenseBelow_iff.mpr fun v hvqn ↦ by
        obtain ⟨w, hwA, u, huv, huw⟩ := isPredenseBelow_iff.mp hA_pre v hvqn
        have hu_tr : u.val.trunc (f n) ≤ w.val.trunc (f n) := by
          rw [CountableSupportPoset.trunc_eq_self_of_initialLt u,
            CountableSupportPoset.trunc_eq_self_of_initialLt w]; exact Subtype.coe_le_coe.mpr huw
        exact ⟨u, huv, huv.trans hvqn, dWit ⟨w, hwA⟩, hdWit_M ⟨w, hwA⟩,
          huw.trans (hdWit_tr ⟨w, hwA⟩),
          ⟨Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_splice_of_le_left hu_tr
              (Subtype.coe_le_coe.mpr (hpNext_eq ⟨w, hwA⟩).1)),
            Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_splice_of_le_left hu_tr
              (Subtype.coe_le_coe.mpr (hpNext_eq ⟨w, hwA⟩).2))⟩⟩
    obtain ⟨qNext, hqNext_master, hqNext_tr, hqNext_le⟩ :=
      ih n st.val.1 pNext hpNext_supp st.property.2.1 hpNext_loc_qn
    refine ⟨(⟨(qNext, pNext), hpNext_supp, hqNext_master,
      I.isLocallyInBelow_step (hf_mono (Nat.lt_succ_self n)).le (hf_lt (n + 1)).le
        hqNext_tr hqNext_le hpNext_loc_qn⟩, A, dMap),
      hA_anti, hA_pre, hqNext_tr, hqNext_le, hpNext_le, fun w hwA ↦ ?_⟩
    dsimp only; rw [show dMap w = dWit ⟨w, hwA⟩ from dite_eq_left hwA]
    exact ⟨hdWit_D ⟨w, hwA⟩, hdWit_M ⟨w, hwA⟩, (hpNext_eq ⟨w, hwA⟩).1, hdWit_tr ⟨w, hwA⟩⟩
  choose nextVal hnext_spec using hex_next
  let seq : ∀ n : ℕ, State n :=
    Nat.rec ⟨(q₀, pStar), hpStar_supp, hq₀_master, hloc⟩ fun n st ↦ (nextVal n st).1
  let qSeq : ∀ n : ℕ, I.InitialLt (f n) := fun n ↦ (seq n).val.1
  let pSeq : ℕ → I.InitialLt β := fun n ↦ (seq n).val.2
  obtain ⟨q, hq_trunc, hq_le_pSeq⟩ := I.exists_cofinal_limit_cond hf_mono hf_lt hf_cof qSeq pSeq
    (fun n ↦ (seq (n + 1)).property.1) (fun k ↦ (hnext_spec k (seq k)).2.2.1)
    (fun k ↦ (hnext_spec k (seq k)).2.2.2.1) (fun k ↦ (hnext_spec k (seq k)).2.2.2.2.1)
  refine ⟨q, isMasterCondition_iff.mpr ?_, hq_trunc 0,
    (hq_le_pSeq 0).trans ((hnext_spec 0 (seq 0)).2.2.2.2.1 q₀)⟩
  rintro _ ⟨D₀, hD₀, rfl⟩ r hrq
  obtain ⟨n, rfl⟩ : D₀ ∈ Set.range Dseq := hDseq_range ▸ hD₀
  obtain ⟨w, hwA, t, htr, htw⟩ := isPredenseBelow_iff.mp (hnext_spec n (seq n)).2.1
    (r.val.truncLt (f n))
    ((CountableSupportPoset.truncLt_mono (f n) (Subtype.coe_le_coe.mpr hrq)).trans_eq (hq_trunc n))
  obtain ⟨hdD, hdM, hsp_d, hw_tr_d⟩ := (hnext_spec n (seq n)).2.2.2.2.2 w hwA
  let z : I.InitialLt β := I.spliceLt (hf_lt n).le t r
  have hzr : z ≤ r := Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_right
    ((CountableSupportPoset.trunc_eq_self_of_initialLt t).trans_le (Subtype.coe_le_coe.mpr htr)))
  have hz_sp_w : z ≤ I.spliceLt (hf_lt n).le w (pSeq (n + 1)) :=
    Subtype.mk_le_mk.mpr (CountableSupportPoset.le_splice_of_le_splice
      (Subtype.coe_le_coe.mpr ((hzr.trans hrq).trans (hq_le_pSeq n))) (by
        rw [CountableSupportPoset.trunc_splice_of_le le_rfl,
          CountableSupportPoset.trunc_eq_self_of_initialLt t,
          CountableSupportPoset.trunc_eq_self_of_initialLt w]
        exact Subtype.coe_le_coe.mpr htw))
  exact ⟨(nextVal n (seq n)).2.2 w, ⟨hdD, hdM⟩, compat_iff.mpr ⟨z, hzr, (hz_sp_w.trans hsp_d).trans
    (Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_right
      ((CountableSupportPoset.trunc_eq_self_of_initialLt w).trans_le
        (Subtype.coe_le_coe.mpr hw_tr_d))))⟩⟩
end TransfiniteGlue

section TransfiniteInduction
variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [OrderTop α]
  {Q : α → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α Q)

private lemma shelah_induction (hmix : I.HasStageAntichainMixing)
    {M : Set (CountableSupportPoset I)} {Zα : Set α} {ZQ : ∀ a, Set (Q a)}
    {𝒟Lt : ∀ b, Set (DenseOpenSet (I.InitialLt b))}
    {𝒟Le : ∀ a, Set (DenseOpenSet (I.InitialLe a))}
    (σStage : ∀ a : α, Q a → I.StageProperStrategy a)
    (hσStage : ∀ a : α, a < ⊤ → ∀ x₀ : Q a, (σStage a x₀).IsWinningFrom x₀)
    (hZα_cnt : Zα.Countable) (h𝒟Lt_cnt : ∀ b, (𝒟Lt b).Countable) (h𝒟Le_cnt : ∀ a, (𝒟Le a).Countable)
    (h𝒟Lt_ne : ∀ b ∈ Zα, (𝒟Lt b).Nonempty) (h𝒟Le_ne : ∀ a ∈ Zα, (𝒟Le a).Nonempty)
    (hsupp : ∀ p ∈ M, support (p : ∀ a, Q a) ⊆ Zα)
    (hM_trunc : ∀ b ∈ Zα, ∀ p ∈ M, p.trunc b ∈ M) (hfiber : ∀ b ∈ Zα, ∀ p ∈ M, p b ∈ ZQ b)
    (hM_upd : ∀ {a : α} (r : I.InitialLt a), r.val ∈ M → ∀ b ∈ ZQ a, (I.upd r b).val ∈ M)
    (hproj_mem : ∀ {γ β : α} (hγβ : γ < β), γ ∈ Zα → ∀ D' ∈ 𝒟Lt β, I.projDenseLe hγβ D' ∈ 𝒟Le γ)
    (hproj_wit : ∀ {γ β : α} (hγβ : γ < β), γ ∈ Zα → ∀ D' ∈ 𝒟Lt β,
      ∀ t : I.InitialLe γ, t.val ∈ M → t ∈ (I.projDenseLe hγβ D').val →
      ∃ d ∈ D'.val, d.val ∈ M ∧ d.val.truncLeSeg γ = t)
    (hdec_mem : ∀ {a : α}, ∀ E ∈ 𝒟Le a, ∀ b ∈ ZQ a, I.updDecisionDenseOpen E b ∈ 𝒟Lt a)
    (hslice_mem : ∀ {b β : α}, b ∈ Zα → ∀ (hb : b < β),
      ∀ D' ∈ 𝒟Lt β, ∀ p : I.InitialLt β, p.val ∈ M → I.sliceDenseLt hb D' p ∈ 𝒟Lt b)
    (hslice_wit : ∀ {b β : α}, b ∈ Zα → ∀ (hb : b < β),
      ∀ D' ∈ 𝒟Lt β, ∀ p : I.InitialLt β, p.val ∈ M → ∀ s : I.InitialLt b, s.val ∈ M →
      (∃ d ∈ D'.val, d ≤ I.spliceLt hb.le s p ∧ d.val.truncLt b = s) →
      ∃ d ∈ D'.val, d.val ∈ M ∧ d ≤ I.spliceLt hb.le s p ∧ d.val.truncLt b = s)
    (hstrat_sub : ∀ {a : α}, ∀ x₀ ∈ ZQ a, ∀ E : ℕ → DenseOpenSet (I.InitialLe a),
      (∀ m, E m ∈ 𝒟Le a) → ∀ n (k : Fin (n + 1)),
      ((σStage a x₀).move n (fun j ↦ E j.val) k : Set (Q a)) ⊆ ZQ a) :
    ∀ β : α, β ∈ Zα → ∀ β₀ : α, β₀ ∈ Zα → ∀ (hβ₀ : β₀ ≤ β)
      (q₀ : I.InitialLt β₀) (pStar : I.InitialLt β),
      support (pStar.val : ∀ a, Q a) ⊆ Zα →
      IsMasterCondition {u : I.InitialLt β₀ | u.val ∈ M} (Subtype.val '' 𝒟Lt β₀) q₀ →
      I.IsLocallyInBelow M hβ₀ q₀ pStar →
      ∃ q : I.InitialLt β,
        IsMasterCondition {p : I.InitialLt β | p.val ∈ M} (Subtype.val '' 𝒟Lt β) q ∧
        q.val.truncLt β₀ = q₀ ∧ q ≤ I.spliceLt hβ₀ q₀ pStar := fun β ↦ by
  induction β using (wellFounded_lt (α := α)).induction with
  | h β ihβ =>
    intro hβZ β₀ hβ₀Z hβ₀ q₀ pStar hpStar_supp hq₀_master hloc
    have hsupp_tr : ∀ (p : I.InitialLt β) (b : α), support (p.val : ∀ a, Q a) ⊆ Zα →
        support ((p.val.truncLt b).val : ∀ a, Q a) ⊆ Zα := fun p b hp c hc ↦ hp fun htop ↦ hc <| by
      by_cases hcb : c < b <;> [simp [hcb, htop]; exact p.val.trunc_apply_of_ge (le_of_not_gt hcb)]
    rcases eq_or_lt_of_le hβ₀ with rfl | hβ₀_lt
    · refine ⟨q₀, hq₀_master, CountableSupportPoset.truncLt_coe_self q₀,
        Subtype.mk_le_mk.mpr fun a ↦ ?_⟩
      by_cases ha : a < β₀
      · rw [CountableSupportPoset.splice_apply_of_lt ha]; exact I.stageLe_refl a _ _
      · rw [CountableSupportPoset.splice_apply_of_ge (le_of_not_gt ha),
          pStar.property a (le_of_not_gt ha)]; exact I.stageLe_top a _ _
    · let S : Set α := {a : α | a ∈ Zα ∧ β₀ ≤ a ∧ a < β}
      by_cases hmax : ∃ γ ∈ S, ∀ a ∈ S, a ≤ γ
      · obtain ⟨γ, ⟨hγZ, hβ₀γ, hγβ⟩, hγ_max⟩ := hmax
        obtain ⟨qγ, hqγ_master, hqγ_tr, hqγ_le⟩ := ihβ γ hγβ hγZ β₀ hβ₀Z hβ₀γ q₀
          (pStar.val.truncLt γ) (hsupp_tr pStar γ hpStar_supp) hq₀_master
          (I.isLocallyInBelow_trunc hβ₀γ hγβ.le (hM_trunc γ hγZ) hloc)
        exact I.shelah_case_greatest hmix hβ₀γ hγβ (σStage γ)
          (hσStage γ (lt_of_lt_of_le hγβ le_top))
          (h𝒟Le_cnt γ) (h𝒟Le_ne γ hγZ) hsupp (hfiber γ hγZ) hM_upd
          (fun a hγa haβ haZ ↦ not_lt_of_ge (hγ_max a ⟨haZ, hβ₀γ.trans hγa.le, haβ⟩) hγa)
          (hproj_mem hγβ hγZ) (hproj_wit hγβ hγZ) hdec_mem hstrat_sub
          hpStar_supp hqγ_master hqγ_tr hqγ_le hloc
      · push Not at hmax
        obtain ⟨f, hf0, hf_mono, hf_S, hf_cof⟩ := exists_strictMono_cofinal (S := S) (β₀ := β₀)
          ⟨hβ₀Z, le_rfl, hβ₀_lt⟩ (hZα_cnt.mono fun _ h ↦ h.1) hmax
        exact I.shelah_case_limit hmix hZα_cnt hβ₀_lt (h𝒟Lt_cnt β) (h𝒟Lt_ne β hβZ)
          hsupp (fun _ hbZ hb ↦ hslice_mem hbZ hb) (fun _ hbZ hb ↦ hslice_wit hbZ hb)
          f hf0 hf_mono (fun n ↦ (hf_S n).1) (fun n ↦ (hf_S n).2.2)
          (fun a haZ h1 h2 ↦ hf_cof a ⟨haZ, h1, h2⟩)
          (fun n q_n p_n hp_n hqn_m hloc_n ↦
            ihβ (f (n + 1)) (hf_S (n + 1)).2.2 (hf_S (n + 1)).1 (f n) (hf_S n).1
              (hf_mono (Nat.lt_succ_self n)).le q_n (p_n.val.truncLt (f (n + 1)))
              (hsupp_tr p_n (f (n + 1)) hp_n) hqn_m
              (I.isLocallyInBelow_trunc (hf_mono (Nat.lt_succ_self n)).le (hf_S (n + 1)).2.2.le
                (hM_trunc (f (n + 1)) (hf_S (n + 1)).1) hloc_n))
          hpStar_supp hq₀_master hloc

end TransfiniteInduction

section SkolemDriver
variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [OrderBot α] [OrderTop α]
  {Q : α → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α Q)

private noncomputable def skolemIterStep {Idx : Type (max u v)}
    (D₀ : Idx → DenseOpenSet (I.InitialLt ⊤)) (σStage : ∀ a : α, Q a → I.StageProperStrategy a)
    (projWit : ∀ {γ β : α} (hγβ : γ < β) (D : DenseOpenSet (I.InitialLt β)) (t : I.InitialLe γ),
      t ∈ (I.projDenseLe hγβ D).val → I.InitialLt β)
    (sliceWit : ∀ {b β : α} (hb : b < β) (D : DenseOpenSet (I.InitialLt β)) (p : I.InitialLt β)
      (s : I.InitialLt b), (∃ d ∈ D.val, d ≤ I.spliceLt hb.le s p ∧ d.val.truncLt b = s) →
      I.InitialLt β) : List (EnvItem I Idx) → Set.CountableSubset (EnvItem I Idx) := fun L ↦ by
  classical
  exact match L with
  | [] => Set.CountableSubset.singleton (.stage ⊥) ⊔ Set.CountableSubset.singleton (.stage ⊤) ⊔
      Set.CountableSubset.singleton (.cond ⊤) ⊔
      Set.CountableSubset.singleton (.denseLt ⟨⊥, univDenseOpen (I.InitialLt ⊥)⟩) ⊔
      Set.CountableSubset.singleton (.denseLt ⟨⊤, univDenseOpen (I.InitialLt ⊤)⟩)
  | [.idx i] => Set.CountableSubset.singleton (.denseLt ⟨⊤, D₀ i⟩)
  | [.stage a] => Set.CountableSubset.singleton (.denseLt ⟨a, univDenseOpen (I.InitialLt a)⟩) ⊔
      Set.CountableSubset.singleton (.denseLe ⟨a, univDenseOpen (I.InitialLe a)⟩) ⊔
      Set.CountableSubset.singleton (.fiber ⟨a, ⊤⟩)
  | [.cond p] => Set.CountableSubset.map .stage p.supp
  | [.cond p, .stage b] => Set.CountableSubset.singleton (.cond (p.trunc b)) ⊔
      Set.CountableSubset.singleton (.cond (p.truncLe b)) ⊔
      Set.CountableSubset.singleton (.fiber ⟨b, p b⟩)
  | [.cond r, .fiber ⟨a, y⟩] =>
    if hr : ∀ c, a ≤ c → r c = ⊤ then Set.CountableSubset.singleton (.cond (I.upd ⟨r, hr⟩ y).val)
    else ⊥
  | [.denseLt ⟨β, D⟩, .stage γ] =>
    if hγβ : γ < β then Set.CountableSubset.singleton (.denseLe ⟨γ, I.projDenseLe hγβ D⟩) else ⊥
  | [.denseLt ⟨β, D⟩, .stage γ, .cond t] =>
    if h : γ < β ∧ ∀ c, γ < c → t c = ⊤ then
      if ht : (⟨t, h.2⟩ : I.InitialLe γ) ∈ (I.projDenseLe h.1 D).val then
        Set.CountableSubset.singleton (.cond (projWit h.1 D ⟨t, h.2⟩ ht).val)
      else ⊥
    else ⊥
  | [.denseLe ⟨a, E⟩, .fiber ⟨a', b⟩] =>
    if h : a' = a then
      Set.CountableSubset.singleton (.denseLt ⟨a, I.updDecisionDenseOpen E (h ▸ b)⟩)
    else ⊥
  | [.denseLt ⟨β, D⟩, .cond p, .stage b] =>
    if h : b < β ∧ ∀ c, β ≤ c → p c = ⊤ then
      Set.CountableSubset.singleton (.denseLt ⟨b, I.sliceDenseLt h.1 D ⟨p, h.2⟩⟩)
    else ⊥
  | [.denseLt ⟨β, D⟩, .cond p, .stage b, .cond s] =>
    if h : b < β ∧ (∀ c, β ≤ c → p c = ⊤) ∧ ∀ c, b ≤ c → s c = ⊤ then
      if hs : ∃ d ∈ D.val, d ≤ I.spliceLt h.1.le ⟨s, h.2.2⟩ ⟨p, h.2.1⟩ ∧
          d.val.truncLt b = ⟨s, h.2.2⟩ then
        Set.CountableSubset.singleton (.cond (sliceWit h.1 D ⟨p, h.2.1⟩ ⟨s, h.2.2⟩ hs).val)
      else ⊥
    else ⊥
  | [.denseLt ⟨b, D⟩, .cond u] =>
    if hu : ∀ c, b ≤ c → u c = ⊤ then
      Set.CountableSubset.singleton (.cond (Classical.choose
          (isDense_iff.mp D.property.1 ⟨u, hu⟩)).val)
    else ⊥
  | .fiber ⟨a, x₀⟩ :: rest =>
    match extractDenseLeList I a rest with
    | [] => ⊥
    | e₀ :: es =>
      let n := es.length
      ⟨⋃ k : Fin (n + 1), (fun y : Q a ↦ EnvItem.fiber ⟨a, y⟩) ''
          ((σStage a x₀).move n (fun j ↦ (e₀ :: es).getD j.val e₀) k : Set (Q a)),
        Set.countable_iUnion fun k ↦
          (Set.CountableSubset.countable_coe ((σStage a x₀).move n _ k)).image _⟩
  | _ => ⊥

private lemma forall_mem_pair {X : Type*} {p : X → Prop} {x₁ x₂ : X} (h₁ : p x₁) (h₂ : p x₂) :
    ∀ x ∈ ([x₁, x₂] : List X), p x :=
  List.forall_mem_cons.mpr ⟨h₁, List.forall_mem_singleton.mpr h₂⟩

private lemma forall_mem_triple {X : Type*} {p : X → Prop} {x₁ x₂ x₃ : X}
    (h₁ : p x₁) (h₂ : p x₂) (h₃ : p x₃) : ∀ x ∈ ([x₁, x₂, x₃] : List X), p x :=
  List.forall_mem_cons.mpr ⟨h₁, forall_mem_pair h₂ h₃⟩

private lemma forall_mem_quad {X : Type*} {p : X → Prop} {x₁ x₂ x₃ x₄ : X}
    (h₁ : p x₁) (h₂ : p x₂) (h₃ : p x₃) (h₄ : p x₄) : ∀ x ∈ ([x₁, x₂, x₃, x₄] : List X), p x :=
  List.forall_mem_cons.mpr ⟨h₁, forall_mem_triple h₂ h₃ h₄⟩

/-- **Shelah's Bounded Countable-Support Iteration Theorem**: on a bounded well-ordered index
type `(α, <, ⊥, ⊤)`, if `I` satisfies `HasStageAntichainMixing` and every stage `a < ⊤` satisfies
`IsProperStage a`, then `I.InitialLt ⊤` is a proper forcing preorder. -/
theorem isProper_initialLt_top (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ a : α, a < ⊤ → I.IsProperStage a) : IsProper (I.InitialLt ⊤) where
  exists_club_master Idx D hd hlow := by
    classical
    let D₀ : Idx → DenseOpenSet (I.InitialLt ⊤) := fun i ↦ ⟨D i, hd i, hlow i⟩
    let σStage : ∀ a : α, Q a → I.StageProperStrategy a := fun a x₀ ↦
      if ha : a < ⊤ then Classical.choose (hprop a ha x₀) else ⟨fun _ _ _ ↦ ⊥⟩
    have hσStage : ∀ a : α, a < ⊤ → ∀ x₀ : Q a, (σStage a x₀).IsWinningFrom x₀ := fun a ha x₀ ↦ by
      rw [show σStage a x₀ = Classical.choose (hprop a ha x₀) from dite_eq_left ha]
      exact Classical.choose_spec (hprop a ha x₀)
    choose projWit hprojWit_D hprojWit_eq using fun {γ β : α} (hγβ : γ < β)
      (D' : DenseOpenSet (I.InitialLt β)) (t : I.InitialLe γ) (ht : t ∈
          (I.projDenseLe hγβ D').val) ↦
      ht
    choose sliceWit hsliceWit_D hsliceWit_le hsliceWit_tr using fun {b β : α} (hb : b < β)
      (D' : DenseOpenSet (I.InitialLt β)) (p : I.InitialLt β) (s : I.InitialLt b)
      (hs : ∃ d ∈ D'.val, d ≤ I.spliceLt hb.le s p ∧ d.val.truncLt b = s) ↦ hs
    let skFn := I.skolemIterStep D₀ σStage (@projWit) (@sliceWit)
    let π : Idx ⊕ I.InitialLt ⊤ → EnvItem I Idx
      | Sum.inl i => .idx i | Sum.inr p => .cond p.val
    have hπ_inj : Function.Injective π := by
      rintro (i₁ | p₁) (i₂ | p₂) h <;>
        [exact congrArg Sum.inl (envItem_idx_inj I h); cases h; cases h;
         exact congrArg Sum.inr (Subtype.ext (envItem_cond_inj I h))]
    obtain ⟨𝒞, h𝒞_club, h𝒞_sub⟩ :=
      (Set.CountableSubset.isClub_skolemClosedSet skFn).exists_isClub_subset_image_comap hπ_inj
    refine ⟨𝒞, h𝒞_club, fun Z₀ hZ₀ p₀ hp₀Z₀ ↦ ?_⟩
    obtain ⟨Z, hZ_sk, rfl⟩ := h𝒞_sub hZ₀
    let M : Set (CountableSupportPoset I) := {p | EnvItem.cond p ∈ Z}
    let Zα : Set α := {a | EnvItem.stage a ∈ Z}
    let ZQ : ∀ a : α, Set (Q a) := fun a ↦ {y | EnvItem.fiber ⟨a, y⟩ ∈ Z}
    let 𝒟Lt : ∀ b : α, Set (DenseOpenSet (I.InitialLt b)) :=
      fun b ↦ {D' | EnvItem.denseLt ⟨b, D'⟩ ∈ Z}
    let 𝒟Le : ∀ a : α, Set (DenseOpenSet (I.InitialLe a)) :=
      fun a ↦ {E' | EnvItem.denseLe ⟨a, E'⟩ ∈ Z}
    have hbase : skFn [] ≤ Z := hZ_sk [] (by simp)
    have hbotZ : (⊥ : α) ∈ Zα := Set.CountableSubset.singleton_le_iff.mp
      (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans hbase))))
    have htopZ : (⊤ : α) ∈ Zα := Set.CountableSubset.singleton_le_iff.mp
      (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans hbase))))
    have htopM : (⊤ : CountableSupportPoset I) ∈ M := Set.CountableSubset.singleton_le_iff.mp
      (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans hbase)))
    have hsupp : ∀ p ∈ M, support (p : ∀ a, Q a) ⊆ Zα := fun p hp a ha ↦
      (hZ_sk [.cond p] (List.forall_mem_singleton.mpr hp))
        (Set.CountableSubset.mem_map_iff.mpr ⟨a, ha, rfl⟩)
    have hstrat_sub : ∀ {a : α}, ∀ x₀ ∈ ZQ a, ∀ E : ℕ → DenseOpenSet (I.InitialLe a),
        (∀ m, E m ∈ 𝒟Le a) → ∀ n (k : Fin (n + 1)),
        ((σStage a x₀).move n (fun j ↦ E j.val) k : Set (Q a)) ⊆ ZQ a :=
      fun {a} x₀ hx₀ E hE n k y hy ↦ by
        let L := EnvItem.fiber ⟨a, x₀⟩ ::
          (List.range (n + 1)).map fun j ↦ EnvItem.denseLe (I := I) (Idx := Idx) ⟨a, E j⟩
        have hcl := hZ_sk L (by
          simp only [L, List.mem_cons, List.mem_map, List.mem_range]
          rintro _ (rfl | ⟨j, _, rfl⟩) <;> [exact hx₀; exact hE j])
        have hextr : extractDenseLeList (Idx := Idx) I a
            ((List.range (n + 1)).map fun j ↦ EnvItem.denseLe ⟨a, E j⟩) =
            E 0 :: (List.range n).map fun j ↦ E (j + 1) := by
          rw [extractDenseLeList_map_range I Idx a E (n + 1), List.range_succ_eq_map,
            List.map_cons, List.map_map]; rfl
        have hget_union : ∀ (es : List (DenseOpenSet (I.InitialLe a))) (m : ℕ), es.length = m →
            (∀ idx < m + 1, (E 0 :: es).getD idx (E 0) = E idx) →
            (⋃ k' : Fin (es.length + 1), (fun z : Q a ↦ EnvItem.fiber (I := I) (Idx := Idx) ⟨a, z⟩)
              '' ((σStage a x₀).move es.length (fun j ↦ (E 0 :: es).getD j.val (E 0)) k' : Set
                  (Q a)))
            = ⋃ k' : Fin (m + 1), (fun z : Q a ↦ EnvItem.fiber ⟨a, z⟩) ''
              ((σStage a x₀).move m (fun j ↦ E j.val) k' : Set (Q a)) := by
          rintro es _ rfl hg
          rw [show (fun j : Fin (es.length + 1) ↦ (E 0 :: es).getD j.val (E 0)) = fun j ↦ E j.val
            from funext fun j ↦ hg j.val j.isLt]
        dsimp only [L, skFn, skolemIterStep] at hcl; rw [hextr] at hcl; dsimp only at hcl
        refine hcl ?_
        change EnvItem.fiber ⟨a, y⟩ ∈ ⋃ k', _
        rw [hget_union ((List.range n).map fun j ↦ E (j + 1)) n (by simp) (by
          rintro (_ | idx) hlt <;> [rfl; simp [Nat.lt_of_succ_lt_succ hlt]])]
        exact Set.mem_iUnion.mpr ⟨k, y, hy, rfl⟩
    have hp₀M : p₀.val ∈ M := Set.CountableSubset.mem_comap_iff (π := π).mp hp₀Z₀
    have hq₀_master :
        IsMasterCondition {u : I.InitialLt ⊥ | u.val ∈ M} (Subtype.val '' 𝒟Lt ⊥) ⊤ := by
      rw [isMasterCondition_iff]; rintro _ ⟨D', hD', rfl⟩ r _
      let dWit : I.InitialLt ⊥ := Classical.choose (isDense_iff.mp D'.property.1 ⊤)
      have hcl := hZ_sk [.denseLt ⟨⊥, D'⟩, .cond ⊤] (forall_mem_pair hD' htopM)
      have hc : ∀ c : α, (⊥ : α) ≤ c → (⊤ : CountableSupportPoset I) c = ⊤ := fun _ _ ↦ rfl
      dsimp only [skFn, skolemIterStep] at hcl; rw [dite_eq_left hc] at hcl
      have hr_eq : r = ⊤ := Subtype.ext (CountableSupportPoset.ext fun c ↦ r.property c bot_le)
      have hd_eq : dWit = ⊤ :=
          Subtype.ext (CountableSupportPoset.ext fun c ↦ dWit.property c bot_le)
      exact ⟨dWit, ⟨(Classical.choose_spec (isDense_iff.mp D'.property.1 ⊤)).2,
        Set.CountableSubset.singleton_le_iff.mp hcl⟩, by rw [hr_eq, hd_eq]⟩
    have hloc₀ : I.IsLocallyInBelow M (bot_le : (⊥ : α) ≤ ⊤) ⊤ p₀ := isDenseBelow_iff.mpr
      fun v hv ↦ ⟨v, le_rfl, hv, p₀, hp₀M,
        (show p₀.val.truncLt ⊥ = ⊤ from
          Subtype.ext (CountableSupportPoset.ext fun _ ↦ p₀.val.trunc_apply_of_ge bot_le)) ▸ le_top,
        le_rfl, le_rfl⟩
    obtain ⟨q, hq_master, -, hq_le⟩ := I.shelah_induction (M := M) (Zα := Zα) (ZQ := ZQ)
      (𝒟Lt := 𝒟Lt) (𝒟Le := 𝒟Le) hmix σStage hσStage
      ((Set.CountableSubset.countable_coe Z).preimage (envItem_stage_inj I))
      (fun b ↦ (Set.CountableSubset.countable_coe Z).preimage (envItem_denseLt_inj I b))
      (fun a ↦ (Set.CountableSubset.countable_coe Z).preimage (envItem_denseLe_inj I a))
      (fun b hb ↦ ⟨univDenseOpen _, Set.CountableSubset.singleton_le_iff.mp
        (le_sup_left.trans (le_sup_left.trans
          (hZ_sk [.stage b] (List.forall_mem_singleton.mpr hb))))⟩)
      (fun a ha ↦ ⟨univDenseOpen _, Set.CountableSubset.singleton_le_iff.mp
        (le_sup_right.trans (le_sup_left.trans
          (hZ_sk [.stage a] (List.forall_mem_singleton.mpr ha))))⟩)
      hsupp
      (fun b hb p hp ↦ Set.CountableSubset.singleton_le_iff.mp (le_sup_left.trans
        (le_sup_left.trans (hZ_sk [.cond p, .stage b] (forall_mem_pair hp hb)))))
      (fun b hb p hp ↦ Set.CountableSubset.singleton_le_iff.mp (le_sup_right.trans
        (hZ_sk [.cond p, .stage b] (forall_mem_pair hp hb))))
      (fun {a} r hr b hb ↦ by
        have hcl := hZ_sk [.cond r.val, .fiber ⟨a, b⟩] (forall_mem_pair hr hb)
        dsimp only [skFn, skolemIterStep] at hcl; rw [dite_eq_left r.property] at hcl
        exact Set.CountableSubset.singleton_le_iff.mp hcl)
      (fun {γ β} hγβ hγ D' hD' ↦ by
        have hcl := hZ_sk [.denseLt ⟨β, D'⟩, .stage γ] (forall_mem_pair hD' hγ)
        dsimp only [skFn, skolemIterStep] at hcl; rw [dite_eq_left hγβ] at hcl
        exact Set.CountableSubset.singleton_le_iff.mp hcl)
      (fun {γ β} hγβ hγ D' hD' t htM htE ↦ by
        have hcl := hZ_sk [.denseLt ⟨β, D'⟩, .stage γ, .cond t.val] (forall_mem_triple hD' hγ htM)
        dsimp only [skFn, skolemIterStep] at hcl
        rw [dite_eq_left (⟨hγβ, t.property⟩ : γ < β ∧ ∀ c, γ < c →
            t.val c = ⊤), dite_eq_left htE] at hcl
        exact ⟨projWit hγβ D' t htE, hprojWit_D hγβ D' t htE,
          Set.CountableSubset.singleton_le_iff.mp hcl, hprojWit_eq hγβ D' t htE⟩)
      (fun {a} E hE b hb ↦ by
        have hcl := hZ_sk [.denseLe ⟨a, E⟩, .fiber ⟨a, b⟩] (forall_mem_pair hE hb)
        dsimp only [skFn, skolemIterStep] at hcl; rw [dite_eq_left rfl] at hcl
        exact Set.CountableSubset.singleton_le_iff.mp hcl)
      (fun {b β} hbZ hb D' hD' p hpM ↦ by
        have hcl := hZ_sk [.denseLt ⟨β, D'⟩, .cond p.val, .stage b] (forall_mem_triple hD' hpM hbZ)
        dsimp only [skFn, skolemIterStep] at hcl
        rw [dite_eq_left (⟨hb, p.property⟩ : b < β ∧ ∀ c, β ≤ c → p.val c = ⊤)] at hcl
        exact Set.CountableSubset.singleton_le_iff.mp hcl)
      (fun {b β} hbZ hb D' hD' p hpM s hsM hsE ↦ by
        have hcl := hZ_sk [.denseLt ⟨β, D'⟩, .cond p.val, .stage b, .cond s.val]
          (forall_mem_quad hD' hpM hbZ hsM)
        dsimp only [skFn, skolemIterStep] at hcl
        have hcond : b < β ∧ (∀ c, β ≤ c → p.val c = ⊤) ∧ ∀ c, b ≤ c → s.val c = ⊤ :=
            ⟨hb, p.property, s.property⟩
        rw [dite_eq_left hcond, dite_eq_left hsE] at hcl
        exact ⟨sliceWit hb D' p s hsE, hsliceWit_D hb D' p s hsE,
          Set.CountableSubset.singleton_le_iff.mp hcl,
          hsliceWit_le hb D' p s hsE, hsliceWit_tr hb D' p s hsE⟩)
      hstrat_sub ⊤ htopZ ⊥ hbotZ bot_le ⊤ p₀ (hsupp p₀.val hp₀M) hq₀_master hloc₀
    refine ⟨q, hq_le.trans_eq (Subtype.ext (CountableSupportPoset.ext fun c ↦
      CountableSupportPoset.splice_apply_of_ge bot_le _ p₀.val)), isMasterCondition_iff.mpr ?_⟩
    rintro _ ⟨i, hiZ₀, rfl⟩ r hrq
    have hiZ : EnvItem.idx i ∈ Z :=
      (Set.CountableSubset.mem_comap_iff (hπ := hπ_inj) (a := Z) (y := Sum.inl i)).mp hiZ₀
    have hDi_mem : D₀ i ∈ 𝒟Lt ⊤ := Set.CountableSubset.singleton_le_iff.mp
      (hZ_sk [.idx i] (List.forall_mem_singleton.mpr hiZ))
    obtain ⟨s, ⟨hsD, hsM⟩, hrs⟩ :=
      isMasterCondition_iff.mp hq_master (D i) ⟨D₀ i, hDi_mem, rfl⟩ r hrq
    exact ⟨s, ⟨hsD,
      (Set.CountableSubset.mem_comap_iff (hπ := hπ_inj) (a := Z) (y := Sum.inr s)).mpr hsM⟩, hrs⟩
end SkolemDriver
end CountableSupportIter
end ShelahIteration

/-! ### `[Nontrivial]` non-vacuity and non-tautology witnesses -/

section Witnesses

private abbrev TopTrivFiber (R : Type) : Bool → Type
  | false => R
  | true => PUnit

private instance instTopTrivFiber (R : Type) [Top R] (b : Bool) : Top (TopTrivFiber R b) :=
  match b with
  | false => ‹Top R›
  | true => ⟨PUnit.unit⟩

private def topTrivIter (R : Type) [Preorder R] [OrderTop R] :
    CountableSupportIter Bool (TopTrivFiber R) where
  stagePreorder b r := match b, r with
    | false, _ => inferInstanceAs (Preorder R)
    | true, _ => inferInstanceAs (Preorder PUnit)
  stage_le_top b r x := match b, r, x with
    | false, _, _ => le_top
    | true, _, _ => le_rfl
  stage_le_mono {b r' r} hr {y₁ y₂} hyx := match b, r', r, hr, y₁, y₂, hyx with
    | false, _, _, _, _, _, hyx => hyx
    | true, _, _, _, _, _, hyx => hyx

/-- `[Nontrivial]` positive and negative witnesses for `CountableSupportIter.isProper_initialLt_top`
over `Bool` (`⊥ = false < true = ⊤`): there exist countable-support iterations over `Bool` whose
`InitialLt ⊤` posets are `[Nontrivial]` and respectively satisfy and fail `IsProper`. -/
theorem nontrivial_isProper_and_not_isProper_initialLt_top_bool :
    (∃ (Q : Bool → Type) (inst : ∀ b, Top (Q b)) (I : @CountableSupportIter Bool _ Q inst),
      Nontrivial (I.InitialLt (⊤ : Bool)) ∧ IsProper (I.InitialLt (⊤ : Bool))) ∧
    (∃ (Q : Bool → Type) (inst : ∀ b, Top (Q b)) (J : @CountableSupportIter Bool _ Q inst),
      Nontrivial (J.InitialLt (⊤ : Bool)) ∧ ¬ IsProper (J.InitialLt (⊤ : Bool))) := by
  let I := topTrivIter BinaryTreeCond
  have hImix : I.HasStageAntichainMixing := by
    rintro (⟨⟩ | ⟨⟩)
    · exact I.hasStageAntichainMixingAt_of_isBot Bool.false_le
    · intro _ _ _ _ _; exact ⟨PUnit.unit, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hIprop : ∀ b : Bool, b < ⊤ → I.IsProperStage b := by
    rintro (⟨⟩ | ⟨⟩) hb
    · exact fun x₀ ↦ ⟨⟨fun _ _ _ ↦ ⟨Set.univ, Set.countable_univ⟩⟩, fun E ↦
        ⟨x₀, I.stageLeLt_refl false ⊤ x₀, fun k t _ ↦ by
          obtain ⟨t', ht't, ht'E⟩ := isDense_iff.mp (E k).property.1 t
          exact ⟨t', ht't, t'.val false, Set.mem_iUnion₂.mpr ⟨k, le_rfl, trivial⟩,
            I.stageLeLt_refl false (t'.val.truncLt false) (t'.val false),
            by rwa [I.upd_truncLt_self t']⟩⟩⟩
    · exact False.elim (lt_irrefl (⊤ : Bool) hb)
  have htop_le_false : ∀ hc : (⊤ : Bool) ≤ false, False :=
    fun hc ↦ not_lt_of_ge hc Bool.false_lt_true
  have hInontriv : Nontrivial (I.InitialLt (⊤ : Bool)) :=
    ⟨⟨⟨⟨fun | false => ⟨[false]⟩ | true => PUnit.unit, Set.to_countable _⟩⟩,
        fun c hc ↦ by cases c <;> [exact False.elim (htop_le_false hc); rfl]⟩,
     ⟨⟨⟨fun | false => ⟨[true]⟩ | true => PUnit.unit, Set.to_countable _⟩⟩,
        fun c hc ↦ by cases c <;> [exact False.elim (htop_le_false hc); rfl]⟩,
     fun h ↦ by
       have hf : (⟨[false]⟩ : BinaryTreeCond) = ⟨[true]⟩ :=
         congrArg (fun u : I.InitialLt (⊤ : Bool) ↦ u.val false) h
       have hl : ([false] : List Bool) = [true] := congrArg BinaryTreeCond.val hf
       cases hl⟩
  let J := topTrivIter (LevyCollapse (Set ℕ))
  obtain ⟨⟨p₁, p₂, hne⟩, hnotP⟩ := nontrivial_not_isProper_levyCollapse_set_nat
  have hJnontriv : Nontrivial (J.InitialLt (⊤ : Bool)) :=
    ⟨⟨⟨⟨fun | false => p₁ | true => PUnit.unit, Set.to_countable _⟩⟩,
        fun c hc ↦ by cases c <;> [exact False.elim (htop_le_false hc); rfl]⟩,
     ⟨⟨⟨fun | false => p₂ | true => PUnit.unit, Set.to_countable _⟩⟩,
        fun c hc ↦ by cases c <;> [exact False.elim (htop_le_false hc); rfl]⟩,
     fun h ↦ hne (congrArg (fun u : J.InitialLt (⊤ : Bool) ↦ u.val false) h)⟩
  have hJnot : ¬ IsProper (J.InitialLt (⊤ : Bool)) := fun hP ↦ by
    let e : LevyCollapse (Set ℕ) ≃o J.InitialLt (⊤ : Bool) :=
      { toFun := fun p ↦ ⟨⟨⟨fun | false => p | true => PUnit.unit, Set.to_countable _⟩⟩,
          fun c hc ↦ by cases c <;> [exact False.elim (htop_le_false hc); rfl]⟩
        invFun := fun u ↦ u.val false
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ Subtype.ext (CountableSupportPoset.ext fun b ↦ by
          cases b <;> [rfl; exact Subsingleton.elim _ _])
        map_rel_iff' := ⟨fun h ↦ Subtype.coe_le_coe.mpr h false,
          fun h ↦ Subtype.mk_le_mk.mpr fun b ↦ by cases b <;> [exact h; exact le_rfl]⟩ }
    have hd : IsDenseEmbedding e :=
      ⟨e.monotone, fun _ _ ⟨z, hz₁, hz₂⟩ ↦ compat_iff.mpr ⟨e.symm z,
        e.map_rel_iff'.mp ((e.apply_symm_apply z).le.trans hz₁),
        e.map_rel_iff'.mp ((e.apply_symm_apply z).le.trans hz₂)⟩,
        isDense_iff.mpr fun q ↦ ⟨q, le_rfl, e.symm q, e.apply_symm_apply q⟩⟩
    exact hnotP (hd.isProper_iff.mpr hP)
  exact ⟨⟨TopTrivFiber BinaryTreeCond, inferInstance, I, hInontriv,
      I.isProper_initialLt_top hImix hIprop⟩,
    ⟨TopTrivFiber (LevyCollapse (Set ℕ)), inferInstance, J, hJnontriv, hJnot⟩⟩

end Witnesses

end Forcing
