module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelCombinatorics

/-!
# Internal $\Delta$-System Lemma and Maximal Antichains

Internal $\Delta$-system lemma (under standard Lean axioms) on $(\omega_1)^M$ and maximal
antichain existence inside an arbitrary transitive $\mathrm{ZFC}$-model class `M`, built on
`ModelCombinatorics`.

## Main declarations

- `ZFClass.IsZFCModel.deltaSystem_modelOmegaOne`,
  `ZFClass.IsZFCModel.exists_maximal_antichain`.

## Source correspondence

- Kunen (1980), *Set Theory*, II.1.6 ($\Delta$-system lemma).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFClass

variable {M : ZFClass.{u}}

/-! ### 3. Internal $\Delta$-System Lemma on $(\omega_1)^M$ -/

section DeltaSystem

/-- Internal $\Delta$-system lemma for fixed finite size `n` over an unbounded `W₀ ⊆ (ω₁)^M`. -/
private theorem deltaSystem_modelOmegaOne_const (hM : M.IsZFCModel) :
    ∀ (n : ℕ) {W₀ F : ZFSet.{u}}, W₀ ∈ M → F ∈ M → W₀ ⊆ M.modelOmegaOne.toZFSet →
      (∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ W₀, β ∈ α) →
      ZFSet.IsPartialFunc F → W₀ ⊆ F.dom →
      (∀ α ∈ W₀, ∀ s, ZFSet.pair α s ∈ F → s.card = (n : Cardinal.{u})) →
      ∃ W ∈ M, ∃ r ∈ M, W ⊆ W₀ ∧ (∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ W, β ∈ α) ∧
        ∀ α₁ ∈ W, ∀ α₂ ∈ W, α₁ ≠ α₂ →
          ∀ s₁ s₂, ZFSet.pair α₁ s₁ ∈ F → ZFSet.pair α₂ s₂ ∈ F → s₁ ∩ s₂ = r := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have hω1Spec := hZF.modelOmegaOne_spec
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Spec.2.1.1
  have hω1Reg : M.IsInnerModelRegularCardinal M.modelOmegaOne :=
    hM.stInnerModelRegCardinal_modelOmegaOneCard
  intro n
  induction n with
  | zero =>
    intro W₀ F hW₀M _ _ hW₀Unb _ _ hsz
    refine ⟨W₀, hW₀M, ∅, hrud.empty_mem, fun _ h ↦ h, hW₀Unb, fun α₁ hα₁ _ _ _ s₁ _ h1 _ ↦ ?_⟩
    have hs10 : s₁.card = 0 := by simpa using hsz α₁ hα₁ s₁ h1
    apply ZFSet.ext; intro z
    refine ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    have hz1 := (ZFSet.mem_inter.mp hz).1
    have h1le : (1 : Cardinal.{u}) ≤ s₁.card := by
      have hc := ZFSet.card_le_of_subset (x := {z}) (fun u hu ↦ ZFSet.mem_singleton.mp hu ▸ hz1)
      rwa [show ({z} : ZFSet.{u}) = insert z ∅ from rfl,
        ZFSet.card_insert_of_notMem (ZFSet.notMem_empty z), ZFSet.card_empty, zero_add] at hc
    rw [hs10] at h1le; exact (not_le_of_gt zero_lt_one h1le).elim
  | succ n ih =>
    intro W₀ F hW₀M hFM hW₀Sub hW₀Unb hFPF hW₀Dom hsz
    let U := F.ran.sUnion
    have hUM : U ∈ M := hrud.sUnion_mem (hZF.ran_mem hFM)
    by_cases hCase : ∃ x ∈ U, ∀ β ∈ M.modelOmegaOne.toZFSet,
        ∃ α ∈ W₀, β ∈ α ∧ ∃ s, ZFSet.pair α s ∈ F ∧ x ∈ s
    · -- Case 1: Some element `x` occurs in unboundedly many `F(α)`.
      obtain ⟨x, hxU, hxUnb⟩ := hCase
      have hxM := htr.mem_of_mem hUM hxU
      let W₁ := W₀.sep fun α ↦ ∃ s : M, ZFSet.pair α s.val ∈ F ∧ x ∈ s.val
      have hW₁M : W₁ ∈ M := (StDef.ex ((stDef_pairMem_const htr ⟨F, hFM⟩ 1 0).and
        (StDef.of_const_mem ⟨x, hxM⟩ 0))).sep_mem htr hcomp hW₀M
      have hW₁Unb : ∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ W₁, β ∈ α := fun β hβ ↦ by
        obtain ⟨α, hαW₀, hβα, s, hαs, hxs⟩ := hxUnb β hβ
        exact ⟨α, ZFSet.mem_sep.mpr ⟨hαW₀, ⟨s, pair_right_mem htr (htr.mem_of_mem hFM hαs)⟩,
          hαs, hxs⟩, hβα⟩
      let PU := M.powersetIn U
      have hPUM : PU ∈ M := hZF.powersetIn_mem hUM
      let sx : ZFSet.{u} := {x}
      have hsxM : sx ∈ M := hrud.singleton_mem hxM
      let F' := (W₁.prod PU).sep fun q ↦ ∃ α s t : M,
        α.val ∈ W₁ ∧ ZFSet.pair α.val s.val ∈ F ∧ t.val = s.val \ sx ∧ q = ZFSet.pair α.val t.val
      have hF'M : F' ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]) <|
          StDef.ex (StDef.ex (StDef.ex <| (StDef.of_mem_const 2 ⟨W₁, hW₁M⟩).and <|
            (stDef_pairMem_const htr ⟨F, hFM⟩ 2 1).and <|
            (((isDef_isSdiff htr).relabel ![1, 0, 2]).fix ⟨sx, hsxM⟩).relabel ![1, 0] |>.and <|
            ((isDef_isPair htr).relabel ![2, 0, 3])))).sep_mem htr hcomp (hrud.prod_mem hW₁M hPUM)
      have hF'Iff : ∀ α t, ZFSet.pair α t ∈ F' ↔
          α ∈ W₁ ∧ ∃ s, ZFSet.pair α s ∈ F ∧ t = s \ sx := fun α t ↦ by
        simp only [F', ZFSet.mem_sep, ZFSet.pair_mem_prod]
        refine ⟨fun ⟨_, _, s, _, hα, hαs, htEq, hpEq⟩ ↦ ?_, fun ⟨hα, s, hαs, htEq⟩ ↦ ?_⟩
        · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq; exact ⟨hα, s.val, hαs, htEq⟩
        · have hsM := pair_right_mem htr (htr.mem_of_mem hFM hαs)
          have htM : t ∈ M := htEq ▸ hrud.sdiff_mem hsM hsxM
          have htPU : t ∈ PU := mem_powersetIn_iff.mpr ⟨fun z hz ↦
            ZFSet.mem_sUnion.mpr ⟨s, ZFSet.mem_ran_iff.mpr ⟨α, hαs⟩,
              (ZFSet.mem_sdiff.mp (htEq ▸ hz)).1⟩, htM⟩
          exact ⟨⟨hα, htPU⟩, ⟨α, htr.mem_of_mem hW₁M hα⟩, ⟨s, hsM⟩, ⟨t, htM⟩,
            hα, hαs, htEq, rfl⟩
      have hF'PF : ZFSet.IsPartialFunc F' := by
        refine ⟨fun q hq ↦ let ⟨a, _, b, _, e⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hq).1
            ⟨a, b, e⟩, fun α t₁ t₂ h1 h2 ↦ ?_⟩
        obtain ⟨_, s₁, hαs₁, rfl⟩ := (hF'Iff α t₁).mp h1
        obtain ⟨_, s₂, hαs₂, rfl⟩ := (hF'Iff α t₂).mp h2
        rw [hFPF.2 α s₁ s₂ hαs₁ hαs₂]
      have hW₁Dom : W₁ ⊆ F'.dom := fun α hα ↦ by
        obtain ⟨s, hαs⟩ := ZFSet.mem_dom_iff.mp (hW₀Dom (ZFSet.mem_sep.mp hα).1)
        exact ZFSet.mem_dom_iff.mpr ⟨s \ sx, (hF'Iff α _).mpr ⟨hα, s, hαs, rfl⟩⟩
      have hsz' : ∀ α ∈ W₁, ∀ t, ZFSet.pair α t ∈ F' → t.card = (n : Cardinal.{u}) :=
        fun α hα t hαt ↦ by
          obtain ⟨_, s, hαs, rfl⟩ := (hF'Iff α t).mp hαt
          obtain ⟨hαW₀, s₀, hαs₀, hxs₀⟩ := ZFSet.mem_sep.mp hα
          have hxs : x ∈ s := hFPF.2 α s₀ s hαs₀ hαs ▸ hxs₀
          have hxNot : x ∉ s \ sx := fun h ↦ (ZFSet.mem_sdiff.mp h).2 (ZFSet.mem_singleton.mpr rfl)
          have hins : insert x (s \ sx) = s := ZFSet.ext fun z ↦ by
            simp only [ZFSet.mem_insert_iff, ZFSet.mem_sdiff, sx, ZFSet.mem_singleton]
            exact ⟨fun h ↦ h.elim (· ▸ hxs) And.left, fun hz ↦ (em (z = x)).imp id (⟨hz, ·⟩)⟩
          have h1 : (s \ sx).card + 1 = ((n + 1 : ℕ) : Cardinal.{u}) := by
            rw [← ZFSet.card_insert_of_notMem hxNot, hins, hsz α hαW₀ s hαs]
          obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp
            ((le_self_add.trans_eq h1).trans_lt Cardinal.natCast_lt_aleph0)
          rw [hk, ← Nat.cast_add_one] at h1
          rw [hk, Nat.succ.inj (Nat.cast_injective h1)]
      obtain ⟨W, hWM, r', hr'M, hWW₁, hWUnb, hWDelta⟩ := ih hW₁M hF'M
        (fun α hα ↦ hW₀Sub (ZFSet.mem_sep.mp hα).1) hW₁Unb hF'PF hW₁Dom hsz'
      refine ⟨W, hWM, insert x r', hrud.insert_mem hxM hr'M,
        fun α hα ↦ (ZFSet.mem_sep.mp (hWW₁ hα)).1, hWUnb,
        fun α₁ hα₁ α₂ hα₂ hne s₁ s₂ h1 h2 ↦ ?_⟩
      have hEq' := hWDelta α₁ hα₁ α₂ hα₂ hne (s₁ \ sx) (s₂ \ sx)
        ((hF'Iff α₁ _).mpr ⟨hWW₁ hα₁, s₁, h1, rfl⟩)
        ((hF'Iff α₂ _).mpr ⟨hWW₁ hα₂, s₂, h2, rfl⟩)
      obtain ⟨_, s₁₀, h1₀, hx1₀⟩ := ZFSet.mem_sep.mp (hWW₁ hα₁)
      obtain ⟨_, s₂₀, h2₀, hx2₀⟩ := ZFSet.mem_sep.mp (hWW₁ hα₂)
      have hx1 : x ∈ s₁ := hFPF.2 α₁ s₁₀ s₁ h1₀ h1 ▸ hx1₀
      have hx2 : x ∈ s₂ := hFPF.2 α₂ s₂₀ s₂ h2₀ h2 ▸ hx2₀
      apply ZFSet.ext; intro z
      rw [ZFSet.mem_inter, ZFSet.mem_insert_iff, ← hEq', ZFSet.mem_inter,
        ZFSet.mem_sdiff, ZFSet.mem_sdiff, ZFSet.mem_singleton]
      by_cases hzx : z = x
      · subst hzx; simp [hx1, hx2]
      · simp [hzx]
    · -- Case 2: Every `x ∈ U` occurs in boundedly many `F(α)`. Build disjoint sequence.
      have hBndAll : ∀ x ∈ U, ∃ β ∈ M.modelOmegaOne.toZFSet,
          ∀ α ∈ W₀, ∀ s, ZFSet.pair α s ∈ F → x ∈ s → α ∈ β := fun x hxU ↦ by
        by_contra hno
        refine hCase ⟨x, hxU, fun β hβ ↦ ?_⟩
        by_contra hnone
        refine hno ⟨insert β β, ?_, fun α hαW₀ s hαs hxs ↦ ?_⟩
        · obtain ⟨βo, hβo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
          have hlim := hZF.stSuccLimit_of_isInnerModelCardinal hω1Spec.1.le hω1Spec.2.1
          exact (Ordinal.toZFSet_add_one βo).symm ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (hlim.succ_lt hβo)
        · obtain ⟨βo, _, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ
          obtain ⟨αo, _, hαEq⟩ := Ordinal.mem_toZFSet_iff.mp (hW₀Sub hαW₀)
          rcases lt_trichotomy αo βo with hlt | rfl | hgt
          · exact ZFSet.mem_insert_iff.mpr
              (.inr (hαEq ▸ hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
          · exact ZFSet.mem_insert_iff.mpr (.inl (hαEq.symm.trans hβEq))
          · exact (hnone ⟨α, hαW₀, hαEq ▸ hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt,
              s, hαs, hxs⟩).elim
      let Good : M → M → M → Prop := fun ξ g α ↦
        α.val ∈ W₀ ∧ ξ.val ∈ α.val ∧
        ∀ ζ β : M, ζ.val ∈ ξ.val → ZFSet.pair ζ.val β.val ∈ g.val →
          β.val ∈ α.val ∧ ∀ s t : M, ZFSet.pair β.val s.val ∈ F → ZFSet.pair α.val t.val ∈ F →
            ∀ z : M, z.val ∈ s.val → z.val ∉ t.val
      let Step : M → M → M → Prop := fun ξ g α ↦
        Good ξ g α ∧ ∀ α' : M, α'.val ∈ α.val → ¬ Good ξ g α'
      have hGoodDef : M.StDef 3 (fun xs ↦ Good (xs 0) (xs 1) (xs 2)) :=
        (StDef.of_mem_const 2 ⟨W₀, hW₀M⟩).and <| (StDef.of_mem 0 2).and <|
        StDef.all (StDef.all ((StDef.of_mem 1 2).imp (((isDef_pairMem htr).relabel ![1, 0, 3]).imp
          ((StDef.of_mem 0 4).and (StDef.all (StDef.all
            ((stDef_pairMem_const htr ⟨F, hFM⟩ 2 1).imp
              ((stDef_pairMem_const htr ⟨F, hFM⟩ 6 0).imp
                (StDef.all ((StDef.of_mem 0 2).imp (StDef.of_mem 0 1).not))))))))))
      have hStepDef : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) :=
        hGoodDef.and (StDef.all ((StDef.of_mem 0 3).imp (hGoodDef.relabel ![1, 2, 0]).not))
      have hStepTot : ∀ (ξ : Ordinal.{u}) (hξ : ξ < M.modelOmegaOne) (g : M),
          M.IsRecSeq Step ⟨ξ.toZFSet, hZF.stToZFSet_mm_ofle hξ.le hω1M⟩ g →
          ∃! α : M, Step ⟨ξ.toZFSet, hZF.stToZFSet_mm_ofle hξ.le hω1M⟩ g α := by
        intro ξ hξ g hg
        have hξM := hZF.stToZFSet_mm_ofle hξ.le hω1M
        have hξω1 := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ
        -- Bound `g.ran` below `γ₁ < ω₁^M` using regularity of `ω₁^M`.
        have hgd : g.val.dom = ξ.toZFSet := hg.2.2.1
        have hgFunc : ZFSet.IsFunc ξ.toZFSet M.modelOmegaOne.toZFSet g.val := by
          refine ⟨fun q hq ↦ ?_, fun ζ hζ ↦ ?_⟩
          · obtain ⟨ζ, α, rfl⟩ := hg.2.1.1 q hq
            have hζξ : ζ ∈ ξ.toZFSet := by
              rw [← hgd]; exact ZFSet.mem_dom_iff.mpr ⟨α, hq⟩
            have hst := hg.2.2.2 ⟨ζ, htr.mem_of_mem hξM hζξ⟩ hζξ
              ⟨_, hZF.funcRestrict_mem g.property (htr.mem_of_mem hξM hζξ)⟩
              ⟨α, pair_right_mem htr (htr.mem_of_mem g.property hq)⟩ rfl hq
            exact ZFSet.pair_mem_prod.mpr ⟨hζξ, hW₀Sub hst.1.1⟩
          · have hζDom : ζ ∈ g.val.dom := by rw [hg.2.2.1]; exact hζ
            obtain ⟨α, hζα⟩ := ZFSet.mem_dom_iff.mp hζDom
            exact ⟨α, hζα, fun α' hα' ↦ hg.2.1.2 ζ α' α hα' hζα⟩
        obtain ⟨γ₁, hγ₁ω1, hγ₁Bnd⟩ :=
          hZF.bdd_of_isInnerModelRegularCardinal hω1Reg hξ g.property hgFunc
        -- Collect `B = ⋃_{ζ < ξ} F(g(ζ))`, show `B` is `M`-countable, and bound `bnd''B`.
        let ℱ := F.ran.sep fun s ↦ ∃ ζ β : M,
          ζ.val ∈ ξ.toZFSet ∧ ZFSet.pair ζ.val β.val ∈ g.val ∧ ZFSet.pair β.val s ∈ F
        have hℱM : ℱ ∈ M :=
          (StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨_, hξM⟩).and <|
            (stDef_pairMem_const htr ⟨g.val, g.property⟩ 1 0).and <|
            (stDef_pairMem_const htr ⟨F, hFM⟩ 0 2)))).sep_mem htr hcomp (hZF.ran_mem hFM)
        let embℱ := (ℱ.prod ξ.toZFSet).sep fun q ↦ ∃ s ζ : M,
          s.val ∈ ℱ ∧ ζ.val ∈ ξ.toZFSet ∧ (∃ β : M, ZFSet.pair ζ.val β.val ∈ g.val ∧
              ZFSet.pair β.val s.val ∈ F) ∧
          (∀ ζ' : M, ζ'.val ∈ ζ.val →
              ¬ ∃ β : M, ZFSet.pair ζ'.val β.val ∈ g.val ∧ ZFSet.pair β.val s.val ∈ F) ∧
          q = ZFSet.pair s.val ζ.val
        have hembℱM : embℱ ∈ M := by
          have hhit : M.StDef 2 (fun xs ↦ ∃ β : M, ZFSet.pair (xs 0).val β.val ∈ g.val ∧
              ZFSet.pair β.val (xs 1).val ∈ F) :=
            StDef.ex ((stDef_pairMem_const htr ⟨g.val, g.property⟩ 1 0).and
              (stDef_pairMem_const htr ⟨F, hFM⟩ 0 2))
          exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]) <|
            StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨ℱ, hℱM⟩).and <|
              (StDef.of_mem_const 0 ⟨_, hξM⟩).and <| (hhit.relabel ![0, 1]).and <|
              (StDef.all ((StDef.of_mem 0 1).imp (hhit.relabel ![0, 2]).not)).and <|
              ((isDef_isPair htr).relabel ![1, 0, 2]))).sep_mem htr hcomp (hrud.prod_mem hℱM hξM)
        have hembℱInj : ZFSet.IsZFInjection ℱ ξ.toZFSet embℱ := by
          refine ⟨⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun s hs ↦ ?_⟩,
            fun s₁ _ s₂ _ ζ h1 h2 ↦ ?_⟩
          · obtain ⟨_, ζ₀, β₀, hζ₀, hζ₀β, hβ₀s⟩ := ZFSet.mem_sep.mp hs
            obtain ⟨ζo, hζo, hζ₀Eq⟩ := Ordinal.mem_toZFSet_iff.mp hζ₀
            let S : Set Ordinal.{u} :=
              {α : Ordinal.{u} | α < ξ ∧ ∃ β, ZFSet.pair α.toZFSet β ∈ g.val ∧ ZFSet.pair β s ∈ F}
            have hSne : S.Nonempty := ⟨ζo, hζo, β₀.val, hζ₀Eq ▸ hζ₀β, hβ₀s⟩
            let ζ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
            obtain ⟨hζξ, β, hζβ, hβs⟩ :=
              WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
            have hζMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hζξ
            have hmin : ∀ ζ' : M, ζ'.val ∈ ζ.toZFSet →
                ¬ ∃ β' : M, ZFSet.pair ζ'.val β'.val ∈ g.val ∧ ZFSet.pair β'.val s ∈ F :=
              fun ζ' hlt ⟨β', h1', h2'⟩ ↦ by
                obtain ⟨η, hηζ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
                exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
                  ⟨hηζ.trans hζξ, β'.val, hEq ▸ h1', h2'⟩ hηζ
            refine ⟨ζ.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hs, hζMem⟩,
                ⟨s, htr.mem_of_mem hℱM hs⟩, ⟨_, htr.mem_of_mem hξM hζMem⟩, hs, hζMem,
                ⟨⟨β, pair_right_mem htr (htr.mem_of_mem g.property hζβ)⟩, hζβ, hβs⟩, hmin, rfl⟩,
              fun ζ' hζ' ↦ ?_⟩
            obtain ⟨_, s', ζ'', _, hζ''ξ, ⟨β', h1', h2'⟩, hmin', hpEq⟩ := ZFSet.mem_sep.mp hζ'
            obtain ⟨es, eζ⟩ := ZFSet.pair_injective hpEq
            obtain ⟨η, _, hζ''Eq⟩ := Ordinal.mem_toZFSet_iff.mp hζ''ξ
            rw [eζ, ← hζ''Eq]
            rcases lt_trichotomy η ζ with hlt | rfl | hgt
            · exact (hmin ζ'' (hζ''Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
                ⟨β', h1', es ▸ h2'⟩).elim
            · rfl
            · exact (hmin' ⟨_, htr.mem_of_mem hξM hζMem⟩
                (hζ''Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
                ⟨⟨β, pair_right_mem htr (htr.mem_of_mem g.property hζβ)⟩, hζβ, es.symm ▸ hβs⟩).elim
          · obtain ⟨_, s₁', ζ₁, _, _, ⟨β₁, h1g, h1F⟩, _, hp1⟩ := ZFSet.mem_sep.mp h1
            obtain ⟨_, s₂', ζ₂, _, _, ⟨β₂, h2g, h2F⟩, _, hp2⟩ := ZFSet.mem_sep.mp h2
            obtain ⟨es1, eζ1⟩ := ZFSet.pair_injective hp1
            obtain ⟨es2, eζ2⟩ := ZFSet.pair_injective hp2
            have eβ := hg.2.1.2 ζ₁.val β₁.val β₂.val h1g (eζ1.symm.trans eζ2 ▸ h2g)
            rw [es1, es2]; exact hFPF.2 β₁.val s₁'.val s₂'.val h1F (eβ ▸ h2F)
        have hξCnt : M.IsModelCountable ξ.toZFSet := hM.isModelCountable_iff_lt_modelOmegaOne.mpr
          ⟨hξM, ξ, hξ, ZFSet.funcId _, hZF.funcId_mem hξM,
            (ZFSet.isZFBijection_funcId _).isZFInjection⟩
        have hℱCnt : M.IsModelCountable ℱ := hZF.isModelCountable_of_inj hℱM hembℱM hembℱInj hξCnt
        let B := ℱ.sUnion
        have hBM : B ∈ M := hrud.sUnion_mem hℱM
        have hBCnt : M.IsModelCountable B := hM.isModelCountable_sUnion hℱCnt fun s hs ↦ by
          obtain ⟨_, ζ, β, hζ, hζβ, hβs⟩ := ZFSet.mem_sep.mp hs
          have hβW₀ : β.val ∈ W₀ :=
            (hg.2.2.2 ζ hζ ⟨_, hZF.funcRestrict_mem g.property ζ.property⟩ β rfl hζβ).1.1
          exact hZF.isModelFinite_isModelCountable <|
            hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨htr.mem_of_mem hℱM hs,
              hsz β.val hβW₀ s hβs ▸ Cardinal.natCast_lt_aleph0⟩
        obtain ⟨_, injB, hinjBM, hinjB⟩ := hBCnt
        -- Function `bndω : ω → ω₁^M` bounding occurrences of each `x ∈ B`.
        let bndω := (Ordinal.omega0.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun q ↦ ∃ k δ : M,
          k.val ∈ Ordinal.omega0.toZFSet ∧ δ.val ∈ M.modelOmegaOne.toZFSet ∧
              q = ZFSet.pair k.val δ.val ∧
          ((∃ x : M, x.val ∈ B ∧ ZFSet.pair x.val k.val ∈ injB ∧
              (∀ α s : M, α.val ∈ W₀ → ZFSet.pair α.val s.val ∈ F → x.val ∈ s.val → α.val ∈ δ.val) ∧
              (∀ δ' : M, δ'.val ∈ δ.val → ¬ ∀ α s : M, α.val ∈ W₀ → ZFSet.pair α.val s.val ∈ F →
                x.val ∈ s.val → α.val ∈ δ'.val)) ∨
            ((¬ ∃ x : M, x.val ∈ B ∧ ZFSet.pair x.val k.val ∈ injB) ∧ δ.val = ∅))
        have hbndωM : bndω ∈ M := by
          have hcov : M.StDef 2 (fun xs ↦ ∀ α s : M, α.val ∈ W₀ → ZFSet.pair α.val s.val ∈ F →
              (xs 0).val ∈ s.val → α.val ∈ (xs 1).val) :=
            StDef.all (StDef.all ((StDef.of_mem_const 1 ⟨W₀, hW₀M⟩).imp
              ((stDef_pairMem_const htr ⟨F, hFM⟩ 1 0).imp
                ((StDef.of_mem 2 0).imp (StDef.of_mem 1 3)))))
          exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply, Subtype.ext_iff]) <|
            StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
              (StDef.of_mem_const 0 ⟨_, hω1M⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
              ((StDef.ex ((StDef.of_mem_const 0 ⟨B, hBM⟩).and <|
                (stDef_pairMem_const htr ⟨injB, hinjBM⟩ 0 2).and <|
                (hcov.relabel ![0, 1]).and <|
                (StDef.all ((StDef.of_mem 0 2).imp (hcov.relabel ![1, 0]).not)))).or
                (((StDef.ex ((StDef.of_mem_const 0 ⟨B, hBM⟩).and
                  (stDef_pairMem_const htr ⟨injB, hinjBM⟩ 0 2))).not).and
                  (StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩))))).sep_mem htr hcomp
            (hrud.prod_mem hωM hω1M)
        have hbndωFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet bndω := by
          refine ⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun k hkω ↦ ?_⟩
          have hkM := htr.mem_of_mem hωM hkω
          by_cases hex : ∃ x ∈ B, ZFSet.pair x k ∈ injB
          · obtain ⟨x, hxB, hxk⟩ := hex
            have hxU : x ∈ U := by
              obtain ⟨s, hsℱ, hxs⟩ := ZFSet.mem_sUnion.mp hxB
              exact ZFSet.mem_sUnion.mpr ⟨s, (ZFSet.mem_sep.mp hsℱ).1, hxs⟩
            obtain ⟨δ₀, hδ₀ω1, hδ₀⟩ := hBndAll x hxU
            obtain ⟨δo, hδo, hδ₀Eq⟩ := Ordinal.mem_toZFSet_iff.mp hδ₀ω1
            let S : Set Ordinal.{u} := {η : Ordinal.{u} | η < M.modelOmegaOne ∧
              ∀ α ∈ W₀, ∀ s, ZFSet.pair α s ∈ F → x ∈ s → α ∈ η.toZFSet}
            have hSne : S.Nonempty := ⟨δo, hδo, hδ₀Eq ▸ hδ₀⟩
            let δ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
            obtain ⟨hδω1, hδCov⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
            have hδMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hδω1
            have hδMin : ∀ δ' : M, δ'.val ∈ δ.toZFSet → ¬ ∀ α s : M, α.val ∈ W₀ →
                ZFSet.pair α.val s.val ∈ F → x ∈ s.val → α.val ∈ δ'.val := fun δ' hlt hcov' ↦ by
              obtain ⟨η, hηδ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
              exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
                ⟨hηδ.trans hδω1, fun α hα s hαs hxs ↦ hEq ▸ hcov' ⟨α, htr.mem_of_mem hW₀M hα⟩
                  ⟨s, pair_right_mem htr (htr.mem_of_mem hFM hαs)⟩ hα hαs hxs⟩ hηδ
            refine ⟨δ.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hkω, hδMem⟩,
                ⟨k, hkM⟩, ⟨_, htr.mem_of_mem hω1M hδMem⟩, hkω, hδMem, rfl,
                .inl ⟨⟨x, htr.mem_of_mem hBM hxB⟩, hxB, hxk,
                  fun α s hα hαs hxs ↦ hδCov α.val hα s.val hαs hxs, hδMin⟩⟩, fun δ' hδ' ↦ ?_⟩
            obtain ⟨_, k', δ'', _, hδ''ω1, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hδ'
            obtain ⟨ek, eδ⟩ := ZFSet.pair_injective hpEq
            rcases hdisj with ⟨x', hx'B, hx'k, hcov', hmin'⟩ | ⟨hno, _⟩
            · have ex := hinjB.2 x'.val hx'B x hxB k (ek ▸ hx'k) hxk
              obtain ⟨η, _, hδ''Eq⟩ := Ordinal.mem_toZFSet_iff.mp hδ''ω1
              rw [eδ, ← hδ''Eq]
              rcases lt_trichotomy η δ with hlt | rfl | hgt
              · exact (hδMin δ'' (hδ''Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
                  (ex ▸ hcov')).elim
              · rfl
              · exact (hmin' ⟨_, htr.mem_of_mem hω1M hδMem⟩
                  (hδ''Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
                  fun α s hα hαs hxs ↦ hδCov α.val hα s.val hαs (ex ▸ hxs)).elim
            · exact (hno ⟨⟨x, htr.mem_of_mem hBM hxB⟩, hxB, ek.symm ▸ hxk⟩).elim
          · have h0ω1 : (∅ : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet :=
              Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
                (Ordinal.omega0_pos.trans hω1Spec.1)
            refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hkω, h0ω1⟩,
                ⟨k, hkM⟩, ⟨∅, hrud.empty_mem⟩, hkω, h0ω1, rfl,
                .inr ⟨fun ⟨x, hxB, hxk⟩ ↦ hex ⟨x.val, hxB, hxk⟩, rfl⟩⟩, fun δ' hδ' ↦ ?_⟩
            obtain ⟨_, k', δ'', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hδ'
            obtain ⟨ek, eδ⟩ := ZFSet.pair_injective hpEq
            rcases hdisj with ⟨x', hx'B, hx'k, _, _⟩ | ⟨_, hδ0⟩
            · exact (hex ⟨x'.val, hx'B, ek ▸ hx'k⟩).elim
            · exact eδ.trans hδ0
        obtain ⟨γ₂, hγ₂ω1, hγ₂Bnd⟩ :=
          hZF.bdd_of_isInnerModelRegularCardinal hω1Reg hω1Spec.1 hbndωM hbndωFunc
        let γ := max ξ (max γ₁ γ₂)
        have hγω1 : γ < M.modelOmegaOne := max_lt hξ (max_lt hγ₁ω1 hγ₂ω1)
        obtain ⟨α₀, hα₀W₀, hγα₀⟩ := hW₀Unb γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγω1)
        obtain ⟨α₀o, hα₀o, hα₀Eq⟩ := Ordinal.mem_toZFSet_iff.mp (hW₀Sub hα₀W₀)
        have hγα₀' : γ < α₀o := Ordinal.toZFSet_mem_toZFSet_iff.mp (hα₀Eq ▸ hγα₀)
        have hGoodα₀ : Good ⟨ξ.toZFSet, hξM⟩ g ⟨α₀, htr.mem_of_mem hW₀M hα₀W₀⟩ := by
          refine ⟨hα₀W₀, hα₀Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
            ((le_max_left ξ _).trans_lt hγα₀'), fun ζ β hζξ hζβ ↦ ?_⟩
          have hβγ₁ := hγ₁Bnd ζ.val hζξ β.val hζβ
          obtain ⟨βo, hβγ₁', hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβγ₁
          refine ⟨(by
            change β.val ∈ α₀; rw [← hα₀Eq, ← hβEq]
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
              (hβγ₁'.trans (((le_max_left γ₁ γ₂).trans (le_max_right ξ _)).trans_lt hγα₀'))),
            fun s t hβs hαt z hzs hzt ↦ ?_⟩
          have hzB : z.val ∈ B := ZFSet.mem_sUnion.mpr ⟨s.val, ZFSet.mem_sep.mpr
            ⟨ZFSet.mem_ran_iff.mpr ⟨β.val, hβs⟩, ζ, β, hζξ, hζβ, hβs⟩, hzs⟩
          obtain ⟨k, hzk, _⟩ := hinjB.1.2 z.val hzB
          have hkω := (ZFSet.pair_mem_prod.mp (hinjB.1.1 hzk)).2
          obtain ⟨δ, hkδ, _⟩ := hbndωFunc.2 k hkω
          have hδγ₂ := hγ₂Bnd k hkω δ hkδ
          obtain ⟨δo, hδγ₂', hδEq⟩ := Ordinal.mem_toZFSet_iff.mp hδγ₂
          obtain ⟨_, k', δ', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hkδ
          obtain ⟨ek, eδ⟩ := ZFSet.pair_injective hpEq
          rcases hdisj with ⟨z', hz'B, hz'k, hcov', _⟩ | ⟨hno, _⟩
          · have ez := hinjB.2 z'.val hz'B z.val hzB k (ek ▸ hz'k) hzk
            have hα₀δ : α₀ ∈ δ'.val :=
              hcov' ⟨α₀, htr.mem_of_mem hW₀M hα₀W₀⟩ t hα₀W₀ hαt (ez ▸ hzt)
            have hα₀lt : α₀o < δo := Ordinal.toZFSet_mem_toZFSet_iff.mp
              (by rw [hα₀Eq, hδEq, eδ]; exact hα₀δ)
            exact (not_lt_of_ge ((hδγ₂'.trans
              (((le_max_right γ₁ γ₂).trans (le_max_right ξ _)).trans_lt hγα₀')).le)) hα₀lt
          · exact hno ⟨z, hzB, ek.symm ▸ hzk⟩
        -- Take the least ordinal `α ∈ W₀` satisfying `Good ξ g α`.
        let T : Set Ordinal.{u} := {η : Ordinal.{u} | ∃ hη : η < M.modelOmegaOne,
          Good ⟨ξ.toZFSet, hξM⟩ g ⟨η.toZFSet, hZF.stToZFSet_mm_ofle hη.le hω1M⟩}
        have hTne : T.Nonempty := ⟨α₀o, hα₀o, by
          convert hGoodα₀ using 1; exact Subtype.ext hα₀Eq⟩
        let α := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) T hTne
        obtain ⟨hαω1, hGoodα⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) T hTne
        have hαM := hZF.stToZFSet_mm_ofle hαω1.le hω1M
        have hminα : ∀ α' : M, α'.val ∈ α.toZFSet → ¬ Good ⟨ξ.toZFSet, hξM⟩ g α' :=
          fun α' hlt hG' ↦ by
            obtain ⟨η, hηα, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
            exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) T
              ⟨hηα.trans hαω1, by convert hG' using 1; exact Subtype.ext hEq⟩ hηα
        refine ⟨⟨α.toZFSet, hαM⟩, ⟨hGoodα, hminα⟩, fun α' hα' ↦ ?_⟩
        obtain ⟨η, hηω1, hα'Eq⟩ := Ordinal.mem_toZFSet_iff.mp (hW₀Sub hα'.1.1)
        apply Subtype.ext; rw [← hα'Eq]
        rcases lt_trichotomy η α with hlt | rfl | hgt
        · exact (hminα α' (hα'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hα'.1).elim
        · rfl
        · exact (hα'.2 ⟨α.toZFSet, hαM⟩
            (hα'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) hGoodα).elim
      obtain ⟨G, hGrec, _⟩ := hZF.transfiniteRecursion hω1M hStepDef hStepTot
      have hGd : G.val.dom = M.modelOmegaOne.toZFSet := hGrec.2.2.1
      let W := G.val.ran
      have hWM : W ∈ M := hZF.ran_mem G.property
      have hWSub : W ⊆ W₀ := fun α hα ↦ by
        obtain ⟨ξ, hξα⟩ := ZFSet.mem_ran_iff.mp hα
        have hξω1 : ξ ∈ M.modelOmegaOne.toZFSet := by
          rw [← hGd]; exact ZFSet.mem_dom_iff.mpr ⟨α, hξα⟩
        exact (hGrec.2.2.2 ⟨ξ, htr.mem_of_mem hω1M hξω1⟩ hξω1
          ⟨_, hZF.funcRestrict_mem G.property (htr.mem_of_mem hω1M hξω1)⟩
          ⟨α, htr.mem_of_mem hWM hα⟩ rfl hξα).1.1
      have hWUnb : ∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ W, β ∈ α := fun β hβ ↦ by
        have hβDom : β ∈ G.val.dom := by rw [hGd]; exact hβ
        obtain ⟨α, hβα⟩ := ZFSet.mem_dom_iff.mp hβDom
        have hst := hGrec.2.2.2 ⟨β, htr.mem_of_mem hω1M hβ⟩ hβ
          ⟨_, hZF.funcRestrict_mem G.property (htr.mem_of_mem hω1M hβ)⟩
          ⟨α, pair_right_mem htr (htr.mem_of_mem G.property hβα)⟩ rfl hβα
        exact ⟨α, ZFSet.mem_ran_iff.mpr ⟨β, hβα⟩, hst.1.2.1⟩
      refine ⟨W, hWM, ∅, hrud.empty_mem, hWSub, hWUnb, fun α₁ hα₁ α₂ hα₂ hne s₁ s₂ h1 h2 ↦ ?_⟩
      obtain ⟨ξ₁, hξ₁⟩ := ZFSet.mem_ran_iff.mp hα₁
      obtain ⟨ξ₂, hξ₂⟩ := ZFSet.mem_ran_iff.mp hα₂
      have hξ₁ω1 : ξ₁ ∈ M.modelOmegaOne.toZFSet := by
        rw [← hGd]; exact ZFSet.mem_dom_iff.mpr ⟨α₁, hξ₁⟩
      have hξ₂ω1 : ξ₂ ∈ M.modelOmegaOne.toZFSet := by
        rw [← hGd]; exact ZFSet.mem_dom_iff.mpr ⟨α₂, hξ₂⟩
      obtain ⟨o₁, _, ho₁⟩ := Ordinal.mem_toZFSet_iff.mp hξ₁ω1
      obtain ⟨o₂, _, ho₂⟩ := Ordinal.mem_toZFSet_iff.mp hξ₂ω1
      have hdisj : ∀ z, z ∈ s₁ → z ∉ s₂ := by
        rcases lt_trichotomy o₁ o₂ with hlt | rfl | hgt
        · have h12 : ξ₁ ∈ ξ₂ := ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
          have hst := hGrec.2.2.2 ⟨ξ₂, htr.mem_of_mem hω1M hξ₂ω1⟩ hξ₂ω1
            ⟨_, hZF.funcRestrict_mem G.property (htr.mem_of_mem hω1M hξ₂ω1)⟩
            ⟨α₂, htr.mem_of_mem hWM hα₂⟩ rfl hξ₂
          have hdisj' := (hst.1.2.2 ⟨ξ₁, htr.mem_of_mem hω1M hξ₁ω1⟩
            ⟨α₁, htr.mem_of_mem hWM hα₁⟩ h12 (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hξ₁, h12⟩)).2
            ⟨s₁, pair_right_mem htr (htr.mem_of_mem hFM h1)⟩
            ⟨s₂, pair_right_mem htr (htr.mem_of_mem hFM h2)⟩ h1 h2
          exact fun z hz1 ↦ hdisj' ⟨z, htr.mem_of_mem (pair_right_mem htr (htr.mem_of_mem hFM h1))
            hz1⟩ hz1
        · exact (hne (hGrec.2.1.2 ξ₁ α₁ α₂ hξ₁ (ho₁.symm.trans ho₂ ▸ hξ₂))).elim
        · have h21 : ξ₂ ∈ ξ₁ := ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
          have hst := hGrec.2.2.2 ⟨ξ₁, htr.mem_of_mem hω1M hξ₁ω1⟩ hξ₁ω1
            ⟨_, hZF.funcRestrict_mem G.property (htr.mem_of_mem hω1M hξ₁ω1)⟩
            ⟨α₁, htr.mem_of_mem hWM hα₁⟩ rfl hξ₁
          have hdisj' := (hst.1.2.2 ⟨ξ₂, htr.mem_of_mem hω1M hξ₂ω1⟩
            ⟨α₂, htr.mem_of_mem hWM hα₂⟩ h21 (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hξ₂, h21⟩)).2
            ⟨s₂, pair_right_mem htr (htr.mem_of_mem hFM h2)⟩
            ⟨s₁, pair_right_mem htr (htr.mem_of_mem hFM h1)⟩ h2 h1
          exact fun z hz1 hz2 ↦ hdisj'
            ⟨z, htr.mem_of_mem (pair_right_mem htr (htr.mem_of_mem hFM h2)) hz2⟩ hz2 hz1
      exact ZFSet.ext fun z ↦ ⟨fun hz ↦ (hdisj z (ZFSet.mem_inter.mp hz).1
        (ZFSet.mem_inter.mp hz).2).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩

/-- **Internal $\Delta$-System Lemma on $(\omega_1)^M$**: every $(\omega_1)^M$-indexed family
`F ∈ M` of `M`-finite sets contains an unbounded subfamily `W ⊆ (ω₁)^M` in `M` with a common root
`r ∈ M` such that `F(α₁) ∩ F(α₂) = r` for all distinct `α₁, α₂ ∈ W`. -/
theorem IsZFCModel.deltaSystem_modelOmegaOne (hM : M.IsZFCModel) {F : ZFSet.{u}}
    (hFM : F ∈ M) (hFPF : ZFSet.IsPartialFunc F) (hFdom : F.dom = M.modelOmegaOne.toZFSet)
    (hFin : ∀ α s, ZFSet.pair α s ∈ F → M.IsModelFinite s) :
    ∃ W ∈ M, ∃ r ∈ M, W ⊆ M.modelOmegaOne.toZFSet ∧
      (∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ W, β ∈ α) ∧
      ∀ α₁ ∈ W, ∀ α₂ ∈ W, α₁ ≠ α₂ →
        ∀ s₁ s₂, ZFSet.pair α₁ s₁ ∈ F → ZFSet.pair α₂ s₂ ∈ F → s₁ ∩ s₂ = r := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have hω1Spec := hZF.modelOmegaOne_spec
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Spec.2.1.1
  have hω1Reg : M.IsInnerModelRegularCardinal M.modelOmegaOne :=
    hM.stInnerModelRegCardinal_modelOmegaOneCard
  -- By regularity of `(ω₁)^M`, some finite size `k ∈ ω` occurs unboundedly often.
  have hHasSize : ∃ n : ℕ, ∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ M.modelOmegaOne.toZFSet,
      β ∈ α ∧ ∃ s, ZFSet.pair α s ∈ F ∧ s.card = (n : Cardinal.{u}) := by
    by_contra hnone
    have hbndAll : ∀ k ∈ Ordinal.omega0.toZFSet, ∃ δ ∈ M.modelOmegaOne.toZFSet,
        ∀ α s, α ∈ M.modelOmegaOne.toZFSet → ZFSet.pair α s ∈ F →
          (∃ b ∈ M, ZFSet.IsZFBijection s k b) → α ∈ δ := fun k hkω ↦ by
      obtain ⟨αk, hαk, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαk
      have hnot : ¬ ∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ M.modelOmegaOne.toZFSet,
          β ∈ α ∧ ∃ s, ZFSet.pair α s ∈ F ∧ s.card = (n : Cardinal.{u}) := fun h ↦ hnone ⟨n, h⟩
      have ⟨β, hβω1, hnoβ⟩ : ∃ β ∈ M.modelOmegaOne.toZFSet, ¬ ∃ α ∈ M.modelOmegaOne.toZFSet,
          β ∈ α ∧ ∃ s, ZFSet.pair α s ∈ F ∧ s.card = (n : Cardinal.{u}) := by
        by_contra h; exact hnot fun β hβ ↦ by_contra fun h1 ↦ h ⟨β, hβ, h1⟩
      obtain ⟨βo, hβo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβω1
      have hlim := hZF.stSuccLimit_of_isInnerModelCardinal hω1Spec.1.le hω1Spec.2.1
      refine ⟨(βo + 1).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hlim.succ_lt hβo),
        fun α s hαω1 hαs ⟨b, _, hb⟩ ↦ ?_⟩
      obtain ⟨αo, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hαω1
      have hsc : s.card = (n : Cardinal.{u}) := by
        have hc := ZFSet.card_eq_of_isZFBijection hb
        rwa [Ordinal.card_toZFSet, Ordinal.card_nat] at hc
      have hle : αo ≤ βo := not_lt.mp fun hgt ↦
        hnoβ ⟨αo.toZFSet, hαω1, Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt, s, hαs, hsc⟩
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr hle)
    let bnd := (Ordinal.omega0.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun q ↦ ∃ k δ : M,
      k.val ∈ Ordinal.omega0.toZFSet ∧ δ.val ∈ M.modelOmegaOne.toZFSet ∧
          q = ZFSet.pair k.val δ.val ∧
      (∀ α s b : M, α.val ∈ M.modelOmegaOne.toZFSet → ZFSet.pair α.val s.val ∈ F →
        ZFSet.IsZFBijection s.val k.val b.val → α.val ∈ δ.val) ∧
      (∀ δ' : M, δ'.val ∈ δ.val → ¬ ∀ α s b : M, α.val ∈ M.modelOmegaOne.toZFSet →
        ZFSet.pair α.val s.val ∈ F → ZFSet.IsZFBijection s.val k.val b.val → α.val ∈ δ'.val)
    have hbndM : bnd ∈ M := by
      have hcov : M.StDef 2 (fun xs ↦ ∀ α s b : M, α.val ∈ M.modelOmegaOne.toZFSet →
          ZFSet.pair α.val s.val ∈ F → ZFSet.IsZFBijection s.val (xs 0).val b.val →
              α.val ∈ (xs 1).val) :=
        StDef.all (StDef.all (StDef.all ((StDef.of_mem_const 2 ⟨_, hω1M⟩).imp
          ((stDef_pairMem_const htr ⟨F, hFM⟩ 2 1).imp
            (((isDef_isBij htr).relabel ![1, 3, 0]).imp (StDef.of_mem 2 4))))))
      exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
        StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
          (StDef.of_mem_const 0 ⟨_, hω1M⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
          (hcov.relabel ![1, 0]).and <|
          (StDef.all ((StDef.of_mem 0 1).imp (hcov.relabel ![2, 0]).not)))).sep_mem htr hcomp
        (hrud.prod_mem hωM hω1M)
    have hbndFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet bnd := by
      refine ⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun k hkω ↦ ?_⟩
      obtain ⟨δ₀, hδ₀ω1, hδ₀⟩ := hbndAll k hkω
      obtain ⟨δo, hδo, hδ₀Eq⟩ := Ordinal.mem_toZFSet_iff.mp hδ₀ω1
      let S : Set Ordinal.{u} := {η : Ordinal.{u} | η < M.modelOmegaOne ∧
        ∀ α s, α ∈ M.modelOmegaOne.toZFSet → ZFSet.pair α s ∈ F →
          (∃ b ∈ M, ZFSet.IsZFBijection s k b) → α ∈ η.toZFSet}
      have hSne : S.Nonempty := ⟨δo, hδo, hδ₀Eq ▸ hδ₀⟩
      let δ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
      obtain ⟨hδω1, hδCov⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
      have hδMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hδω1
      have hδMin : ∀ δ' : M, δ'.val ∈ δ.toZFSet → ¬ ∀ α s b : M, α.val ∈ M.modelOmegaOne.toZFSet →
          ZFSet.pair α.val s.val ∈ F → ZFSet.IsZFBijection s.val k b.val → α.val ∈ δ'.val :=
        fun δ' hlt hcov' ↦ by
          obtain ⟨η, hηδ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
          exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
            ⟨hηδ.trans hδω1, fun α s hα hαs ⟨b, hbM, hb⟩ ↦
              hEq ▸ hcov' ⟨α, htr.mem_of_mem hω1M hα⟩
                ⟨s, pair_right_mem htr (htr.mem_of_mem hFM hαs)⟩ ⟨b, hbM⟩ hα hαs hb⟩ hηδ
      refine ⟨δ.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hkω, hδMem⟩,
          ⟨k, htr.mem_of_mem hωM hkω⟩, ⟨_, htr.mem_of_mem hω1M hδMem⟩, hkω, hδMem, rfl,
          fun α s b hα hαs hb ↦ hδCov α.val s.val hα hαs ⟨b.val, b.property, hb⟩, hδMin⟩, fun δ'
              hδ' ↦ ?_⟩
      obtain ⟨_, k', δ'', _, hδ''ω1, hpEq, hcov', hmin'⟩ := ZFSet.mem_sep.mp hδ'
      obtain ⟨ek, eδ⟩ := ZFSet.pair_injective hpEq
      obtain ⟨η, _, hδ''Eq⟩ := Ordinal.mem_toZFSet_iff.mp hδ''ω1
      rw [eδ, ← hδ''Eq]
      rcases lt_trichotomy η δ with hlt | rfl | hgt
      · exact (hδMin δ'' (hδ''Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (ek ▸ hcov')).elim
      · rfl
      · exact (hmin' ⟨_, htr.mem_of_mem hω1M hδMem⟩
          (hδ''Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
          fun α s b hα hαs hb ↦ hδCov α.val s.val hα hαs ⟨b.val, b.property, ek ▸ hb⟩).elim
    obtain ⟨γ, hγω1, hγBnd⟩ :=
      hZF.bdd_of_isInnerModelRegularCardinal hω1Reg hω1Spec.1 hbndM hbndFunc
    have hγMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγω1
    obtain ⟨s, hγs⟩ := ZFSet.mem_dom_iff.mp (hFdom.symm ▸ hγMem)
    obtain ⟨_, k, hkω, b, hbM, hb⟩ := hFin γ.toZFSet s hγs
    obtain ⟨δ, hkδ, _⟩ := hbndFunc.2 k hkω
    have hδγ := hγBnd k hkω δ hkδ
    obtain ⟨_, k', δ', _, _, hpEq, hcov, _⟩ := ZFSet.mem_sep.mp hkδ
    obtain ⟨ek, eδ⟩ := ZFSet.pair_injective hpEq
    have hγδ : γ.toZFSet ∈ δ'.val := hcov ⟨_, htr.mem_of_mem hω1M hγMem⟩
      ⟨s, pair_right_mem htr (htr.mem_of_mem hFM hγs)⟩ ⟨b, hbM⟩ hγMem hγs (ek.symm ▸ hb)
    exact ZFSet.mem_asymm (eδ ▸ hγδ) hδγ
  obtain ⟨n, hnUnb⟩ := hHasSize
  let nZ : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
  have hnM : nZ ∈ M := hrud.natCast_toZFSet_mem n
  let W₀ := M.modelOmegaOne.toZFSet.sep fun α ↦ ∃ s b : M,
    ZFSet.pair α s.val ∈ F ∧ ZFSet.IsZFBijection s.val nZ b.val
  have hW₀M : W₀ ∈ M :=
    (StDef.ex (StDef.ex ((stDef_pairMem_const htr ⟨F, hFM⟩ 2 1).and
      ((((isDef_isBij htr).relabel ![1, 0, 2]).fix ⟨nZ, hnM⟩).relabel ![1, 0])))).sep_mem htr hcomp
      hω1M
  have hW₀Unb : ∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ W₀, β ∈ α := fun β hβ ↦ by
    obtain ⟨α, hαω1, hβα, s, hαs, hsc⟩ := hnUnb β hβ
    have hsM := pair_right_mem htr (htr.mem_of_mem hFM hαs)
    obtain ⟨b, hbM, hb⟩ := hZF.exists_bij_nat_of_card_eq n hsM hsc
    exact ⟨α, ZFSet.mem_sep.mpr ⟨hαω1, ⟨s, hsM⟩, ⟨b, hbM⟩, hαs, hb⟩, hβα⟩
  have hW₀Sz : ∀ α ∈ W₀, ∀ s, ZFSet.pair α s ∈ F → s.card = (n : Cardinal.{u}) :=
    fun α hα s hαs ↦ by
      obtain ⟨_, s', b, hαs', hb⟩ := ZFSet.mem_sep.mp hα
      have hc := ZFSet.card_eq_of_isZFBijection (hFPF.2 α s' s hαs' hαs ▸ hb)
      rwa [Ordinal.card_toZFSet, Ordinal.card_nat] at hc
  obtain ⟨W, hWM, r, hrM, hWW₀, hWUnb, hWDelta⟩ := deltaSystem_modelOmegaOne_const hM n hW₀M hFM
    ZFSet.sep_subset hW₀Unb hFPF (fun α hα ↦ hFdom.symm ▸ (ZFSet.mem_sep.mp hα).1) hW₀Sz
  exact ⟨W, hWM, r, hrM, fun α hα ↦ (ZFSet.mem_sep.mp (hWW₀ hα)).1, hWUnb, hWDelta⟩

end DeltaSystem

/-! ### 4. Maximal Antichains in `M` -/

section MaximalAntichains

/-- Every subset `S ∈ M` of a forcing poset `(pSet, leSet, one)` in `M` contains a maximal
antichain `A ∈ M`. -/
theorem IsZFCModel.exists_maximal_antichain (hM : M.IsZFCModel) {pSet leSet one S : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hSM : S ∈ M) (hSp : S ⊆ pSet) :
    ∃ A ∈ M, A ⊆ S ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        ¬ ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) ∧
      ∀ s ∈ S, ∃ a ∈ A, ∃ r ∈ pSet, ZFSet.pair r s ∈ leSet ∧ ZFSet.pair r a ∈ leSet := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  obtain ⟨θ, hθM, enum, henumM, henum⟩ := hM.exists_wellOrder hSM
  let oneZ : ZFSet.{u} := insert ∅ ∅
  have h1M : oneZ ∈ M := hrud.insert_mem hrud.empty_mem hrud.empty_mem
  have h01 : (∅ : ZFSet.{u}) ≠ oneZ := fun h ↦ by
    have hmem : (∅ : ZFSet.{u}) ∈ oneZ := ZFSet.mem_insert_iff.mpr (.inl rfl)
    rw [← h] at hmem
    exact ZFSet.notMem_empty ∅ hmem
  let Compat : M → M → Prop := fun p q ↦
    ∃ r : M, r.val ∈ pSet ∧ ZFSet.pair r.val p.val ∈ leSet ∧ ZFSet.pair r.val q.val ∈ leSet
  have hCompatDef : M.StDef 2 (fun xs ↦ Compat (xs 0) (xs 1)) :=
    StDef.ex ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
      (stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1).and
        (stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 2))
  let Step : M → M → M → Prop := fun α g y ↦
    ((∃ s : M, ZFSet.pair α.val s.val ∈ enum ∧
        ∀ β t : M, β.val ∈ α.val → ZFSet.pair β.val oneZ ∈ g.val → ZFSet.pair β.val t.val ∈ enum →
          ¬ Compat s t) ∧ y.val = oneZ) ∨
    ((¬ ∃ s : M, ZFSet.pair α.val s.val ∈ enum ∧
        ∀ β t : M, β.val ∈ α.val → ZFSet.pair β.val oneZ ∈ g.val → ZFSet.pair β.val t.val ∈ enum →
          ¬ Compat s t) ∧ y.val = ∅)
  have hStepDef : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) := by
    have hPick : M.StDef 3 (fun xs ↦ ∃ s : M, ZFSet.pair (xs 0).val s.val ∈ enum ∧
        ∀ β t : M, β.val ∈ (xs 0).val → ZFSet.pair β.val oneZ ∈ (xs 1).val →
          ZFSet.pair β.val t.val ∈ enum → ¬ Compat s t) :=
      StDef.ex ((stDef_pairMem_const htr ⟨enum, henumM⟩ 1 0).and <|
        StDef.all (StDef.all ((StDef.of_mem 1 3).imp
          (((((isDef_pairMem htr).relabel ![1, 0, 2]).fix ⟨oneZ, h1M⟩).relabel ![1, 4]).imp
            ((stDef_pairMem_const htr ⟨enum, henumM⟩ 1 0).imp
              (hCompatDef.relabel ![2, 0]).not)))))
    exact ((hPick.and (StDef.of_const_eq 2 ⟨oneZ, h1M⟩)).or
      (hPick.not.and (StDef.of_const_eq 2 ⟨∅, hrud.empty_mem⟩))).congr fun xs ↦ by
        simp only [Step, Subtype.ext_iff]
  have hStepTot : ∀ (α : Ordinal.{u}) (hα : α < θ) (g : M),
      M.IsRecSeq Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hθM⟩ g →
      ∃! y : M, Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hθM⟩ g y := by
    intro α hα g _
    by_cases h : ∃ s : M, ZFSet.pair α.toZFSet s.val ∈ enum ∧
        ∀ β t : M, β.val ∈ α.toZFSet → ZFSet.pair β.val oneZ ∈ g.val →
            ZFSet.pair β.val t.val ∈ enum →
          ¬ Compat s t
    · exact ⟨⟨oneZ, h1M⟩, .inl ⟨h, rfl⟩, fun y hy ↦ Subtype.ext
        (hy.elim And.right fun ⟨hno, _⟩ ↦ (hno h).elim)⟩
    · exact ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨h, rfl⟩, fun y hy ↦ Subtype.ext
        (hy.elim (fun ⟨hyes, _⟩ ↦ (h hyes).elim) And.right)⟩
  obtain ⟨H, hHrec, _⟩ := hZF.transfiniteRecursion hθM hStepDef hStepTot
  let A := S.sep fun s ↦ ∃ α : M, α.val ∈ θ.toZFSet ∧ ZFSet.pair α.val s ∈ enum ∧
    ZFSet.pair α.val oneZ ∈ H.val
  have hAM : A ∈ M :=
    (StDef.ex ((StDef.of_mem_const 0 ⟨_, hθM⟩).and <|
      (stDef_pairMem_const htr ⟨enum, henumM⟩ 0 1).and <|
      (((stDef_pairMem_const htr ⟨H.val, H.property⟩ 1 0).fix ⟨oneZ, h1M⟩).relabel ![0]))).sep_mem
          htr hcomp
      hSM
  refine ⟨A, hAM, ZFSet.sep_subset, fun p hp q hq hne ⟨r, hrp, hrpLe, hrqLe⟩ ↦ ?_,
    fun s hs ↦ ?_⟩
  · obtain ⟨_, α, hαθ, hαp, hα1⟩ := ZFSet.mem_sep.mp hp
    obtain ⟨_, β, hβθ, hβq, hβ1⟩ := ZFSet.mem_sep.mp hq
    obtain ⟨αo, _, hαEq⟩ := Ordinal.mem_toZFSet_iff.mp hαθ
    obtain ⟨βo, _, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβθ
    rcases lt_trichotomy αo βo with hlt | rfl | hgt
    · have hαβ : α.val ∈ β.val := hαEq ▸ hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      have hst := hHrec.2.2.2 β hβθ ⟨_, hZF.funcRestrict_mem H.property β.property⟩ ⟨oneZ, h1M⟩
          rfl hβ1
      obtain ⟨s, hβs, hinc⟩ := hst.elim And.left fun ⟨_, h01'⟩ ↦ (h01 h01'.symm).elim
      have hsq : s.val = q := (henum.1.2 β.val hβθ).unique hβs hβq
      exact hinc α ⟨p, htr.mem_of_mem hAM hp⟩ hαβ
        (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hα1, hαβ⟩) hαp
        ⟨⟨r, htr.mem_of_mem hpM hrp⟩, hrp, hsq ▸ hrqLe, hrpLe⟩
    · exact hne ((henum.1.2 α.val hαθ).unique hαp (hαEq.symm.trans hβEq ▸ hβq))
    · have hβα : β.val ∈ α.val := hαEq ▸ hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      have hst := hHrec.2.2.2 α hαθ ⟨_, hZF.funcRestrict_mem H.property α.property⟩ ⟨oneZ, h1M⟩
          rfl hα1
      obtain ⟨t, hαt, hinc⟩ := hst.elim And.left fun ⟨_, h01'⟩ ↦ (h01 h01'.symm).elim
      have htp : t.val = p := (henum.1.2 α.val hαθ).unique hαt hαp
      exact hinc β ⟨q, htr.mem_of_mem hAM hq⟩ hβα
        (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hβ1, hβα⟩) hβq
        ⟨⟨r, htr.mem_of_mem hpM hrp⟩, hrp, htp ▸ hrpLe, hrqLe⟩
  · obtain ⟨α, hαθ, hαs⟩ := henum.2.2 s hs
    have hHd : H.val.dom = θ.toZFSet := hHrec.2.2.1
    have hαDom : α ∈ H.val.dom := by rw [hHd]; exact hαθ
    obtain ⟨y, hαy⟩ := ZFSet.mem_dom_iff.mp hαDom
    have hst := hHrec.2.2.2 ⟨α, htr.mem_of_mem hθM hαθ⟩ hαθ
      ⟨_, hZF.funcRestrict_mem H.property (htr.mem_of_mem hθM hαθ)⟩
      ⟨y, pair_right_mem htr (htr.mem_of_mem H.property hαy)⟩ rfl hαy
    rcases hst with ⟨_, rfl⟩ | ⟨hno, _⟩
    · exact ⟨s, ZFSet.mem_sep.mpr ⟨hs, ⟨α, htr.mem_of_mem hθM hαθ⟩, hαθ, hαs, hαy⟩,
        s, hSp hs, hP.2.2.1 s (hSp hs), hP.2.2.1 s (hSp hs)⟩
    · have hex : ∃ β t : M, β.val ∈ α ∧ ZFSet.pair β.val oneZ ∈ ZFSet.funcRestrict H.val α ∧
          ZFSet.pair β.val t.val ∈ enum ∧ Compat ⟨s, htr.mem_of_mem hSM hs⟩ t := by
        by_contra h
        exact hno ⟨⟨s, htr.mem_of_mem hSM hs⟩, hαs, fun β t hβα hβ1 hβt hc ↦
          h ⟨β, t, hβα, hβ1, hβt, hc⟩⟩
      obtain ⟨β, t, hβα, hβ1, hβt, r, hrp, hrs, hrt⟩ := hex
      have hβθ : β.val ∈ θ.toZFSet := (ZFSet.isOrdinal_toZFSet θ).isTransitive.mem_trans hβα hαθ
      have htS : t.val ∈ S := (ZFSet.pair_mem_prod.mp (henum.1.1 hβt)).2
      exact ⟨t.val, ZFSet.mem_sep.mpr ⟨htS, β, hβθ, hβt,
          (ZFSet.pair_mem_funcRestrict_iff.mp hβ1).1⟩,
        r.val, hrp, hrs, hrt⟩

end MaximalAntichains

end ZFClass
