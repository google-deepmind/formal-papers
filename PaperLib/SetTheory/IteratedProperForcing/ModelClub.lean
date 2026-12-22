module

public import PaperLib.SetTheory.IteratedProperForcing.FinSubsets
public import PaperLib.SetTheory.IteratedProperForcing.ModelRelativize

/-!
# Internal Clubs in $[H]^\omega$ and Kueker's Monotone Selector

This module develops the theory of internal clubs $C \subseteq [H]^\omega$ inside any transitive
$\mathrm{ZFC}$ model `M`:

1. **Internal clubs** (`IsModelClub`): cofinal, $\omega$-chain-closed families of $M$-countable
   subsets of $H$.
2. **Kueker's monotone selector and closure lemma** (`IsZFCModel.exists_monotone_club_selector`,
   `IsZFCModel.mem_club_of_closed_under_monotone`): every internal club $C \subseteq [H]^\omega$
   admits a monotone function $g : [H]^{<\omega} \to C$ in `M` with $s \subseteq g(s)$, and any
   $M$-countable $X \subseteq H$ closed under $g$ lies in $C$.
3. **Continuous club closure operator** (`IsZFCModel.exists_clubClosure_op`): iterating $g$ yields
   a definable, monotone, $\omega$-continuous closure operator into $C$.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFClass

section ClubsAndKueker

/-- Internal club family `C ⊆ [H]^ω` inside `M`: elements are `M`-countable subsets of `H`,
`C` is cofinal in `[H]^ω`, and `C` is closed under ascending `ω`-chains in `M`. -/
def IsModelClub (M : ZFClass.{u}) (H C : ZFSet.{u}) : Prop :=
  (∀ X ∈ C, X ⊆ H ∧ M.IsModelCountable X) ∧
  (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → ∃ X ∈ C, Y ⊆ X) ∧
  (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet C f →
    (∀ m n : ℕ, m ≤ n → ∀ X Y,
      ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
      ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y) →
    H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
      ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) ∈ C)

@[simp]
theorem isModelClub_iff {M : ZFClass.{u}} {H C : ZFSet.{u}} :
    M.IsModelClub H C ↔
      (∀ X ∈ C, X ⊆ H ∧ M.IsModelCountable X) ∧
      (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → ∃ X ∈ C, Y ⊆ X) ∧
      (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet C f →
        (∀ m n : ℕ, m ≤ n → ∀ X Y,
          ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
          ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y) →
        H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
          ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) ∈ C) := Iff.rfl

private theorem IsZFCModel.exists_monotone_club_stages {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H C : ZFSet.{u}} (hHM : H ∈ M) (hCM : C ∈ M) (hC : M.IsModelClub H C) :
    ∃ ch F X₀ : ZFSet.{u}, ch ∈ M ∧ F ∈ M ∧ X₀ ∈ C ∧
      ZFSet.IsFunc ((powersetM M H).sep fun Y ↦ M.IsModelCountable Y) C ch ∧
      (∀ Y ∈ (powersetM M H).sep fun Y ↦ M.IsModelCountable Y,
        ∀ X, ZFSet.pair Y X ∈ ch → Y ⊆ X) ∧
      ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = Ordinal.omega0.toZFSet ∧
      ZFSet.zfApp F (0 : Ordinal.{u}).toZFSet = {ZFSet.pair ∅ X₀} ∧
      (∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet
          (ZFSet.zfApp F (n : Ordinal.{u}).toZFSet) ∈ F) ∧
      (∀ n : ℕ,
        let gp := ZFSet.zfApp F (n : Ordinal.{u}).toZFSet
        let gn := ZFSet.zfApp F ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
        (ZFSet.IsZFPartialFunc gp ∧
          ∀ p ∈ gp, ∃ s X, p = ZFSet.pair s X ∧ s ∈ finSubsetsM M H ∧ X ∈ C) ∧
        (∀ s ∈ finSubsetsM M H, ∀ X ∈ C, ZFSet.pair s X ∈ gn ↔
          ZFSet.pair s X ∈ gp ∨
          (s ∉ ZFSet.pfaDm gp ∧ (∀ x ∈ s, s \ {x} ∈ ZFSet.pfaDm gp) ∧
            ∃ Y ∈ (powersetM M H).sep fun Y ↦ M.IsModelCountable Y,
              (∀ z ∈ H, z ∈ Y ↔
                z ∈ s ∨ ∃ x ∈ s, ∃ W ∈ C, ZFSet.pair (s \ {x}) W ∈ gp ∧ z ∈ W) ∧
              ZFSet.pair Y X ∈ ch))) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let finH := finSubsetsM M H
  have hfinHM : finH ∈ M := hzf.finSubsetsM_mem hHM
  let cntH := (powersetM M H).sep fun Y ↦ M.IsModelCountable Y
  have hcntHM : cntH ∈ M :=
    (uDef_isModelCountable.toModelDef hzf).sep_mem htr hzf.satisfiesComprehension
      (hzf.powersetM_mem hHM)
  -- Fix a choice function `ch : cntH → C` in `M` with `Y ⊆ ch(Y)`.
  obtain ⟨ch, hchM, hchFunc, hchSub⟩ := hM.pfa_exists_choice hcntHM hCM
    (uDef_sub.toModelDef htr) (fun Y hY ↦ by
      obtain ⟨hYp, hYcnt⟩ := ZFSet.mem_sep.mp hY
      obtain ⟨hYH, hYM⟩ := mem_powersetM_iff.mp hYp
      exact hC.2.1 Y hYM hYH hYcnt)
  have hsdiff1 : ModelDef M 3 (fun xs ↦ (xs 2).val = (xs 0).val \ {(xs 1).val}) :=
    hzf.modelDef_sdiff_singleton
  have hchPair : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ ch) :=
    ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨ch, hchM⟩
  -- Predicate for the new-stage branch on `(gp, s, X)`.
  have hbranch : ModelDef M 3 (fun xs ↦
      (xs 1).val ∉ ZFSet.pfaDm (xs 0).val ∧
      (∀ x ∈ (xs 1).val, (xs 1).val \ {x} ∈ ZFSet.pfaDm (xs 0).val) ∧
      ∃ Y ∈ cntH, (∀ z ∈ H, z ∈ Y ↔
          z ∈ (xs 1).val ∨ ∃ x ∈ (xs 1).val, ∃ W ∈ C,
            ZFSet.pair ((xs 1).val \ {x}) W ∈ (xs 0).val ∧ z ∈ W) ∧
        ZFSet.pair Y (xs 2).val ∈ ch) := by
    have ha : ModelDef M 3 (fun xs ↦ (xs 1).val ∉ ZFSet.pfaDm (xs 0).val) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ZFSet.pfa_mem_dom_i]
        exact not_congr
          ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hy)⟩, hy⟩,
           fun ⟨y, hy⟩ ↦ ⟨y.val, hy⟩⟩) <|
        (ModelDef.ex ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 1])).not
    have hb : ModelDef M 3
        (fun xs ↦ ∀ x ∈ (xs 1).val, (xs 1).val \ {x} ∈ ZFSet.pfaDm (xs 0).val) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro h x hx
          obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp (h x.val hx)
          exact ⟨⟨(xs 1).val \ {x.val}, hrud.sdiff_mem (xs 1).property
              (hrud.singleton_mem x.property)⟩, rfl,
            ⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hy)⟩, hy⟩
        · intro h x hx
          obtain ⟨t, ht, y, hy⟩ := h ⟨x, htr.mem_of_mem (xs 1).property hx⟩ hx
          exact ZFSet.pfa_mem_dom_i.mpr ⟨y.val, ht ▸ hy⟩) <|
        ModelDef.all <| (ModelDef.of_mem 0 2).imp <| ModelDef.ex <|
          (hsdiff1.relabel ![3, 1, 0]).and <|
          ModelDef.ex ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 3])
    have hc : ModelDef M 3 (fun xs ↦
        ∃ Y ∈ cntH, (∀ z ∈ H, z ∈ Y ↔
            z ∈ (xs 1).val ∨ ∃ x ∈ (xs 1).val, ∃ W ∈ C,
              ZFSet.pair ((xs 1).val \ {x}) W ∈ (xs 0).val ∧ z ∈ W) ∧
          ZFSet.pair Y (xs 2).val ∈ ch) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨Y, hY, hYiff, hYch⟩
          refine ⟨⟨Y, htr.mem_of_mem hcntHM hY⟩, hY, fun z hz ↦ (hYiff z.val hz).trans
            (or_congr_right ?_), hYch⟩
          constructor
          · rintro ⟨x, hx, W, hWC, hp, hzW⟩
            have hxM : x ∈ M := htr.mem_of_mem (xs 1).property hx
            exact ⟨⟨x, hxM⟩, hx,
              ⟨(xs 1).val \ {x}, hrud.sdiff_mem (xs 1).property (hrud.singleton_mem hxM)⟩,
              rfl, ⟨W, htr.mem_of_mem hCM hWC⟩, hWC, hp, hzW⟩
          · rintro ⟨x, hx, t, ht, W, hWC, hp, hzW⟩
            exact ⟨x.val, hx, W.val, hWC, ht ▸ hp, hzW⟩
        · rintro ⟨Y, hY, hYiff, hYch⟩
          refine ⟨Y.val, hY, fun z hz ↦ (hYiff ⟨z, htr.mem_of_mem hHM hz⟩ hz).trans
            (or_congr_right ?_), hYch⟩
          constructor
          · rintro ⟨x, hx, t, ht, W, hWC, hp, hzW⟩
            exact ⟨x.val, hx, W.val, hWC, ht ▸ hp, hzW⟩
          · rintro ⟨x, hx, W, hWC, hp, hzW⟩
            have hxM : x ∈ M := htr.mem_of_mem (xs 1).property hx
            exact ⟨⟨x, hxM⟩, hx,
              ⟨(xs 1).val \ {x}, hrud.sdiff_mem (xs 1).property (hrud.singleton_mem hxM)⟩,
              rfl, ⟨W, htr.mem_of_mem hCM hWC⟩, hWC, hp, hzW⟩) <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨cntH, hcntHM⟩).and <|
        (ModelDef.all <| (ModelDef.of_mem_const 0 ⟨H, hHM⟩).imp <|
          (ModelDef.of_mem 0 1).iff <|
          (ModelDef.of_mem 0 3).or <|
          ModelDef.ex <| (ModelDef.of_mem 0 4).and <|
          ModelDef.ex <| (hsdiff1.relabel ![5, 1, 0]).and <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨C, hCM⟩).and <|
            ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 5]).and
            (ModelDef.of_mem 3 0)).and
        (hchPair.relabel ![0, 3])
    exact ha.and (hb.and hc)
  -- Define deterministic step `Step g_prev g_next`: extend `g_prev` to all `s ∈ finH` whose
  -- single-element deletions lie in `pfaDm g_prev`.
  let StepPred : ZFSet.{u} → ZFSet.{u} → Prop := fun gp gn ↦
    ZFSet.IsZFPartialFunc gn ∧
    (∀ p ∈ gn, ∃ s X, p = ZFSet.pair s X ∧ s ∈ finH ∧ X ∈ C) ∧
    (∀ s ∈ finH, ∀ X ∈ C, ZFSet.pair s X ∈ gn ↔
      ZFSet.pair s X ∈ gp ∨
      (s ∉ ZFSet.pfaDm gp ∧ (∀ x ∈ s, s \ {x} ∈ ZFSet.pfaDm gp) ∧
        ∃ Y ∈ cntH, (∀ z ∈ H, z ∈ Y ↔
            z ∈ s ∨ ∃ x ∈ s, ∃ W ∈ C, ZFSet.pair (s \ {x}) W ∈ gp ∧ z ∈ W) ∧
          ZFSet.pair Y X ∈ ch))
  have hdefStep : ModelDef M 2 (fun xs ↦ StepPred (xs 0).val (xs 1).val) := by
    have h1 : ModelDef M 2 (fun xs ↦ ZFSet.IsZFPartialFunc (xs 1).val) :=
      (uDef_isPartialFunc.toModelDef htr).relabel ![1]
    have h2 : ModelDef M 2 (fun xs ↦
        ∀ p ∈ (xs 1).val, ∃ s X, p = ZFSet.pair s X ∧ s ∈ finH ∧ X ∈ C) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro h p hp
          obtain ⟨s, X, hpEq, hs, hX⟩ := h p.val hp
          exact ⟨⟨s, htr.mem_of_mem hfinHM hs⟩,
            ⟨X, htr.mem_of_mem hCM hX⟩, hpEq, hs, hX⟩
        · intro h p hp
          obtain ⟨s, X, hpEq, hs, hX⟩ := h ⟨p, htr.mem_of_mem (xs 1).property hp⟩ hp
          exact ⟨s.val, X.val, hpEq, hs, hX⟩) <|
        ModelDef.all <| (ModelDef.of_mem 0 2).imp <|
          ModelDef.ex <| ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
            (ModelDef.of_mem_const 1 ⟨finH, hfinHM⟩).and (ModelDef.of_mem_const 0 ⟨C, hCM⟩)
    have h3 : ModelDef M 2 (fun xs ↦
        ∀ s ∈ finH, ∀ X ∈ C, ZFSet.pair s X ∈ (xs 1).val ↔
          ZFSet.pair s X ∈ (xs 0).val ∨
          (s ∉ ZFSet.pfaDm (xs 0).val ∧ (∀ x ∈ s, s \ {x} ∈ ZFSet.pfaDm (xs 0).val) ∧
            ∃ Y ∈ cntH, (∀ z ∈ H, z ∈ Y ↔
                z ∈ s ∨
                  ∃ x ∈ s, ∃ W ∈ C, ZFSet.pair (s \ {x}) W ∈ (xs 0).val ∧ z ∈ W) ∧
              ZFSet.pair Y X ∈ ch)) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h s hs X hX ↦ h s.val hs X.val hX,
          fun h s hs X hX ↦
            h ⟨s, htr.mem_of_mem hfinHM hs⟩ hs ⟨X, htr.mem_of_mem hCM hX⟩ hX⟩) <|
        ModelDef.all <| (ModelDef.of_mem_const 0 ⟨finH, hfinHM⟩).imp <|
        ModelDef.all <| (ModelDef.of_mem_const 0 ⟨C, hCM⟩).imp <|
          ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 3]).iff
          (((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).or (hbranch.relabel ![2, 1, 0]))
    exact h1.and (h2.and h3)
  -- Wrap `StepPred` so it is total on all `gp ∈ M` (fallback `gn = ∅` if `gp` is not valid).
  let IsValid : ZFSet.{u} → Prop := fun gp ↦
    ZFSet.IsZFPartialFunc gp ∧
      ∀ p ∈ gp, ∃ s X, p = ZFSet.pair s X ∧ s ∈ finH ∧ X ∈ C
  let Step : M → M → Prop := fun gp gn ↦
    (IsValid gp.val ∧ StepPred gp.val gn.val) ∨ (¬ IsValid gp.val ∧ gn.val = ∅)
  have hdefValid : ModelDef M 1 (fun xs ↦ IsValid (xs 0).val) :=
    (uDef_isPartialFunc.toModelDef htr).and <|
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h p hp ↦ let ⟨s, X, hpEq, hs, hX⟩ := h p.val hp
            ⟨⟨s, htr.mem_of_mem hfinHM hs⟩, ⟨X, htr.mem_of_mem hCM hX⟩, hpEq, hs, hX⟩,
          fun h p hp ↦ let ⟨s, X, hpEq, hs, hX⟩ := h ⟨p, htr.mem_of_mem (xs 0).property hp⟩ hp
            ⟨s.val, X.val, hpEq, hs, hX⟩⟩) <|
      ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
          (ModelDef.of_mem_const 1 ⟨finH, hfinHM⟩).and (ModelDef.of_mem_const 0 ⟨C, hCM⟩)
  have hdefStepTot : ModelDef M 2 (fun xs ↦ Step (xs 0) (xs 1)) :=
    ((hdefValid.relabel ![0]).and hdefStep).or
      (((hdefValid.relabel ![0]).not).and ((uDef_isEmpty.toModelDef htr).relabel ![1]))
  -- Prove existence and uniqueness for `Step`.
  have huniq : ∀ gp : M, ∃! gn : M, Step gp gn := fun gp ↦ by
    by_cases hv : IsValid gp.val
    · let gn := (finH.prod C).sep fun p ↦
        ∃ s X, p = ZFSet.pair s X ∧
          (ZFSet.pair s X ∈ gp.val ∨
            (s ∉ ZFSet.pfaDm gp.val ∧ (∀ x ∈ s, s \ {x} ∈ ZFSet.pfaDm gp.val) ∧
              ∃ Y ∈ cntH, (∀ z ∈ H, z ∈ Y ↔
                  z ∈ s ∨
                    ∃ x ∈ s, ∃ W ∈ C, ZFSet.pair (s \ {x}) W ∈ gp.val ∧ z ∈ W) ∧
                ZFSet.pair Y X ∈ ch))
      have hgnM : gn ∈ M := by
        have hpmgp : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ gp.val) :=
          ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix gp
        have hbr : ModelDef M 2 (fun xs ↦
            (xs 0).val ∉ ZFSet.pfaDm gp.val ∧
            (∀ x ∈ (xs 0).val, (xs 0).val \ {x} ∈ ZFSet.pfaDm gp.val) ∧
            ∃ Y ∈ cntH, (∀ z ∈ H, z ∈ Y ↔
                z ∈ (xs 0).val ∨ ∃ x ∈ (xs 0).val, ∃ W ∈ C,
                  ZFSet.pair ((xs 0).val \ {x}) W ∈ gp.val ∧ z ∈ W) ∧
              ZFSet.pair Y (xs 1).val ∈ ch) := hbranch.fix gp
        exact (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun ⟨s, X, hp, h⟩ ↦ ⟨⟨s, pfa_pairL_mem htr (hp ▸ (xs 0).property)⟩,
              ⟨X, pfa_pairR_mem htr (hp ▸ (xs 0).property)⟩, hp, h⟩,
            fun ⟨s, X, hp, h⟩ ↦ ⟨s.val, X.val, hp, h⟩⟩) <|
          ModelDef.ex <| ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
            (hpmgp.relabel ![1, 0]).or (hbr.relabel ![1, 0])).sep_mem
          htr hzf.satisfiesComprehension (hrud.prod_mem hfinHM hCM)
      have hgnPair : ∀ s ∈ finH, ∀ X ∈ C, ZFSet.pair s X ∈ gn ↔
          ZFSet.pair s X ∈ gp.val ∨
          (s ∉ ZFSet.pfaDm gp.val ∧ (∀ x ∈ s, s \ {x} ∈ ZFSet.pfaDm gp.val) ∧
            ∃ Y ∈ cntH, (∀ z ∈ H, z ∈ Y ↔
                z ∈ s ∨
                  ∃ x ∈ s, ∃ W ∈ C, ZFSet.pair (s \ {x}) W ∈ gp.val ∧ z ∈ W) ∧
              ZFSet.pair Y X ∈ ch) := fun s hs X hX ↦ by
        rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
        refine ⟨fun ⟨_, s', X', hp, h⟩ ↦ ?_, fun h ↦ ⟨⟨hs, hX⟩, s, X, rfl, h⟩⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; exact h
      have hgnEl : ∀ p ∈ gn, ∃ s X, p = ZFSet.pair s X ∧ s ∈ finH ∧ X ∈ C := by
        intro p hp
        obtain ⟨hpP, s, X, rfl, _⟩ := ZFSet.mem_sep.mp hp
        obtain ⟨hs, hX⟩ := ZFSet.pair_mem_prod.mp hpP
        exact ⟨s, X, rfl, hs, hX⟩
      have hgnPF : ZFSet.IsZFPartialFunc gn := by
        refine ⟨fun p hp ↦ let ⟨s, X, hpEq, _, _⟩ := hgnEl p hp; ⟨s, X, hpEq⟩,
          fun s X₁ X₂ h1 h2 ↦ ?_⟩
        obtain ⟨hs, hX₁⟩ := ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h1).1
        obtain ⟨_, hX₂⟩ := ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h2).1
        rcases (hgnPair s hs X₁ hX₁).mp h1 with
          h1p | ⟨h1nd, _, Y₁, hY₁, hY₁iff, hY₁ch⟩
        · rcases (hgnPair s hs X₂ hX₂).mp h2 with h2p | ⟨h2nd, _, _⟩
          · exact hv.1.2 s X₁ X₂ h1p h2p
          · exact (h2nd (ZFSet.pfa_mem_dom_i.mpr ⟨X₁, h1p⟩)).elim
        · rcases (hgnPair s hs X₂ hX₂).mp h2 with
            h2p | ⟨_, _, Y₂, hY₂, hY₂iff, hY₂ch⟩
          · exact (h1nd (ZFSet.pfa_mem_dom_i.mpr ⟨X₂, h2p⟩)).elim
          · have hYeq : Y₁ = Y₂ := ZFSet.ext fun z ↦ by
              have h1sub : Y₁ ⊆ H := (mem_powersetM_iff.mp (ZFSet.mem_sep.mp hY₁).1).1
              have h2sub : Y₂ ⊆ H := (mem_powersetM_iff.mp (ZFSet.mem_sep.mp hY₂).1).1
              exact ⟨fun hz ↦ (hY₂iff z (h1sub hz)).mpr ((hY₁iff z (h1sub hz)).mp hz),
                     fun hz ↦ (hY₁iff z (h2sub hz)).mpr ((hY₂iff z (h2sub hz)).mp hz)⟩
            exact hchFunc.isZFPartialFunc.2 Y₁ X₁ X₂ hY₁ch (hYeq ▸ hY₂ch)
      refine ⟨⟨gn, hgnM⟩, .inl ⟨hv, hgnPF, hgnEl, hgnPair⟩, fun y hy ↦ Subtype.ext ?_⟩
      rcases hy with ⟨_, _, hyEl, hyPair⟩ | ⟨hnv, _⟩
      · refine ZFSet.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
        · obtain ⟨s, X, rfl, hs, hX⟩ := hyEl p hp
          exact (hgnPair s hs X hX).mpr ((hyPair s hs X hX).mp hp)
        · obtain ⟨s, X, rfl, hs, hX⟩ := hgnEl p hp
          exact (hyPair s hs X hX).mpr ((hgnPair s hs X hX).mp hp)
      · exact (hnv hv).elim
    · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨hv, rfl⟩, fun y hy ↦ Subtype.ext ?_⟩
      rcases hy with ⟨hv', _⟩ | ⟨_, hy0⟩
      · exact (hv hv').elim
      · exact hy0
  -- Base stage `g₀ = {pair ∅ (ch ∅)}`.
  have hempCnt : (∅ : ZFSet.{u}) ∈ cntH := ZFSet.mem_sep.mpr
    ⟨mem_powersetM_iff.mpr ⟨ZFSet.empty_subset H, hrud.empty_mem⟩,
      hrud.empty_mem, ∅, hrud.empty_mem, ZFSet.isZFInjection_empty _⟩
  obtain ⟨X₀, hX₀ch, _⟩ := hchFunc.2 ∅ hempCnt
  have hX₀C : X₀ ∈ C := (ZFSet.pair_mem_prod.mp (hchFunc.1 hX₀ch)).2
  let g₀ : ZFSet.{u} := {ZFSet.pair ∅ X₀}
  have hg₀M : g₀ ∈ M :=
    hrud.singleton_mem (hrud.pair_mem hrud.empty_mem (htr.mem_of_mem hCM hX₀C))
  obtain ⟨F, hFM, hFpf, hFdom, hF0, hFstep⟩ := hzf.exists_nat_rec hg₀M hdefStepTot huniq
  have hFmem : ∀ n : ℕ, ∃ gn ∈ M, ZFSet.pair (n : Ordinal.{u}).toZFSet gn ∈ F := by
    intro n
    have hnω : (n : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F :=
      hFdom ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    obtain ⟨gn, hgn⟩ := ZFSet.pfa_mem_dom_i.mp hnω
    exact ⟨gn, pfa_pairR_mem htr (htr.mem_of_mem hFM hgn), hgn⟩
  let gAt : ℕ → ZFSet.{u} := fun n ↦ ZFSet.zfApp F (n : Ordinal.{u}).toZFSet
  have hgAt_pair : ∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet (gAt n) ∈ F := fun n ↦ by
    obtain ⟨gn, _, hgn⟩ := hFmem n
    have hEq : gAt n = gn := ZFSet.zfApp_eq_of_pair_mem hFpf hgn
    rw [hEq]; exact hgn
  have hgAt_mem : ∀ n : ℕ, gAt n ∈ M := fun n ↦
    pfa_pairR_mem htr (htr.mem_of_mem hFM (hgAt_pair n))
  have hgAt_zero : gAt 0 = g₀ := ZFSet.zfApp_eq_of_pair_mem hFpf hF0
  have hempFin : (∅ : ZFSet.{u}) ∈ finH := mem_finSubsetsM_iff.mpr
    ⟨hrud.empty_mem, ZFSet.empty_subset H, 0, ∅, hrud.empty_mem, ZFSet.isZFInjection_empty _⟩
  have hg₀Valid : IsValid g₀ := by
    refine ⟨⟨fun p hp ↦ ⟨∅, X₀, ZFSet.mem_singleton.mp hp⟩,
      fun a b₁ b₂ h1 h2 ↦ ?_⟩, fun p hp ↦ ?_⟩
    · exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).2.trans
        (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2.symm
    · exact ⟨∅, X₀, ZFSet.mem_singleton.mp hp, hempFin, hX₀C⟩
  have hgAt_valid_step : ∀ n : ℕ, IsValid (gAt n) ∧ StepPred (gAt n) (gAt (n + 1)) := by
    intro n
    have hstep : ∀ k : ℕ, IsValid (gAt k) := by
      intro k
      induction k with
      | zero => rw [hgAt_zero]; exact hg₀Valid
      | succ k ih =>
        have hS := hFstep k ⟨gAt k, hgAt_mem k⟩ ⟨gAt (k + 1), hgAt_mem (k + 1)⟩
          (hgAt_pair k) (hgAt_pair (k + 1))
        rcases hS with ⟨_, hpf, hel, _⟩ | ⟨hnv, _⟩
        · exact ⟨hpf, hel⟩
        · exact (hnv ih).elim
    have hvn := hstep n
    have hS := hFstep n ⟨gAt n, hgAt_mem n⟩ ⟨gAt (n + 1), hgAt_mem (n + 1)⟩
      (hgAt_pair n) (hgAt_pair (n + 1))
    rcases hS with ⟨_, hsp⟩ | ⟨hnv, _⟩
    · exact ⟨hvn, hsp⟩
    · exact (hnv hvn).elim
  exact ⟨ch, F, X₀, hchM, hFM, hX₀C, hchFunc, hchSub, hFpf, hFdom, hgAt_zero, hgAt_pair,
    fun n ↦ ⟨(hgAt_valid_step n).1, (hgAt_valid_step n).2.2.2⟩⟩

/-- **Kueker's Monotone Club-Selector inside `M`**: every internal club `C ⊆ [H]^ω` admits a
monotone `g : finSubsetsM M H → C` in `M` with `s ⊆ g(s)` for every finite `s ⊆ H`. -/
theorem IsZFCModel.exists_monotone_club_selector {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H C : ZFSet.{u}} (hHM : H ∈ M) (hCM : C ∈ M) (hC : M.IsModelClub H C) :
    ∃ g ∈ M, ZFSet.IsFunc (finSubsetsM M H) C g ∧
      (∀ s ∈ finSubsetsM M H, s ⊆ ZFSet.zfApp g s) ∧
      (∀ s ∈ finSubsetsM M H, ∀ t ∈ finSubsetsM M H, s ⊆ t →
        ZFSet.zfApp g s ⊆ ZFSet.zfApp g t) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let finH := finSubsetsM M H
  let cntH := (powersetM M H).sep fun Y ↦ M.IsModelCountable Y
  have hsdiff1 : ModelDef M 3 (fun xs ↦ (xs 2).val = (xs 0).val \ {(xs 1).val}) :=
    hzf.modelDef_sdiff_singleton
  obtain ⟨ch, F, X₀, _, hFM, _, hchFunc, hchSub, hFpf, hFdom, hgAt_zero, hgAt_pair,
      hgAt_valid_step⟩ := hM.exists_monotone_club_stages hHM hCM hC
  let gAt : ℕ → ZFSet.{u} := fun n ↦ ZFSet.zfApp F (n : Ordinal.{u}).toZFSet
  have hgAt_mem : ∀ n : ℕ, gAt n ∈ M := fun n ↦
    pfa_pairR_mem htr (htr.mem_of_mem hFM (hgAt_pair n))
  have hgAt_mono : ∀ m n : ℕ, m ≤ n → gAt m ⊆ gAt n := fun m n hmn ↦ by
    induction hmn with
    | refl => exact fun _ h ↦ h
    | @step k _ ih =>
      intro p hp
      obtain ⟨s, X, rfl, hs, hX⟩ := (hgAt_valid_step k).1.2 p (ih hp)
      exact ((hgAt_valid_step k).2 s hs X hX).mpr (.inl (ih hp))
  have hgAt_dom : ∀ n : ℕ, ∀ s ∈ finSubsetsLe M H n, s ∈ ZFSet.pfaDm (gAt n) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      obtain ⟨_, _, f, _, hf⟩ := mem_finSubsetsLe_iff.mp hs
      have hs0 : s = ∅ := ZFSet.ext fun x ↦ ⟨fun hx ↦ by
        obtain ⟨y, hy, _⟩ := hf.1.2 x hx
        exact (ZFSet.notMem_empty y (Ordinal.toZFSet_zero ▸
          (ZFSet.pair_mem_prod.mp (hf.1.1 hy)).2)).elim,
        fun hx ↦ (ZFSet.notMem_empty x hx).elim⟩
      rw [hs0, show gAt 0 = {ZFSet.pair ∅ X₀} from hgAt_zero]
      exact ZFSet.pfa_mem_dom_i.mpr ⟨X₀, ZFSet.mem_singleton.mpr rfl⟩
    | succ n ih =>
      intro s hs
      by_cases hdom : s ∈ ZFSet.pfaDm (gAt n)
      · obtain ⟨X, hX⟩ := ZFSet.pfa_mem_dom_i.mp hdom
        exact ZFSet.pfa_mem_dom_i.mpr ⟨X, hgAt_mono n (n + 1) (Nat.le_succ n) hX⟩
      · obtain ⟨hsM, hsH, f, hfM, hf⟩ := mem_finSubsetsLe_iff.mp hs
        have hsFin : s ∈ finH := mem_finSubsetsM_iff.mpr ⟨hsM, hsH, n + 1, f, hfM, hf⟩
        have hdel : ∀ x ∈ s, s \ {x} ∈ ZFSet.pfaDm (gAt n) := fun x hx ↦ by
          obtain ⟨g', hg'M, hg'⟩ := hzf.isZFInjection_sdiff_singleton hsM hx hfM hf
          exact ih (s \ {x}) (mem_finSubsetsLe_iff.mpr
            ⟨hrud.sdiff_mem hsM (hrud.singleton_mem (htr.mem_of_mem hsM hx)),
             fun w hw ↦ hsH (ZFSet.mem_sdiff.mp hw).1, g', hg'M, hg'⟩)
        -- Build `Y_s ∈ cntH` and pick `X = ch(Y_s) ∈ C`.
        let F_s := C.sep fun W ↦ ∃ x ∈ s, ZFSet.pair (s \ {x}) W ∈ gAt n
        have hFsM : F_s ∈ M := by
          have hpmg : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ gAt n) :=
            ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨gAt n, hgAt_mem n⟩
          exact (ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            constructor
            · rintro ⟨x, hx, hp⟩
              have hxM : x ∈ M := htr.mem_of_mem hsM hx
              exact ⟨⟨x, hxM⟩, hx,
                ⟨s \ {x}, hrud.sdiff_mem hsM (hrud.singleton_mem hxM)⟩, rfl, hp⟩
            · rintro ⟨x, hx, _, ht, hp⟩; exact ⟨x.val, hx, ht ▸ hp⟩) <|
            ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨s, hsM⟩).and <|
            ModelDef.ex <|
              ((hsdiff1.fix ⟨s, hsM⟩).relabel ![1, 0]).and (hpmg.relabel ![0, 2])).sep_mem
            htr hzf.satisfiesComprehension hCM
        have hsCnt : M.IsModelCountable s := ⟨hsM, f, hfM, ⟨⟨fun p hp ↦ by
          obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
          exact ZFSet.pair_mem_prod.mpr ⟨ha,
            (ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive _
              (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))) hb⟩,
          hf.1.2⟩, hf.2⟩⟩
        have hFsCnt : M.IsModelCountable F_s := by
          let mp := (s.prod F_s).sep fun p ↦
            ∃ x W, p = ZFSet.pair x W ∧ ZFSet.pair (s \ {x}) W ∈ gAt n
          have hmpM : mp ∈ M := by
            have hpmg : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ gAt n) :=
              ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨gAt n, hgAt_mem n⟩
            exact (ModelDef.congr (fun xs ↦ by
              simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]
              constructor
              · rintro ⟨x, W, hp, hW⟩
                have hxM : x ∈ M := pfa_pairL_mem htr (hp ▸ (xs 0).property)
                exact ⟨⟨x, hxM⟩, ⟨W, pfa_pairR_mem htr (hp ▸ (xs 0).property)⟩, hp,
                  ⟨s \ {x}, hrud.sdiff_mem hsM (hrud.singleton_mem hxM)⟩, rfl, hW⟩
              · rintro ⟨x, W, hp, _, ht, hW⟩; exact ⟨x.val, W.val, hp, ht ▸ hW⟩) <|
              ModelDef.ex <| ModelDef.ex <|
                ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
                ModelDef.ex <| ((hsdiff1.fix ⟨s, hsM⟩).relabel ![2, 0]).and
                  (hpmg.relabel ![0, 1])).sep_mem
              htr hzf.satisfiesComprehension (hrud.prod_mem hsM hFsM)
          have hmpFunc : ZFSet.IsFunc s F_s mp := ⟨ZFSet.sep_subset, fun x hx ↦ by
            obtain ⟨W, hW⟩ := ZFSet.pfa_mem_dom_i.mp (hdel x hx)
            obtain ⟨_, _, hpEq, _, hWC⟩ := (hgAt_valid_step n).1.2 _ hW
            obtain ⟨_, rfl⟩ := ZFSet.pair_injective hpEq
            have hWF : W ∈ F_s := ZFSet.mem_sep.mpr ⟨hWC, x, hx, hW⟩
            refine ⟨W,
              ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hWF⟩, x, W, rfl, hW⟩,
              fun W₂ hW₂ ↦ ?_⟩
            obtain ⟨_, x', W₂', hp, hW₂p⟩ := ZFSet.mem_sep.mp hW₂
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
            exact (hgAt_valid_step n).1.1.2 (s \ {x}) W₂ W hW₂p hW⟩
          have hmpSurj : ∀ W ∈ F_s, ∃ x ∈ s, ZFSet.pair x W ∈ mp := fun W hW ↦ by
            obtain ⟨_, x, hx, hxp⟩ := ZFSet.mem_sep.mp hW
            exact ⟨x, hx,
              ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hW⟩, x, W, rfl, hxp⟩⟩
          rw [hM.isModelCountable_iff_modelCard_le_omega0 hFsM]
          exact (hM.modelCard_le_of_surjection hsM hFsM hmpM hmpFunc hmpSurj).trans
            ((hM.isModelCountable_iff_modelCard_le_omega0 hsM).mp hsCnt)
        let Y := s ∪ ZFSet.sUnion F_s
        have hYM : Y ∈ M := hrud.union_mem hsM (hrud.sUnion_mem hFsM)
        have hYsub : Y ⊆ H := fun z hz ↦ by
          rcases ZFSet.mem_union.mp hz with hzs | hzF
          · exact hsH hzs
          · obtain ⟨W, hWF, hzW⟩ := ZFSet.mem_sUnion.mp hzF
            exact (hC.1 W (ZFSet.mem_sep.mp hWF).1).1 hzW
        have hYcnt : M.IsModelCountable Y := by
          have hUcnt := hM.pfa_countable_sUnion hFsCnt
            (fun W hW ↦ (hC.1 W (ZFSet.mem_sep.mp hW).1).2)
          rw [hM.isModelCountable_iff_modelCard_le_omega0 hYM]
          exact hM.modelCard_union_le hsM (hrud.sUnion_mem hFsM) le_rfl
            hM.isInnerModelCardinal_omega0
            ((hM.isModelCountable_iff_modelCard_le_omega0 hsM).mp hsCnt)
            ((hM.isModelCountable_iff_modelCard_le_omega0 (hrud.sUnion_mem hFsM)).mp hUcnt)
        have hYmem : Y ∈ cntH :=
          ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨hYsub, hYM⟩, hYcnt⟩
        obtain ⟨X, hXch, _⟩ := hchFunc.2 Y hYmem
        have hXC : X ∈ C := (ZFSet.pair_mem_prod.mp (hchFunc.1 hXch)).2
        refine ZFSet.pfa_mem_dom_i.mpr ⟨X,
          ((hgAt_valid_step n).2 s hsFin X hXC).mpr (.inr ⟨hdom, hdel, Y, hYmem, fun z _ ↦ ?_,
            hXch⟩)⟩
        rw [ZFSet.mem_union, ZFSet.mem_sUnion]
        exact or_congr_right
          ⟨fun ⟨W, hWF, hzW⟩ ↦ let ⟨hWC, x, hx, hp⟩ := ZFSet.mem_sep.mp hWF
            ⟨x, hx, W, hWC, hp, hzW⟩,
          fun ⟨x, hx, W, hWC, hp, hzW⟩ ↦
            ⟨W, ZFSet.mem_sep.mpr ⟨hWC, x, hx, hp⟩, hzW⟩⟩
  -- Take `g := ⋃_{n < ω} gAt n`.
  let g := ZFSet.sUnion (ZFSet.pfaRn F)
  have hgM : g ∈ M := hrud.sUnion_mem (hzf.zfRan_mem hFM)
  have hmem_g : ∀ p, p ∈ g ↔ ∃ n : ℕ, p ∈ gAt n := fun p ↦ by
    rw [ZFSet.mem_sUnion]
    constructor
    · rintro ⟨gn, hgnRan, hp⟩
      obtain ⟨m, hmF⟩ := ZFSet.pfa_mem_ran_i.mp hgnRan
      have hmω : m ∈ Ordinal.omega0.toZFSet := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨gn, hmF⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      have hEq : gAt n = gn := ZFSet.zfApp_eq_of_pair_mem hFpf hmF
      exact ⟨n, by rw [hEq]; exact hp⟩
    · rintro ⟨n, hp⟩
      exact ⟨gAt n, ZFSet.pfa_mem_ran_i.mpr ⟨_, hgAt_pair n⟩, hp⟩
  have hgFunc : ZFSet.IsFunc finH C g := by
    refine ⟨fun p hp ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨n, hpn⟩ := (hmem_g p).mp hp
      obtain ⟨s, X, rfl, hs, hX⟩ := (hgAt_valid_step n).1.2 p hpn
      exact ZFSet.pair_mem_prod.mpr ⟨hs, hX⟩
    · obtain ⟨hsM, hsH, n, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp hs
      obtain ⟨X, hXn⟩ := ZFSet.pfa_mem_dom_i.mp
        (hgAt_dom n s (mem_finSubsetsLe_iff.mpr ⟨hsM, hsH, f, hfM, hf⟩))
      refine ⟨X, (hmem_g _).mpr ⟨n, hXn⟩, fun X' hX' ↦ ?_⟩
      obtain ⟨m, hX'm⟩ := (hmem_g _).mp hX'
      exact (hgAt_valid_step (max n m)).1.1.2 s X' X
        (hgAt_mono m (max n m) (le_max_right n m) hX'm)
        (hgAt_mono n (max n m) (le_max_left n m) hXn)
  have hgSelfAndDel : ∀ s ∈ finH,
      s ⊆ ZFSet.zfApp g s ∧ ∀ x ∈ s, ZFSet.zfApp g (s \ {x}) ⊆ ZFSet.zfApp g s := by
    intro s hs
    obtain ⟨hsM, hsH, n, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp hs
    have hXpair : ZFSet.pair s (ZFSet.zfApp g s) ∈ g := pair_zfApp_mem_of_isFunc hgFunc hs
    obtain ⟨m, hm⟩ := (hmem_g _).mp hXpair
    have hmin : ∀ r : ℕ, ZFSet.pair s (ZFSet.zfApp g s) ∈ gAt r →
        ∃ k : ℕ, ZFSet.pair s (ZFSet.zfApp g s) ∈ gAt k ∧
          ∀ j < k, ZFSet.pair s (ZFSet.zfApp g s) ∉ gAt j := by
      intro r
      induction r with
      | zero => intro h0; exact ⟨0, h0, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      | succ r ih =>
        intro hr1
        by_cases hr : ZFSet.pair s (ZFSet.zfApp g s) ∈ gAt r
        · exact ih hr
        · exact ⟨r + 1, hr1, fun j hj hgj ↦ hr (hgAt_mono j r (Nat.lt_succ_iff.mp hj) hgj)⟩
    obtain ⟨k, hk, hkmin⟩ := hmin m hm
    cases k with
    | zero =>
      rw [show gAt 0 = {ZFSet.pair ∅ X₀} from hgAt_zero] at hk
      obtain ⟨rfl, _⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hk)
      exact ⟨ZFSet.empty_subset _, fun x hx ↦ (ZFSet.notMem_empty x hx).elim⟩
    | succ k =>
      have hnot : ZFSet.pair s (ZFSet.zfApp g s) ∉ gAt k := hkmin k (Nat.lt_succ_self k)
      have hXC : ZFSet.zfApp g s ∈ C := zfApp_mem_of_isFunc hgFunc hs
      rcases ((hgAt_valid_step k).2 s hs _ hXC).mp hk with
        hin | ⟨_, hdel, Y, hYcnt, hYiff, hYch⟩
      · exact (hnot hin).elim
      · have hYsubX : Y ⊆ ZFSet.zfApp g s := hchSub Y hYcnt _ hYch
        refine ⟨fun z hz ↦ hYsubX ((hYiff z (hsH hz)).mpr (.inl hz)), fun x hx z hz ↦ ?_⟩
        obtain ⟨W, hWk⟩ := ZFSet.pfa_mem_dom_i.mp (hdel x hx)
        obtain ⟨_, _, hpEq, hsxFin, hWC⟩ := (hgAt_valid_step k).1.2 _ hWk
        obtain ⟨_, rfl⟩ := ZFSet.pair_injective hpEq
        have hWeq : ZFSet.zfApp g (s \ {x}) = W :=
          ZFSet.zfApp_eq_of_pair_mem hgFunc.isZFPartialFunc ((hmem_g _).mpr ⟨k, hWk⟩)
        rw [hWeq] at hz
        exact hYsubX ((hYiff z ((hC.1 W hWC).1 hz)).mpr (.inr ⟨x, hx, W, hWC, hWk, hz⟩))
  have hgMono : ∀ n : ℕ, ∀ t ∈ finSubsetsLe M H n, ∀ s ∈ finH, s ⊆ t →
      ZFSet.zfApp g s ⊆ ZFSet.zfApp g t := by
    intro n
    induction n with
    | zero =>
      intro t ht s hs hst
      obtain ⟨_, _, f, _, hf⟩ := mem_finSubsetsLe_iff.mp ht
      have ht0 : t = ∅ := ZFSet.ext fun x ↦ ⟨fun hx ↦ by
        obtain ⟨y, hy, _⟩ := hf.1.2 x hx
        exact (ZFSet.notMem_empty y (Ordinal.toZFSet_zero ▸
          (ZFSet.pair_mem_prod.mp (hf.1.1 hy)).2)).elim,
        fun hx ↦ (ZFSet.notMem_empty x hx).elim⟩
      have hs0 : s = ∅ := ZFSet.ext fun x ↦
        ⟨fun hx ↦ (ZFSet.notMem_empty x (ht0 ▸ hst hx)).elim,
         fun hx ↦ (ZFSet.notMem_empty x hx).elim⟩
      rw [hs0, ht0]
    | succ n ih =>
      intro t ht s hs hst
      by_cases hEq : s = t
      · rw [hEq]
      · have hne : ∃ x ∈ t, x ∉ s := by
          by_contra hall
          exact hEq (ZFSet.ext fun x ↦ ⟨fun hx ↦ hst hx, fun hx ↦ by
            by_contra hxs; exact hall ⟨x, hx, hxs⟩⟩)
        obtain ⟨x, hxt, hxs⟩ := hne
        obtain ⟨htM, htH, f, hfM, hf⟩ := mem_finSubsetsLe_iff.mp ht
        obtain ⟨g', hg'M, hg'⟩ := hzf.isZFInjection_sdiff_singleton htM hxt hfM hf
        have htx : t \ {x} ∈ finSubsetsLe M H n := mem_finSubsetsLe_iff.mpr
          ⟨hrud.sdiff_mem htM (hrud.singleton_mem (htr.mem_of_mem htM hxt)),
           fun w hw ↦ htH (ZFSet.mem_sdiff.mp hw).1, g', hg'M, hg'⟩
        have hstx : s ⊆ t \ {x} := fun w hw ↦
          ZFSet.mem_sdiff.mpr ⟨hst hw, fun hwx ↦ hxs (ZFSet.mem_singleton.mp hwx ▸ hw)⟩
        have htFin : t ∈ finH := mem_finSubsetsM_iff.mpr ⟨htM, htH, n + 1, f, hfM, hf⟩
        exact (ih (t \ {x}) htx s hs hstx).trans ((hgSelfAndDel t htFin).2 x hxt)
  exact ⟨g, hgM, hgFunc, fun s hs ↦ (hgSelfAndDel s hs).1, fun s hs t ht hst ↦ by
    obtain ⟨htM, htH, n, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp ht
    exact hgMono n t (mem_finSubsetsLe_iff.mpr ⟨htM, htH, f, hfM, hf⟩) s hs hst⟩

/-- **Kueker's Closure Lemma**: any `M`-countable subset `X ⊆ H` closed under a monotone selector
`g : finSubsetsM M H → C` belongs to the club `C`. -/
theorem IsZFCModel.mem_club_of_closed_under_monotone {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H C g X : ZFSet.{u}} (hHM : H ∈ M) (hCM : C ∈ M) (hgM : g ∈ M)
    (hC : M.IsModelClub H C) (hgFunc : ZFSet.IsFunc (finSubsetsM M H) C g)
    (hgSelf : ∀ s ∈ finSubsetsM M H, s ⊆ ZFSet.zfApp g s)
    (hgMono : ∀ s ∈ finSubsetsM M H, ∀ t ∈ finSubsetsM M H, s ⊆ t →
      ZFSet.zfApp g s ⊆ ZFSet.zfApp g t)
    (hXH : X ⊆ H) (hXcnt : M.IsModelCountable X)
    (hXcl : ∀ s ∈ finSubsetsM M H, s ⊆ X → ZFSet.zfApp g s ⊆ X) : X ∈ C := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hXM, e, heM, heInj⟩ := hXcnt
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  let seq := (Ordinal.omega0.toZFSet.prod C).sep fun p ↦
    ∃ m W, p = ZFSet.pair m W ∧
      ∃ s ∈ finSubsetsM M H, (∀ x ∈ X, x ∈ s ↔ ∃ k ∈ m, ZFSet.pair x k ∈ e) ∧
        s ⊆ X ∧ ZFSet.pair s W ∈ g
  have hseqM : seq ∈ M := by
    have hfinHM : finSubsetsM M H ∈ M := hzf.finSubsetsM_mem hHM
    have hpme : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ e) :=
      ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨e, heM⟩
    have hpmg : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ g) :=
      ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨g, hgM⟩
    have hsubX : ModelDef M 1 (fun xs ↦ (xs 0).val ⊆ X) :=
      ((uDef_sub.toModelDef htr).relabel ![1, 0]).fix ⟨X, hXM⟩
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨m, W, hp, s, hsFin, hsiff, hsX, hsg⟩
        have hmM : m ∈ M := pfa_pairL_mem htr (hp ▸ (xs 0).property)
        refine ⟨⟨m, hmM⟩, ⟨W, pfa_pairR_mem htr (hp ▸ (xs 0).property)⟩, hp,
          ⟨s, htr.mem_of_mem hfinHM hsFin⟩, hsFin,
          fun x hx ↦ (hsiff x.val hx).trans ?_, hsX, hsg⟩
        exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨⟨k, htr.mem_of_mem hmM hk⟩, hk, hxk⟩,
               fun ⟨k, hk, hxk⟩ ↦ ⟨k.val, hk, hxk⟩⟩
      · rintro ⟨m, W, hp, s, hsFin, hsiff, hsX, hsg⟩
        refine ⟨m.val, W.val, hp, s.val, hsFin, fun x hx ↦
          (hsiff ⟨x, htr.mem_of_mem hXM hx⟩ hx).trans ?_, hsX, hsg⟩
        exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k.val, hk, hxk⟩,
               fun ⟨k, hk, hxk⟩ ↦ ⟨⟨k, htr.mem_of_mem m.property hk⟩, hk, hxk⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨finSubsetsM M H, hfinHM⟩).and <|
        (ModelDef.all <| (ModelDef.of_mem_const 0 ⟨X, hXM⟩).imp <|
          (ModelDef.of_mem 0 1).iff <|
            ModelDef.ex ((ModelDef.of_mem 0 4).and (hpme.relabel ![1, 0]))).and <|
        (hsubX.relabel ![0]).and (hpmg.relabel ![0, 1])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hωM hCM)
  let sAt : ℕ → ZFSet.{u} := fun n ↦
    X.sep fun x ↦ ∃ k ∈ (n : Ordinal.{u}).toZFSet, ZFSet.pair x k ∈ e
  have hsAt_fin : ∀ n : ℕ, sAt n ∈ finSubsetsM M H := fun n ↦ by
    have hnM : (n : Ordinal.{u}).toZFSet ∈ M := hrud.natCast_toZFSet_mem n
    have hpme : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ e) :=
      ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨e, heM⟩
    have hsM : sAt n ∈ M := (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨⟨k, htr.mem_of_mem hnM hk⟩, hk, hxk⟩,
             fun ⟨k, hk, hxk⟩ ↦ ⟨k.val, hk, hxk⟩⟩) <|
      ModelDef.ex ((ModelDef.of_mem_const 0 ⟨(n : Ordinal.{u}).toZFSet, hnM⟩).and
        (hpme.relabel ![1, 0]))).sep_mem htr hzf.satisfiesComprehension hXM
    let fn := ZFSet.zfRestrict e (sAt n)
    have hfnM : fn ∈ M := hzf.zfRestrict_mem heM hsM
    have hfnInj : ZFSet.IsZFInjection (sAt n) (n : Ordinal.{u}).toZFSet fn := by
      refine ⟨⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩, fun x₁ hx₁ x₂ hx₂ k h1 h2 ↦ ?_⟩
      · obtain ⟨h1, a, h2, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hp
        obtain ⟨_, k, hk, hxk⟩ := ZFSet.mem_sep.mp h2
        have hbk : b = k := heInj.1.isZFPartialFunc.2 a b k h1 hxk
        exact ZFSet.pair_mem_prod.mpr ⟨h2, hbk ▸ hk⟩
      · obtain ⟨_, k, hk, hxk⟩ := ZFSet.mem_sep.mp hx
        refine ⟨k, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hxk, hx⟩, fun k' hk' ↦ ?_⟩
        exact heInj.1.isZFPartialFunc.2 x k' k (ZFSet.pair_mem_zfRestrict_iff.mp hk').1 hxk
      · exact heInj.2 x₁ (ZFSet.mem_sep.mp hx₁).1 x₂ (ZFSet.mem_sep.mp hx₂).1 k
          (ZFSet.pair_mem_zfRestrict_iff.mp h1).1 (ZFSet.pair_mem_zfRestrict_iff.mp h2).1
    exact mem_finSubsetsM_iff.mpr
      ⟨hsM, fun z hz ↦ hXH (ZFSet.mem_sep.mp hz).1, n, fn, hfnM, hfnInj⟩
  have hseqPair : ∀ n : ℕ, ∀ W, ZFSet.pair (n : Ordinal.{u}).toZFSet W ∈ seq ↔
      W = ZFSet.zfApp g (sAt n) := fun n W ↦ by
    constructor
    · intro h
      obtain ⟨_, m', W', hp, s, _, hsiff, hsX, hsg⟩ := ZFSet.mem_sep.mp h
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
      have hseq : s = sAt n := ZFSet.ext fun x ↦
        ⟨fun hx ↦ ZFSet.mem_sep.mpr ⟨hsX hx, (hsiff x (hsX hx)).mp hx⟩,
         fun hx ↦ (hsiff x (ZFSet.mem_sep.mp hx).1).mpr (ZFSet.mem_sep.mp hx).2⟩
      exact (ZFSet.zfApp_eq_of_pair_mem hgFunc.isZFPartialFunc (hseq ▸ hsg)).symm
    · rintro rfl
      exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n),
         zfApp_mem_of_isFunc hgFunc (hsAt_fin n)⟩,
        _, _, rfl, sAt n, hsAt_fin n,
        fun x hx ↦
          ⟨fun h ↦ (ZFSet.mem_sep.mp h).2, fun h ↦ ZFSet.mem_sep.mpr ⟨hx, h⟩⟩,
        ZFSet.sep_subset, pair_zfApp_mem_of_isFunc hgFunc (hsAt_fin n)⟩
  have hseqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet C seq := ⟨ZFSet.sep_subset, fun m hm ↦ by
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hm
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨ZFSet.zfApp g (sAt n), (hseqPair n _).mpr rfl, fun W hW ↦ (hseqPair n W).mp hW⟩⟩
  have hseqAsc : ∀ m n : ℕ, m ≤ n → ∀ W₁ W₂,
      ZFSet.pair (m : Ordinal.{u}).toZFSet W₁ ∈ seq →
      ZFSet.pair (n : Ordinal.{u}).toZFSet W₂ ∈ seq → W₁ ⊆ W₂ := by
    intro m n hmn W₁ W₂ h1 h2
    rw [(hseqPair m W₁).mp h1, (hseqPair n W₂).mp h2]
    refine hgMono (sAt m) (hsAt_fin m) (sAt n) (hsAt_fin n) fun x hx ↦ ?_
    obtain ⟨hxX, k, hkm, hxk⟩ := ZFSet.mem_sep.mp hx
    refine ZFSet.mem_sep.mpr ⟨hxX, k, ?_, hxk⟩
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkm
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hα.trans_le (Nat.cast_le.mpr hmn))
  have hUmem := hC.2.2 seq hseqM hseqFunc hseqAsc
  have hUeq : H.sep (fun z ↦ ∃ n : ℕ, ∃ W,
      ZFSet.pair (n : Ordinal.{u}).toZFSet W ∈ seq ∧ z ∈ W) = X := ZFSet.ext fun z ↦ by
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_, n, W, hW, hzW⟩
      rw [(hseqPair n W).mp hW] at hzW
      exact hXcl (sAt n) (hsAt_fin n) ZFSet.sep_subset hzW
    · intro hzX
      obtain ⟨k, hzk, _⟩ := heInj.1.2 z hzX
      obtain ⟨α, hα, rfl⟩ :=
        Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (heInj.1.1 hzk)).2
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      have hzSn : z ∈ sAt (n + 1) := ZFSet.mem_sep.mpr
        ⟨hzX, _,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n)), hzk⟩
      exact ⟨hXH hzX, n + 1, ZFSet.zfApp g (sAt (n + 1)), (hseqPair (n + 1) _).mpr rfl,
        hgSelf (sAt (n + 1)) (hsAt_fin (n + 1)) hzSn⟩
  exact hUeq ▸ hUmem

/-- Continuous closure operator `clubClosure M H g Y`: iteratively closes `Y ⊆ H` under the
monotone club-selector `g : finSubsetsM M H → C`. -/
theorem IsZFCModel.exists_clubClosure_op {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H C g : ZFSet.{u}} (hHM : H ∈ M) (hCM : C ∈ M) (hgM : g ∈ M)
    (hC : M.IsModelClub H C) (hgFunc : ZFSet.IsFunc (finSubsetsM M H) C g)
    (hgSelf : ∀ s ∈ finSubsetsM M H, s ⊆ ZFSet.zfApp g s)
    (hgMono : ∀ s ∈ finSubsetsM M H, ∀ t ∈ finSubsetsM M H, s ⊆ t →
      ZFSet.zfApp g s ⊆ ZFSet.zfApp g t) :
    ∃ cl : ZFSet.{u} → ZFSet.{u},
      (∀ Y ∈ M, Y ⊆ H → cl Y ∈ M ∧ Y ⊆ cl Y ∧ cl Y ⊆ H) ∧
      (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → cl Y ∈ C) ∧
      (∀ Y₁ ∈ M, ∀ Y₂ ∈ M, Y₁ ⊆ H → Y₂ ⊆ H →
        Y₁ ⊆ Y₂ → cl Y₁ ⊆ cl Y₂) ∧
      (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet (powersetM M H) f →
        (∀ m n : ℕ, m ≤ n → ∀ X₁ X₂,
          ZFSet.pair (m : Ordinal.{u}).toZFSet X₁ ∈ f →
          ZFSet.pair (n : Ordinal.{u}).toZFSet X₂ ∈ f → X₁ ⊆ X₂) →
        cl (H.sep fun z ↦
            ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) =
          H.sep fun z ↦
            ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ cl X) ∧
      ModelDef M 2 (fun xs ↦ (xs 0).val ⊆ H ∧ (xs 1).val = cl (xs 0).val) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let finH := finSubsetsM M H
  have hfinHM : finH ∈ M := hzf.finSubsetsM_mem hHM
  let step1 : ZFSet.{u} → ZFSet.{u} := fun A ↦
    H.sep fun z ↦
      z ∈ A ∨ ∃ s ∈ finH, s ⊆ A ∧ ∃ W ∈ C, ZFSet.pair s W ∈ g ∧ z ∈ W
  have hpmg : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ g) :=
    ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨g, hgM⟩
  have hstep1_mem : ∀ A ∈ M, step1 A ∈ M := fun A hAM ↦ by
    have hsubA : ModelDef M 1 (fun xs ↦ (xs 0).val ⊆ A) :=
      ((uDef_sub.toModelDef htr).relabel ![1, 0]).fix ⟨A, hAM⟩
    exact (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine or_congr_right ⟨fun ⟨s, hs, hsA, W, hW, hsg, hzW⟩ ↦
          ⟨⟨s, htr.mem_of_mem hfinHM hs⟩, hs, hsA,
            ⟨W, htr.mem_of_mem hCM hW⟩, hW, hsg, hzW⟩,
        fun ⟨s, hs, hsA, W, hW, hsg, hzW⟩ ↦ ⟨s.val, hs, hsA, W.val, hW, hsg, hzW⟩⟩) <|
      (ModelDef.of_mem_const 0 ⟨A, hAM⟩).or <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨finH, hfinHM⟩).and <|
        (hsubA.relabel ![0]).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨C, hCM⟩).and <|
          (hpmg.relabel ![1, 0]).and (ModelDef.of_mem 2 0)).sep_mem
      htr hzf.satisfiesComprehension hHM
  have hdefStep1 : ModelDef M 2 (fun xs ↦ (xs 1).val = step1 (xs 0).val) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro hEq
        refine ⟨fun z hz ↦ by rw [hEq] at hz; exact ZFSet.sep_subset hz, fun z hz ↦ ?_⟩
        rw [hEq, ZFSet.mem_sep]
        refine ⟨fun h ↦ h.2.imp id fun ⟨s, hs, hsA, W, hW, hsg, hzW⟩ ↦
            ⟨⟨s, htr.mem_of_mem hfinHM hs⟩, hs, hsA,
              ⟨W, htr.mem_of_mem hCM hW⟩, hW, hsg, hzW⟩,
          fun h ↦ ⟨hz, h.imp id fun ⟨s, hs, hsA, W, hW, hsg, hzW⟩ ↦
            ⟨s.val, hs, hsA, W.val, hW, hsg, hzW⟩⟩⟩
      · rintro ⟨hsub, hiff⟩
        refine ZFSet.ext fun z ↦ ?_
        rw [ZFSet.mem_sep]
        constructor
        · intro hz
          have hzH : z ∈ H := hsub hz
          exact ⟨hzH, ((hiff ⟨z, htr.mem_of_mem hHM hzH⟩ hzH).mp hz).imp id
            fun ⟨s, hs, hsA, W, hW, hsg, hzW⟩ ↦ ⟨s.val, hs, hsA, W.val, hW, hsg, hzW⟩⟩
        · rintro ⟨hzH, h⟩
          exact (hiff ⟨z, htr.mem_of_mem hHM hzH⟩ hzH).mpr (h.imp id
            fun ⟨s, hs, hsA, W, hW, hsg, hzW⟩ ↦
              ⟨⟨s, htr.mem_of_mem hfinHM hs⟩, hs, hsA,
                ⟨W, htr.mem_of_mem hCM hW⟩, hW, hsg, hzW⟩)) <|
      ((uDef_sub.toModelDef htr).relabel ![1, 0]).fix ⟨H, hHM⟩ |>.relabel ![1] |>.and <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨H, hHM⟩).imp <|
        (ModelDef.of_mem 0 2).iff <|
          (ModelDef.of_mem 0 1).or <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨finH, hfinHM⟩).and <|
          ((uDef_sub.toModelDef htr).relabel ![0, 2]).and <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨C, hCM⟩).and <|
            (hpmg.relabel ![1, 0]).and (ModelDef.of_mem 2 0)
  let iterStep : ℕ → ZFSet.{u} → ZFSet.{u} := fun n Y ↦ Nat.rec Y (fun _ ih ↦ step1 ih) n
  let cl : ZFSet.{u} → ZFSet.{u} := fun Y ↦ H.sep fun z ↦ ∃ n : ℕ, z ∈ iterStep n Y
  have hiter_sub : ∀ Y, Y ⊆ H → ∀ n : ℕ, iterStep n Y ⊆ H := fun Y hYH n ↦ by
    cases n with
    | zero => exact hYH
    | succ n => exact ZFSet.sep_subset
  have hiter_asc : ∀ Y, Y ⊆ H → ∀ m n : ℕ, m ≤ n → iterStep m Y ⊆ iterStep n Y :=
    fun Y hYH m n hmn ↦ by
      induction hmn with
      | refl => exact fun _ h ↦ h
      | @step k _ ih =>
        exact fun z hz ↦ ZFSet.mem_sep.mpr ⟨hiter_sub Y hYH k (ih hz), .inl (ih hz)⟩
  have hiter_mono : ∀ Y₁ Y₂, Y₁ ⊆ Y₂ → ∀ n : ℕ, iterStep n Y₁ ⊆ iterStep n Y₂ := by
    intro Y₁ Y₂ h12 n
    induction n with
    | zero => exact h12
    | succ n ih =>
      intro z hz
      obtain ⟨hzH, h⟩ := ZFSet.mem_sep.mp hz
      exact ZFSet.mem_sep.mpr ⟨hzH, h.imp (fun h1 ↦ ih h1)
        fun ⟨s, hs, hs1, W, hW, hsg, hzW⟩ ↦
          ⟨s, hs, fun x hx ↦ ih (hs1 hx), W, hW, hsg, hzW⟩⟩
  have hcl_rec : ∀ Y ∈ M, ∃ F ∈ M, ZFSet.IsZFPartialFunc F ∧
      ZFSet.pfaDm F = Ordinal.omega0.toZFSet ∧
      ∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet (iterStep n Y) ∈ F := fun Y hYM ↦ by
    obtain ⟨F, hFM, hFpf, hFdom, hF0, hFstep⟩ :=
      hzf.exists_nat_rec (S := fun x y : M ↦ y.val = step1 x.val) hYM hdefStep1
        (fun x ↦ ⟨⟨step1 x.val, hstep1_mem x.val x.property⟩, rfl, fun y hy ↦ Subtype.ext hy⟩)
    refine ⟨F, hFM, hFpf, hFdom, fun n ↦ ?_⟩
    induction n with
    | zero => exact hF0
    | succ n ih =>
      have hn1 : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F :=
        hFdom ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
      obtain ⟨v, hv⟩ := ZFSet.pfa_mem_dom_i.mp hn1
      have hvEq : v = step1 (iterStep n Y) :=
        hFstep n ⟨iterStep n Y, pfa_pairR_mem htr (htr.mem_of_mem hFM ih)⟩
          ⟨v, pfa_pairR_mem htr (htr.mem_of_mem hFM hv)⟩ ih hv
      exact show ZFSet.pair _ (step1 (iterStep n Y)) ∈ F from by rw [← hvEq]; exact hv
  have hcl_eq_sUnion : ∀ Y, Y ⊆ H → ∀ F, ZFSet.IsZFPartialFunc F →
      ZFSet.pfaDm F = Ordinal.omega0.toZFSet →
      (∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet (iterStep n Y) ∈ F) →
      cl Y = ZFSet.sUnion (ZFSet.pfaRn F) := fun Y hYH F hFpf hFdom hFp ↦ ZFSet.ext fun z ↦ by
    rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨_, n, hzn⟩
      exact ⟨iterStep n Y, ZFSet.pfa_mem_ran_i.mpr ⟨_, hFp n⟩, hzn⟩
    · rintro ⟨A, hAF, hzA⟩
      obtain ⟨m, hmF⟩ := ZFSet.pfa_mem_ran_i.mp hAF
      have hmω : m ∈ Ordinal.omega0.toZFSet := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨A, hmF⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      have hAeq : A = iterStep n Y := hFpf.2 _ A (iterStep n Y) hmF (hFp n)
      exact ⟨hiter_sub Y hYH n (hAeq ▸ hzA), n, hAeq ▸ hzA⟩
  have hcl_mem : ∀ Y ∈ M, Y ⊆ H → cl Y ∈ M ∧ Y ⊆ cl Y ∧ cl Y ⊆ H := by
    intro Y hYM hYH
    obtain ⟨F, hFM, hFpf, hFdom, hFp⟩ := hcl_rec Y hYM
    refine ⟨hcl_eq_sUnion Y hYH F hFpf hFdom hFp ▸ hrud.sUnion_mem (hzf.zfRan_mem hFM),
      fun z hz ↦ ZFSet.mem_sep.mpr ⟨hYH hz, 0, hz⟩, ZFSet.sep_subset⟩
  have hcl_closed : ∀ Y, Y ⊆ H → ∀ s ∈ finH, s ⊆ cl Y → ZFSet.zfApp g s ⊆ cl Y :=
    fun Y hYH s hs hscl ↦ by
      obtain ⟨N, hN⟩ := hzf.exists_stage_subset_of_finSubset (hiter_asc Y hYH) hs
        (fun x hx ↦ (ZFSet.mem_sep.mp (hscl hx)).2)
      intro z hz
      have hWC : ZFSet.zfApp g s ∈ C := zfApp_mem_of_isFunc hgFunc hs
      exact ZFSet.mem_sep.mpr ⟨(hC.1 _ hWC).1 hz, N + 1,
        ZFSet.mem_sep.mpr ⟨(hC.1 _ hWC).1 hz, .inr
          ⟨s, hs, hN, ZFSet.zfApp g s, hWC, pair_zfApp_mem_of_isFunc hgFunc hs, hz⟩⟩⟩
  have hcl_club : ∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → cl Y ∈ C := by
    intro Y hYM hYH hYcnt
    have hstep_cnt : ∀ n : ℕ, M.IsModelCountable (iterStep n Y) := by
      intro n
      induction n with
      | zero => exact hYcnt
      | succ n ih =>
        let A := iterStep n Y
        have hAM : A ∈ M := ih.1
        have hAH : A ⊆ H := hiter_sub Y hYH n
        let finA := finSubsetsM M A
        have hfinAM : finA ∈ M := hzf.finSubsetsM_mem hAM
        have hfinAcnt : M.IsModelCountable finA := hM.isModelCountable_finSubsetsM ih
        let r := ZFSet.zfRestrict g finA
        have hrM : r ∈ M := hzf.zfRestrict_mem hgM hfinAM
        let K := ZFSet.pfaRn r
        have hKM : K ∈ M := hzf.zfRan_mem hrM
        have hrFunc : ZFSet.IsFunc finA K r := ⟨fun p hp ↦ by
          obtain ⟨_, a, h2, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hp
          exact ZFSet.pair_mem_prod.mpr ⟨h2, ZFSet.pfa_mem_ran_i.mpr ⟨a, hp⟩⟩,
          fun s hs ↦ by
            obtain ⟨hsM, hsA, k, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp hs
            have hsH : s ∈ finH :=
              mem_finSubsetsM_iff.mpr ⟨hsM, fun x hx ↦ hAH (hsA hx), k, f, hfM, hf⟩
            have hsg : ZFSet.pair s (ZFSet.zfApp g s) ∈ g := pair_zfApp_mem_of_isFunc hgFunc hsH
            refine ⟨ZFSet.zfApp g s,
              ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hsg, hs⟩, fun W hW ↦ ?_⟩
            exact hgFunc.isZFPartialFunc.2 s W _ (ZFSet.pair_mem_zfRestrict_iff.mp hW).1 hsg⟩
        have hrSurj : ∀ W ∈ K, ∃ s ∈ finA, ZFSet.pair s W ∈ r := fun W hW ↦ by
          obtain ⟨s, hs⟩ := ZFSet.pfa_mem_ran_i.mp hW
          exact ⟨s, (ZFSet.pair_mem_zfRestrict_iff.mp hs).2, hs⟩
        have hKcnt : M.IsModelCountable K := by
          rw [hM.isModelCountable_iff_modelCard_le_omega0 hKM]
          exact (hM.modelCard_le_of_surjection hfinAM hKM hrM hrFunc hrSurj).trans
            ((hM.isModelCountable_iff_modelCard_le_omega0 hfinAM).mp hfinAcnt)
        have hKsubC : ∀ W ∈ K, W ∈ C := fun W hW ↦ by
          obtain ⟨s, hs⟩ := ZFSet.pfa_mem_ran_i.mp hW
          exact (ZFSet.pair_mem_prod.mp (hgFunc.1 (ZFSet.pair_mem_zfRestrict_iff.mp hs).1)).2
        have hUcnt : M.IsModelCountable (ZFSet.sUnion K) :=
          hM.pfa_countable_sUnion hKcnt (fun W hW ↦ (hC.1 W (hKsubC W hW)).2)
        have hStepEq : step1 A = A ∪ ZFSet.sUnion K := ZFSet.ext fun z ↦ by
          rw [ZFSet.mem_sep, ZFSet.mem_union, ZFSet.mem_sUnion]
          constructor
          · rintro ⟨_, hzA | ⟨s, hs, hsA, W, _, hsg, hzW⟩⟩
            · exact .inl hzA
            · obtain ⟨hsM, _, k, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp hs
              have hsFinA : s ∈ finA := mem_finSubsetsM_iff.mpr ⟨hsM, hsA, k, f, hfM, hf⟩
              exact .inr ⟨W, ZFSet.pfa_mem_ran_i.mpr
                ⟨s, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hsg, hsFinA⟩⟩, hzW⟩
          · rintro (hzA | ⟨W, hWK, hzW⟩)
            · exact ⟨hAH hzA, .inl hzA⟩
            · obtain ⟨s, hsr⟩ := ZFSet.pfa_mem_ran_i.mp hWK
              obtain ⟨hsg, hsFinA⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hsr
              obtain ⟨hsM, hsA, k, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp hsFinA
              have hsFinH : s ∈ finH :=
                mem_finSubsetsM_iff.mpr ⟨hsM, fun x hx ↦ hAH (hsA hx), k, f, hfM, hf⟩
              exact ⟨(hC.1 W (hKsubC W hWK)).1 hzW, .inr
                ⟨s, hsFinH, hsA, W, hKsubC W hWK, hsg, hzW⟩⟩
        rw [show iterStep (n + 1) Y = step1 A from rfl, hStepEq,
          hM.isModelCountable_iff_modelCard_le_omega0 (hrud.union_mem hAM (hrud.sUnion_mem hKM))]
        exact hM.modelCard_union_le hAM (hrud.sUnion_mem hKM) le_rfl hM.isInnerModelCardinal_omega0
          ((hM.isModelCountable_iff_modelCard_le_omega0 hAM).mp ih)
          ((hM.isModelCountable_iff_modelCard_le_omega0 (hrud.sUnion_mem hKM)).mp hUcnt)
    obtain ⟨F, hFM, hFpf, hFdom, hFp⟩ := hcl_rec Y hYM
    have hRanM : ZFSet.pfaRn F ∈ M := hzf.zfRan_mem hFM
    have hFFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (ZFSet.pfaRn F) F :=
      ⟨fun p hp ↦ by
        obtain ⟨a, b, rfl⟩ := hFpf.1 p hp
        exact ZFSet.pair_mem_prod.mpr
          ⟨hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hp⟩, ZFSet.pfa_mem_ran_i.mpr ⟨a, hp⟩⟩,
       fun a ha ↦ by
         obtain ⟨b, hb⟩ := ZFSet.pfa_mem_dom_i.mp (hFdom.symm ▸ ha)
         exact ⟨b, hb, fun b' hb' ↦ hFpf.2 a b' b hb' hb⟩⟩
    have hRanCnt : M.IsModelCountable (ZFSet.pfaRn F) := by
      have hωCnt : M.IsModelCountable Ordinal.omega0.toZFSet :=
        ⟨hzf.pfa_omega0_mem, ZFSet.zfId Ordinal.omega0.toZFSet,
         hzf.pfaId_mem hzf.pfa_omega0_mem, (ZFSet.zfId_isZFBijection _).isZFInjection⟩
      rw [hM.isModelCountable_iff_modelCard_le_omega0 hRanM]
      exact (hM.modelCard_le_of_surjection hzf.pfa_omega0_mem hRanM hFM hFFunc
        (fun A hA ↦ let ⟨m, hm⟩ := ZFSet.pfa_mem_ran_i.mp hA
          ⟨m, hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨A, hm⟩, hm⟩)).trans
        ((hM.isModelCountable_iff_modelCard_le_omega0 hzf.pfa_omega0_mem).mp hωCnt)
    have hclCnt : M.IsModelCountable (cl Y) := by
      rw [hcl_eq_sUnion Y hYH F hFpf hFdom hFp]
      refine hM.pfa_countable_sUnion hRanCnt fun A hA ↦ ?_
      obtain ⟨m, hm⟩ := ZFSet.pfa_mem_ran_i.mp hA
      obtain ⟨α, hα, rfl⟩ :=
        Ordinal.mem_toZFSet_iff.mp (hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨A, hm⟩)
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      exact hFpf.2 _ A (iterStep n Y) hm (hFp n) ▸ hstep_cnt n
    exact hM.mem_club_of_closed_under_monotone hHM hCM hgM hC hgFunc hgSelf hgMono
      ZFSet.sep_subset hclCnt (hcl_closed Y hYH)
  have hcl_mono : ∀ Y₁ ∈ M, ∀ Y₂ ∈ M, Y₁ ⊆ H → Y₂ ⊆ H →
      Y₁ ⊆ Y₂ → cl Y₁ ⊆ cl Y₂ :=
    fun Y₁ _ Y₂ _ _ _ h12 z hz ↦ by
      obtain ⟨hzH, n, hzn⟩ := ZFSet.mem_sep.mp hz
      exact ZFSet.mem_sep.mpr ⟨hzH, n, hiter_mono Y₁ Y₂ h12 n hzn⟩
  have hcl_cont : ∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet (powersetM M H) f →
      (∀ m n : ℕ, m ≤ n → ∀ X₁ X₂,
        ZFSet.pair (m : Ordinal.{u}).toZFSet X₁ ∈ f →
        ZFSet.pair (n : Ordinal.{u}).toZFSet X₂ ∈ f → X₁ ⊆ X₂) →
      cl (H.sep fun z ↦
          ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) =
        H.sep fun z ↦
          ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ cl X := by
    intro f hfM hfFunc hfAsc
    let U := H.sep fun z ↦
      ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X
    let V := H.sep fun z ↦
      ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ cl X
    have hfAt : ∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet
        (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈ f := fun n ↦
      pair_zfApp_mem_of_isFunc hfFunc
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
    have hfSubH : ∀ n : ℕ, ZFSet.zfApp f (n : Ordinal.{u}).toZFSet ⊆ H := fun n ↦
      (mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 (hfAt n))).2).1
    have hiterU : ∀ k : ℕ, iterStep k U ⊆ V := by
      intro k
      induction k with
      | zero =>
        intro z hz
        obtain ⟨hzH, n, X, hnX, hzX⟩ := ZFSet.mem_sep.mp hz
        exact ZFSet.mem_sep.mpr ⟨hzH, n, X, hnX, ZFSet.mem_sep.mpr ⟨hzH, 0, hzX⟩⟩
      | succ k ih =>
        intro z hz
        obtain ⟨hzH, hzk | ⟨s, hs, hsk, W, _, hsg, hzW⟩⟩ := ZFSet.mem_sep.mp hz
        · exact ih hzk
        · have hsV : ∀ x ∈ s, ∃ n : ℕ,
              x ∈ cl (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) := fun x hx ↦ by
            obtain ⟨_, n, X, hnX, hxcl⟩ := ZFSet.mem_sep.mp (ih (hsk hx))
            exact ⟨n, (ZFSet.zfApp_eq_of_pair_mem hfFunc.isZFPartialFunc hnX).symm ▸ hxcl⟩
          have hclAsc : ∀ m n : ℕ, m ≤ n →
              cl (ZFSet.zfApp f (m : Ordinal.{u}).toZFSet) ⊆
                cl (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) := fun m n hmn x hx ↦ by
            obtain ⟨hxH, j, hxj⟩ := ZFSet.mem_sep.mp hx
            exact ZFSet.mem_sep.mpr
              ⟨hxH, j, hiter_mono _ _ (hfAsc m n hmn _ _ (hfAt m) (hfAt n)) j hxj⟩
          obtain ⟨N, hN⟩ := hzf.exists_stage_subset_of_finSubset hclAsc hs hsV
          have hWeq : W = ZFSet.zfApp g s :=
            (ZFSet.zfApp_eq_of_pair_mem hgFunc.isZFPartialFunc hsg).symm
          exact ZFSet.mem_sep.mpr ⟨hzH, N, ZFSet.zfApp f (N : Ordinal.{u}).toZFSet, hfAt N,
            hcl_closed _ (hfSubH N) s hs hN (hWeq ▸ hzW)⟩
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨_, k, hzk⟩ := ZFSet.mem_sep.mp hz
      exact hiterU k hzk
    · obtain ⟨hzH, n, X, hnX, hzcl⟩ := ZFSet.mem_sep.mp hz
      obtain ⟨_, k, hzk⟩ := ZFSet.mem_sep.mp hzcl
      have hXsubU : X ⊆ U := fun x hx ↦
        ZFSet.mem_sep.mpr
          ⟨(mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hnX)).2).1 hx, n, X, hnX, hx⟩
      exact ZFSet.mem_sep.mpr ⟨hzH, k, hiter_mono X U hXsubU k hzk⟩
  have hnatSucc_eq : ∀ n : ℕ, ((n + 1 : ℕ) : Ordinal.{u}).toZFSet =
      insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet := fun n ↦ ZFSet.ext fun w ↦ by
    rw [mem_natCast_succ_toZFSet_iff, ZFSet.mem_insert_iff, or_comm]
  have hcl_def : ModelDef M 2 (fun xs ↦ (xs 0).val ⊆ H ∧ (xs 1).val = cl (xs 0).val) := by
    have hrecDef : ModelDef M 2 (fun xs ↦
        ∃ F ∈ M, ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = Ordinal.omega0.toZFSet ∧
          ZFSet.pair ∅ (xs 0).val ∈ F ∧
          (∀ n ∈ Ordinal.omega0.toZFSet, ∀ a b,
            ZFSet.pair n a ∈ F → ZFSet.pair (insert n n) b ∈ F → b = step1 a) ∧
          (xs 1).val = ZFSet.sUnion (ZFSet.pfaRn F)) := by
      have hStepClause : ModelDef M 3 (fun xs ↦
          ∀ n ∈ Ordinal.omega0.toZFSet, ∀ a b,
            ZFSet.pair n a ∈ (xs 0).val →
              ZFSet.pair (insert n n) b ∈ (xs 0).val → b = step1 a) :=
        ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          constructor
          · intro h n hn a b hna hnb
            exact h n.val hn a.val b.val hna (by
              obtain ⟨s, hs, hsb⟩ := hnb; exact hs ▸ hsb)
          · intro h n hn a b hna hnb
            have hnM : n ∈ M := htr.mem_of_mem hzf.pfa_omega0_mem hn
            exact h ⟨n, hnM⟩ hn ⟨a, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hna)⟩
              ⟨b, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hnb)⟩ hna
              ⟨⟨insert n n, hrud.insert_mem hnM hnM⟩, rfl, hnb⟩) <|
          ModelDef.all <|
          (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hzf.pfa_omega0_mem⟩).imp <|
          ModelDef.all <| ModelDef.all <|
            ((uDef_pairMem.toModelDef htr).relabel ![2, 1, 3]).imp <|
            (ModelDef.ex (((uDef_isInsert.toModelDef htr).relabel ![3, 3, 0]).and
              ((uDef_pairMem.toModelDef htr).relabel ![0, 1, 4]))).imp
            (hdefStep1.relabel ![1, 0])
      exact ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨F, hFM, hpf, hdom, h0, hst, hu⟩
          refine ⟨⟨F, hFM⟩, hpf,
            ⟨⟨Ordinal.omega0.toZFSet, hzf.pfa_omega0_mem⟩, rfl, hdom.symm⟩,
            ⟨⟨∅, hrud.empty_mem⟩, rfl, h0⟩, hst,
            ⟨⟨ZFSet.pfaRn F, hzf.zfRan_mem hFM⟩, rfl, hu⟩⟩
        · rintro ⟨F, hpf, ⟨_, hw, hdom⟩, ⟨_, he, h0⟩, hst, ⟨_, hr, hu⟩⟩
          exact ⟨F.val, F.property, hpf, (hw ▸ hdom).symm, he ▸ h0, hst, hr ▸ hu⟩) <|
        ModelDef.ex <|
          ((uDef_isPartialFunc.toModelDef htr).relabel ![0]).and <|
          (ModelDef.ex (((uDef_isOmega.toModelDef htr).relabel ![0]).and
            ((uDef_isDom.toModelDef htr).relabel ![1, 0]))).and <|
          (ModelDef.ex (((uDef_isEmpty.toModelDef htr).relabel ![0]).and
            ((uDef_pairMem.toModelDef htr).relabel ![0, 2, 1]))).and <|
          (hStepClause.and <|
            ModelDef.ex (((uDef_isRan.toModelDef htr).relabel ![1, 0]).and
              ((uDef_isSUnion.toModelDef htr).relabel ![0, 3])))
    exact ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine and_congr_right fun hsub ↦ ⟨fun hEq ↦ ?_, ?_⟩
      · obtain ⟨F, hFM, hFpf, hFdom, hFp⟩ := hcl_rec (xs 0).val (xs 0).property
        refine ⟨F, hFM, hFpf, hFdom, Ordinal.toZFSet_zero ▸ hFp 0, fun n hn a b hna hnb ↦ ?_,
          hEq.trans (hcl_eq_sUnion (xs 0).val hsub F hFpf hFdom hFp)⟩
        obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
        rw [← hnatSucc_eq k] at hnb
        have ha : a = iterStep k (xs 0).val := hFpf.2 _ a _ hna (hFp k)
        have hb : b = iterStep (k + 1) (xs 0).val := hFpf.2 _ b _ hnb (hFp (k + 1))
        exact hb.trans (congrArg step1 ha.symm)
      · rintro ⟨F, _, hFpf, hFdom, hF0, hFst, hEq⟩
        have hFp : ∀ n : ℕ,
            ZFSet.pair (n : Ordinal.{u}).toZFSet (iterStep n (xs 0).val) ∈ F := by
          intro n
          induction n with
          | zero => exact Ordinal.toZFSet_zero.symm ▸ hF0
          | succ n ih =>
            have hn1 : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F :=
              hFdom ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
            obtain ⟨b, hb⟩ := ZFSet.pfa_mem_dom_i.mp hn1
            have hbEq : b = step1 (iterStep n (xs 0).val) :=
              hFst _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)) _ b ih
                (hnatSucc_eq n ▸ hb)
            exact show ZFSet.pair _ (step1 (iterStep n (xs 0).val)) ∈ F from by
              rw [← hbEq]; exact hb
        exact hEq.trans (hcl_eq_sUnion (xs 0).val hsub F hFpf hFdom hFp).symm) <|
      (((uDef_sub.toModelDef htr).relabel ![1, 0]).fix ⟨H, hHM⟩ |>.relabel ![0]).and hrecDef
  exact ⟨cl, hcl_mem, hcl_club, hcl_mono, hcl_cont, hcl_def⟩

end ClubsAndKueker

end ZFClass

