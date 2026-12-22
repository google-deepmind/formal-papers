module

public import PaperLib.SetTheory.IteratedProperForcing.ChainCondition

/-!
# Internal Finite Subsets inside Transitive ZFC Models

This module defines `finSubsetsLe` and `finSubsetsM` (finite subsets of an ambient set `H` inside a
transitive model `M`) and proves their closure under `M`, single-element deletion, countability of
`finSubsetsM M A` for `M`-countable `A`, and stage absorption along ascending `ω`-chains.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFClass

section FinSubsets

/-- Internal set of finite subsets of `H` of size at most `n` inside `M`. -/
noncomputable def finSubsetsLe (M : ZFClass.{u}) (H : ZFSet.{u}) (n : ℕ) : ZFSet.{u} :=
  (powersetM M H).sep fun s ↦ ∃ f ∈ M, ZFSet.IsZFInjection s (n : Ordinal.{u}).toZFSet f

@[simp]
theorem mem_finSubsetsLe_iff {M : ZFClass.{u}} {H : ZFSet.{u}} {n : ℕ} {s : ZFSet.{u}} :
    s ∈ finSubsetsLe M H n ↔
      s ∈ M ∧ s ⊆ H ∧ ∃ f ∈ M, ZFSet.IsZFInjection s (n : Ordinal.{u}).toZFSet f := by
  rw [finSubsetsLe, ZFSet.mem_sep, mem_powersetM_iff]; tauto

/-- Internal set of all finite subsets of `H` inside `M`. -/
noncomputable def finSubsetsM (M : ZFClass.{u}) (H : ZFSet.{u}) : ZFSet.{u} :=
  (powersetM M H).sep fun s ↦
    ∃ n : ℕ, ∃ f ∈ M, ZFSet.IsZFInjection s (n : Ordinal.{u}).toZFSet f

@[simp]
theorem mem_finSubsetsM_iff {M : ZFClass.{u}} {H s : ZFSet.{u}} :
    s ∈ finSubsetsM M H ↔
      s ∈ M ∧ s ⊆ H ∧
        ∃ n : ℕ, ∃ f ∈ M, ZFSet.IsZFInjection s (n : Ordinal.{u}).toZFSet f := by
  rw [finSubsetsM, ZFSet.mem_sep, mem_powersetM_iff]; tauto

theorem IsZFModel.finSubsetsLe_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {H : ZFSet.{u}} (hHM : H ∈ M) (n : ℕ) : finSubsetsLe M H n ∈ M := by
  let htr := hM.isTransitiveClass
  have hnM : (n : Ordinal.{u}).toZFSet ∈ M := hM.isRudimentaryClosed.natCast_toZFSet_mem n
  have hdef : ModelDef M 1 (fun xs ↦
      ∃ f ∈ M, ZFSet.IsZFInjection (xs 0).val (n : Ordinal.{u}).toZFSet f) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨⟨f, hf⟩, h⟩,
        fun ⟨f, h⟩ ↦ ⟨f.val, f.property, h⟩⟩) <|
      ModelDef.ex (((uDef_isInj.toModelDef htr).relabel ![1, 0, 2]).fix
        ⟨(n : Ordinal.{u}).toZFSet, hnM⟩ |>.relabel ![1, 0])
  exact hdef.sep_mem htr hM.satisfiesComprehension (hM.powersetM_mem hHM)

theorem IsZFModel.finSubsetsM_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {H : ZFSet.{u}} (hHM : H ∈ M) : finSubsetsM M H ∈ M := by
  have hωM : Ordinal.omega0.toZFSet ∈ M := hM.pfa_omega0_mem
  have hdef : ModelDef M 1 (fun xs ↦
      ∃ n : ℕ, ∃ f ∈ M, ZFSet.IsZFInjection (xs 0).val (n : Ordinal.{u}).toZFSet f) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨n, f, hfM, hf⟩
        exact ⟨⟨(n : Ordinal.{u}).toZFSet, hM.isRudimentaryClosed.natCast_toZFSet_mem n⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), ⟨f, hfM⟩, hf⟩
      · rintro ⟨m, hmω, f, hf⟩
        obtain ⟨α, hα, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hmω
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact ⟨n, f.val, f.property, hEq.symm ▸ hf⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
        ModelDef.ex ((uDef_isInj.toModelDef hM.isTransitiveClass).relabel ![2, 1, 0])
  exact hdef.sep_mem hM.isTransitiveClass hM.satisfiesComprehension (hM.powersetM_mem hHM)

theorem mem_natCast_succ_toZFSet_iff {n : ℕ} {w : ZFSet.{u}} :
    w ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ↔
      w ∈ (n : Ordinal.{u}).toZFSet ∨ w = (n : Ordinal.{u}).toZFSet := by
  constructor
  · intro hw
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 (n + 1)))
    have hkn : k < n + 1 := Nat.cast_lt.mp hα
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
    · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt))
    · exact .inr rfl
  · rintro (hw | rfl)
    · obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (hα.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
    · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))

theorem IsZFModel.isZFInjection_sdiff_singleton {M : ZFClass.{u}} (hM : M.IsZFModel)
    {s x f : ZFSet.{u}} {n : ℕ} (hsM : s ∈ M) (hx : x ∈ s) (hfM : f ∈ M)
    (hf : ZFSet.IsZFInjection s ((n + 1 : ℕ) : Ordinal.{u}).toZFSet f) :
    ∃ g ∈ M, ZFSet.IsZFInjection (s \ {x}) (n : Ordinal.{u}).toZFSet g := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let nSet := (n : Ordinal.{u}).toZFSet
  have hnM : nSet ∈ M := hrud.natCast_toZFSet_mem n
  have hn1M : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ M := hrud.natCast_toZFSet_mem (n + 1)
  have hxM : x ∈ M := htr.mem_of_mem hsM hx
  have hsxM : s \ {x} ∈ M := hrud.sdiff_mem hsM (hrud.singleton_mem hxM)
  obtain ⟨y₀, hy₀, _⟩ := hf.1.2 x hx
  have hy₀n1 : y₀ ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet :=
    (ZFSet.pair_mem_prod.mp (hf.1.1 hy₀)).2
  have hy₀M : y₀ ∈ M := htr.mem_of_mem hn1M hy₀n1
  let g := ((s \ {x}).prod nSet).sep fun p ↦
    ∃ a b, p = ZFSet.pair a b ∧
      ((ZFSet.pair a b ∈ f ∧ b ≠ nSet) ∨ (ZFSet.pair a nSet ∈ f ∧ b = y₀))
  have hgM : g ∈ M := by
    have hpmf : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ f) :=
      ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨f, hfM⟩
    have hpmfn : ModelDef M 1 (fun xs ↦ ZFSet.pair (xs 0).val nSet ∈ f) :=
      (hpmf.relabel ![1, 0]).fix ⟨nSet, hnM⟩
    have hdef : ModelDef M 1 (fun xs ↦
        ∃ a b, (xs 0).val = ZFSet.pair a b ∧
          ((ZFSet.pair a b ∈ f ∧ b ≠ nSet) ∨ (ZFSet.pair a nSet ∈ f ∧ b = y₀))) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
        constructor
        · rintro ⟨a, b, hp, h⟩
          exact ⟨⟨a, pfa_pairL_mem htr (hp ▸ (xs 0).property)⟩,
            ⟨b, pfa_pairR_mem htr (hp ▸ (xs 0).property)⟩, hp, h⟩
        · rintro ⟨a, b, hp, h⟩; exact ⟨a.val, b.val, hp, h⟩) <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
          ((hpmf.relabel ![1, 0]).and (ModelDef.of_const_eq 0 ⟨nSet, hnM⟩).not).or
          ((hpmfn.relabel ![1]).and (ModelDef.of_const_eq 0 ⟨y₀, hy₀M⟩))
    exact hdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hsxM hnM)
  have hmemG : ∀ a b, ZFSet.pair a b ∈ g ↔
      a ∈ s \ {x} ∧ b ∈ nSet ∧
        ((ZFSet.pair a b ∈ f ∧ b ≠ nSet) ∨ (ZFSet.pair a nSet ∈ f ∧ b = y₀)) := by
    intro a b
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨a', b', hp, h⟩ ↦ ?_, fun h ↦ ⟨a, b, rfl, h⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    exact h
  have hfn_ne : ∀ a ∈ s \ {x}, ZFSet.pair a nSet ∈ f → y₀ ∈ nSet := fun a ha hfan ↦ by
    rcases mem_natCast_succ_toZFSet_iff.mp hy₀n1 with h | hEq
    · exact h
    · have hy₀n : ZFSet.pair x nSet ∈ f := by
        change ZFSet.pair x (n : Ordinal.{u}).toZFSet ∈ f; rw [← hEq]; exact hy₀
      have hax : a = x := hf.2 a (ZFSet.mem_sdiff.mp ha).1 x hx nSet hfan hy₀n
      exact ((ZFSet.mem_sdiff.mp ha).2 (ZFSet.mem_singleton.mpr hax)).elim
  refine ⟨g, hgM, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩,
    fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_⟩
  · have has : a ∈ s := (ZFSet.mem_sdiff.mp ha).1
    obtain ⟨b, hfab, huniq⟩ := hf.1.2 a has
    have hbn1 : b ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet :=
      (ZFSet.pair_mem_prod.mp (hf.1.1 hfab)).2
    rcases mem_natCast_succ_toZFSet_iff.mp hbn1 with hbn | rfl
    · have hbne : b ≠ nSet := fun hEq ↦ by rw [hEq] at hbn; exact ZFSet.mem_irrefl nSet hbn
      refine ⟨b, (hmemG a b).mpr ⟨ha, hbn, .inl ⟨hfab, hbne⟩⟩, fun b' hb' ↦ ?_⟩
      obtain ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := (hmemG a b').mp hb'
      · exact huniq b' h1
      · exact (hbne (huniq nSet h1).symm).elim
    · have hy₀n : y₀ ∈ nSet := hfn_ne a ha hfab
      refine ⟨y₀, (hmemG a y₀).mpr ⟨ha, hy₀n, .inr ⟨hfab, rfl⟩⟩,
        fun b' hb' ↦ ?_⟩
      obtain ⟨_, _, ⟨h1, hne⟩ | ⟨_, hEq⟩⟩ := (hmemG a b').mp hb'
      · exact (hne (huniq b' h1)).elim
      · exact hEq
  · obtain ⟨_, _, ⟨h1f, _⟩ | ⟨h1f, h1b⟩⟩ := (hmemG a₁ b).mp h1
    · obtain ⟨_, _, ⟨h2f, _⟩ | ⟨h2f, h2b⟩⟩ := (hmemG a₂ b).mp h2
      · exact hf.2 a₁ (ZFSet.mem_sdiff.mp ha₁).1 a₂ (ZFSet.mem_sdiff.mp ha₂).1 b h1f h2f
      · have hax : a₁ = x := hf.2 a₁ (ZFSet.mem_sdiff.mp ha₁).1 x hx y₀ (h2b ▸ h1f) hy₀
        exact ((ZFSet.mem_sdiff.mp ha₁).2 (ZFSet.mem_singleton.mpr hax)).elim
    · obtain ⟨_, _, ⟨h2f, _⟩ | ⟨h2f, _⟩⟩ := (hmemG a₂ b).mp h2
      · have hax : a₂ = x := hf.2 a₂ (ZFSet.mem_sdiff.mp ha₂).1 x hx y₀ (h1b ▸ h2f) hy₀
        exact ((ZFSet.mem_sdiff.mp ha₂).2 (ZFSet.mem_singleton.mpr hax)).elim
      · exact hf.2 a₁ (ZFSet.mem_sdiff.mp ha₁).1 a₂ (ZFSet.mem_sdiff.mp ha₂).1 nSet h1f h2f

private theorem IsZFCModel.isModelCountable_powersetM_nat {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (n : ℕ) : M.IsModelCountable (powersetM M (n : Ordinal.{u}).toZFSet) := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  induction n with
  | zero =>
    have hP0 : powersetM M ((0 : ℕ) : Ordinal.{u}).toZFSet = {∅} := ZFSet.ext fun z ↦ by
      rw [mem_powersetM_iff, ZFSet.mem_singleton]
      refine ⟨fun ⟨hz, _⟩ ↦ ZFSet.ext fun w ↦
        ⟨fun hw ↦ (ZFSet.notMem_empty w (Ordinal.toZFSet_zero ▸ hz hw)).elim,
         fun hw ↦ (ZFSet.notMem_empty w hw).elim⟩,
        fun h ↦ h ▸ ⟨ZFSet.empty_subset _, hrud.empty_mem⟩⟩
    rw [hP0]
    have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
    refine ⟨hrud.singleton_mem hrud.empty_mem, {ZFSet.pair ∅ ∅},
      hrud.singleton_mem (hrud.pair_mem hrud.empty_mem hrud.empty_mem),
      ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ _ _ _ ↦
        (ZFSet.mem_singleton.mp ha₁).trans (ZFSet.mem_singleton.mp ha₂).symm⟩
    · rw [ZFSet.mem_singleton.mp hp]
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, h0ω⟩
    · rw [ZFSet.mem_singleton.mp ha]
      exact ⟨∅, ZFSet.mem_singleton.mpr rfl,
        fun b hb ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hb)).2⟩
  | succ n ih =>
    let P_n := powersetM M (n : Ordinal.{u}).toZFSet
    let P_n1 := powersetM M ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
    have hPnM : P_n ∈ M := hzf.powersetM_mem (hrud.natCast_toZFSet_mem n)
    have hPn1M : P_n1 ∈ M := hzf.powersetM_mem (hrud.natCast_toZFSet_mem (n + 1))
    let nSet := (n : Ordinal.{u}).toZFSet
    have hnM : nSet ∈ M := hrud.natCast_toZFSet_mem n
    let Q := P_n1.sep fun s ↦ nSet ∈ s
    have hQM : Q ∈ M :=
      (ModelDef.of_const_mem ⟨nSet, hnM⟩ 0).sep_mem hzf.isTransitiveClass
        hzf.satisfiesComprehension hPn1M
    have hPeq : P_n1 = P_n ∪ Q := ZFSet.ext fun s ↦ by
      rw [ZFSet.mem_union, ZFSet.mem_sep, mem_powersetM_iff, mem_powersetM_iff]
      constructor
      · intro ⟨hsub, hsM⟩
        by_cases hn : nSet ∈ s
        · exact .inr ⟨⟨hsub, hsM⟩, hn⟩
        · exact .inl ⟨fun w hw ↦ (mem_natCast_succ_toZFSet_iff.mp (hsub hw)).resolve_right
            (fun hEq ↦ hn (by change (n : Ordinal.{u}).toZFSet ∈ s; rw [← hEq]; exact hw)), hsM⟩
      · rintro (⟨hsub, hsM⟩ | ⟨⟨hsub, hsM⟩, _⟩)
        · exact ⟨fun w hw ↦ mem_natCast_succ_toZFSet_iff.mpr (.inl (hsub hw)), hsM⟩
        · exact ⟨hsub, hsM⟩
    let strip := (Q.prod P_n).sep fun p ↦ ∃ s, p = ZFSet.pair s (s \ {nSet})
    have hstripM : strip ∈ M := by
      have hsing : ModelDef M 1 (fun xs ↦ (xs 0).val = {nSet}) :=
        ModelDef.congr (fun xs ↦ by simp [Subtype.ext_iff])
          (ModelDef.of_const_eq 0 ⟨{nSet}, hrud.singleton_mem hnM⟩)
      have hdef : ModelDef M 1 (fun xs ↦ ∃ s, (xs 0).val = ZFSet.pair s (s \ {nSet})) :=
        ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          constructor
          · rintro ⟨s, hp⟩
            have hsM : s ∈ M := pfa_pairL_mem hzf.isTransitiveClass (hp ▸ (xs 0).property)
            exact ⟨⟨s, hsM⟩, ⟨{nSet}, hrud.singleton_mem hnM⟩, rfl,
              ⟨s \ {nSet}, hrud.sdiff_mem hsM (hrud.singleton_mem hnM)⟩, rfl, hp⟩
          · rintro ⟨s, _, hw, _, hd, hp⟩; exact ⟨s.val, by rw [hp, hd, hw]⟩) <|
          ModelDef.ex <| ModelDef.ex <| (hsing.relabel ![0]).and <| ModelDef.ex <|
            ((uDef_isSdiff.toModelDef hzf.isTransitiveClass).relabel ![2, 1, 0]).and
            ((uDef_isPair.toModelDef hzf.isTransitiveClass).relabel ![2, 0, 3])
      exact hdef.sep_mem hzf.isTransitiveClass hzf.satisfiesComprehension (hrud.prod_mem hQM hPnM)
    have hstripInj : ZFSet.IsZFInjection Q P_n strip := by
      refine ⟨⟨ZFSet.sep_subset, fun s hs ↦ ?_⟩, fun s₁ hs₁ s₂ hs₂ t h1 h2 ↦ ?_⟩
      · obtain ⟨hs1, _⟩ := ZFSet.mem_sep.mp hs
        obtain ⟨hsub, hsM⟩ := mem_powersetM_iff.mp hs1
        have hs'M : s \ {nSet} ∈ P_n := mem_powersetM_iff.mpr
          ⟨fun w hw ↦
            (mem_natCast_succ_toZFSet_iff.mp (hsub (ZFSet.mem_sdiff.mp hw).1)).resolve_right
              (fun hEq ↦ (ZFSet.mem_sdiff.mp hw).2 (ZFSet.mem_singleton.mpr hEq)),
           hrud.sdiff_mem hsM (hrud.singleton_mem hnM)⟩
        refine ⟨s \ {nSet},
          ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hs, hs'M⟩, s, rfl⟩,
          fun t ht ↦ ?_⟩
        obtain ⟨_, s', hp⟩ := ZFSet.mem_sep.mp ht
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
        rfl
      · obtain ⟨_, s₁', hp₁⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, s₂', hp₂⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₁
        obtain ⟨rfl, hEq⟩ := ZFSet.pair_injective hp₂
        have hn1 : nSet ∈ s₁ := (ZFSet.mem_sep.mp hs₁).2
        have hn2 : nSet ∈ s₂ := (ZFSet.mem_sep.mp hs₂).2
        refine ZFSet.ext fun w ↦ ?_
        by_cases hw : w = nSet
        · subst hw; exact ⟨fun _ ↦ hn2, fun _ ↦ hn1⟩
        · have hne : w ∉ ({nSet} : ZFSet.{u}) := fun h ↦ hw (ZFSet.mem_singleton.mp h)
          have hmem : w ∈ s₁ \ {nSet} ↔ w ∈ s₂ \ {nSet} := by rw [hEq]
          simpa [ZFSet.mem_sdiff, hne] using hmem
    have hQcnt : M.IsModelCountable Q := by
      rw [hM.isModelCountable_iff_modelCard_le_omega0 hQM]
      exact ((hM.modelCard_le_iff_exists_injection hQM hPnM).mpr
          ⟨strip, hstripM, hstripInj⟩).trans
        ((hM.isModelCountable_iff_modelCard_le_omega0 hPnM).mp ih)
    change M.IsModelCountable P_n1
    rw [hPeq, hM.isModelCountable_iff_modelCard_le_omega0 (hrud.union_mem hPnM hQM)]
    exact hM.modelCard_union_le hPnM hQM le_rfl hM.isInnerModelCardinal_omega0
      ((hM.isModelCountable_iff_modelCard_le_omega0 hPnM).mp ih)
      ((hM.isModelCountable_iff_modelCard_le_omega0 hQM).mp hQcnt)

private theorem finSubsetsLe_omega_bounded {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ∀ n : ℕ, ∀ s ∈ finSubsetsLe M Ordinal.omega0.toZFSet n,
      ∃ m : ℕ, s ⊆ (m : Ordinal.{u}).toZFSet := by
  intro n
  induction n with
  | zero =>
    intro s hs
    obtain ⟨_, _, f, _, hf⟩ := mem_finSubsetsLe_iff.mp hs
    refine ⟨0, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, _⟩ := hf.1.2 x hx
    exact (ZFSet.notMem_empty y (Ordinal.toZFSet_zero ▸
      (ZFSet.pair_mem_prod.mp (hf.1.1 hy)).2)).elim
  | succ n ih =>
    intro s hs
    obtain ⟨hsM, hsub, f, hfM, hf⟩ := mem_finSubsetsLe_iff.mp hs
    by_cases hne : ∃ x, x ∈ s
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hsub hx)
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
      obtain ⟨g, hgM, hg⟩ := hM.isZFInjection_sdiff_singleton hsM hx hfM hf
      have hsx : s \ {(k : Ordinal.{u}).toZFSet} ∈ finSubsetsLe M Ordinal.omega0.toZFSet n :=
        mem_finSubsetsLe_iff.mpr
          ⟨hM.isRudimentaryClosed.sdiff_mem hsM
            (hM.isRudimentaryClosed.singleton_mem (hM.isRudimentaryClosed.natCast_toZFSet_mem k)),
           fun w hw ↦ hsub (ZFSet.mem_sdiff.mp hw).1, g, hgM, hg⟩
      obtain ⟨m, hm⟩ := ih _ hsx
      refine ⟨max m (k + 1), fun w hw ↦ ?_⟩
      by_cases hwk : w = (k : Ordinal.{u}).toZFSet
      · rw [hwk]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right m (k + 1))))
      · have hwm := hm (ZFSet.mem_sdiff.mpr ⟨hw, fun h ↦ hwk (ZFSet.mem_singleton.mp h)⟩)
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hwm
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (hβ.trans_le (Nat.cast_le.mpr (le_max_left m (k + 1))))
    · exact ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

/-- In any `M.IsZFCModel`, the set of finite subsets of an `M`-countable set is `M`-countable. -/
theorem IsZFCModel.isModelCountable_finSubsetsM {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A : ZFSet.{u}} (hA : M.IsModelCountable A) : M.IsModelCountable (finSubsetsM M A) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hfinωM : finSubsetsM M Ordinal.omega0.toZFSet ∈ M := hzf.finSubsetsM_mem hωM
  have hfinωCnt : M.IsModelCountable (finSubsetsM M Ordinal.omega0.toZFSet) := by
    let F := (powersetM M (powersetM M Ordinal.omega0.toZFSet)).sep fun p ↦
      ∃ m ∈ Ordinal.omega0.toZFSet, p = powersetM M m
    have hFM : F ∈ M := by
      have hdef : ModelDef M 1 (fun xs ↦
          ∃ m ∈ Ordinal.omega0.toZFSet, (xs 0).val = powersetM M m) :=
        ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨fun ⟨m, hm, hEq⟩ ↦ ⟨⟨m, htr.mem_of_mem hωM hm⟩, hm, hEq⟩,
                 fun ⟨m, hm, hEq⟩ ↦ ⟨m.val, hm, hEq⟩⟩) <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
            ((uDef_isPowersetM.toModelDef htr).relabel ![0, 1])
      exact hdef.sep_mem htr hzf.satisfiesComprehension
        (hzf.powersetM_mem (hzf.powersetM_mem hωM))
    have hFCnt : M.IsModelCountable F := by
      let map := (Ordinal.omega0.toZFSet.prod F).sep fun p ↦
        ∃ m, p = ZFSet.pair m (powersetM M m)
      have hmapM : map ∈ M := by
        have hdef : ModelDef M 1 (fun xs ↦ ∃ m, (xs 0).val = ZFSet.pair m (powersetM M m)) :=
          ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            constructor
            · rintro ⟨m, hp⟩
              have hmM : m ∈ M := pfa_pairL_mem htr (hp ▸ (xs 0).property)
              exact ⟨⟨m, hmM⟩, ⟨powersetM M m, hzf.powersetM_mem hmM⟩, rfl, hp⟩
            · rintro ⟨m, w, hw, hp⟩; exact ⟨m.val, hw ▸ hp⟩) <|
            ModelDef.ex <| ModelDef.ex <|
              ((uDef_isPowersetM.toModelDef htr).relabel ![1, 0]).and
              ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2])
        exact hdef.sep_mem htr hzf.satisfiesComprehension (hrud.prod_mem hωM hFM)
      have hmapSurj : ZFSet.IsFunc Ordinal.omega0.toZFSet F map ∧
          ∀ y ∈ F, ∃ m ∈ Ordinal.omega0.toZFSet, ZFSet.pair m y ∈ map := by
        refine ⟨⟨ZFSet.sep_subset, fun m hm ↦ ?_⟩, fun y hy ↦ ?_⟩
        · have hmM : m ∈ M := htr.mem_of_mem hωM hm
          have hpmF : powersetM M m ∈ F := ZFSet.mem_sep.mpr
            ⟨mem_powersetM_iff.mpr ⟨fun s hs ↦
              mem_powersetM_iff.mpr ⟨fun z hz ↦
                (ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive m hm
                  ((mem_powersetM_iff.mp hs).1 hz),
                (mem_powersetM_iff.mp hs).2⟩,
              hzf.powersetM_mem hmM⟩, m, hm, rfl⟩
          refine ⟨powersetM M m,
            ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hm, hpmF⟩, m, rfl⟩,
            fun y hy ↦ ?_⟩
          obtain ⟨_, m', hp⟩ := ZFSet.mem_sep.mp hy
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; rfl
        · obtain ⟨_, m, hm, rfl⟩ := ZFSet.mem_sep.mp hy
          exact ⟨m, hm, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hm, hy⟩, m, rfl⟩⟩
      rw [hM.isModelCountable_iff_modelCard_le_omega0 hFM]
      exact (hM.modelCard_le_of_surjection hωM hFM hmapM hmapSurj.1 hmapSurj.2).trans
        (hM.modelCard_toZFSet_le hωM)
    have hFmem : ∀ p ∈ F, M.IsModelCountable p := fun p hp ↦ by
      obtain ⟨_, m, hm, rfl⟩ := ZFSet.mem_sep.mp hp
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hm
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      exact hM.isModelCountable_powersetM_nat n
    have hsub : finSubsetsM M Ordinal.omega0.toZFSet ⊆ ZFSet.sUnion F := fun s hs ↦ by
      obtain ⟨hsM, hsubω, n, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp hs
      obtain ⟨m, hm⟩ := finSubsetsLe_omega_bounded hzf n s
        (mem_finSubsetsLe_iff.mpr ⟨hsM, hsubω, f, hfM, hf⟩)
      have hmω : (m : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m)
      have hpmF : powersetM M (m : Ordinal.{u}).toZFSet ∈ F := ZFSet.mem_sep.mpr
        ⟨mem_powersetM_iff.mpr ⟨fun t ht ↦
          mem_powersetM_iff.mpr ⟨fun z hz ↦
            (ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive _ hmω
              ((mem_powersetM_iff.mp ht).1 hz),
            (mem_powersetM_iff.mp ht).2⟩,
          hzf.powersetM_mem (hrud.natCast_toZFSet_mem m)⟩, _, hmω, rfl⟩
      exact ZFSet.mem_sUnion.mpr ⟨_, hpmF, mem_powersetM_iff.mpr ⟨hm, hsM⟩⟩
    rw [hM.isModelCountable_iff_modelCard_le_omega0 hfinωM]
    exact (hM.modelCard_le_of_subset hfinωM (hrud.sUnion_mem hFM) hsub).trans
      ((hM.isModelCountable_iff_modelCard_le_omega0 (hrud.sUnion_mem hFM)).mp
        (hM.pfa_countable_sUnion hFCnt hFmem))
  obtain ⟨hAM, e, heM, heInj⟩ := hA
  have hfinAM : finSubsetsM M A ∈ M := hzf.finSubsetsM_mem hAM
  let img := ((finSubsetsM M A).prod (finSubsetsM M Ordinal.omega0.toZFSet)).sep fun p ↦
    ∃ s t, p = ZFSet.pair s t ∧
      ∀ y ∈ Ordinal.omega0.toZFSet, y ∈ t ↔ ∃ x ∈ s, ZFSet.pair x y ∈ e
  have himgM : img ∈ M := by
    have hpme : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ e) :=
      ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨e, heM⟩
    have hdef : ModelDef M 1 (fun xs ↦
        ∃ s t, (xs 0).val = ZFSet.pair s t ∧
          ∀ y ∈ Ordinal.omega0.toZFSet, y ∈ t ↔ ∃ x ∈ s, ZFSet.pair x y ∈ e) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨s, t, hp, h⟩
          have hsM : s ∈ M := pfa_pairL_mem htr (hp ▸ (xs 0).property)
          have htM : t ∈ M := pfa_pairR_mem htr (hp ▸ (xs 0).property)
          refine ⟨⟨s, hsM⟩, ⟨t, htM⟩, hp, fun y hy ↦ (h y.val hy).trans ?_⟩
          exact ⟨fun ⟨x, hx, hxe⟩ ↦ ⟨⟨x, htr.mem_of_mem hsM hx⟩, hx, hxe⟩,
                 fun ⟨x, hx, hxe⟩ ↦ ⟨x.val, hx, hxe⟩⟩
        · rintro ⟨s, t, hp, h⟩
          refine ⟨s.val, t.val, hp, fun y hy ↦ (h ⟨y, htr.mem_of_mem hωM hy⟩ hy).trans ?_⟩
          exact ⟨fun ⟨x, hx, hxe⟩ ↦ ⟨x.val, hx, hxe⟩,
                 fun ⟨x, hx, hxe⟩ ↦ ⟨⟨x, htr.mem_of_mem s.property hx⟩, hx, hxe⟩⟩) <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
          ModelDef.all <| (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).imp <|
            (ModelDef.of_mem 0 1).iff <|
              ModelDef.ex ((ModelDef.of_mem 0 3).and (hpme.relabel ![0, 1]))
    exact hdef.sep_mem htr hzf.satisfiesComprehension (hrud.prod_mem hfinAM hfinωM)
  have himgInj :
      ZFSet.IsZFInjection (finSubsetsM M A) (finSubsetsM M Ordinal.omega0.toZFSet) img := by
    have hmemImg : ∀ s t, ZFSet.pair s t ∈ img ↔
        s ∈ finSubsetsM M A ∧ t ∈ finSubsetsM M Ordinal.omega0.toZFSet ∧
        ∀ y ∈ Ordinal.omega0.toZFSet, y ∈ t ↔ ∃ x ∈ s, ZFSet.pair x y ∈ e := by
      intro s t
      rw [ZFSet.mem_sep, ZFSet.pair_mem_prod, and_assoc]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun ⟨s', t', hp, h⟩ ↦ ?_, fun h ↦ ⟨s, t, rfl, h⟩⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; exact h
    refine ⟨⟨ZFSet.sep_subset, fun s hs ↦ ?_⟩, fun s₁ hs₁ s₂ hs₂ t h1 h2 ↦ ?_⟩
    · obtain ⟨hsM, hsA, n, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp hs
      let t := Ordinal.omega0.toZFSet.sep fun y ↦ ∃ x ∈ s, ZFSet.pair x y ∈ e
      have htM : t ∈ M := by
        have hpme : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ e) :=
          ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨e, heM⟩
        exact (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨fun ⟨x, hx, hxe⟩ ↦ ⟨⟨x, htr.mem_of_mem hsM hx⟩, hx, hxe⟩,
                 fun ⟨x, hx, hxe⟩ ↦ ⟨x.val, hx, hxe⟩⟩) <|
          ModelDef.ex ((ModelDef.of_mem_const 0 ⟨s, hsM⟩).and (hpme.relabel ![0, 1]))).sep_mem
          htr hzf.satisfiesComprehension hωM
      have htf : t ∈ finSubsetsM M Ordinal.omega0.toZFSet := by
        let g := (t.prod (n : Ordinal.{u}).toZFSet).sep fun p ↦
          ∃ y k, p = ZFSet.pair y k ∧ ∃ x ∈ s, ZFSet.pair x y ∈ e ∧ ZFSet.pair x k ∈ f
        have hnM : (n : Ordinal.{u}).toZFSet ∈ M := hrud.natCast_toZFSet_mem n
        have hgM : g ∈ M := by
          have hpme : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ e) :=
            ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨e, heM⟩
          have hpmf : ModelDef M 2 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ f) :=
            ((uDef_pairMem.toModelDef htr).relabel ![1, 2, 0]).fix ⟨f, hfM⟩
          exact (ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            constructor
            · rintro ⟨y, k, hp, x, hxs, hxe, hxf⟩
              exact ⟨⟨y, pfa_pairL_mem htr (hp ▸ (xs 0).property)⟩,
                ⟨k, pfa_pairR_mem htr (hp ▸ (xs 0).property)⟩, hp,
                ⟨x, htr.mem_of_mem hsM hxs⟩, hxs, hxe, hxf⟩
            · rintro ⟨y, k, hp, x, hxs, hxe, hxf⟩
              exact ⟨y.val, k.val, hp, x.val, hxs, hxe, hxf⟩) <|
            ModelDef.ex <| ModelDef.ex <|
              ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
              ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨s, hsM⟩).and <|
                (hpme.relabel ![0, 2]).and (hpmf.relabel ![0, 1])).sep_mem
            htr hzf.satisfiesComprehension (hrud.prod_mem htM hnM)
        have hgInj : ZFSet.IsZFInjection t (n : Ordinal.{u}).toZFSet g := by
          refine ⟨⟨ZFSet.sep_subset, fun y hy ↦ ?_⟩,
            fun y₁ hy₁ y₂ hy₂ k hk1 hk2 ↦ ?_⟩
          · obtain ⟨_, x, hxs, hxy⟩ := ZFSet.mem_sep.mp hy
            obtain ⟨k, hxk, hkuniq⟩ := hf.1.2 x hxs
            refine ⟨k, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
              ⟨hy, (ZFSet.pair_mem_prod.mp (hf.1.1 hxk)).2⟩, y, k, rfl, x, hxs, hxy, hxk⟩,
              fun k' hk' ↦ ?_⟩
            obtain ⟨_, y', k'', hp, x', hx's, hx'y, hx'k⟩ := ZFSet.mem_sep.mp hk'
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
            have hEqx : x' = x := heInj.2 x' (hsA hx's) x (hsA hxs) y hx'y hxy
            exact hkuniq k' (hEqx ▸ hx'k)
          · obtain ⟨_, _, _, hp₁, x₁, hx₁s, hx₁y, hx₁k⟩ := ZFSet.mem_sep.mp hk1
            obtain ⟨_, _, _, hp₂, x₂, hx₂s, hx₂y, hx₂k⟩ := ZFSet.mem_sep.mp hk2
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₁
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₂
            have hEqx : x₁ = x₂ := hf.2 x₁ hx₁s x₂ hx₂s k hx₁k hx₂k
            obtain ⟨_, _, huniq⟩ := heInj.1.2 x₁ (hsA hx₁s)
            exact (huniq y₁ hx₁y).trans (huniq y₂ (hEqx ▸ hx₂y)).symm
        exact mem_finSubsetsM_iff.mpr ⟨htM, ZFSet.sep_subset, n, g, hgM, hgInj⟩
      refine ⟨t, (hmemImg s t).mpr ⟨hs, htf, fun y hy ↦ by
        rw [ZFSet.mem_sep]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩⟩, fun t' ht' ↦ ?_⟩
      obtain ⟨_, ht'fin, ht'iff⟩ := (hmemImg s t').mp ht'
      have ht'sub : t' ⊆ Ordinal.omega0.toZFSet := (mem_finSubsetsM_iff.mp ht'fin).2.1
      refine ZFSet.ext fun y ↦ ?_
      constructor
      · intro hy; exact ZFSet.mem_sep.mpr ⟨ht'sub hy, (ht'iff y (ht'sub hy)).mp hy⟩
      · intro hy; exact (ht'iff y (ZFSet.mem_sep.mp hy).1).mpr (ZFSet.mem_sep.mp hy).2
    · obtain ⟨_, _, ht1⟩ := (hmemImg s₁ t).mp h1
      obtain ⟨_, _, ht2⟩ := (hmemImg s₂ t).mp h2
      have hs₁A : s₁ ⊆ A := (mem_finSubsetsM_iff.mp hs₁).2.1
      have hs₂A : s₂ ⊆ A := (mem_finSubsetsM_iff.mp hs₂).2.1
      refine ZFSet.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨y, hxy, _⟩ := heInj.1.2 x (hs₁A hx)
        have hyω : y ∈ Ordinal.omega0.toZFSet := (ZFSet.pair_mem_prod.mp (heInj.1.1 hxy)).2
        obtain ⟨x', hx', hx'y⟩ := (ht2 y hyω).mp ((ht1 y hyω).mpr ⟨x, hx, hxy⟩)
        exact heInj.2 x' (hs₂A hx') x (hs₁A hx) y hx'y hxy ▸ hx'
      · obtain ⟨y, hxy, _⟩ := heInj.1.2 x (hs₂A hx)
        have hyω : y ∈ Ordinal.omega0.toZFSet := (ZFSet.pair_mem_prod.mp (heInj.1.1 hxy)).2
        obtain ⟨x', hx', hx'y⟩ := (ht1 y hyω).mp ((ht2 y hyω).mpr ⟨x, hx, hxy⟩)
        exact heInj.2 x' (hs₁A hx') x (hs₂A hx) y hx'y hxy ▸ hx'
  rw [hM.isModelCountable_iff_modelCard_le_omega0 hfinAM]
  exact ((hM.modelCard_le_iff_exists_injection hfinAM hfinωM).mpr ⟨img, himgM, himgInj⟩).trans
    ((hM.isModelCountable_iff_modelCard_le_omega0 hfinωM).mp hfinωCnt)

theorem IsZFModel.modelDef_sdiff_singleton {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ModelDef M 3 (fun xs ↦ (xs 2).val = (xs 0).val \ {(xs 1).val}) :=
  ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsing : ({(xs 1).val} : ZFSet.{u}) = {(xs 1).val, (xs 1).val} :=
      ZFSet.ext fun z ↦ by simp
    refine ⟨fun h ↦
      ⟨⟨{(xs 1).val}, hM.isRudimentaryClosed.singleton_mem (xs 1).property⟩, hsing, h⟩,
      fun ⟨_, hu, hEq⟩ ↦ hEq.trans (congrArg _ (hu.trans hsing.symm))⟩) <|
    ModelDef.ex <|
      ((uDef_isUpair.toModelDef hM.isTransitiveClass).relabel ![2, 2, 0]).and
      ((uDef_isSdiff.toModelDef hM.isTransitiveClass).relabel ![1, 0, 3])

/-- Any internal finite subset `s ∈ finSubsetsM M H` whose elements lie in an ascending `ω`-chain
`A : ℕ → ZFSet` is contained in a single stage `A N`. -/
theorem IsZFModel.exists_stage_subset_of_finSubset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {H s : ZFSet.{u}} {A : ℕ → ZFSet.{u}} (hA : ∀ m n : ℕ, m ≤ n → A m ⊆ A n)
    (hs : s ∈ finSubsetsM M H) (hmem : ∀ x ∈ s, ∃ n : ℕ, x ∈ A n) :
    ∃ N : ℕ, s ⊆ A N := by
  obtain ⟨hsM, _, n, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp hs
  suffices ∀ k : ℕ, ∀ t ∈ M,
      (∃ g ∈ M, ZFSet.IsZFInjection t (k : Ordinal.{u}).toZFSet g) →
      (∀ x ∈ t, ∃ m : ℕ, x ∈ A m) → ∃ N : ℕ, t ⊆ A N from
    this n s hsM ⟨f, hfM, hf⟩ hmem
  intro k
  induction k with
  | zero =>
    intro t _ ⟨g, _, hg⟩ _
    refine ⟨0, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, _⟩ := hg.1.2 x hx
    exact (ZFSet.notMem_empty y (Ordinal.toZFSet_zero ▸
      (ZFSet.pair_mem_prod.mp (hg.1.1 hy)).2)).elim
  | succ k ih =>
    intro t htM ⟨g, hgM, hg⟩ htmem
    by_cases hne : ∃ x, x ∈ t
    · obtain ⟨x, hxt⟩ := hne
      obtain ⟨g', hg'M, hg'⟩ := hM.isZFInjection_sdiff_singleton htM hxt hgM hg
      have htxM : t \ {x} ∈ M := hM.isRudimentaryClosed.sdiff_mem htM
        (hM.isRudimentaryClosed.singleton_mem (hM.isTransitiveClass.mem_of_mem htM hxt))
      obtain ⟨N₁, hN₁⟩ := ih (t \ {x}) htxM ⟨g', hg'M, hg'⟩
        (fun z hz ↦ htmem z (ZFSet.mem_sdiff.mp hz).1)
      obtain ⟨N₂, hN₂⟩ := htmem x hxt
      refine ⟨max N₁ N₂, fun z hz ↦ ?_⟩
      by_cases hzx : z = x
      · exact hA N₂ (max N₁ N₂) (le_max_right N₁ N₂) (hzx ▸ hN₂)
      · exact hA N₁ (max N₁ N₂) (le_max_left N₁ N₂)
          (hN₁ (ZFSet.mem_sdiff.mpr ⟨hz, fun h ↦ hzx (ZFSet.mem_singleton.mp h)⟩))
    · refine ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

end FinSubsets

end ZFClass
