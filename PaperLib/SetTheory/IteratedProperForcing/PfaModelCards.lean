module

public import PaperLib.SetTheory.IteratedProperForcing.ModelRec

/-!
# Internal Cardinal Arithmetic, Well-Ordering, and Supercompact Inaccessibility

Internal cardinal theory (under standard Lean axioms) inside arbitrary transitive $\mathrm{ZF}$-
and $\mathrm{ZFC}$-model classes `M : ZFClass.{u}` (without assuming `M` contains all ambient
ordinals):

1. **Ordinal collapse, Hartogs numbers, and internal well-ordering**:
   `ZFClass.IsZFModel.pfa_ord_relIso_eps`,
   `ZFClass.IsZFModel.pfa_not_inj_of_card`,
   `ZFClass.IsZFModel.pfa_exists_card_bij`, `ZFClass.IsZFModel.pfa_hartogs`,
   `ZFClass.IsZFCModel.pfa_ord_bijection`.
2. **Internal cardinality `ZFClass.modelCard` and Cantor–Bernstein**:
   `ZFClass.modelCard`, `ZFClass.IsZFCModel.isInnerModelCardinal_modelCard`,
   `ZFClass.IsZFCModel.exists_bijection_modelCard`,
   `ZFClass.IsZFCModel.modelCard_toZFSet_of_isInnerModelCardinal`,
   `ZFClass.IsZFCModel.modelCard_le_iff_exists_injection`,
   `ZFClass.IsZFCModel.modelCard_eq_iff_hasModelEquinumerous`,
   `ZFClass.IsZFCModel.modelCard_le_of_subset`, `ZFClass.IsZFCModel.modelCard_le_of_surjection`,
   `ZFClass.IsZFCModel.isModelCountable_iff_modelCard_le_omega0`,
   `ZFClass.IsZFCModel.cantor_modelCard_lt_powersetM`.
3. **Infinite cardinals, successor specification, and Hessenberg pairing**:
   `ZFClass.IsZFModel.pfa_isSuccLim_card`,
   `ZFClass.IsZFModel.pfa_ordSucc_spec`, `ZFClass.IsZFModel.pfa_omegaOne_spec`,
   `ZFClass.IsZFModel.pfa_exists_inj_prod`.
-/

@[expose] public section

universe u

open scoped Cardinal
open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

/-! ### 1. Ordinal Collapse, Hartogs Number, and Internal Well-Ordering -/

section HartogsAndWellOrdering

/-- Every subset `Y ∈ M` of an ordinal `α.toZFSet` in a transitive $\mathrm{ZF}$-model `M` is
internally order-isomorphic to a unique ordinal `τ ≤ α` with `τ.toZFSet ∈ M`. -/
theorem IsZFModel.pfa_ord_relIso_eps {M : ZFClass.{u}} (hM : M.IsZFModel) {α : Ordinal.{u}}
    {Y : ZFSet.{u}} (hYM : Y ∈ M) (hY : Y ⊆ α.toZFSet) :
    ∃ τ ≤ α, τ.toZFSet ∈ M ∧ ∃ k ∈ M, ZFSet.IsZFOrdRelIso k τ.toZFSet Y (ZFSet.epsRel Y) := by
  let E := ZFSet.epsRel Y
  have hEM : E ∈ M := hM.epsRel_mem hYM
  have hwf : IsModelWellFounded M Y E :=
    isModelWellFounded_of_wellFounded M (ZFSet.wellFounded_epsRel Y)
  have hlt : ∀ x ∈ Y, ∀ y ∈ Y, ZFSet.pair x y ∈ E ↔ x.rank < y.rank := fun x hx y hy ↦ by
    rw [ZFSet.pair_mem_epsRel_iff, and_iff_right hx, and_iff_right hy,
      ← Ordinal.toZFSet_mem_toZFSet_iff,
      ((ZFSet.isOrdinal_toZFSet α).mem (hY hx)).toZFSet_rank_eq,
      ((ZFSet.isOrdinal_toZFSet α).mem (hY hy)).toZFSet_rank_eq]
  have htrans : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y,
      ZFSet.pair a b ∈ E → ZFSet.pair b c ∈ E → ZFSet.pair a c ∈ E := fun a ha b hb c hc h1 h2 ↦
    (hlt a ha c hc).mpr (((hlt a ha b hb).mp h1).trans ((hlt b hb c hc).mp h2))
  have htri : ∀ a ∈ Y, ∀ b ∈ Y, ZFSet.pair a b ∈ E ∨ a = b ∨ ZFSet.pair b a ∈ E :=
    fun a ha b hb ↦ by
    rcases lt_trichotomy a.rank b.rank with h1 | h2 | h3
    · exact .inl ((hlt a ha b hb).mpr h1)
    · refine .inr (.inl ?_)
      rw [← ((ZFSet.isOrdinal_toZFSet α).mem (hY ha)).toZFSet_rank_eq,
        ← ((ZFSet.isOrdinal_toZFSet α).mem (hY hb)).toZFSet_rank_eq, h2]
    · exact .inr (.inr ((hlt b hb a ha).mpr h3))
  obtain ⟨τ, hτM, k, hkM, hk⟩ := hM.pfa_ord_relIso hYM hEM hwf htrans htri
  have hle : ∀ β < τ, ∀ y, ZFSet.pair β.toZFSet y ∈ k → β ≤ y.rank := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβτ y hβy
      refine le_of_forall_lt fun γ hγβ ↦ ?_
      obtain ⟨z, hγz, _⟩ := hk.2.1.2 γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγβ.trans hβτ))
      have hzY := (ZFSet.pair_mem_prod.mp (hk.2.1.1 hγz)).2
      have hyY := (ZFSet.pair_mem_prod.mp (hk.2.1.1 hβy)).2
      have hzy : ZFSet.pair z y ∈ E := (hk.2.2.2 _
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγβ.trans hβτ)) _
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβτ) z hzY y hyY hγz hβy).mp
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ)
      exact (ih γ hγβ (hγβ.trans hβτ) z hγz).trans_lt ((hlt z hzY y hyY).mp hzy)
  refine ⟨τ, le_of_forall_lt fun β hβτ ↦ ?_, hτM, k, hkM, hk⟩
  obtain ⟨y, hβy, _⟩ := hk.2.1.2 β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβτ)
  exact (hle β hβτ y hβy).trans_lt
    (by simpa using ZFSet.rank_lt_of_mem (hY (ZFSet.pair_mem_prod.mp (hk.2.1.1 hβy)).2))

/-- Inside a transitive $\mathrm{ZF}$-model `M`, no `M`-cardinal `κ` injects into a smaller
ordinal `α < κ`. -/
theorem IsZFModel.pfa_not_inj_of_card {M : ZFClass.{u}}
    (hM : M.IsZFModel) {κ α : Ordinal.{u}} (hκ : M.IsInnerModelCardinal κ) (hα : α < κ) :
    ¬ ∃ f ∈ M, ZFSet.IsZFInjection κ.toZFSet α.toZFSet f := by
  rintro ⟨f, hfM, hf⟩
  let Y := ZFSet.pfaRn f
  have hYM : Y ∈ M := hM.zfRan_mem hfM
  have hYsub : Y ⊆ α.toZFSet := fun y hy ↦ by
    obtain ⟨x, hxy⟩ := ZFSet.pfa_mem_ran_i.mp hy
    exact (ZFSet.pair_mem_prod.mp (hf.1.1 hxy)).2
  obtain ⟨τ, hτα, hτM, k, hkM, hk⟩ := hM.pfa_ord_relIso_eps hYM hYsub
  have hfBij : ZFSet.IsZFBijection κ.toZFSet Y f :=
    ⟨⟨fun p hp ↦ by
        obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.pfa_mem_ran_i.mpr ⟨a, hp⟩⟩, hf.1.2⟩,
      hf.2, fun y hy ↦ by
        obtain ⟨a, hay⟩ := ZFSet.pfa_mem_ran_i.mp hy
        exact ⟨a, (ZFSet.pair_mem_prod.mp (hf.1.1 hay)).1, hay⟩⟩
  exact hκ.2 τ (hτα.trans_lt hα)
    ⟨ZFSet.pfaCmp τ.toZFSet κ.toZFSet k (ZFSet.pfaIv Y κ.toZFSet f),
      hM.pfaComp_mem hτM hκ.1 hkM (hM.pfaInv_mem hYM hκ.1 hfM),
      ZFSet.pfaCmp_isZFBij hk.isZFBijection (ZFSet.pfaIv_isZFBij hfBij)⟩

/-- Every ordinal `γ.toZFSet ∈ M` in a transitive $\mathrm{ZF}$-model `M` is equinumerous in `M`
with an `M`-cardinal `θ ≤ γ`. -/
theorem IsZFModel.pfa_exists_card_bij {M : ZFClass.{u}} (hM : M.IsZFModel)
    {γ : Ordinal.{u}} (hγ : γ.toZFSet ∈ M) :
    ∃ θ ≤ γ, M.IsInnerModelCardinal θ ∧ ∃ e ∈ M, ZFSet.IsZFBijection θ.toZFSet γ.toZFSet e := by
  let S : Set Ordinal.{u} :=
    {θ : Ordinal.{u} | ∃ e ∈ M, ZFSet.IsZFBijection θ.toZFSet γ.toZFSet e}
  have hγS : γ ∈ S := ⟨ZFSet.zfId γ.toZFSet, hM.pfaId_mem hγ, ZFSet.zfId_isZFBijection _⟩
  let θ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S ⟨γ, hγS⟩
  obtain ⟨e, heM, he⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S ⟨γ, hγS⟩
  have hθγ : θ ≤ γ := not_lt.mp fun h ↦ WellFounded.not_lt_min _ S hγS h
  have hθM : θ.toZFSet ∈ M :=
    hθγ.eq_or_lt.elim (fun h ↦ h ▸ hγ) (fun h ↦ hM.ord_mem_of_lt h hγ)
  refine ⟨θ, hθγ, ⟨hθM, fun η hηθ ⟨g, hgM, hg⟩ ↦ ?_⟩, e, heM, he⟩
  have hηM : η.toZFSet ∈ M := hM.ord_mem_of_lt hηθ hθM
  exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
    ⟨ZFSet.pfaCmp η.toZFSet γ.toZFSet g e, hM.pfaComp_mem hηM hγ hgM heM,
      ZFSet.pfaCmp_isZFBij hg he⟩ hηθ

/-- **Internal Hartogs Theorem** in any transitive $\mathrm{ZF}$-model `M`: for every `A ∈ M`,
there exists an `M`-cardinal `κ` (`κ.toZFSet ∈ M`) that does not inject into `A` in `M`, while
every ordinal `ξ < κ` does inject into `A` in `M`. -/
theorem IsZFModel.pfa_hartogs {M : ZFClass.{u}} (hM : M.IsZFModel) {A : ZFSet.{u}}
    (hA : A ∈ M) :
    ∃ κ : Ordinal.{u}, M.IsInnerModelCardinal κ ∧
      (∀ ξ < κ, ∃ f ∈ M, ZFSet.IsZFInjection ξ.toZFSet A f) ∧
      ¬ ∃ f ∈ M, ZFSet.IsZFInjection κ.toZFSet A f := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let PA := powersetM M A
  have hPAM : PA ∈ M := hM.powersetM_mem hA
  let PAA := powersetM M (A.prod A)
  have hPAAM : PAA ∈ M := hM.powersetM_mem (hrud.prod_mem hA hA)
  let W := (PA.prod PAA).sep fun p ↦
    ∃ S R ξ f : M, p = ZFSet.pair S.val R.val ∧ ZFSet.IsZFOrdRelIso f.val ξ.val S.val R.val
  have hWM : W ∈ M := (ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
    ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex
      (((uDef_isPair.toModelDef htr).relabel ![3, 2, 4]).and
        ((uDef_isOrdRelIso.toModelDef htr).relabel ![0, 1, 3, 2])))))).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hPAM hPAAM)
  have hdefP : ModelDef M 2 (fun xs ↦
      ∃ S R f : M, (xs 0).val = ZFSet.pair S.val R.val ∧
          ZFSet.IsZFOrdRelIso f.val (xs 1).val S.val R.val) :=
    ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex
        (((uDef_isPair.toModelDef htr).relabel ![2, 1, 3]).and
          ((uDef_isOrdRelIso.toModelDef htr).relabel ![0, 4, 2, 1]))))
  have huniq : ∀ p : M, p.val ∈ W → ∃! ξ : M,
      ∃ S R f : M, p.val = ZFSet.pair S.val R.val ∧
          ZFSet.IsZFOrdRelIso f.val ξ.val S.val R.val := by
    intro p hp
    obtain ⟨_, S, R, ξ, f, hpEq, hf⟩ := ZFSet.mem_sep.mp hp
    refine ⟨ξ, ⟨S, R, f, hpEq, hf⟩, fun ξ' ⟨S', R', f', hpEq', hf'⟩ ↦ ?_⟩
    obtain ⟨hS, hR⟩ := ZFSet.pair_injective (hpEq.symm.trans hpEq')
    rw [← hS, ← hR] at hf'
    exact Subtype.ext (hf'.unique hf).1
  obtain ⟨H, hHM, hH⟩ := hdefP.replacement hM.satisfiesReplacement hWM huniq
  have hHiff : ∀ z : ZFSet.{u}, z ∈ H ↔
      z ∈ M ∧ ∃ S ∈ M, S ⊆ A ∧ ∃ R ∈ M, R ⊆ A.prod A ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f z S R := by
    intro z; rw [hH]; constructor
    · rintro ⟨hzM, p, hpW, S, R, f, hpEq, hf⟩
      have hpProd := ZFSet.pair_mem_prod.mp (hpEq ▸ (ZFSet.mem_sep.mp hpW).1)
      exact ⟨hzM, S.val, S.property, (mem_powersetM_iff.mp hpProd.1).1,
        R.val, R.property, (mem_powersetM_iff.mp hpProd.2).1, f.val, f.property, hf⟩
    · rintro ⟨hzM, S, hSM, hSA, R, hRM, hRAA, f, hfM, hf⟩
      have hpM : ZFSet.pair S R ∈ M := hrud.pair_mem hSM hRM
      have hpW : ZFSet.pair S R ∈ W := ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨mem_powersetM_iff.mpr ⟨hSA, hSM⟩,
          mem_powersetM_iff.mpr ⟨hRAA, hRM⟩⟩, ⟨S, hSM⟩, ⟨R, hRM⟩, ⟨z, hzM⟩, ⟨f, hfM⟩, rfl, hf⟩
      exact ⟨hzM, ⟨_, hpM⟩, hpW, ⟨S, hSM⟩, ⟨R, hRM⟩, ⟨f, hfM⟩, rfl, hf⟩
  have hHmemOrd : ∀ z ∈ H, z.IsOrdinal := fun z hz ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, hf⟩ := (hHiff z).mp hz; exact hf.1
  have hHtr : H.IsTransitive := by
    intro z hz w hwz
    obtain ⟨hzM, S, hSM, hSA, R, hRM, hRAA, f, hfM, hf⟩ := (hHiff z).mp hz
    have hwM : w ∈ M := htr.mem_of_mem hzM hwz
    have hwSub : w ⊆ z := fun u hu ↦ hf.1.isTransitive w hwz hu
    let S' := ZFSet.zfImage f w
    have hS'M : S' ∈ M := hM.zfImage_mem hfM hwM
    have hS'sub : S' ⊆ S := fun v hv ↦ by
      obtain ⟨u, _, huv⟩ := ZFSet.mem_zfImage_iff.mp hv
      exact (ZFSet.pair_mem_prod.mp (hf.2.1.1 huv)).2
    let R' := R.sep (fun p ↦ p ∈ S'.prod S')
    have hR'M : R' ∈ M := (ModelDef.of_mem_const 0 ⟨_, hrud.prod_mem hS'M hS'M⟩).sep_mem
      htr hM.satisfiesComprehension hRM
    let f' := ZFSet.zfRestrict f w
    have hf'M : f' ∈ M := hM.zfRestrict_mem hfM hwM
    have hf' : ZFSet.IsZFOrdRelIso f' w S' R' := by
      refine ⟨hf.1.mem hwz, ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩, fun v hv ↦ ?_,
        fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
      · obtain ⟨hpf, u, hu, v, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hp
        exact ZFSet.pair_mem_prod.mpr ⟨hu, ZFSet.mem_zfImage_iff.mpr ⟨u, hu, hpf⟩⟩
      · obtain ⟨v, huv, huniq'⟩ := hf.2.1.2 u (hwSub hu)
        exact ⟨v, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨huv, hu⟩,
          fun v' hv' ↦ huniq' v' (ZFSet.pair_mem_zfRestrict_iff.mp hv').1⟩
      · obtain ⟨u, hu, huv⟩ := ZFSet.mem_zfImage_iff.mp hv
        exact ⟨u, hu, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨huv, hu⟩⟩
      · rw [ZFSet.mem_sep, ZFSet.pair_mem_prod, and_iff_left ⟨hv₁, hv₂⟩]
        exact hf.2.2.2 u₁ (hwSub hu₁) u₂ (hwSub hu₂) v₁ (hS'sub hv₁) v₂ (hS'sub hv₂)
          (ZFSet.pair_mem_zfRestrict_iff.mp h1).1 (ZFSet.pair_mem_zfRestrict_iff.mp h2).1
    exact (hHiff w).mpr ⟨hwM, S', hS'M, fun t ht ↦ hSA (hS'sub ht),
      R', hR'M, fun t ht ↦ hRAA (ZFSet.sep_subset ht), f', hf'M, hf'⟩
  have hHord : H.IsOrdinal :=
    ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr ⟨hHtr, fun z hz ↦ (hHmemOrd z hz).isTransitive⟩
  let κ := H.rank
  have hκEq : κ.toZFSet = H := hHord.toZFSet_rank_eq
  have hκM : κ.toZFSet ∈ M := hκEq.symm ▸ hHM
  have hltInj : ∀ ξ < κ, ∃ f ∈ M, ZFSet.IsZFInjection ξ.toZFSet A f := fun ξ hξ ↦ by
    have hξH : ξ.toZFSet ∈ H := hκEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ
    obtain ⟨_, S, _, hSA, _, _, _, f, hfM, hf⟩ := (hHiff _).mp hξH
    have hi := hf.isZFBijection.isZFInjection
    refine ⟨f, hfM, ⟨fun p hp ↦ ?_, hi.1.2⟩, hi.2⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hi.1.1 hp)
    exact ZFSet.pair_mem_prod.mpr ⟨hu, hSA hv⟩
  have hnoInj : ¬ ∃ f ∈ M, ZFSet.IsZFInjection κ.toZFSet A f := by
    rintro ⟨f, hfM, hf⟩
    let S := ZFSet.pfaRn f
    have hSM : S ∈ M := hM.zfRan_mem hfM
    have hSA : S ⊆ A := fun v hv ↦ by
      obtain ⟨u, huv⟩ := ZFSet.pfa_mem_ran_i.mp hv
      exact (ZFSet.pair_mem_prod.mp (hf.1.1 huv)).2
    let R := (S.prod S).sep fun p ↦
      ∃ u v x y : M, u.val ∈ κ.toZFSet ∧ v.val ∈ κ.toZFSet ∧ u.val ∈ v.val ∧
        ZFSet.pair u.val x.val ∈ f ∧ ZFSet.pair v.val y.val ∈ f ∧ p = ZFSet.pair x.val y.val
    have hRM : R ∈ M := (ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex
        ((ModelDef.of_mem_const 3 ⟨_, hκM⟩).and <| (ModelDef.of_mem_const 2 ⟨_, hκM⟩).and <|
          (ModelDef.of_mem 3 2).and <| (mDef_pairMem_const htr ⟨f, hfM⟩ 3 1).and <|
          (mDef_pairMem_const htr ⟨f, hfM⟩ 2 0).and <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 4])))))).sep_mem
      htr hM.satisfiesComprehension (hrud.prod_mem hSM hSM)
    have hfIso : ZFSet.IsZFOrdRelIso f κ.toZFSet S R := by
      refine ⟨ZFSet.isOrdinal_toZFSet κ, ⟨fun p hp ↦ ?_, hf.1.2⟩, fun v hv ↦ ?_,
        fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
      · obtain ⟨u, hu, v, _, rfl⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
        exact ZFSet.pair_mem_prod.mpr ⟨hu, ZFSet.pfa_mem_ran_i.mpr ⟨u, hp⟩⟩
      · obtain ⟨u, huv⟩ := ZFSet.pfa_mem_ran_i.mp hv
        exact ⟨u, (ZFSet.pair_mem_prod.mp (hf.1.1 huv)).1, huv⟩
      · simp only [R, ZFSet.mem_sep, ZFSet.pair_mem_prod]
        constructor
        · intro hu12
          exact ⟨⟨hv₁, hv₂⟩, ⟨u₁, htr.mem_of_mem hκM hu₁⟩, ⟨u₂, htr.mem_of_mem hκM hu₂⟩,
            ⟨v₁, htr.mem_of_mem hSM hv₁⟩, ⟨v₂, htr.mem_of_mem hSM hv₂⟩,
            hu₁, hu₂, hu12, h1, h2, rfl⟩
        · rintro ⟨_, u₁', u₂', v₁', v₂', hu₁', hu₂', hu12', h1', h2', hpEq⟩
          obtain ⟨e1, e2⟩ := ZFSet.pair_injective hpEq
          have eu1 : u₁ = u₁'.val := hf.2 u₁ hu₁ u₁'.val hu₁' v₁ h1 (e1 ▸ h1')
          have eu2 : u₂ = u₂'.val := hf.2 u₂ hu₂ u₂'.val hu₂' v₂ h2 (e2 ▸ h2')
          exact eu1.symm ▸ eu2.symm ▸ hu12'
    have hself : H ∈ H := (hHiff H).mpr ⟨hHM, S, hSM, hSA, R, hRM, fun p hp ↦ by
        obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hp)
        exact ZFSet.pair_mem_prod.mpr ⟨hSA hx, hSA hy⟩,
      f, hfM, hκEq ▸ hfIso⟩
    exact ZFSet.mem_irrefl H hself
  refine ⟨κ, ⟨hκM, fun β hβ ⟨e, heM, he⟩ ↦ ?_⟩, hltInj, hnoInj⟩
  obtain ⟨g, hgM, hg⟩ := hltInj β hβ
  have hβM : β.toZFSet ∈ M := hM.ord_mem_of_lt hβ hκM
  exact hnoInj ⟨ZFSet.pfaCmp κ.toZFSet A (ZFSet.pfaIv κ.toZFSet β.toZFSet e) g,
    hM.pfaComp_mem hκM hA (hM.pfaInv_mem hκM hβM heM) hgM,
    ZFSet.pfaCmp_isZFInj (ZFSet.pfaIv_isZFBij he).isZFInjection hg⟩

/-- **Internal Well-Ordering Theorem** in any transitive $\mathrm{ZFC}$-model `M`: every set
`A ∈ M` is equinumerous in `M` with an `M`-cardinal `α` (`α.toZFSet ∈ M`). -/
theorem IsZFCModel.pfa_ord_bijection {M : ZFClass.{u}} (hM : M.IsZFCModel) {A : ZFSet.{u}}
    (hA : A ∈ M) :
    ∃ α : Ordinal.{u}, M.IsInnerModelCardinal α ∧
      ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet A f := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  obtain ⟨κ, hκCard, _, hnoInj⟩ := hZF.pfa_hartogs hA
  let P := (powersetM M A).sep (fun T ↦ ∃ z, z ∈ T)
  have hPM : P ∈ M := (ModelDef.congr (fun xs ↦
    ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z, htr.mem_of_mem (xs 0).property hz⟩, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z.val, hz⟩⟩)
    (ModelDef.ex (ModelDef.of_mem 0 1))).sep_mem htr hZF.satisfiesComprehension
      (hZF.powersetM_mem hA)
  have h0notP : (∅ : ZFSet.{u}) ∉ P := fun h0 ↦
    let ⟨_, z, hz⟩ := ZFSet.mem_sep.mp h0; ZFSet.notMem_empty z hz
  obtain ⟨ch, hchM, hchF, hchMem⟩ := hM.satisfiesChoice P hPM h0notP
  let E := ZFSet.epsRel κ.toZFSet
  have hEM : E ∈ M := hZF.epsRel_mem hκCard.1
  have hwfV := ZFSet.wellFounded_epsRel κ.toZFSet
  let G : M → M → M → Prop := fun _ h y ↦
    ∃ r : M, r.val = A \ ZFSet.pfaRn h.val ∧
      ((r.val = ∅ ∧ y.val = A) ∨ (r.val ≠ ∅ ∧ ZFSet.pair r.val y.val ∈ ch))
  have hdefRem : ModelDef M 2 (fun xs ↦ (xs 1).val = A \ ZFSet.pfaRn (xs 0).val) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hZF.zfRan_mem (xs 0).property⟩, rfl, h⟩, fun ⟨_, hr, h⟩ ↦ hr ▸ h⟩) <|
      ModelDef.ex (((uDef_isRan.toModelDef htr).relabel ![1, 0]).and
        (((uDef_isSdiff.toModelDef htr).fix ⟨A, hA⟩).relabel ![0, 2]))
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by simp [G, Function.comp_apply, Subtype.ext_iff]) <|
      ModelDef.ex ((hdefRem.relabel ![2, 0]).and
        ((((uDef_isEmpty.toModelDef htr).relabel ![0]).and (ModelDef.of_const_eq 3 ⟨A, hA⟩)).or
          (((uDef_isEmpty.toModelDef htr).relabel ![0]).not.and
            (mDef_pairMem_const htr ⟨ch, hchM⟩ 0 3))))
  have htot : ∀ a : M, a.val ∈ κ.toZFSet → ∀ h : M, ZFSet.IsZFPartialFunc h.val →
      ZFSet.pfaDm h.val = ZFSet.predRel κ.toZFSet E a.val → ∃! y : M, G a h y := by
    intro _ _ h _ _
    let r := A \ ZFSet.pfaRn h.val
    have hrM : r ∈ M := hrud.sdiff_mem hA (hZF.zfRan_mem h.property)
    by_cases hr0 : r = ∅
    · refine ⟨⟨A, hA⟩, ⟨⟨r, hrM⟩, rfl, .inl ⟨hr0, rfl⟩⟩, fun y ⟨r', hr', hy⟩ ↦ ?_⟩
      have hr'0 : r'.val = ∅ := hr'.trans hr0
      rcases hy with ⟨_, hyA⟩ | ⟨hne, _⟩
      · exact Subtype.ext hyA
      · exact (hne hr'0).elim
    · have hrP : r ∈ P := by
        refine ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr
          ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1, hrM⟩, ?_⟩
        by_contra! hemp
        exact hr0 (ZFSet.ext fun z ↦
          ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩)
      obtain ⟨y, hry, hyu⟩ := hchF.2 r hrP
      have hyM : y ∈ M := htr.mem_of_mem hA (ZFSet.mem_sdiff.mp (hchMem r hrP y hry)).1
      refine ⟨⟨y, hyM⟩, ⟨⟨r, hrM⟩, rfl, .inr ⟨hr0, hry⟩⟩, fun y' ⟨r', hr', hy'⟩ ↦ ?_⟩
      rcases hy' with ⟨h0, _⟩ | ⟨_, hry'⟩
      · exact (hr0 (hr'.symm.trans h0)).elim
      · have hrEq : r'.val = r := hr'
        exact Subtype.ext (hyu y'.val (hrEq ▸ hry'))
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hZF.exists_wfRec hκCard.1 hEM (isModelWellFounded_of_wellFounded M hwfV) hdefG htot
  have hstep : ∀ β < κ,
      (A \ ZFSet.zfImage F β.toZFSet = ∅ ∧ ZFSet.zfApp F β.toZFSet = A) ∨
      (ZFSet.zfApp F β.toZFSet ∈ A ∧ ZFSet.zfApp F β.toZFSet ∉ ZFSet.zfImage F β.toZFSet) := by
    intro β hβ
    have hβM : β.toZFSet ∈ M := hZF.ord_mem_of_lt hβ hκCard.1
    have hβκ : β.toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
    have hpredEq : ZFSet.predRel κ.toZFSet E β.toZFSet = β.toZFSet := by
      ext z; rw [ZFSet.mem_predRel_iff, ZFSet.pair_mem_epsRel_iff]
      exact ⟨fun ⟨_, _, _, hz⟩ ↦ hz,
        fun hz ↦ ⟨(ZFSet.isOrdinal_toZFSet κ).isTransitive _ hβκ hz,
          (ZFSet.isOrdinal_toZFSet κ).isTransitive _ hβκ hz, hβκ, hz⟩⟩
    have hranEq : ZFSet.pfaRn (ZFSet.zfRestrict F (ZFSet.predRel κ.toZFSet E β.toZFSet)) =
        ZFSet.zfImage F β.toZFSet := by
      ext z; rw [ZFSet.pfa_mem_ran_i, ZFSet.mem_zfImage_iff, hpredEq]
      exact exists_congr fun a ↦ ZFSet.pair_mem_zfRestrict_iff.trans and_comm
    obtain ⟨r, hrEq, hcase⟩ := hFG ⟨β.toZFSet, hβM⟩ hβκ
    dsimp only at hrEq hcase
    rw [hranEq] at hrEq
    rcases hcase with ⟨hr0, hyA⟩ | ⟨hrne, hry⟩
    · exact .inl ⟨hrEq.symm.trans hr0, hyA⟩
    · have hrP : r.val ∈ P := by
        refine ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr
          ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp (hrEq ▸ hz)).1, r.property⟩, ?_⟩
        by_contra! hemp
        exact hrne (ZFSet.ext fun z ↦
          ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩)
      have hmem := ZFSet.mem_sdiff.mp (hrEq ▸ hchMem r.val hrP _ hry)
      exact .inr hmem
  have hexHit : ∃ β < κ, ZFSet.zfApp F β.toZFSet = A := by
    by_contra! hne
    refine hnoInj ⟨F, hFM, ZFSet.isFunc_iff_partialFunc.mpr ⟨hFpf, hFdom, fun b hb ↦ ?_⟩,
      fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_⟩
    · obtain ⟨a, hab⟩ := ZFSet.pfa_mem_ran_i.mp hb
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hab⟩)
      rw [← ZFSet.zfApp_eq_of_pair_mem hFpf hab]
      exact ((hstep β hβ).resolve_left fun h ↦ hne β hβ h.2).1
    · obtain ⟨β₁, hβ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
      obtain ⟨β₂, hβ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
      have hb1 := ZFSet.zfApp_eq_of_pair_mem hFpf h1
      have hb2 := ZFSet.zfApp_eq_of_pair_mem hFpf h2
      rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
      · exfalso
        have hnot := ((hstep β₂ hβ₂).resolve_left fun h ↦ hne β₂ hβ₂ h.2).2
        exact hnot (ZFSet.mem_zfImage_iff.mpr
          ⟨β₁.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt, hb2 ▸ h1⟩)
      · rfl
      · exfalso
        have hnot := ((hstep β₁ hβ₁).resolve_left fun h ↦ hne β₁ hβ₁ h.2).2
        exact hnot (ZFSet.mem_zfImage_iff.mpr
          ⟨β₂.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt, hb1 ▸ h2⟩)
  let S : Set Ordinal.{u} := {β : Ordinal.{u} | β < κ ∧ ZFSet.zfApp F β.toZFSet = A}
  let γ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hexHit
  obtain ⟨hγκ, hγA⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hexHit
  have hγM : γ.toZFSet ∈ M := hZF.ord_mem_of_lt hγκ hκCard.1
  have hltNe : ∀ β < γ, ZFSet.zfApp F β.toZFSet ≠ A := fun β hβ hEq ↦
    WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S ⟨hβ.trans hγκ, hEq⟩ hβ
  have hγDiff : A \ ZFSet.zfImage F γ.toZFSet = ∅ := by
    rcases hstep γ hγκ with ⟨h0, _⟩ | ⟨hAA, _⟩
    · exact h0
    · exact (ZFSet.mem_irrefl A (hγA ▸ hAA)).elim
  let g := ZFSet.zfRestrict F γ.toZFSet
  have hgM : g ∈ M := hZF.zfRestrict_mem hFM hγM
  have hgBij : ZFSet.IsZFBijection γ.toZFSet A g := by
    have hgpf : ZFSet.IsZFPartialFunc g :=
      ⟨fun p hp ↦ hFpf.1 p (ZFSet.mem_zfRestrict_iff.mp hp).1,
       fun a b₁ b₂ h1 h2 ↦ hFpf.2 a b₁ b₂ (ZFSet.pair_mem_zfRestrict_iff.mp h1).1
         (ZFSet.pair_mem_zfRestrict_iff.mp h2).1⟩
    have hgdom : ZFSet.pfaDm g = γ.toZFSet := by
      ext a; simp only [g, ZFSet.pfa_mem_dom_i, ZFSet.pair_mem_zfRestrict_iff]
      refine ⟨fun ⟨_, _, ha⟩ ↦ ha, fun ha ↦ ?_⟩
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      exact ⟨ZFSet.zfApp F β.toZFSet,
        ZFSet.pair_zfApp_mem (hFdom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβ.trans hγκ)), ha⟩
    refine ⟨ZFSet.isFunc_iff_partialFunc.mpr ⟨hgpf, hgdom, fun b hb ↦ ?_⟩,
      fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨a, hab⟩ := ZFSet.pfa_mem_ran_i.mp hb
      obtain ⟨habF, haγ⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hab
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haγ
      rw [← ZFSet.zfApp_eq_of_pair_mem hFpf habF]
      exact ((hstep β (hβ.trans hγκ)).resolve_left fun h ↦ hltNe β hβ h.2).1
    · obtain ⟨β₁, hβ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
      obtain ⟨β₂, hβ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
      have h1F := (ZFSet.pair_mem_zfRestrict_iff.mp h1).1
      have h2F := (ZFSet.pair_mem_zfRestrict_iff.mp h2).1
      have hb1 := ZFSet.zfApp_eq_of_pair_mem hFpf h1F
      have hb2 := ZFSet.zfApp_eq_of_pair_mem hFpf h2F
      rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
      · exfalso
        have hnot := ((hstep β₂ (hβ₂.trans hγκ)).resolve_left fun h ↦ hltNe β₂ hβ₂ h.2).2
        exact hnot (ZFSet.mem_zfImage_iff.mpr
          ⟨β₁.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt, hb2 ▸ h1F⟩)
      · rfl
      · exfalso
        have hnot := ((hstep β₁ (hβ₁.trans hγκ)).resolve_left fun h ↦ hltNe β₁ hβ₁ h.2).2
        exact hnot (ZFSet.mem_zfImage_iff.mpr
          ⟨β₂.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt, hb1 ▸ h2F⟩)
    · have hbImg : b ∈ ZFSet.zfImage F γ.toZFSet := by
        by_contra hnot
        exact ZFSet.notMem_empty b (hγDiff ▸ ZFSet.mem_sdiff.mpr ⟨hb, hnot⟩)
      obtain ⟨a, haγ, habF⟩ := ZFSet.mem_zfImage_iff.mp hbImg
      exact ⟨a, haγ, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨habF, haγ⟩⟩
  obtain ⟨θ, _, hθCard, e, heM, he⟩ := hZF.pfa_exists_card_bij hγM
  exact ⟨θ, hθCard, ZFSet.pfaCmp θ.toZFSet A e g, hZF.pfaComp_mem hθCard.1 hA heM hgM,
    ZFSet.pfaCmp_isZFBij he hgBij⟩

end HartogsAndWellOrdering

/-! ### 2. Internal Cardinality `modelCard`, Cantor–Bernstein, and Cantor's Theorem -/

section ModelCard

/-- Internal cardinality `(|x|)^M` of a set `x` inside a transitive class `M`: the unique
`M`-cardinal equinumerous with `x` in `M` (defaulting to `0` if none exists). -/
noncomputable def modelCard (M : ZFClass.{u}) (x : ZFSet.{u}) : Ordinal.{u} := by
  classical
  exact if ∃ α : Ordinal.{u}, M.IsInnerModelCardinal α ∧
      ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet x f then
    sInf {α : Ordinal.{u} | M.IsInnerModelCardinal α ∧ ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet x f}
  else 0

theorem IsZFCModel.modelCard_spec {M : ZFClass.{u}} (hM : M.IsZFCModel) {x : ZFSet.{u}}
    (hx : x ∈ M) :
    M.IsInnerModelCardinal (M.modelCard x) ∧
      ∃ f ∈ M, ZFSet.IsZFBijection (M.modelCard x).toZFSet x f := by
  have hex := hM.pfa_ord_bijection hx
  have hEq : M.modelCard x = sInf {α : Ordinal.{u} | M.IsInnerModelCardinal α ∧
      ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet x f} := by
    simp only [modelCard, hex, ↓reduceIte]
  rw [hEq]
  exact csInf_mem (s := {α : Ordinal.{u} | M.IsInnerModelCardinal α ∧
      ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet x f}) hex

theorem IsZFCModel.isInnerModelCardinal_modelCard {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x : ZFSet.{u}} (hx : x ∈ M) : M.IsInnerModelCardinal (M.modelCard x) :=
  (hM.modelCard_spec hx).1

theorem IsZFCModel.exists_bijection_modelCard {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x : ZFSet.{u}} (hx : x ∈ M) :
    ∃ f ∈ M, ZFSet.IsZFBijection (M.modelCard x).toZFSet x f :=
  (hM.modelCard_spec hx).2

theorem IsZFCModel.modelCard_eq_of_bijection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x : ZFSet.{u}} (hx : x ∈ M) {α : Ordinal.{u}} (hα : M.IsInnerModelCardinal α)
    {f : ZFSet.{u}} (hfM : f ∈ M) (hf : ZFSet.IsZFBijection α.toZFSet x f) :
    M.modelCard x = α := by
  obtain ⟨hθ, g, hgM, hg⟩ := hM.modelCard_spec hx
  rcases lt_trichotomy (M.modelCard x) α with hlt | hEq | hgt
  · exfalso
    exact hα.2 (M.modelCard x) hlt
      ⟨ZFSet.pfaCmp (M.modelCard x).toZFSet α.toZFSet g (ZFSet.pfaIv x α.toZFSet f),
        hM.isZFModel.pfaComp_mem hθ.1 hα.1 hgM (hM.isZFModel.pfaInv_mem hx hα.1 hfM),
        ZFSet.pfaCmp_isZFBij hg (ZFSet.pfaIv_isZFBij hf)⟩
  · exact hEq
  · exfalso
    exact hθ.2 α hgt
      ⟨ZFSet.pfaCmp α.toZFSet (M.modelCard x).toZFSet f
          (ZFSet.pfaIv x (M.modelCard x).toZFSet g),
        hM.isZFModel.pfaComp_mem hα.1 hθ.1 hfM (hM.isZFModel.pfaInv_mem hx hθ.1 hgM),
        ZFSet.pfaCmp_isZFBij hf (ZFSet.pfaIv_isZFBij hg)⟩

theorem IsZFCModel.modelCard_toZFSet_of_isInnerModelCardinal {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {α : Ordinal.{u}} (hα : M.IsInnerModelCardinal α) : M.modelCard α.toZFSet = α :=
  hM.modelCard_eq_of_bijection hα.1 hα (hM.isZFModel.pfaId_mem hα.1) (ZFSet.zfId_isZFBijection _)

@[simp]
theorem IsZFCModel.modelCard_empty {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    M.modelCard ∅ = 0 := by
  have h0 : M.IsInnerModelCardinal 0 :=
    ⟨Ordinal.toZFSet_zero.symm ▸ hM.isZFModel.isRudimentaryClosed.empty_mem,
      fun β hβ ↦ (not_lt_of_ge (zero_le (a := β)) hβ).elim⟩
  simpa [Ordinal.toZFSet_zero] using hM.modelCard_toZFSet_of_isInnerModelCardinal h0

theorem IsZFCModel.modelCard_toZFSet_le {M : ZFClass.{u}} (hM : M.IsZFCModel) {γ : Ordinal.{u}}
    (hγ : γ.toZFSet ∈ M) : M.modelCard γ.toZFSet ≤ γ := by
  obtain ⟨θ, hθγ, hθCard, e, heM, he⟩ := hM.isZFModel.pfa_exists_card_bij hγ
  rwa [hM.modelCard_eq_of_bijection hγ hθCard heM he]

/-- **Internal Cardinal Comparison (Cantor–Bernstein)** in any transitive $\mathrm{ZFC}$-model `M`:
`M.modelCard x ≤ M.modelCard y` iff `M` contains an injection from `x` into `y`. -/
theorem IsZFCModel.modelCard_le_iff_exists_injection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    M.modelCard x ≤ M.modelCard y ↔ ∃ f ∈ M, ZFSet.IsZFInjection x y f := by
  obtain ⟨hα, ex, hexM, hex⟩ := hM.modelCard_spec hx
  obtain ⟨hβ, ey, heyM, hey⟩ := hM.modelCard_spec hy
  constructor
  · intro hle
    have hinc : ZFSet.IsZFInjection (M.modelCard x).toZFSet (M.modelCard y).toZFSet
        (ZFSet.zfId (M.modelCard x).toZFSet) := by
      have hid := (ZFSet.zfId_isZFBijection (M.modelCard x).toZFSet).isZFInjection
      refine ⟨⟨fun p hp ↦ ?_, hid.1.2⟩, hid.2⟩
      obtain ⟨a, ha, rfl⟩ := ZFSet.mem_zfId_iff.mp hp
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      exact ZFSet.pair_mem_prod.mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le hle)⟩
    have hf1 := ZFSet.pfaCmp_isZFInj (ZFSet.pfaIv_isZFBij hex).isZFInjection hinc
    have hf2 := ZFSet.pfaCmp_isZFInj hf1 hey.isZFInjection
    refine ⟨ZFSet.pfaCmp x y (ZFSet.pfaCmp x (M.modelCard y).toZFSet
        (ZFSet.pfaIv x (M.modelCard x).toZFSet ex) (ZFSet.zfId (M.modelCard x).toZFSet)) ey,
      hM.isZFModel.pfaComp_mem hx hy
        (hM.isZFModel.pfaComp_mem hx hβ.1 (hM.isZFModel.pfaInv_mem hx hα.1 hexM)
          (hM.isZFModel.pfaId_mem hα.1)) heyM, hf2⟩
  · rintro ⟨f, hfM, hf⟩
    by_contra! hlt
    have hg1 := ZFSet.pfaCmp_isZFInj hex.isZFInjection hf
    have hg2 := ZFSet.pfaCmp_isZFInj hg1 (ZFSet.pfaIv_isZFBij hey).isZFInjection
    exact hM.isZFModel.pfa_not_inj_of_card hα hlt
      ⟨_, hM.isZFModel.pfaComp_mem hα.1 hβ.1 (hM.isZFModel.pfaComp_mem hα.1 hy hexM hfM)
        (hM.isZFModel.pfaInv_mem hy hβ.1 heyM), hg2⟩

/-- Two sets in a transitive $\mathrm{ZFC}$-model `M` have the same `modelCard` iff they are
equinumerous in `M`. -/
theorem IsZFCModel.modelCard_eq_iff_hasModelEquinumerous {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    M.modelCard x = M.modelCard y ↔ M.HasModelEquinumerous x y := by
  obtain ⟨hα, ex, hexM, hex⟩ := hM.modelCard_spec hx
  obtain ⟨hβ, ey, heyM, hey⟩ := hM.modelCard_spec hy
  constructor
  · intro hEq
    have hey' : ZFSet.IsZFBijection (M.modelCard x).toZFSet y ey := hEq ▸ hey
    refine ⟨hx, hy, ZFSet.pfaCmp x y (ZFSet.pfaIv x (M.modelCard x).toZFSet ex) ey,
      hM.isZFModel.pfaComp_mem hx hy (hM.isZFModel.pfaInv_mem hx hα.1 hexM) heyM,
      ZFSet.pfaCmp_isZFBij (ZFSet.pfaIv_isZFBij hex) hey'⟩
  · rintro ⟨_, _, f, hfM, hf⟩
    exact hM.modelCard_eq_of_bijection hy hα (hM.isZFModel.pfaComp_mem hα.1 hy hexM hfM)
      (ZFSet.pfaCmp_isZFBij hex hf) |>.symm

theorem IsZFCModel.modelCard_le_of_subset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ⊆ y) :
    M.modelCard x ≤ M.modelCard y := by
  rw [hM.modelCard_le_iff_exists_injection hx hy]
  refine ⟨ZFSet.zfId x, hM.isZFModel.pfaId_mem hx, ⟨fun p hp ↦ ?_,
    (ZFSet.zfId_isZFBijection x).1.2⟩, (ZFSet.zfId_isZFBijection x).2.1⟩
  obtain ⟨a, ha, rfl⟩ := ZFSet.mem_zfId_iff.mp hp
  exact ZFSet.pair_mem_prod.mpr ⟨ha, hxy ha⟩

/-- If `f ∈ M` is a surjection from `x` onto `y`, then `M.modelCard y ≤ M.modelCard x`. -/
theorem IsZFCModel.modelCard_le_of_surjection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x y f : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (hfM : f ∈ M)
    (hf : ZFSet.IsFunc x y f) (hsurj : ∀ b ∈ y, ∃ a ∈ x, ZFSet.pair a b ∈ f) :
    M.modelCard y ≤ M.modelCard x := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  rw [hM.modelCard_le_iff_exists_injection hy hx]
  let fib : ZFSet.{u} → ZFSet.{u} := fun b ↦ x.sep (fun a ↦ ZFSet.pair a b ∈ f)
  have hfibM : ∀ b : M, fib b.val ∈ M := fun b ↦
    ((mDef_pairMem_const htr ⟨f, hfM⟩ 1 0).fix b).sep_mem htr hZF.satisfiesComprehension hx
  have hdefF : ModelDef M 2 (fun xs ↦ ∀ a : M, a.val ∈ (xs 1).val ↔
      a.val ∈ x ∧ ZFSet.pair a.val (xs 0).val ∈ f) :=
    ModelDef.congr (fun xs ↦ by simp) <|
      ModelDef.all ((ModelDef.of_mem 0 2).iff
        ((ModelDef.of_mem_const 0 ⟨x, hx⟩).and (mDef_pairMem_const htr ⟨f, hfM⟩ 0 1)))
  have hfibEq : ∀ b s : M,
      (∀ a : M, a.val ∈ s.val ↔ a.val ∈ x ∧ ZFSet.pair a.val b.val ∈ f) ↔ s.val = fib b.val :=
          fun b s ↦
    ⟨fun h ↦ ZFSet.ext fun a ↦ by
        rw [ZFSet.mem_sep]
        exact ⟨fun ha ↦ (h ⟨a, htr.mem_of_mem s.property ha⟩).mp ha,
          fun ha ↦ (h ⟨a, htr.mem_of_mem hx ha.1⟩).mpr ha⟩,
     fun h a ↦ by simp [h, fib]⟩
  obtain ⟨F, hFM, hF⟩ := hdefF.replacement hZF.satisfiesReplacement hy fun b _ ↦
    ⟨⟨_, hfibM b⟩, (hfibEq b _).mpr rfl, fun s hs ↦ Subtype.ext ((hfibEq b s).mp hs)⟩
  have h0notF : (∅ : ZFSet.{u}) ∉ F := fun h0 ↦ by
    obtain ⟨_, b, hb, hEq⟩ := (hF ∅).mp h0
    have h0Eq : (∅ : ZFSet.{u}) = fib b.val := (hfibEq b ⟨∅, hrud.empty_mem⟩).mp hEq
    obtain ⟨a, ha, hab⟩ := hsurj b.val hb
    exact ZFSet.notMem_empty a (h0Eq.symm ▸ ZFSet.mem_sep.mpr ⟨ha, hab⟩)
  obtain ⟨ch, hchM, hchF, hchMem⟩ := hM.satisfiesChoice F hFM h0notF
  let g := (y.prod x).sep fun p ↦
    ∃ b a s : M, b.val ∈ y ∧ (∀ u : M, u.val ∈ s.val ↔ u.val ∈ x ∧ ZFSet.pair u.val b.val ∈ f) ∧
      ZFSet.pair s.val a.val ∈ ch ∧ p = ZFSet.pair b.val a.val
  have hgM : g ∈ M := (ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
    ModelDef.ex (ModelDef.ex (ModelDef.ex
      ((ModelDef.of_mem_const 2 ⟨y, hy⟩).and <| (hdefF.relabel ![2, 0]).and <|
        (mDef_pairMem_const htr ⟨ch, hchM⟩ 0 1).and <|
        ((uDef_isPair.toModelDef htr).relabel ![2, 1, 3]))))).sep_mem
    htr hZF.satisfiesComprehension (hrud.prod_mem hy hx)
  refine ⟨g, hgM, ⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun b hb ↦ ?_⟩,
    fun b₁ _ b₂ _ a h1 h2 ↦ ?_⟩
  · have hbM : b ∈ M := htr.mem_of_mem hy hb
    have hsF : fib b ∈ F := (hF _).mpr ⟨hfibM ⟨b, hbM⟩, ⟨b, hbM⟩, hb, (hfibEq ⟨b, hbM⟩ _).mpr rfl⟩
    obtain ⟨a, hsa, hauniq⟩ := hchF.2 (fib b) hsF
    have ⟨hax, hab⟩ := ZFSet.mem_sep.mp (hchMem _ hsF _ hsa)
    refine ⟨a, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hb, hax⟩,
      ⟨b, hbM⟩, ⟨a, htr.mem_of_mem hx hax⟩, ⟨fib b, hfibM ⟨b, hbM⟩⟩,
      hb, (hfibEq ⟨b, hbM⟩ _).mpr rfl, hsa, rfl⟩, fun a' ha' ↦ ?_⟩
    obtain ⟨_, b', a'', s', _, hs', hsa', hpEq⟩ := ZFSet.mem_sep.mp ha'
    obtain ⟨hbEq, haEq⟩ := ZFSet.pair_injective hpEq
    have hsEq : s'.val = fib b := ((hfibEq b' s').mp hs').trans (hbEq ▸ rfl)
    exact haEq.trans (hauniq a''.val (hsEq ▸ hsa'))
  · obtain ⟨_, b₁', a₁', s₁', hb₁', hs₁', hsa₁', hp1⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, b₂', a₂', s₂', hb₂', hs₂', hsa₂', hp2⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨eb1, ea1⟩ := ZFSet.pair_injective hp1
    obtain ⟨eb2, ea2⟩ := ZFSet.pair_injective hp2
    have hs1F : s₁'.val ∈ F := (hF _).mpr ⟨s₁'.property, b₁', hb₁', hs₁'⟩
    have hs2F : s₂'.val ∈ F := (hF _).mpr ⟨s₂'.property, b₂', hb₂', hs₂'⟩
    have h1f := ((hs₁' a₁').mp (hchMem _ hs1F _ hsa₁')).2
    have h2f := ((hs₂' a₂').mp (hchMem _ hs2F _ hsa₂')).2
    have h1a := ((hs₁' a₁').mp (hchMem _ hs1F _ hsa₁')).1
    have hEq := (hf.2 a₁'.val h1a).unique h1f ((ea1.symm.trans ea2) ▸ h2f)
    exact eb1.trans (hEq.trans eb2.symm)

theorem IsZFCModel.modelCard_zfImage_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {f A : ZFSet.{u}} (hfM : f ∈ M) (hAM : A ∈ M) (hpf : ZFSet.IsZFPartialFunc f) :
    M.modelCard (ZFSet.zfImage f A) ≤ M.modelCard A := by
  let hZF := hM.isZFModel
  let D := A.sep (fun a ↦ a ∈ ZFSet.pfaDm f)
  have hDM : D ∈ M := (ModelDef.of_mem_const 0 ⟨_, hZF.zfDom_mem hfM⟩).sep_mem
    hZF.isTransitiveClass hZF.satisfiesComprehension hAM
  let g := ZFSet.zfRestrict f D
  have hgM : g ∈ M := hZF.zfRestrict_mem hfM hDM
  have hgF : ZFSet.IsFunc D (ZFSet.zfImage f A) g := by
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨hpf', a, haD, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hp
      exact ZFSet.pair_mem_prod.mpr
        ⟨haD, ZFSet.mem_zfImage_iff.mpr ⟨a, (ZFSet.mem_sep.mp haD).1, hpf'⟩⟩
    · obtain ⟨_, haDom⟩ := ZFSet.mem_sep.mp ha
      obtain ⟨b, hab⟩ := ZFSet.pfa_mem_dom_i.mp haDom
      exact ⟨b, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hab, ha⟩,
        fun b' hb' ↦ hpf.2 a b' b (ZFSet.pair_mem_zfRestrict_iff.mp hb').1 hab⟩
  have hsurj : ∀ b ∈ ZFSet.zfImage f A, ∃ a ∈ D, ZFSet.pair a b ∈ g := fun b hb ↦ by
    obtain ⟨a, haA, hab⟩ := ZFSet.mem_zfImage_iff.mp hb
    have haD : a ∈ D := ZFSet.mem_sep.mpr ⟨haA, ZFSet.pfa_mem_dom_i.mpr ⟨b, hab⟩⟩
    exact ⟨a, haD, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hab, haD⟩⟩
  exact (hM.modelCard_le_of_surjection hDM (hZF.zfImage_mem hfM hAM) hgM hgF hsurj).trans
    (hM.modelCard_le_of_subset hDM hAM ZFSet.sep_subset)

theorem IsZFCModel.isInnerModelCardinal_omega0 {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    M.IsInnerModelCardinal Ordinal.omega0 :=
  Cardinal.ord_aleph0 ▸
    isInnerModelCardinal_ord ℵ₀ (Cardinal.ord_aleph0.symm ▸ hM.isZFModel.pfa_omega0_mem)

theorem IsZFCModel.isModelCountable_iff_modelCard_le_omega0 {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x : ZFSet.{u}} (hx : x ∈ M) :
    M.IsModelCountable x ↔ M.modelCard x ≤ Ordinal.omega0 := by
  rw [isModelCountable_iff, and_iff_right hx,
    ← hM.modelCard_le_iff_exists_injection hx hM.isZFModel.pfa_omega0_mem,
    hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0]

/-- **Internal Cantor's Theorem**: in any transitive $\mathrm{ZFC}$-model `M`,
`M.modelCard x < M.modelCard (powersetM M x)` for every `x ∈ M`. -/
theorem IsZFCModel.cantor_modelCard_lt_powersetM {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x : ZFSet.{u}} (hx : x ∈ M) : M.modelCard x < M.modelCard (powersetM M x) := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  have hpxM : powersetM M x ∈ M := hZF.powersetM_mem hx
  by_contra! hle
  obtain ⟨g, hgM, hg⟩ := (hM.modelCard_le_iff_exists_injection hpxM hx).mp hle
  let D := x.sep fun a ↦ ∃ s : M, ZFSet.pair s.val a ∈ g ∧ a ∉ s.val
  have hDM : D ∈ M := (ModelDef.congr (fun xs ↦ by simp) <|
    ModelDef.ex ((mDef_pairMem_const htr ⟨g, hgM⟩ 0 1).and (ModelDef.of_mem 1 0).not)).sep_mem
    htr hZF.satisfiesComprehension hx
  have hDpx : D ∈ powersetM M x := mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hDM⟩
  obtain ⟨a, hDa, _⟩ := hg.1.2 D hDpx
  have hax : a ∈ x := (ZFSet.pair_mem_prod.mp (hg.1.1 hDa)).2
  by_cases haD : a ∈ D
  · obtain ⟨_, s, hsa, hanots⟩ := ZFSet.mem_sep.mp haD
    have hspx : s.val ∈ powersetM M x := (ZFSet.pair_mem_prod.mp (hg.1.1 hsa)).1
    exact hanots (hg.2 s.val hspx D hDpx a hsa hDa ▸ haD)
  · exact haD (ZFSet.mem_sep.mpr ⟨hax, ⟨D, hDM⟩, hDa, haD⟩)

end ModelCard

/-! ### 3. Infinite Cardinals, Successor Specification, and Hessenberg Pairing -/

section InfiniteCardinals

/-- Every infinite `M`-cardinal is a limit ordinal. -/
theorem IsZFModel.pfa_isSuccLim_card {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ) :
    Order.IsSuccLimit κ := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hne0 : κ ≠ 0 := ne_of_gt (Ordinal.omega0_pos.trans_le hω)
  refine ⟨fun hmin ↦ hne0 (le_antisymm (hmin (zero_le (a := κ))) (zero_le (a := κ))),
    fun α hα ↦ ?_⟩
  have hακ : α < κ := hα.lt
  have hκEq : κ = α + 1 := (Order.covBy_iff_add_one_eq.mp hα).symm
  have hωα : Ordinal.omega0 ≤ α := by
    by_contra! hlt
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
    have hlt' : ((n : Ordinal.{u}) + 1) < Ordinal.omega0 := by
      simpa [Nat.cast_add, Nat.cast_one] using Ordinal.natCast_lt_omega0 (n + 1)
    exact not_lt_of_ge hω (hκEq.symm ▸ hlt')
  have hαM : α.toZFSet ∈ M := hM.ord_mem_of_lt hακ hκ.1
  have hωM : Ordinal.omega0.toZFSet ∈ M := hM.pfa_omega0_mem
  let f := (α.toZFSet.prod κ.toZFSet).sep fun p ↦
    ∃ a b : M, p = ZFSet.pair a.val b.val ∧
      ((a.val = ∅ ∧ b.val = α.toZFSet) ∨
       (a.val ∈ Ordinal.omega0.toZFSet ∧ a.val ≠ ∅ ∧ a.val = insert b.val b.val) ∨
       (a.val ∉ Ordinal.omega0.toZFSet ∧ b.val = a.val))
  have hfM : f ∈ M := (ModelDef.congr (fun xs ↦ by simp [Function.comp_apply, Subtype.ext_iff]) <|
    ModelDef.ex (ModelDef.ex
      (((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        (((ModelDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩).and
          (ModelDef.of_const_eq 0 ⟨α.toZFSet, hαM⟩)).or <|
        (((ModelDef.of_mem_const 1 ⟨_, hωM⟩).and
          ((ModelDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩).not.and
            ((uDef_isInsert.toModelDef htr).relabel ![0, 0, 1]))).or <|
        ((ModelDef.of_mem_const 1 ⟨_, hωM⟩).not.and (ModelDef.of_eq 0 1))))))).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hαM hκ.1)
  have hpairF : ∀ a b, ZFSet.pair a b ∈ f ↔
      a ∈ α.toZFSet ∧ b ∈ κ.toZFSet ∧
        ((a = ∅ ∧ b = α.toZFSet) ∨
         (a ∈ Ordinal.omega0.toZFSet ∧ a ≠ ∅ ∧ a = insert b b) ∨
         (a ∉ Ordinal.omega0.toZFSet ∧ b = a)) := fun a b ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨ha, hb⟩, a', b', hp, hc⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
      exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩
      exact ⟨⟨ha, hb⟩, ⟨a, htr.mem_of_mem hαM ha⟩, ⟨b, htr.mem_of_mem hκ.1 hb⟩, rfl, hc⟩
  have hbij : ZFSet.IsZFBijection α.toZFSet κ.toZFSet f := by
    refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      by_cases h0 : ξ = 0
      · subst h0
        refine ⟨α.toZFSet, (hpairF _ _).mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ,
          .inl ⟨Ordinal.toZFSet_zero, rfl⟩⟩, fun b hb ↦ ?_⟩
        rcases ((hpairF _ _).mp hb).2.2 with ⟨_, rfl⟩ | ⟨_, hne, _⟩ | ⟨hno, _⟩
        · rfl
        · exact (hne Ordinal.toZFSet_zero).elim
        · exact (hno (Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)).elim
      · by_cases hltω : ξ < Ordinal.omega0
        · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hltω
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using h0)
          have hins : (((m + 1 : ℕ) : Ordinal.{u})).toZFSet =
              insert ((m : Ordinal.{u}).toZFSet) ((m : Ordinal.{u}).toZFSet) := by
            rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
          have hmκ : (m : Ordinal.{u}) < κ := (Ordinal.natCast_lt_omega0 m).trans_le hω
          have hne : (((m + 1 : ℕ) : Ordinal.{u})).toZFSet ≠ ∅ := fun he ↦
            ZFSet.notMem_empty (m : Ordinal.{u}).toZFSet
              (he ▸ hins ▸ ZFSet.mem_insert_iff.mpr (.inl rfl))
          refine ⟨(m : Ordinal.{u}).toZFSet, (hpairF _ _).mpr
            ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr hmκ,
              .inr (.inl ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hltω, hne, hins⟩)⟩, fun b hb ↦ ?_⟩
          rcases ((hpairF _ _).mp hb).2.2 with ⟨he, _⟩ | ⟨_, _, hbi⟩ | ⟨hno, _⟩
          · exact (hne he).elim
          · obtain ⟨η, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((hpairF _ _).mp hb).2.1
            have hEq : (((m + 1 : ℕ) : Ordinal.{u})) = η + 1 :=
              Ordinal.toZFSet_injective (hbi.trans (Ordinal.toZFSet_add_one η).symm)
            have hmη : (m : Ordinal.{u}) = η := by
              have hsucc : Order.succ (m : Ordinal.{u}) = Order.succ η := by
                simpa [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hEq
              exact Order.succ_eq_succ_iff.mp hsucc
            exact congrArg Ordinal.toZFSet hmη.symm
          · exact (hno (Ordinal.toZFSet_mem_toZFSet_iff.mpr hltω)).elim
        · refine ⟨ξ.toZFSet, (hpairF _ _).mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (hξ.trans hακ), .inr (.inr ⟨fun hm ↦ hltω (Ordinal.toZFSet_mem_toZFSet_iff.mp hm),
              rfl⟩)⟩, fun b hb ↦ ?_⟩
          rcases ((hpairF _ _).mp hb).2.2 with ⟨he, _⟩ | ⟨hm, _, _⟩ | ⟨_, rfl⟩
          · exact (h0 (Ordinal.toZFSet_injective (he.trans Ordinal.toZFSet_zero.symm))).elim
          · exact (hltω (Ordinal.toZFSet_mem_toZFSet_iff.mp hm)).elim
          · rfl
    · rcases ((hpairF _ _).mp h1).2.2 with ⟨h10, hb1⟩ | ⟨h1ω, _, h1i⟩ | ⟨h1no, hb1⟩ <;>
      rcases ((hpairF _ _).mp h2).2.2 with ⟨h20, hb2⟩ | ⟨h2ω, _, h2i⟩ | ⟨h2no, hb2⟩
      · exact h10.trans h20.symm
      · exfalso
        have hαω : α < Ordinal.omega0 := by
          have : α.toZFSet ∈ a₂ := hb1 ▸ h2i ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
          exact Ordinal.toZFSet_mem_toZFSet_iff.mp
            ((ZFSet.isOrdinal_toZFSet _).isTransitive _ h2ω this)
        exact not_lt_of_ge hωα hαω
      · exfalso
        have hEq : a₂ = α.toZFSet := hb2.symm.trans hb1
        exact ZFSet.mem_irrefl α.toZFSet (hEq ▸ ha₂)
      · exfalso
        have hαω : α < Ordinal.omega0 := by
          have : α.toZFSet ∈ a₁ := hb2 ▸ h1i ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
          exact Ordinal.toZFSet_mem_toZFSet_iff.mp
            ((ZFSet.isOrdinal_toZFSet _).isTransitive _ h1ω this)
        exact not_lt_of_ge hωα hαω
      · exact h1i.trans h2i.symm
      · exfalso
        have hbω : b ∈ Ordinal.omega0.toZFSet := (ZFSet.isOrdinal_toZFSet _).isTransitive _ h1ω
          (h1i ▸ ZFSet.mem_insert_iff.mpr (.inl rfl))
        exact h2no (hb2 ▸ hbω)
      · exfalso
        have hEq : a₁ = α.toZFSet := hb1.symm.trans hb2
        exact ZFSet.mem_irrefl α.toZFSet (hEq ▸ ha₁)
      · exfalso
        have hbω : b ∈ Ordinal.omega0.toZFSet := (ZFSet.isOrdinal_toZFSet _).isTransitive _ h2ω
          (h2i ▸ ZFSet.mem_insert_iff.mpr (.inl rfl))
        exact h1no (hb1 ▸ hbω)
      · exact hb1.symm.trans hb2
    · obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
      by_cases hηα : η = α
      · subst hηα
        exact ⟨∅, Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (Ordinal.omega0_pos.trans_le hωα), (hpairF _ _).mpr
            ⟨Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
              (Ordinal.omega0_pos.trans_le hωα), hb, .inl ⟨rfl, rfl⟩⟩⟩
      · have hηlt : η < α := lt_of_le_of_ne
          (Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one, ← hκEq])) hηα
        by_cases hηω : η < Ordinal.omega0
        · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hηω
          have hm1 : ((m + 1 : ℕ) : Ordinal.{u}) < Ordinal.omega0 :=
            Ordinal.natCast_lt_omega0 (m + 1)
          have hins : (((m + 1 : ℕ) : Ordinal.{u})).toZFSet =
              insert ((m : Ordinal.{u}).toZFSet) ((m : Ordinal.{u}).toZFSet) := by
            rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
          have hne : (((m + 1 : ℕ) : Ordinal.{u})).toZFSet ≠ ∅ := fun he ↦
            ZFSet.notMem_empty (m : Ordinal.{u}).toZFSet
              (he ▸ hins ▸ ZFSet.mem_insert_iff.mpr (.inl rfl))
          exact ⟨(((m + 1 : ℕ) : Ordinal.{u})).toZFSet,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (hm1.trans_le hωα), (hpairF _ _).mpr
              ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hm1.trans_le hωα), hb,
                .inr (.inl ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hm1, hne, hins⟩)⟩⟩
        · exact ⟨η.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hηlt, (hpairF _ _).mpr
            ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hηlt, hb,
              .inr (.inr ⟨fun hm ↦ hηω (Ordinal.toZFSet_mem_toZFSet_iff.mp hm), rfl⟩)⟩⟩
  exact hκ.2 α hακ ⟨f, hfM, hbij⟩

/-- Specification of the internal cardinal successor `M.innerModelOrdSucc α`. -/
theorem IsZFModel.pfa_ordSucc_spec {M : ZFClass.{u}} (hM : M.IsZFModel) {α : Ordinal.{u}}
    (hα : α.toZFSet ∈ M) :
    α < M.innerModelOrdSucc α ∧ M.IsInnerModelCardinal (M.innerModelOrdSucc α) ∧
      ∀ γ : Ordinal.{u}, α < γ → M.IsInnerModelCardinal γ → M.innerModelOrdSucc α ≤ γ := by
  obtain ⟨κ, hκCard, _, hnoInj⟩ := hM.pfa_hartogs hα
  have hακ : α < κ := by
    by_contra! hle
    exact hnoInj ⟨ZFSet.zfId κ.toZFSet, hM.pfaId_mem hκCard.1,
      ⟨fun p hp ↦ by
        obtain ⟨a, ha, rfl⟩ := ZFSet.mem_zfId_iff.mp hp
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
        exact ZFSet.pair_mem_prod.mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβ.trans_le hle)⟩,
       (ZFSet.zfId_isZFBijection _).1.2⟩, (ZFSet.zfId_isZFBijection _).2.1⟩
  have hex : ∃ γ : Ordinal.{u}, α < γ ∧ M.IsInnerModelCardinal γ := ⟨κ, hακ, hκCard⟩
  rw [innerModelOrdSucc_eq_sInf hex]
  have hmem := csInf_mem (s := {γ : Ordinal.{u} | α < γ ∧ M.IsInnerModelCardinal γ}) hex
  exact ⟨hmem.1, hmem.2, fun γ hαγ hγc ↦ csInf_le (OrderBot.bddBelow _) ⟨hαγ, hγc⟩⟩

/-- Specification of `M.modelOmegaOne` in any transitive $\mathrm{ZF}$-model `M`. -/
theorem IsZFModel.pfa_omegaOne_spec {M : ZFClass.{u}} (hM : M.IsZFModel) :
    Ordinal.omega0 < M.modelOmegaOne ∧ M.IsInnerModelCardinal M.modelOmegaOne ∧
      ∀ γ : Ordinal.{u}, Ordinal.omega0 < γ → M.IsInnerModelCardinal γ → M.modelOmegaOne ≤ γ :=
  hM.pfa_ordSucc_spec hM.pfa_omega0_mem

private theorem IsZFModel.exists_isZFInjection_nat_prod {M : ZFClass.{u}} (hM : M.IsZFModel)
    (m n : ℕ) :
    ∃ f ∈ M, ZFSet.IsZFInjection
      ((m : Ordinal.{u}).toZFSet.prod (n : Ordinal.{u}).toZFSet)
      (((m * n : ℕ) : Ordinal.{u}).toZFSet) f := by
  let hrud := hM.isRudimentaryClosed
  induction m with
  | zero =>
    refine ⟨∅, hrud.empty_mem, ?_⟩
    have h0 : ((0 : ℕ) : Ordinal.{u}).toZFSet.prod (n : Ordinal.{u}).toZFSet = ∅ := by
      ext p; simp [ZFSet.mem_prod, Ordinal.toZFSet_zero]
    rw [h0]; exact ZFSet.isZFInjection_empty _
  | succ m ih =>
    obtain ⟨f, hfM, hf⟩ := ih
    have hmM : (m : Ordinal.{u}).toZFSet ∈ M :=
      hM.ord_mem_of_lt (Ordinal.natCast_lt_omega0 m) hM.pfa_omega0_mem
    have hrow : ∀ k ≤ n, ∃ g ∈ M, ZFSet.IsZFInjection
        (({(m : Ordinal.{u}).toZFSet} : ZFSet.{u}).prod (k : Ordinal.{u}).toZFSet)
        ((((m * n + k : ℕ) : Ordinal.{u})).toZFSet) g ∧
        ∀ p ∈ g, ∀ a b, p = ZFSet.pair a b →
          ((m * n : ℕ) : Ordinal.{u}).toZFSet = b ∨ ((m * n : ℕ) : Ordinal.{u}).toZFSet ∈ b := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨∅, hrud.empty_mem, ?_, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
        have h0 : ({(m : Ordinal.{u}).toZFSet} : ZFSet.{u}).prod
            ((0 : ℕ) : Ordinal.{u}).toZFSet = ∅ := by
          ext p; simp [ZFSet.mem_prod, Ordinal.toZFSet_zero]
        rw [h0]; exact ZFSet.isZFInjection_empty _
      | succ k ihk =>
        obtain ⟨g, hgM, hg, hgbd⟩ := ihk (Nat.le_of_succ_le hk)
        let x := ZFSet.pair (m : Ordinal.{u}).toZFSet (k : Ordinal.{u}).toZFSet
        let y := ((m * n + k : ℕ) : Ordinal.{u}).toZFSet
        have hxM : x ∈ M := hrud.pair_mem hmM
          (hM.ord_mem_of_lt (Ordinal.natCast_lt_omega0 k) hM.pfa_omega0_mem)
        have hyM : y ∈ M :=
          hM.ord_mem_of_lt (Ordinal.natCast_lt_omega0 (m * n + k)) hM.pfa_omega0_mem
        let g' := insert (ZFSet.pair x y) g
        have hg'M : g' ∈ M := hrud.insert_mem (hrud.pair_mem hxM hyM) hgM
        have hklt : ((m * n + k : ℕ) : Ordinal.{u}) < (((m * n + (k + 1) : ℕ) : Ordinal.{u})) :=
          Nat.cast_lt.mpr (by omega)
        refine ⟨g', hg'M, ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩,
          fun p hp a b hpEq ↦ ?_⟩
        · rcases ZFSet.mem_insert_iff.mp hp with rfl | hpg
          · exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
              ⟨ZFSet.mem_singleton.mpr rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr
                (Nat.cast_lt.mpr (Nat.lt_succ_self k))⟩,
              Ordinal.toZFSet_mem_toZFSet_iff.mpr hklt⟩
          · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hg.1.1 hpg)
            obtain ⟨u₁, hu1, u₂, hu2, rfl⟩ := ZFSet.mem_prod.mp hu
            obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu2
            obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
            exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
              ⟨hu1, Ordinal.toZFSet_mem_toZFSet_iff.mpr
                (hβ.trans (Nat.cast_lt.mpr (Nat.lt_succ_self k)))⟩,
              Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans hklt)⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp ha
          obtain ⟨rfl⟩ := ZFSet.mem_singleton.mp hu
          obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
          obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.natCast_lt_omega0 (k + 1)))
          have hjk : j < k + 1 := Nat.cast_lt.mp hβ
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hlt | rfl
          · have ha0 : ZFSet.pair (m : Ordinal.{u}).toZFSet (j : Ordinal.{u}).toZFSet ∈
                ({(m : Ordinal.{u}).toZFSet} : ZFSet.{u}).prod (k : Ordinal.{u}).toZFSet :=
              ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl,
                Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)⟩
            obtain ⟨b, hab, huniq⟩ := hg.1.2 _ ha0
            refine ⟨b, ZFSet.mem_insert_iff.mpr (.inr hab), fun b' hb' ↦ ?_⟩
            rcases ZFSet.mem_insert_iff.mp hb' with hEq | hb'g
            · obtain ⟨hxEq, _⟩ := ZFSet.pair_injective hEq
              have hjkEq : j = k := Nat.cast_injective
                (Ordinal.toZFSet_injective (ZFSet.pair_injective hxEq).2)
              exact (ne_of_lt hlt hjkEq).elim
            · exact huniq b' hb'g
          · refine ⟨y, ZFSet.mem_insert_iff.mpr (.inl rfl), fun b' hb' ↦ ?_⟩
            rcases ZFSet.mem_insert_iff.mp hb' with hEq | hb'g
            · exact (ZFSet.pair_injective hEq).2
            · exfalso
              have hxk := (ZFSet.pair_mem_prod.mp (hg.1.1 hb'g)).1
              have hkk := (ZFSet.pair_mem_prod.mp hxk).2
              exact lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp hkk)
        · rcases ZFSet.mem_insert_iff.mp h1 with h1e | h1g <;>
          rcases ZFSet.mem_insert_iff.mp h2 with h2e | h2g
          · exact (ZFSet.pair_injective h1e).1.trans (ZFSet.pair_injective h2e).1.symm
          · exfalso
            have hyb : b = y := (ZFSet.pair_injective h1e).2
            have hbmem := (ZFSet.pair_mem_prod.mp (hg.1.1 h2g)).2
            exact lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp (hyb ▸ hbmem))
          · exfalso
            have hyb : b = y := (ZFSet.pair_injective h2e).2
            have hbmem := (ZFSet.pair_mem_prod.mp (hg.1.1 h1g)).2
            exact lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp (hyb ▸ hbmem))
          · exact hg.2 a₁ (ZFSet.pair_mem_prod.mp (hg.1.1 h1g)).1
              a₂ (ZFSet.pair_mem_prod.mp (hg.1.1 h2g)).1 b h1g h2g
        · rcases ZFSet.mem_insert_iff.mp hp with rfl | hpg
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · exact .inl (by simp [y])
            · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (by omega)))
          · exact hgbd p hpg a b hpEq
    obtain ⟨g, hgM, hg, hgbd⟩ := hrow n le_rfl
    have hmul : (m + 1) * n = m * n + n := by ring
    refine ⟨f ∪ g, hrud.union_mem hfM hgM, ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩,
      fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩
    · rcases ZFSet.mem_union.mp hp with hpf | hpg
      · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hf.1.1 hpf)
        obtain ⟨u₁, hu1, u₂, hu2, rfl⟩ := ZFSet.mem_prod.mp hu
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu1
        obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβ.trans (Nat.cast_lt.mpr (Nat.lt_succ_self m))),
            hu2⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le (Nat.cast_le.mpr (by omega)))⟩
      · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hg.1.1 hpg)
        obtain ⟨u₁, hu1, u₂, hu2, rfl⟩ := ZFSet.mem_prod.mp hu
        obtain ⟨rfl⟩ := ZFSet.mem_singleton.mp hu1
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self m)), hu2⟩,
          hmul ▸ hv⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp ha
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      obtain ⟨i, rfl⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.natCast_lt_omega0 (m + 1)))
      have him : i < m + 1 := Nat.cast_lt.mp hβ
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ him) with hlt | rfl
      · have ha0 : ZFSet.pair (i : Ordinal.{u}).toZFSet v ∈
            (m : Ordinal.{u}).toZFSet.prod (n : Ordinal.{u}).toZFSet :=
          ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt), hv⟩
        obtain ⟨b, hab, huniq⟩ := hf.1.2 _ ha0
        refine ⟨b, ZFSet.mem_union.mpr (.inl hab), fun b' hb' ↦ ?_⟩
        rcases ZFSet.mem_union.mp hb' with hbf | hbg
        · exact huniq b' hbf
        · exfalso
          have h1 := (ZFSet.pair_mem_prod.mp (ZFSet.pair_mem_prod.mp (hg.1.1 hbg)).1).1
          have himEq : i = m :=
            Nat.cast_injective (Ordinal.toZFSet_injective (ZFSet.mem_singleton.mp h1))
          exact ne_of_lt hlt himEq
      · have ha0 : ZFSet.pair (i : Ordinal.{u}).toZFSet v ∈
            ({(i : Ordinal.{u}).toZFSet} : ZFSet.{u}).prod (n : Ordinal.{u}).toZFSet :=
          ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hv⟩
        obtain ⟨b, hab, huniq⟩ := hg.1.2 _ ha0
        refine ⟨b, ZFSet.mem_union.mpr (.inr hab), fun b' hb' ↦ ?_⟩
        rcases ZFSet.mem_union.mp hb' with hbf | hbg
        · exfalso
          have h1 := (ZFSet.pair_mem_prod.mp (ZFSet.pair_mem_prod.mp (hf.1.1 hbf)).1).1
          exact lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp h1)
        · exact huniq b' hbg
    · rcases ZFSet.mem_union.mp h1 with h1f | h1g <;> rcases ZFSet.mem_union.mp h2 with h2f | h2g
      · exact hf.2 _ (ZFSet.pair_mem_prod.mp (hf.1.1 h1f)).1 _
          (ZFSet.pair_mem_prod.mp (hf.1.1 h2f)).1 b h1f h2f
      · exfalso
        have hblt := (ZFSet.pair_mem_prod.mp (hf.1.1 h1f)).2
        rcases hgbd _ h2g a₂ b rfl with rfl | hge
        · exact lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp hblt)
        · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hblt
          exact not_lt_of_gt hγ (Ordinal.toZFSet_mem_toZFSet_iff.mp hge)
      · exfalso
        have hblt := (ZFSet.pair_mem_prod.mp (hf.1.1 h2f)).2
        rcases hgbd _ h1g a₁ b rfl with rfl | hge
        · exact lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp hblt)
        · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hblt
          exact not_lt_of_gt hγ (Ordinal.toZFSet_mem_toZFSet_iff.mp hge)
      · exact hg.2 _ (ZFSet.pair_mem_prod.mp (hg.1.1 h1g)).1 _
          (ZFSet.pair_mem_prod.mp (hg.1.1 h2g)).1 b h1g h2g

/-- **Internal Hessenberg Pairing**: for every infinite `M`-cardinal `κ`, `M` contains an
injection from `κ.toZFSet.prod κ.toZFSet` into `κ.toZFSet`. -/
theorem IsZFModel.pfa_exists_inj_prod {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ) :
    ∃ f ∈ M, ZFSet.IsZFInjection (κ.toZFSet.prod κ.toZFSet) κ.toZFSet f := by
  classical
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
    let A := κ.toZFSet.prod κ.toZFSet
    have hAM : A ∈ M := hrud.prod_mem hκ.1 hκ.1
    let R := (A.prod A).sep fun p ↦
      ∃ u v a₁ b₁ a₂ b₂ m₁ m₂ : M,
        p = ZFSet.pair u.val v.val ∧ u.val = ZFSet.pair a₁.val b₁.val ∧
            v.val = ZFSet.pair a₂.val b₂.val ∧
        ((a₁.val ∈ b₁.val ∧ m₁.val = b₁.val) ∨ (b₁.val ∈ a₁.val ∧ m₁.val = a₁.val) ∨
          (a₁.val = b₁.val ∧ m₁.val = a₁.val)) ∧
        ((a₂.val ∈ b₂.val ∧ m₂.val = b₂.val) ∨ (b₂.val ∈ a₂.val ∧ m₂.val = a₂.val) ∨
          (a₂.val = b₂.val ∧ m₂.val = a₂.val)) ∧
        (m₁.val ∈ m₂.val ∨ (m₁.val = m₂.val ∧ (a₁.val ∈ a₂.val ∨ (a₁.val = a₂.val ∧
            b₁.val ∈ b₂.val))))
    have hRM : R ∈ M := by
      have heq : ∀ i j : Fin 9, ModelDef M 9 (fun xs ↦ (xs i).val = (xs j).val) := fun i j ↦
        ModelDef.congr (fun xs ↦ Subtype.ext_iff.symm) (ModelDef.of_eq i j)
      have hm1 : ModelDef M 9 (fun xs ↦
          ((xs 6).val ∈ (xs 5).val ∧ (xs 1).val = (xs 5).val) ∨
          ((xs 5).val ∈ (xs 6).val ∧ (xs 1).val = (xs 6).val) ∨
          ((xs 6).val = (xs 5).val ∧ (xs 1).val = (xs 6).val)) :=
        ((ModelDef.of_mem 6 5).and (heq 1 5)).or
          (((ModelDef.of_mem 5 6).and (heq 1 6)).or
            ((heq 6 5).and (heq 1 6)))
      have hm2 : ModelDef M 9 (fun xs ↦
          ((xs 4).val ∈ (xs 3).val ∧ (xs 0).val = (xs 3).val) ∨
          ((xs 3).val ∈ (xs 4).val ∧ (xs 0).val = (xs 4).val) ∨
          ((xs 4).val = (xs 3).val ∧ (xs 0).val = (xs 4).val)) :=
        ((ModelDef.of_mem 4 3).and (heq 0 3)).or
          (((ModelDef.of_mem 3 4).and (heq 0 4)).or
            ((heq 4 3).and (heq 0 4)))
      have hcmp : ModelDef M 9 (fun xs ↦
          (xs 1).val ∈ (xs 0).val ∨
            ((xs 1).val = (xs 0).val ∧
              ((xs 6).val ∈ (xs 4).val ∨ ((xs 6).val = (xs 4).val ∧ (xs 5).val ∈ (xs 3).val)))) :=
        (ModelDef.of_mem 1 0).or
          ((heq 1 0).and
            ((ModelDef.of_mem 6 4).or ((heq 6 4).and (ModelDef.of_mem 5 3))))
      have hbody : ModelDef M 9 (fun xs ↦
          (xs 8).val = ZFSet.pair (xs 7).val (xs 2).val ∧
          (xs 7).val = ZFSet.pair (xs 6).val (xs 5).val ∧
          (xs 2).val = ZFSet.pair (xs 4).val (xs 3).val ∧
          (((xs 6).val ∈ (xs 5).val ∧ (xs 1).val = (xs 5).val) ∨
            ((xs 5).val ∈ (xs 6).val ∧ (xs 1).val = (xs 6).val) ∨
            ((xs 6).val = (xs 5).val ∧ (xs 1).val = (xs 6).val)) ∧
          (((xs 4).val ∈ (xs 3).val ∧ (xs 0).val = (xs 3).val) ∨
            ((xs 3).val ∈ (xs 4).val ∧ (xs 0).val = (xs 4).val) ∨
            ((xs 4).val = (xs 3).val ∧ (xs 0).val = (xs 4).val)) ∧
          ((xs 1).val ∈ (xs 0).val ∨
            ((xs 1).val = (xs 0).val ∧
              ((xs 6).val ∈ (xs 4).val ∨ ((xs 6).val = (xs 4).val ∧ (xs 5).val ∈ (xs 3).val))))) :=
        ((uDef_isPair.toModelDef htr).relabel ![7, 2, 8]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![6, 5, 7]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![4, 3, 2]).and <|
        hm1.and (hm2.and hcmp)
      have hdef : ModelDef M 1 (fun xs ↦
          ∃ u v a₁ b₁ a₂ b₂ m₁ m₂ : M,
            (xs 0).val = ZFSet.pair u.val v.val ∧
            u.val = ZFSet.pair a₁.val b₁.val ∧ v.val = ZFSet.pair a₂.val b₂.val ∧
            ((a₁.val ∈ b₁.val ∧ m₁.val = b₁.val) ∨ (b₁.val ∈ a₁.val ∧ m₁.val = a₁.val) ∨
              (a₁.val = b₁.val ∧ m₁.val = a₁.val)) ∧
            ((a₂.val ∈ b₂.val ∧ m₂.val = b₂.val) ∨ (b₂.val ∈ a₂.val ∧ m₂.val = a₂.val) ∨
              (a₂.val = b₂.val ∧ m₂.val = a₂.val)) ∧
            (m₁.val ∈ m₂.val ∨
              (m₁.val = m₂.val ∧ (a₁.val ∈ a₂.val ∨ (a₁.val = a₂.val ∧ b₁.val ∈ b₂.val))))) :=
        ModelDef.congr (fun xs ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          constructor
          · rintro ⟨u, v, a₁, b₁, a₂, b₂, m₁, m₂, h⟩
            exact ⟨u, a₁, b₁, a₂, b₂, v, m₁, m₂, h⟩
          · rintro ⟨u, a₁, b₁, a₂, b₂, v, m₁, m₂, h⟩
            exact ⟨u, v, a₁, b₁, a₂, b₂, m₁, m₂, h⟩) <|
          ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex
            (ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex hbody)))))))
      exact hdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hAM hAM)
    let key : ZFSet.{u} → Ordinal.{u} ×ₗ Ordinal.{u} ×ₗ Ordinal.{u} := fun u ↦
      if h : ∃ α < κ, ∃ β < κ, u = ZFSet.pair α.toZFSet β.toZFSet then
        let α := Classical.choose h
        let β := Classical.choose (Classical.choose_spec h).2
        toLex (max α β, toLex (α, β))
      else toLex (0, toLex (0, 0))
    have hkey_pair : ∀ {α β : Ordinal.{u}}, α < κ → β < κ →
        key (ZFSet.pair α.toZFSet β.toZFSet) = toLex (max α β, toLex (α, β)) := by
      intro α β hα hβ
      have hex : ∃ α' < κ, ∃ β' < κ,
          ZFSet.pair α.toZFSet β.toZFSet = ZFSet.pair α'.toZFSet β'.toZFSet :=
        ⟨α, hα, β, hβ, rfl⟩
      dsimp only [key]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hsp := (Classical.choose_spec (Classical.choose_spec hex).2).2
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective hsp
      have h1' : Classical.choose hex = α := (Ordinal.toZFSet_injective h1).symm
      have h2' : Classical.choose (Classical.choose_spec hex).2 = β :=
        (Ordinal.toZFSet_injective h2).symm
      exact (congrArg (fun a ↦ toLex (max a (Classical.choose (Classical.choose_spec hex).2),
        toLex (a, Classical.choose (Classical.choose_spec hex).2))) h1').trans
        (congrArg (fun b ↦ toLex (max α b, toLex (α, b))) h2')
    have hR_iff : ∀ {α₁ β₁ α₂ β₂ : Ordinal.{u}}, α₁ < κ → β₁ < κ → α₂ < κ → β₂ < κ →
        (ZFSet.pair (ZFSet.pair α₁.toZFSet β₁.toZFSet)
            (ZFSet.pair α₂.toZFSet β₂.toZFSet) ∈ R ↔
          key (ZFSet.pair α₁.toZFSet β₁.toZFSet) <
            key (ZFSet.pair α₂.toZFSet β₂.toZFSet)) := by
      intro α₁ β₁ α₂ β₂ hα₁ hβ₁ hα₂ hβ₂
      rw [hkey_pair hα₁ hβ₁, hkey_pair hα₂ hβ₂, ZFSet.mem_sep, ZFSet.pair_mem_prod]
      have ha1 : ZFSet.pair α₁.toZFSet β₁.toZFSet ∈ A := ZFSet.pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₁, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₁⟩
      have ha2 : ZFSet.pair α₂.toZFSet β₂.toZFSet ∈ A := ZFSet.pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₂, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₂⟩
      have hmax : ∀ {γ δ : Ordinal.{u}} {m : ZFSet.{u}},
          ((γ.toZFSet ∈ δ.toZFSet ∧ m = δ.toZFSet) ∨
           (δ.toZFSet ∈ γ.toZFSet ∧ m = γ.toZFSet) ∨
           (γ.toZFSet = δ.toZFSet ∧ m = γ.toZFSet)) ↔ m = (max γ δ).toZFSet := by
        intro γ δ m
        simp only [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff]
        rcases lt_trichotomy γ δ with h | rfl | h
        · simp [max_eq_right h.le, ne_of_lt h, not_lt.mpr h.le, h]
        · simp
        · simp [max_eq_left h.le, ne_of_gt h, not_lt.mpr h.le, h]
      constructor
      · rintro ⟨_, u, v, a₁, b₁, a₂, b₂, m₁, m₂, hp, hu, hv, hm1, hm2, hcmp⟩
        obtain ⟨huEq, hvEq⟩ := ZFSet.pair_injective hp
        rw [← huEq] at hu; rw [← hvEq] at hv
        obtain ⟨ha1Eq, hb1Eq⟩ := ZFSet.pair_injective hu
        obtain ⟨ha2Eq, hb2Eq⟩ := ZFSet.pair_injective hv
        rw [← ha1Eq, ← hb1Eq] at hm1
        rw [← ha2Eq, ← hb2Eq] at hm2
        have hm1e : m₁.val = (max α₁ β₁).toZFSet := hmax.mp hm1
        have hm2e : m₂.val = (max α₂ β₂).toZFSet := hmax.mp hm2
        rw [← ha1Eq, ← hb1Eq, ← ha2Eq, ← hb2Eq, hm1e, hm2e] at hcmp
        simp only [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff] at hcmp
        simpa [Prod.Lex.lt_iff] using hcmp
      · intro hlt
        refine ⟨⟨ha1, ha2⟩, ⟨_, htr.mem_of_mem hAM ha1⟩, ⟨_, htr.mem_of_mem hAM ha2⟩,
          ⟨_, hM.ord_mem_of_lt hα₁ hκ.1⟩, ⟨_, hM.ord_mem_of_lt hβ₁ hκ.1⟩,
          ⟨_, hM.ord_mem_of_lt hα₂ hκ.1⟩, ⟨_, hM.ord_mem_of_lt hβ₂ hκ.1⟩,
          ⟨_, hM.ord_mem_of_lt (max_lt hα₁ hβ₁) hκ.1⟩,
          ⟨_, hM.ord_mem_of_lt (max_lt hα₂ hβ₂) hκ.1⟩,
          rfl, rfl, rfl, hmax.mpr rfl, hmax.mpr rfl, ?_⟩
        simp only [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff]
        simpa [Prod.Lex.lt_iff] using hlt
    have hR_lt : ∀ u v, ZFSet.pair u v ∈ R → key u < key v := fun u v huv ↦ by
      have hp := ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp huv).1
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := ZFSet.mem_prod.mp hp.1
      obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := ZFSet.mem_prod.mp hp.2
      obtain ⟨α₁, hα₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
      obtain ⟨β₁, hβ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb₁
      obtain ⟨α₂, hα₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
      obtain ⟨β₂, hβ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb₂
      exact (hR_iff hα₁ hβ₁ hα₂ hβ₂).mp huv
    have hwf : IsModelWellFounded M A R := by
      have hsub : Subrelation (fun x y : A ↦ ZFSet.pair x.val y.val ∈ R)
          (InvImage (· < ·) (fun x : A ↦ key x.val)) := fun h ↦ hR_lt _ _ h
      exact isModelWellFounded_of_wellFounded M (hsub.wf (InvImage.wf _ wellFounded_lt))
    have htrans : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
        ZFSet.pair a b ∈ R → ZFSet.pair b c ∈ R → ZFSet.pair a c ∈ R := by
      intro a ha b hb c hc hab hbc
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := ZFSet.mem_prod.mp ha
      obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := ZFSet.mem_prod.mp hc
      obtain ⟨α₁, hα₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
      obtain ⟨β₁, hβ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb₁
      obtain ⟨α₂, hα₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
      obtain ⟨β₂, hβ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb₂
      exact (hR_iff hα₁ hβ₁ hα₂ hβ₂).mpr ((hR_lt _ _ hab).trans (hR_lt _ _ hbc))
    have htri : ∀ a ∈ A, ∀ b ∈ A, ZFSet.pair a b ∈ R ∨ a = b ∨ ZFSet.pair b a ∈ R := by
      intro a ha b hb
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := ZFSet.mem_prod.mp ha
      obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := ZFSet.mem_prod.mp hb
      obtain ⟨α₁, hα₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
      obtain ⟨β₁, hβ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb₁
      obtain ⟨α₂, hα₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
      obtain ⟨β₂, hβ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb₂
      rcases lt_trichotomy (key (ZFSet.pair α₁.toZFSet β₁.toZFSet))
          (key (ZFSet.pair α₂.toZFSet β₂.toZFSet)) with h | h | h
      · exact .inl ((hR_iff hα₁ hβ₁ hα₂ hβ₂).mpr h)
      · rw [hkey_pair hα₁ hβ₁, hkey_pair hα₂ hβ₂] at h
        have h2 := congrArg
          (fun z : Ordinal.{u} ×ₗ Ordinal.{u} ×ₗ Ordinal.{u} ↦ ofLex (ofLex z).2) h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact .inr (.inl rfl)
      · exact .inr (.inr ((hR_iff hα₂ hβ₂ hα₁ hβ₁).mpr h))
    obtain ⟨τ, hτM, k, hkM, hk⟩ := hM.pfa_ord_relIso hAM hRM hwf htrans htri
    have hkBij : ZFSet.IsZFBijection τ.toZFSet A k :=
      ⟨hk.2.1, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ by
        obtain ⟨α₁, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
        obtain ⟨α₂, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
        have hbA : b ∈ A := (ZFSet.pair_mem_prod.mp (hk.2.1.1 h1)).2
        rcases lt_trichotomy α₁ α₂ with h | rfl | h
        · exact (lt_irrefl _ (hR_lt b b ((hk.2.2.2 _ ha₁ _ ha₂ b hbA b hbA h1 h2).mp
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)))).elim
        · rfl
        · exact (lt_irrefl _ (hR_lt b b ((hk.2.2.2 _ ha₂ _ ha₁ b hbA b hbA h2 h1).mp
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)))).elim,
       hk.2.2.1⟩
    have hτκ : τ ≤ κ := by
      by_contra! hκτ
      obtain ⟨u, hκu, _⟩ := hk.2.1.2 κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκτ)
      have huA : u ∈ A := (ZFSet.pair_mem_prod.mp (hk.2.1.1 hκu)).2
      obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := ZFSet.mem_prod.mp huA
      obtain ⟨α₀, hα₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₀
      obtain ⟨β₀, hβ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb₀
      let δ := max α₀ β₀ + 1
      have hδκ : δ < κ :=
        (hM.pfa_isSuccLim_card hω hκ).succ_lt (max_lt hα₀ hβ₀)
      have hδM : δ.toZFSet ∈ M := hM.ord_mem_of_lt hδκ hκ.1
      let g := ZFSet.zfRestrict k κ.toZFSet
      have hgM : g ∈ M := hM.zfRestrict_mem hkM hκ.1
      have hgInj : ZFSet.IsZFInjection κ.toZFSet (δ.toZFSet.prod δ.toZFSet) g := by
        refine ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_⟩
        · obtain ⟨hpk, a, ha, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hp
          obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          have hbA : b ∈ A := (ZFSet.pair_mem_prod.mp (hk.2.1.1 hpk)).2
          have hbR : ZFSet.pair b (ZFSet.pair α₀.toZFSet β₀.toZFSet) ∈ R :=
            (hk.2.2.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans hκτ))
              κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκτ) b hbA _ huA hpk hκu).mp
              (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
          obtain ⟨u₁, hu1, u₂, hu2, rfl⟩ := ZFSet.mem_prod.mp hbA
          obtain ⟨γ₁, hγ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu1
          obtain ⟨γ₂, hγ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu2
          have hlt := (hR_iff hγ₁ hγ₂ hα₀ hβ₀).mp hbR
          rw [hkey_pair hγ₁ hγ₂, hkey_pair hα₀ hβ₀, Prod.Lex.lt_iff] at hlt
          have hmaxle : max γ₁ γ₂ ≤ max α₀ β₀ := by
            rcases hlt with h1 | ⟨h1, _⟩
            · exact h1.le
            · exact h1.le
          exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.pair_mem_prod.mpr
            ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr
                (Order.lt_succ_iff.mpr ((le_max_left _ _).trans hmaxle)),
             Ordinal.toZFSet_mem_toZFSet_iff.mpr
                (Order.lt_succ_iff.mpr ((le_max_right _ _).trans hmaxle))⟩⟩
        · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          obtain ⟨b, hkb, huniq⟩ := hk.2.1.2 ξ.toZFSet
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans hκτ))
          exact ⟨b, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hkb, ha⟩,
            fun b' hb' ↦ huniq b' (ZFSet.pair_mem_zfRestrict_iff.mp hb').1⟩
        · obtain ⟨ξ₁, hξ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
          obtain ⟨ξ₂, hξ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
          exact hkBij.2.1 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ₁.trans hκτ))
            _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ₂.trans hκτ))
            b (ZFSet.pair_mem_zfRestrict_iff.mp h1).1
            (ZFSet.pair_mem_zfRestrict_iff.mp h2).1
      obtain ⟨θ, hθδ, hθCard, e, heM, he⟩ := hM.pfa_exists_card_bij hδM
      have hθκ : θ < κ := hθδ.trans_lt hδκ
      let eInv := ZFSet.pfaIv δ.toZFSet θ.toZFSet e
      have heInvM : eInv ∈ M := hM.pfaInv_mem hδM hθCard.1 heM
      have heInv : ZFSet.IsZFBijection δ.toZFSet θ.toZFSet eInv := ZFSet.pfaIv_isZFBij he
      let prodMap := ((δ.toZFSet.prod δ.toZFSet).prod (θ.toZFSet.prod θ.toZFSet)).sep fun p ↦
        ∃ a₁ b₁ c₁ d₁ : M,
          p = ZFSet.pair (ZFSet.pair a₁.val b₁.val) (ZFSet.pair c₁.val d₁.val) ∧
          ZFSet.pair a₁.val c₁.val ∈ eInv ∧ ZFSet.pair b₁.val d₁.val ∈ eInv
      have hpmM : prodMap ∈ M := by
        have hbody : ModelDef M 7 (fun xs ↦
            (xs 6).val = ZFSet.pair (xs 1).val (xs 0).val ∧
            (xs 1).val = ZFSet.pair (xs 5).val (xs 4).val ∧
            (xs 0).val = ZFSet.pair (xs 3).val (xs 2).val ∧
            ZFSet.pair (xs 5).val (xs 3).val ∈ eInv ∧ ZFSet.pair (xs 4).val (xs 2).val ∈ eInv) :=
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 6]).and <|
          ((uDef_isPair.toModelDef htr).relabel ![5, 4, 1]).and <|
          ((uDef_isPair.toModelDef htr).relabel ![3, 2, 0]).and <|
          (mDef_pairMem_const htr ⟨eInv, heInvM⟩ 5 3).and
            (mDef_pairMem_const htr ⟨eInv, heInvM⟩ 4 2)
        exact (ModelDef.congr (fun xs ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          constructor
          · rintro ⟨a₁, b₁, c₁, d₁, hp, h1, h2⟩
            exact ⟨a₁, b₁, c₁, d₁, ⟨_, hrud.pair_mem a₁.property b₁.property⟩,
              ⟨_, hrud.pair_mem c₁.property d₁.property⟩, hp, rfl, rfl, h1, h2⟩
          · rintro ⟨a₁, b₁, c₁, d₁, u, v, hp, hu, hv, h1, h2⟩
            exact ⟨a₁, b₁, c₁, d₁, by rw [hp, hu, hv], h1, h2⟩) <|
          ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex
            (ModelDef.ex (ModelDef.ex hbody)))))).sep_mem
          htr hM.satisfiesComprehension
          (hrud.prod_mem (hrud.prod_mem hδM hδM) (hrud.prod_mem hθCard.1 hθCard.1))
      have hpmInj : ZFSet.IsZFInjection (δ.toZFSet.prod δ.toZFSet) (θ.toZFSet.prod θ.toZFSet)
          prodMap := by
        refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp ha
          obtain ⟨c, huc, hcu⟩ := heInv.1.2 u hu
          obtain ⟨d, hvd, hdu⟩ := heInv.1.2 v hv
          have hc : c ∈ θ.toZFSet := (ZFSet.pair_mem_prod.mp (heInv.1.1 huc)).2
          have hd : d ∈ θ.toZFSet := (ZFSet.pair_mem_prod.mp (heInv.1.1 hvd)).2
          refine ⟨ZFSet.pair c d, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
            ⟨ha, ZFSet.pair_mem_prod.mpr ⟨hc, hd⟩⟩, ⟨u, htr.mem_of_mem hδM hu⟩,
            ⟨v, htr.mem_of_mem hδM hv⟩, ⟨c, htr.mem_of_mem hθCard.1 hc⟩,
            ⟨d, htr.mem_of_mem hθCard.1 hd⟩, rfl, huc, hvd⟩, fun b' hb' ↦ ?_⟩
          obtain ⟨_, a₁, b₁, c₁, d₁, hp, h1, h2⟩ := ZFSet.mem_sep.mp hb'
          obtain ⟨hL, hR⟩ := ZFSet.pair_injective hp
          obtain ⟨ha1, hb1⟩ := ZFSet.pair_injective hL
          rw [← ha1] at h1; rw [← hb1] at h2
          rw [hR, hcu c₁.val h1, hdu d₁.val h2]
        · obtain ⟨_, a₁', b₁', c₁', d₁', hp1, h1a, h1b⟩ := ZFSet.mem_sep.mp h1
          obtain ⟨_, a₂', b₂', c₂', d₂', hp2, h2a, h2b⟩ := ZFSet.mem_sep.mp h2
          obtain ⟨ha1, hb1⟩ := ZFSet.pair_injective hp1
          obtain ⟨ha2, hb2⟩ := ZFSet.pair_injective hp2
          obtain ⟨hcEq, hdEq⟩ := ZFSet.pair_injective (hb1.symm.trans hb2)
          rw [← hcEq] at h2a; rw [← hdEq] at h2b
          rw [ha1, ha2,
              heInv.2.1 _ (ZFSet.pair_mem_prod.mp (heInv.1.1 h1a)).1 _
                (ZFSet.pair_mem_prod.mp (heInv.1.1 h2a)).1 _ h1a h2a,
              heInv.2.1 _ (ZFSet.pair_mem_prod.mp (heInv.1.1 h1b)).1 _
                (ZFSet.pair_mem_prod.mp (heInv.1.1 h2b)).1 _ h1b h2b]
      by_cases hθω : θ < Ordinal.omega0
      · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hθω
        obtain ⟨hmn, hmnM, hmnInj⟩ := hM.exists_isZFInjection_nat_prod m m
        have hltκ : (((m * m : ℕ) : Ordinal.{u})) < κ :=
          (Ordinal.natCast_lt_omega0 (m * m)).trans_le hω
        have h1 := ZFSet.pfaCmp_isZFInj hgInj hpmInj
        have h2 := ZFSet.pfaCmp_isZFInj h1 hmnInj
        exact hM.pfa_not_inj_of_card hκ hltκ
          ⟨_, hM.pfaComp_mem hκ.1 (hM.ord_mem_of_lt hltκ hκ.1)
            (hM.pfaComp_mem hκ.1 (hrud.prod_mem hθCard.1 hθCard.1) hgM hpmM) hmnM, h2⟩
      · obtain ⟨hsq, hsqM, hsqInj⟩ := ih θ hθκ (le_of_not_gt hθω) hθCard
        have h1 := ZFSet.pfaCmp_isZFInj hgInj hpmInj
        have h2 := ZFSet.pfaCmp_isZFInj h1 hsqInj
        exact hM.pfa_not_inj_of_card hκ hθκ
          ⟨_, hM.pfaComp_mem hκ.1 hθCard.1
            (hM.pfaComp_mem hκ.1 (hrud.prod_mem hθCard.1 hθCard.1) hgM hpmM) hsqM, h2⟩
    let kInv := ZFSet.pfaIv A τ.toZFSet k
    have hkInvM : kInv ∈ M := hM.pfaInv_mem hAM hτM hkM
    have hkInv := ZFSet.pfaIv_isZFBij hkBij
    refine ⟨kInv, hkInvM, ⟨fun p hp ↦ ?_, hkInv.1.2⟩, hkInv.2.1⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hkInv.1.1 hp)
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
    exact ZFSet.pair_mem_prod.mpr
      ⟨hu, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le hτκ)⟩

end InfiniteCardinals

end ZFClass
