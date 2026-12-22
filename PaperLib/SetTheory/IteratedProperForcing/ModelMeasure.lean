module

public import PaperLib.SetTheory.IteratedProperForcing.ModelSupercompact

/-!
# Supercompact Measures and Projections inside Transitive ZFC Models

API (under standard Lean axioms) for `κ`-complete fine normal ultrafilters `U ∈ M` on `P_κ(λ)^M`
inside any transitive $\mathrm{ZFC}$-model `M`:
- `ZFClass.setClass`: view a set `V : ZFSet.{u}` as a `ZFClass.{u}` for first-order satisfaction.
- `ZFClass.IsSupercompactMeasure`: bundled `κ`-complete fine normal ultrafilter on `P_κ(λ)^M`.
- Binary intersection closure, complementation, `< κ`-partition completeness, Fodor's
  pressing-down lemma (`fodor`), measure-one ordinal trace `s ∩ κ ∈ κ` (`inter_kappa_ord_mem`),
  and projection `projectMeasure` from `P_κ(μ)^M` down to `P_κ(λ)^M` (`κ ≤ λ ≤ μ`).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

section MeasureHelpers

/-- Uniform definability of binary intersection `z = x ∩ y` across transitive classes. -/
theorem uDef_isInter :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ (xs 2).val = (xs 0).val ∩ (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by simp [h, ZFSet.mem_inter], fun h ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_inter]
      exact ⟨fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 2).property hz⟩).mp hz,
        fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 0).property hz.1⟩).mpr hz⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 3).iff
      ((UniformDef.of_mem 0 1).and (UniformDef.of_mem 0 2))))

/-- Applying a total function graph `f : A → B` at `a ∈ A` yields a pair in `f`. -/
theorem pair_zfApp_mem_of_isFunc {A B f a : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (ha : a ∈ A) : ZFSet.pair a (ZFSet.zfApp f a) ∈ f :=
  ZFSet.pair_zfApp_mem ((ZFSet.isFunc_iff_partialFunc.mp hf).2.1.symm ▸ ha)

/-- Value of a total function graph `f : A → B` at `a ∈ A` lies in `B`. -/
theorem zfApp_mem_of_isFunc {A B f a : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (ha : a ∈ A) : ZFSet.zfApp f a ∈ B :=
  (ZFSet.pair_mem_prod.mp (hf.1 (pair_zfApp_mem_of_isFunc hf ha))).2

/-- External well-foundedness of set membership `∈` on `ZFSet.{u}`. -/
theorem wellFounded_mem : WellFounded (fun a b : ZFSet.{u} ↦ a ∈ b) :=
  ⟨fun x ↦ by
    have htrcl := ZFSet.wellFounded_epsRel (ZFSet.trcl {x})
    have hacc : ∀ a : ZFSet.trcl {x}, Acc (fun u v : ZFSet.{u} ↦ u ∈ v) a.val := fun a ↦ by
      induction a using htrcl.induction with
      | h a ih =>
        refine Acc.intro a.val fun b hba ↦ ?_
        have hb : b ∈ ZFSet.trcl {x} := (ZFSet.isTransitive_trcl {x}) a.val a.property hba
        exact ih ⟨b, hb⟩ (ZFSet.pair_mem_epsRel_iff.mpr ⟨hb, a.property, hba⟩)
    exact hacc ⟨x, ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)⟩⟩

/-- View a set `V : ZFSet.{u}` as a `ZFClass.{u}` so `FirstOrder.Language.set.Structure`
automatically interprets `∈` on `V`. -/
def setClass (V : ZFSet.{u}) : ZFClass.{u} := {z | z ∈ V}

@[simp]
theorem mem_setClass_iff {V z : ZFSet.{u}} : z ∈ setClass V ↔ z ∈ V := Iff.rfl

end MeasureHelpers

section MeasureAPI

/-- `M.IsSupercompactMeasure κ lam Psub U` says that `Psub` is `P_κ(lam)^M` and `U ∈ M` is a
`κ`-complete fine normal ultrafilter on `Psub` inside `M`. -/
structure IsSupercompactMeasure (M : ZFClass.{u}) (κ lam : Ordinal.{u})
    (Psub U : ZFSet.{u}) : Prop where
  omega0_lt : Ordinal.omega0 < κ
  le_lam : κ ≤ lam
  κ_card : M.IsInnerModelCardinal κ
  lam_card : M.IsInnerModelCardinal lam
  Psub_mem : Psub ∈ M
  U_mem : U ∈ M
  mem_Psub_iff : ∀ x, x ∈ Psub ↔
    x ∈ M ∧ x ⊆ lam.toZFSet ∧ ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection x α.toZFSet f
  subset_Psub : ∀ A ∈ U, A ⊆ Psub
  Psub_mem_U : Psub ∈ U
  empty_notMem : (∅ : ZFSet.{u}) ∉ U
  ultra : ∀ A ∈ M, A ⊆ Psub → A ∈ U ∨ (Psub \ A) ∈ U
  upward : ∀ A ∈ U, ∀ B ∈ M, A ⊆ B → B ⊆ Psub → B ∈ U
  complete : ∀ α < κ, ∀ F ∈ M, ZFSet.IsFunc α.toZFSet U F →
    Psub.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) ∈ U
  fine : ∀ β < lam, Psub.sep (fun x ↦ β.toZFSet ∈ x) ∈ U
  normal : ∀ F ∈ M, ZFSet.IsFunc lam.toZFSet U F →
    Psub.sep (fun x ↦ ∀ β < lam, β.toZFSet ∈ x →
      ∀ A, ZFSet.pair β.toZFSet A ∈ F → x ∈ A) ∈ U

/-- Extract a bundled `IsSupercompactMeasure` from `M.IsModelSupercompact κ`. -/
theorem IsModelSupercompact.exists_measure {M : ZFClass.{u}} {κ : Ordinal.{u}}
    (hκ : M.IsModelSupercompact κ) {lam : Ordinal.{u}} (hκlam : κ ≤ lam)
    (hlam : M.IsInnerModelCardinal lam) :
    ∃ Psub U : ZFSet.{u}, M.IsSupercompactMeasure κ lam Psub U := by
  obtain ⟨Psub, hPsubM, hPsub, U, hUM, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hκ.2.2 lam hκlam hlam
  exact ⟨Psub, U, ⟨hκ.1, hκlam, hκ.2.1, hlam, hPsubM, hUM, hPsub, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

theorem IsSupercompactMeasure.inter_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    {A B : ZFSet.{u}} (hA : A ∈ U) (hB : B ∈ U) : A ∩ B ∈ U := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have h2κ : (2 : Ordinal.{u}) < κ := (Ordinal.natCast_lt_omega0 2).trans hU.omega0_lt
  have h0M : (0 : Ordinal.{u}).toZFSet ∈ M :=
    hM.ord_mem_of_lt (Ordinal.omega0_pos.trans hU.omega0_lt) hU.κ_card.1
  have h1M : (1 : Ordinal.{u}).toZFSet ∈ M :=
    hM.ord_mem_of_lt (by simpa using (Ordinal.natCast_lt_omega0 1).trans hU.omega0_lt) hU.κ_card.1
  have h0ne1 : (0 : Ordinal.{u}).toZFSet ≠ (1 : Ordinal.{u}).toZFSet := fun h ↦ by
    have := Ordinal.toZFSet_injective h; norm_num at this
  let F : ZFSet.{u} :=
    {ZFSet.pair (0 : Ordinal.{u}).toZFSet A, ZFSet.pair (1 : Ordinal.{u}).toZFSet B}
  have hFM : F ∈ M := hrud.insert_mem (hrud.pair_mem h0M (htr.mem_of_mem hU.U_mem hA))
    (hrud.singleton_mem (hrud.pair_mem h1M (htr.mem_of_mem hU.U_mem hB)))
  have hFunc : ZFSet.IsFunc (2 : Ordinal.{u}).toZFSet U F := by
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · rcases ZFSet.mem_insert_iff.mp hp with rfl | hp'
      · exact ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (by norm_num), hA⟩
      · rw [ZFSet.mem_singleton.mp hp']
        exact ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (by norm_num), hB⟩
    · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (hξ.trans (Ordinal.natCast_lt_omega0 2))
      have hn : n < 2 := by exact_mod_cast (show ((n : ℕ) : Ordinal.{u}) < 2 from hξ)
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · refine ⟨A, ZFSet.mem_insert_iff.mpr (.inl (by simp)), fun y hy ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hy with h1 | h2
        · exact (ZFSet.pair_injective h1).2
        · have heq : (0 : Ordinal.{u}).toZFSet = (1 : Ordinal.{u}).toZFSet := by
            simpa using (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).1
          exact (h0ne1 heq).elim
      · refine ⟨B, ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr (by simp))),
          fun y hy ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hy with h1 | h2
        · have heq : (1 : Ordinal.{u}).toZFSet = (0 : Ordinal.{u}).toZFSet := by
            simpa using (ZFSet.pair_injective h1).1
          exact (h0ne1 heq.symm).elim
        · exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2
  have hmem := hU.complete 2 h2κ F hFM hFunc
  have hABM : A ∩ B ∈ M :=
    hrud.inter_mem (htr.mem_of_mem hU.U_mem hA) (htr.mem_of_mem hU.U_mem hB)
  refine hU.upward _ hmem (A ∩ B) hABM (fun x hx ↦ ?_)
    (fun x hx ↦ hU.subset_Psub A hA (ZFSet.mem_inter.mp hx).1)
  obtain ⟨_, hall⟩ := ZFSet.mem_sep.mp hx
  exact ZFSet.mem_inter.mpr
    ⟨hall 0 (by norm_num) A (ZFSet.mem_insert_iff.mpr (.inl rfl)),
     hall 1 (by norm_num) B (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))⟩

theorem IsSupercompactMeasure.not_compl_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    {A : ZFSet.{u}} (hA : A ∈ U) : Psub \ A ∉ U := fun hAc ↦ by
  have hint : A ∩ (Psub \ A) = ∅ := ZFSet.ext fun x ↦
    ⟨fun hx ↦ let ⟨h1, h2⟩ := ZFSet.mem_inter.mp hx; ((ZFSet.mem_sdiff.mp h2).2 h1).elim,
     fun hx ↦ (ZFSet.notMem_empty x hx).elim⟩
  exact hU.empty_notMem (hint ▸ hU.inter_mem hM hA hAc)

theorem IsSupercompactMeasure.compl_mem_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    {A : ZFSet.{u}} (hAM : A ∈ M) (hAsub : A ⊆ Psub) : Psub \ A ∈ U ↔ A ∉ U :=
  ⟨fun hAc hA ↦ hU.not_compl_mem hM hA hAc,
   fun hnA ↦ (hU.ultra A hAM hAsub).resolve_left hnA⟩

theorem IsSupercompactMeasure.nonempty_of_mem {M : ZFClass.{u}}
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    {A : ZFSet.{u}} (hA : A ∈ U) : ∃ s, s ∈ A := by
  by_contra! hne
  have hEq : A = ∅ := ZFSet.ext fun z ↦
    ⟨fun h ↦ (hne z h).elim, fun h ↦ (ZFSet.notMem_empty z h).elim⟩
  exact hU.empty_notMem (hEq ▸ hA)

private theorem mDef_fiber_compl_graph {M : ZFClass.{u}} (hM : M.IsZFModel)
    {Psub f : ZFSet.{u}} (hPsub : Psub ∈ M) (hfM : f ∈ M) :
    ModelDef M 1 fun xs ↦
      ∃ ξ A : M, (xs 0).val = ZFSet.pair ξ.val A.val ∧
        ∀ s : M, s.val ∈ A.val ↔ s.val ∈ Psub ∧ ZFSet.pair s.val ξ.val ∉ f :=
  let htr := hM.isTransitiveClass
  ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    ModelDef.ex <| ModelDef.ex <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        (ModelDef.of_mem_const 0 ⟨Psub, hPsub⟩).and
        (mDef_pairMem_const htr ⟨f, hfM⟩ 0 2).not

private theorem fiber_compl_func {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    {δ : Ordinal.{u}} (hδM : δ.toZFSet ∈ M) {f : ZFSet.{u}} (hfM : f ∈ M)
    (hnone : ∀ ξ < δ, Psub.sep (fun s ↦ ZFSet.pair s ξ.toZFSet ∈ f) ∉ U) :
    let F := (δ.toZFSet.prod U).sep fun p ↦
      ∃ ξ A : M, p = ZFSet.pair ξ.val A.val ∧
        ∀ s : M, s.val ∈ A.val ↔ s.val ∈ Psub ∧ ZFSet.pair s.val ξ.val ∉ f
    F ∈ M ∧ ZFSet.IsFunc δ.toZFSet U F := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hFM : ((δ.toZFSet.prod U).sep fun p ↦
      ∃ ξ A : M, p = ZFSet.pair ξ.val A.val ∧
        ∀ s : M, s.val ∈ A.val ↔ s.val ∈ Psub ∧ ZFSet.pair s.val ξ.val ∉ f) ∈ M :=
    (mDef_fiber_compl_graph hM hU.Psub_mem hfM).sep_mem
      htr hM.satisfiesComprehension (hrud.prod_mem hδM hU.U_mem)
  refine ⟨hFM, ZFSet.sep_subset, fun a ha ↦ ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  have hξM : ξ.toZFSet ∈ M := htr.mem_of_mem hδM ha
  let A := Psub.sep fun s ↦ ZFSet.pair s ξ.toZFSet ∈ f
  have hAM : A ∈ M :=
    (ModelDef.congr (fun xs ↦ by simp) <|
      (mDef_pairMem_const htr ⟨f, hfM⟩ 1 0).fix ⟨ξ.toZFSet, hξM⟩ |>.relabel ![0]).sep_mem
      htr hM.satisfiesComprehension hU.Psub_mem
  have hAcU : Psub \ A ∈ U := (hU.ultra A hAM ZFSet.sep_subset).resolve_left (hnone ξ hξ)
  have hAcIff : ∀ s : M, s.val ∈ Psub \ A ↔ s.val ∈ Psub ∧ ZFSet.pair s.val ξ.toZFSet ∉ f :=
      fun s ↦ by
    simp only [ZFSet.mem_sdiff, A, ZFSet.mem_sep]
    exact ⟨fun ⟨hs, hn⟩ ↦ ⟨hs, fun h ↦ hn ⟨hs, h⟩⟩, fun ⟨hs, hn⟩ ↦ ⟨hs, fun ⟨_, h⟩ ↦ hn h⟩⟩
  refine ⟨Psub \ A, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hAcU⟩,
    ⟨ξ.toZFSet, hξM⟩, ⟨Psub \ A, htr.mem_of_mem hU.U_mem hAcU⟩, rfl, hAcIff⟩, fun B hB ↦ ?_⟩
  obtain ⟨_, ξ', B', hEq, hBIff⟩ := ZFSet.mem_sep.mp hB
  obtain ⟨hξEq, hBEq⟩ := ZFSet.pair_injective hEq
  refine ZFSet.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hsM : s ∈ M := htr.mem_of_mem (pfa_pairR_mem htr (htr.mem_of_mem hFM hB)) hs
    exact (hAcIff ⟨s, hsM⟩).mpr (hξEq ▸ (hBIff ⟨s, hsM⟩).mp (hBEq ▸ hs))
  · have hsM : s ∈ M := htr.mem_of_mem (htr.mem_of_mem hU.U_mem hAcU) hs
    exact hBEq.symm ▸ (hBIff ⟨s, hsM⟩).mpr (hξEq.symm ▸ (hAcIff ⟨s, hsM⟩).mp hs)

theorem IsSupercompactMeasure.exists_mem_of_lt_kappa {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    {α : Ordinal.{u}} (hα : α < κ) {f : ZFSet.{u}} (hfM : f ∈ M)
    (hf : ZFSet.IsFunc Psub α.toZFSet f) :
    ∃ ξ < α, Psub.sep (fun s ↦ ZFSet.pair s ξ.toZFSet ∈ f) ∈ U := by
  let htr := hM.isTransitiveClass
  by_contra! hnone
  have hαM : α.toZFSet ∈ M := hM.ord_mem_of_lt hα hU.κ_card.1
  obtain ⟨hFM, hFfunc⟩ := fiber_compl_func hM hU hαM hfM hnone
  obtain ⟨s, hs⟩ := hU.nonempty_of_mem (hU.complete α hα _ hFM hFfunc)
  obtain ⟨hsP, hall⟩ := ZFSet.mem_sep.mp hs
  obtain ⟨y, hsy, _⟩ := hf.2 s hsP
  have hyα : y ∈ α.toZFSet := (ZFSet.pair_mem_prod.mp (hf.1 hsy)).2
  obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyα
  obtain ⟨A, hξA, _⟩ := hFfunc.2 ξ.toZFSet hyα
  have hsA : s ∈ A := hall ξ hξ A hξA
  obtain ⟨_, _, _, hEq, hAIff⟩ := ZFSet.mem_sep.mp hξA
  obtain ⟨hξEq, hAEq⟩ := ZFSet.pair_injective hEq
  exact ((hAIff ⟨s, htr.mem_of_mem hU.Psub_mem hsP⟩).mp (hAEq ▸ hsA)).2 (hξEq ▸ hsy)

theorem IsSupercompactMeasure.exists_mem_of_modelCard_lt {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    {X f : ZFSet.{u}} (hXM : X ∈ M) (hXlt : M.modelCard X < κ) (hfM : f ∈ M)
    (hf : ZFSet.IsFunc Psub X f) :
    ∃ x ∈ X, Psub.sep (fun s ↦ ZFSet.pair s x ∈ f) ∈ U := by
  let hzf := hM.isZFModel
  obtain ⟨e, heM, heBij⟩ := hM.exists_bijection_modelCard hXM
  let α := M.modelCard X
  have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hXlt hU.κ_card.1
  let eInv := ZFSet.pfaIv X α.toZFSet e
  have heInvM : eInv ∈ M := hzf.pfaInv_mem hXM hαM heM
  have heInvBij : ZFSet.IsZFBijection X α.toZFSet eInv := ZFSet.pfaIv_isZFBij heBij
  let g := ZFSet.pfaCmp Psub α.toZFSet f eInv
  have hgM : g ∈ M := hzf.pfaComp_mem hU.Psub_mem hαM hfM heInvM
  have hgFunc : ZFSet.IsFunc Psub α.toZFSet g := ZFSet.zfComp_isFunc hf heInvBij.1
  obtain ⟨ξ, hξα, hξU⟩ := hU.exists_mem_of_lt_kappa hzf hXlt hgM hgFunc
  obtain ⟨x, hξx, _⟩ := heBij.1.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)
  have hxX : x ∈ X := (ZFSet.pair_mem_prod.mp (heBij.1.1 hξx)).2
  have hEq : Psub.sep (fun s ↦ ZFSet.pair s ξ.toZFSet ∈ g) =
      Psub.sep (fun s ↦ ZFSet.pair s x ∈ f) := ZFSet.ext fun s ↦ by
    simp only [ZFSet.mem_sep]
    refine and_congr_right fun hsP ↦ ⟨fun hsg ↦ ?_, fun hsx ↦ ?_⟩
    · obtain ⟨_, _, y, hsy, hyξ⟩ := ZFSet.pair_mem_zfComp_iff.mp hsg
      have hξy : ZFSet.pair ξ.toZFSet y ∈ e := (ZFSet.pair_mem_zfInv_iff.mp hyξ).2.2
      have hyx : y = x :=
        (heBij.1.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)).unique hξy hξx
      exact hyx ▸ hsy
    · exact ZFSet.pair_mem_zfComp_iff.mpr ⟨hsP, Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα,
        x, hsx, ZFSet.pair_mem_zfInv_iff.mpr
          ⟨hxX, Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα, hξx⟩⟩
  exact ⟨x, hxX, hEq ▸ hξU⟩

/-- **Fodor's Pressing-Down Lemma** for a supercompact measure `U` on `P_κ(λ)^M`. -/
theorem IsSupercompactMeasure.fodor {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    {f : ZFSet.{u}} (hfM : f ∈ M) (hf : ZFSet.IsFunc Psub lam.toZFSet f)
    (hreg : Psub.sep (fun s ↦ ∃ y, ZFSet.pair s y ∈ f ∧ y ∈ s) ∈ U) :
    ∃ β < lam, Psub.sep (fun s ↦ ZFSet.pair s β.toZFSet ∈ f) ∈ U := by
  let htr := hM.isTransitiveClass
  by_contra! hnone
  obtain ⟨hFM, hFfunc⟩ := fiber_compl_func hM hU hU.lam_card.1 hfM hnone
  have hdiag := hU.normal _ hFM hFfunc
  obtain ⟨s, hs⟩ := hU.nonempty_of_mem (hU.inter_mem hM hreg hdiag)
  obtain ⟨hs1, hs2⟩ := ZFSet.mem_inter.mp hs
  obtain ⟨hsP, y, hsy, hys⟩ := ZFSet.mem_sep.mp hs1
  obtain ⟨_, hnorm⟩ := ZFSet.mem_sep.mp hs2
  have hylam : y ∈ lam.toZFSet := (ZFSet.pair_mem_prod.mp (hf.1 hsy)).2
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hylam
  obtain ⟨A, hβA, _⟩ := hFfunc.2 β.toZFSet hylam
  have hsA : s ∈ A := hnorm β hβ hys A hβA
  obtain ⟨_, _, _, hEq, hAIff⟩ := ZFSet.mem_sep.mp hβA
  obtain ⟨hβEq, hAEq⟩ := ZFSet.pair_injective hEq
  exact ((hAIff ⟨s, htr.mem_of_mem hU.Psub_mem hsP⟩).mp (hAEq ▸ hsA)).2 (hβEq ▸ hsy)

/-- Helper: restricting an injection `f : s → α` to a subset `t ⊆ s` yields an injection
`t → α` inside `M`. -/
private theorem zfRestrict_isZFInjection {s t α f : ZFSet.{u}} (hts : t ⊆ s)
    (hfInj : ZFSet.IsZFInjection s α f) :
    ZFSet.IsZFInjection t α (ZFSet.zfRestrict f t) := by
  refine ⟨⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩
  · obtain ⟨hfw, a, hat, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
    exact ZFSet.pair_mem_prod.mpr ⟨hat, (ZFSet.pair_mem_prod.mp (hfInj.1.1 hfw)).2⟩
  · obtain ⟨b, hab, huniq⟩ := hfInj.1.2 a (hts ha)
    exact ⟨b, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hab, ha⟩,
      fun b' hb' ↦ huniq b' (ZFSet.pair_mem_zfRestrict_iff.mp hb').1⟩
  · have h1' := ZFSet.pair_mem_zfRestrict_iff.mp h1
    have h2' := ZFSet.pair_mem_zfRestrict_iff.mp h2
    exact hfInj.2 a₁ (hts h1'.2) a₂ (hts h2'.2) b h1'.1 h2'.1

/-- On a measure-1 set of `s ∈ P_κ(λ)^M`, the trace `s ∩ κ` is a von Neumann ordinal `< κ`. -/
theorem IsSupercompactMeasure.inter_kappa_ord_mem {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U) :
    Psub.sep (fun s ↦ (s ∩ κ.toZFSet).IsOrdinal ∧ s ∩ κ.toZFSet ∈ κ.toZFSet) ∈ U := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hκM : κ.toZFSet ∈ M := hU.κ_card.1
  have hlamM : lam.toZFSet ∈ M := hU.lam_card.1
  have hsub_mem : ∀ β < κ, Psub.sep (fun s ↦ β.toZFSet ⊆ s) ∈ U := fun β hβ ↦ by
    have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβ hκM
    let F := (β.toZFSet.prod U).sep fun p ↦
      ∃ ξ A : M, p = ZFSet.pair ξ.val A.val ∧ ∀ s : M, s.val ∈ A.val ↔ s.val ∈ Psub ∧ ξ.val ∈ s.val
    have hFM : F ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
          ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
            (ModelDef.of_mem_const 0 ⟨Psub, hU.Psub_mem⟩).and (ModelDef.of_mem 2 0)).sep_mem
        htr hzf.satisfiesComprehension (hrud.prod_mem hβM hU.U_mem)
    have hFfunc : ZFSet.IsFunc β.toZFSet U F := by
      refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      have hξM : ξ.toZFSet ∈ M := htr.mem_of_mem hβM ha
      have hA_U : Psub.sep (fun s ↦ ξ.toZFSet ∈ s) ∈ U :=
        hU.fine ξ ((hξ.trans hβ).trans_le hU.le_lam)
      refine ⟨_, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hA_U⟩,
        ⟨ξ.toZFSet, hξM⟩, ⟨_, htr.mem_of_mem hU.U_mem hA_U⟩, rfl,
        fun s ↦ by simp only [ZFSet.mem_sep]⟩, fun B hB ↦ ?_⟩
      obtain ⟨_, ξ', B', hEq, hBIff⟩ := ZFSet.mem_sep.mp hB
      obtain ⟨hξEq, hBEq⟩ := ZFSet.pair_injective hEq
      refine ZFSet.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hsM : s ∈ M := htr.mem_of_mem (pfa_pairR_mem htr (htr.mem_of_mem hFM hB)) hs
        exact ZFSet.mem_sep.mpr (hξEq ▸ (hBIff ⟨s, hsM⟩).mp (hBEq ▸ hs))
      · have hsM : s ∈ M := htr.mem_of_mem (htr.mem_of_mem hU.U_mem hA_U) hs
        exact hBEq.symm ▸ (hBIff ⟨s, hsM⟩).mpr (hξEq.symm ▸ ZFSet.mem_sep.mp hs)
    have hcomp := hU.complete β hβ F hFM hFfunc
    have hSetM : Psub.sep (fun s ↦ β.toZFSet ⊆ s) ∈ M :=
      (ModelDef.congr (fun xs ↦ by simp) <|
        ((uDef_sub.toModelDef htr).fix ⟨β.toZFSet, hβM⟩)).sep_mem
        htr hzf.satisfiesComprehension hU.Psub_mem
    refine hU.upward _ hcomp _ hSetM (fun s hs ↦ ?_) ZFSet.sep_subset
    obtain ⟨hsP, hall⟩ := ZFSet.mem_sep.mp hs
    refine ZFSet.mem_sep.mpr ⟨hsP, fun z hz ↦ ?_⟩
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨A, hξA, _⟩ := hFfunc.2 ξ.toZFSet hz
    obtain ⟨_, _, _, hEq, hAIff⟩ := ZFSet.mem_sep.mp hξA
    obtain ⟨hξEq, hAEq⟩ := ZFSet.pair_injective hEq
    exact hξEq ▸ ((hAIff ⟨s, htr.mem_of_mem hU.Psub_mem hsP⟩).mp (hAEq ▸ hall ξ hξ A hξA)).2
  let G := (lam.toZFSet.prod U).sep fun p ↦
    ∃ β A : M, p = ZFSet.pair β.val A.val ∧
      ((β.val ∈ κ.toZFSet ∧ ∀ s : M, s.val ∈ A.val ↔ s.val ∈ Psub ∧ β.val ⊆ s.val) ∨
       (β.val ∉ κ.toZFSet ∧ A.val = Psub))
  have hGM : G ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Subtype.ext_iff]) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ((ModelDef.of_mem_const 1 ⟨κ.toZFSet, hκM⟩).and <|
          ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
            (ModelDef.of_mem_const 0 ⟨Psub, hU.Psub_mem⟩).and
            ((uDef_sub.toModelDef htr).relabel ![2, 0])).or <|
        ((ModelDef.of_mem_const 1 ⟨κ.toZFSet, hκM⟩).not.and
          (ModelDef.of_const_eq 0 ⟨Psub, hU.Psub_mem⟩))).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hlamM hU.U_mem)
  have hGfunc : ZFSet.IsFunc lam.toZFSet U G := by
    refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    have hβM : β.toZFSet ∈ M := htr.mem_of_mem hlamM ha
    by_cases hβκ : β < κ
    · have hβκMem : β.toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβκ
      have hAU : Psub.sep (fun s ↦ β.toZFSet ⊆ s) ∈ U := hsub_mem β hβκ
      refine ⟨_, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hAU⟩,
        ⟨β.toZFSet, hβM⟩, ⟨_, htr.mem_of_mem hU.U_mem hAU⟩, rfl,
        .inl ⟨hβκMem, fun s ↦ by simp only [ZFSet.mem_sep]⟩⟩, fun B hB ↦ ?_⟩
      obtain ⟨_, β', B', hEq, hdisj⟩ := ZFSet.mem_sep.mp hB
      obtain ⟨hβEq, hBEq⟩ := ZFSet.pair_injective hEq
      rcases hdisj with ⟨_, hBIff⟩ | ⟨hnot, _⟩
      · refine ZFSet.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
        · have hsM : s ∈ M := htr.mem_of_mem (pfa_pairR_mem htr (htr.mem_of_mem hGM hB)) hs
          exact ZFSet.mem_sep.mpr (hβEq ▸ (hBIff ⟨s, hsM⟩).mp (hBEq ▸ hs))
        · have hsM : s ∈ M := htr.mem_of_mem (htr.mem_of_mem hU.U_mem hAU) hs
          exact hBEq.symm ▸ (hBIff ⟨s, hsM⟩).mpr (hβEq.symm ▸ ZFSet.mem_sep.mp hs)
      · exact (hnot (hβEq ▸ hβκMem)).elim
    · have hβnMem : β.toZFSet ∉ κ.toZFSet := fun h ↦ hβκ (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
      refine ⟨Psub, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hU.Psub_mem_U⟩,
        ⟨β.toZFSet, hβM⟩, ⟨Psub, hU.Psub_mem⟩, rfl, .inr ⟨hβnMem, rfl⟩⟩, fun B hB ↦ ?_⟩
      obtain ⟨_, β', B', hEq, hdisj⟩ := ZFSet.mem_sep.mp hB
      obtain ⟨hβEq, hBEq⟩ := ZFSet.pair_injective hEq
      rcases hdisj with ⟨hmem, _⟩ | ⟨_, hBP⟩
      · exact (hβnMem (hβEq.symm ▸ hmem)).elim
      · exact hBEq.trans hBP
  have hdiag := hU.normal G hGM hGfunc
  have hGoalM : Psub.sep (fun s ↦ (s ∩ κ.toZFSet).IsOrdinal ∧ s ∩ κ.toZFSet ∈ κ.toZFSet) ∈ M := by
    have h1 : ModelDef M 1 fun xs ↦
        ((xs 0).val ∩ κ.toZFSet).IsOrdinal ∧ (xs 0).val ∩ κ.toZFSet ∈ κ.toZFSet :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.inter_mem
            (xs 0).property hκM⟩, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ heq ▸ h⟩) <|
        ModelDef.ex <|
          ((((uDef_isInter.toModelDef htr).relabel ![1, 0, 2]).fix ⟨κ.toZFSet, hκM⟩).relabel
            ![1, 0]).and <|
          ((uDef_isOrd.toModelDef htr).relabel ![0]).and
            (ModelDef.of_mem_const 0 ⟨κ.toZFSet, hκM⟩)
    exact h1.sep_mem htr hzf.satisfiesComprehension hU.Psub_mem
  refine hU.upward _ hdiag _ hGoalM (fun s hs ↦ ?_) ZFSet.sep_subset
  obtain ⟨hsP, hnorm⟩ := ZFSet.mem_sep.mp hs
  have htr_sk : (s ∩ κ.toZFSet).IsTransitive := fun y hy z hzy ↦ by
    obtain ⟨hys, hyκ⟩ := ZFSet.mem_inter.mp hy
    obtain ⟨β, hβκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyκ
    obtain ⟨A, hβA, _⟩ := hGfunc.2 β.toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβκ.trans_le hU.le_lam))
    have hsA := hnorm β (hβκ.trans_le hU.le_lam) hys A hβA
    obtain ⟨_, _, _, hEq, hdisj⟩ := ZFSet.mem_sep.mp hβA
    obtain ⟨hβEq, hAEq⟩ := ZFSet.pair_injective hEq
    rcases hdisj with ⟨_, hAIff⟩ | ⟨hnot, _⟩
    · have hβsub : β.toZFSet ⊆ s :=
        hβEq ▸ ((hAIff ⟨s, htr.mem_of_mem hU.Psub_mem hsP⟩).mp (hAEq ▸ hsA)).2
      exact ZFSet.mem_inter.mpr ⟨hβsub hzy, (ZFSet.isOrdinal_toZFSet κ).isTransitive _ hyκ hzy⟩
    · exact (hnot (hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβκ)).elim
  have hord_sk : (s ∩ κ.toZFSet).IsOrdinal :=
    ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr ⟨htr_sk, fun y hy ↦
      ((ZFSet.isOrdinal_toZFSet κ).mem (ZFSet.mem_inter.mp hy).2).isTransitive⟩
  have hmem_κ : s ∩ κ.toZFSet ∈ κ.toZFSet := by
    have hle : (s ∩ κ.toZFSet).rank ≤ κ := Ordinal.toZFSet_subset_toZFSet_iff.mp <|
      hord_sk.toZFSet_rank_eq.symm ▸ fun _ hz ↦ (ZFSet.mem_inter.mp hz).2
    rcases lt_or_eq_of_le hle with hlt | hEqRank
    · exact hord_sk.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
    · exfalso
      have hEq : s ∩ κ.toZFSet = κ.toZFSet :=
        hord_sk.toZFSet_rank_eq.symm.trans (congrArg Ordinal.toZFSet hEqRank)
      obtain ⟨_, _, α, hακ, f, hfM, hfInj⟩ := (hU.mem_Psub_iff s).mp hsP
      have hκsub : κ.toZFSet ⊆ s := fun z hz ↦ (ZFSet.mem_inter.mp (hEq.symm ▸ hz)).1
      have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hακ hκM
      have hκle : κ ≤ α := by
        calc κ = M.modelCard κ.toZFSet :=
              (hM.modelCard_toZFSet_of_isInnerModelCardinal hU.κ_card).symm
          _ ≤ M.modelCard α.toZFSet :=
              (hM.modelCard_le_iff_exists_injection hκM hαM).mpr
                ⟨ZFSet.zfRestrict f κ.toZFSet, hzf.zfRestrict_mem hfM hκM,
                 zfRestrict_isZFInjection hκsub hfInj⟩
          _ ≤ α := hM.modelCard_toZFSet_le hαM
      exact not_lt_of_ge hκle hακ
  exact ZFSet.mem_sep.mpr ⟨hsP, hord_sk, hmem_κ⟩

/-- Projection of a supercompact measure `U` on `P_κ(μ)^M` down to `P_κ(lam)^M` (`κ ≤ lam ≤ μ`). -/
noncomputable def projectMeasure (M : ZFClass.{u}) (lam : Ordinal.{u})
    (Psub_μ U Psub_lam : ZFSet.{u}) : ZFSet.{u} :=
  (powersetM M Psub_lam).sep fun A ↦ Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ A) ∈ U

theorem mem_projectMeasure_iff {M : ZFClass.{u}} {lam : Ordinal.{u}}
    {Psub_μ U Psub_lam A : ZFSet.{u}} :
    A ∈ projectMeasure M lam Psub_μ U Psub_lam ↔
      A ⊆ Psub_lam ∧ A ∈ M ∧ Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ A) ∈ U := by
  simp only [projectMeasure, ZFSet.mem_sep, mem_powersetM_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

theorem IsSupercompactMeasure.project {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam μ : Ordinal.{u}} {Psub_μ U Psub_lam : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ μ Psub_μ U)
    (hκlam : κ ≤ lam) (hlamμ : lam ≤ μ) (hlamCard : M.IsInnerModelCardinal lam)
    (hPsub_lamM : Psub_lam ∈ M)
    (hPsub_lam : ∀ x, x ∈ Psub_lam ↔
      x ∈ M ∧ x ⊆ lam.toZFSet ∧ ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection x α.toZFSet f) :
    M.IsSupercompactMeasure κ lam Psub_lam (projectMeasure M lam Psub_μ U Psub_lam) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hlamM : lam.toZFSet ∈ M := hlamCard.1
  let W := projectMeasure M lam Psub_μ U Psub_lam
  have hWM : W ∈ M := by
    have hdef : ModelDef M 1 fun xs ↦ Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ (xs 0).val) ∈ U :=
      ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val]
        constructor
        · intro h
          refine ⟨⟨_, htr.mem_of_mem hU.U_mem h⟩, h, fun s ↦ ?_⟩
          simp only [ZFSet.mem_sep]
          exact and_congr_right fun _ ↦
            ⟨fun hm ↦ ⟨⟨_, hrud.inter_mem s.property hlamM⟩, rfl, hm⟩, fun ⟨_, he, hm⟩ ↦ he ▸ hm⟩
        · rintro ⟨B, hBU, hBiff⟩
          have hEq : B.val = Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ (xs 0).val) :=
              ZFSet.ext fun s ↦ by
            rw [ZFSet.mem_sep]
            constructor
            · intro hs
              obtain ⟨hsP, t, htEq, htm⟩ := (hBiff ⟨s, htr.mem_of_mem B.property hs⟩).mp hs
              exact ⟨hsP, htEq ▸ htm⟩
            · rintro ⟨hsP, hsm⟩
              have hsM : s ∈ M := htr.mem_of_mem hU.Psub_mem hsP
              exact (hBiff ⟨s, hsM⟩).mpr ⟨hsP, ⟨_, hrud.inter_mem hsM hlamM⟩, rfl, hsm⟩
          exact hEq ▸ hBU) <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨U, hU.U_mem⟩).and <|
          ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
            (ModelDef.of_mem_const 0 ⟨Psub_μ, hU.Psub_mem⟩).and <|
            ModelDef.ex <|
              ((((uDef_isInter.toModelDef htr).relabel ![1, 0, 2]).fix ⟨lam.toZFSet, hlamM⟩).relabel
                ![1, 0]).and (ModelDef.of_mem 0 3)
    exact hdef.sep_mem htr hM.satisfiesComprehension (hM.powersetM_mem hPsub_lamM)
  have hproj_mem : ∀ s ∈ Psub_μ, s ∩ lam.toZFSet ∈ Psub_lam := fun s hs ↦ by
    obtain ⟨hsM, _, α, hακ, f, hfM, hfInj⟩ := (hU.mem_Psub_iff s).mp hs
    exact (hPsub_lam _).mpr ⟨hrud.inter_mem hsM hlamM, fun _ h ↦ (ZFSet.mem_inter.mp h).2,
      α, hακ, ZFSet.zfRestrict f (s ∩ lam.toZFSet),
      hM.zfRestrict_mem hfM (hrud.inter_mem hsM hlamM),
      zfRestrict_isZFInjection (fun _ h ↦ (ZFSet.mem_inter.mp h).1) hfInj⟩
  have hpre_mem : ∀ A ∈ M, Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ A) ∈ M := fun A hAM ↦
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero]
      exact ⟨fun hm ↦ ⟨⟨_, hrud.inter_mem (xs 0).property hlamM⟩, rfl, hm⟩,
        fun ⟨_, he, hm⟩ ↦ he ▸ hm⟩) <|
      ModelDef.ex <|
        ((((uDef_isInter.toModelDef htr).relabel ![1, 0, 2]).fix ⟨lam.toZFSet, hlamM⟩).relabel
          ![1, 0]).and (ModelDef.of_mem_const 0 ⟨A, hAM⟩)).sep_mem
      htr hM.satisfiesComprehension hU.Psub_mem
  refine ⟨hU.omega0_lt, hκlam, hU.κ_card, hlamCard, hPsub_lamM, hWM, hPsub_lam,
    fun A hA ↦ (mem_projectMeasure_iff.mp hA).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_projectMeasure_iff.mpr ⟨fun _ h ↦ h, hPsub_lamM, ?_⟩
    have hEq : Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ Psub_lam) = Psub_μ :=
      ZFSet.ext fun s ↦ ⟨fun h ↦ ZFSet.sep_subset h, fun h ↦ ZFSet.mem_sep.mpr ⟨h, hproj_mem s h⟩⟩
    rw [hEq]; exact hU.Psub_mem_U
  · intro hemp
    have hEq : Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ (∅ : ZFSet.{u})) = ∅ :=
      ZFSet.ext fun s ↦ ⟨fun h ↦ (ZFSet.notMem_empty _ (ZFSet.mem_sep.mp h).2).elim,
        fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
    exact hU.empty_notMem (hEq ▸ (mem_projectMeasure_iff.mp hemp).2.2)
  · intro A hAM hAsub
    rcases hU.ultra (Psub_μ.sep fun s ↦ s ∩ lam.toZFSet ∈ A) (hpre_mem A hAM) ZFSet.sep_subset with
      h1 | h2
    · exact .inl (mem_projectMeasure_iff.mpr ⟨hAsub, hAM, h1⟩)
    · refine .inr (mem_projectMeasure_iff.mpr
        ⟨fun _ h ↦ (ZFSet.mem_sdiff.mp h).1, hrud.sdiff_mem hPsub_lamM hAM, ?_⟩)
      have hEq : Psub_μ \ Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ A) =
          Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ Psub_lam \ A) := ZFSet.ext fun s ↦ by
        simp only [ZFSet.mem_sdiff, ZFSet.mem_sep]
        exact ⟨fun ⟨hs, hn⟩ ↦ ⟨hs, hproj_mem s hs, fun hm ↦ hn ⟨hs, hm⟩⟩,
          fun ⟨hs, _, hn⟩ ↦ ⟨hs, fun ⟨_, hm⟩ ↦ hn hm⟩⟩
      exact hEq ▸ h2
  · intro A hA B hBM hAB hBsub
    refine mem_projectMeasure_iff.mpr ⟨hBsub, hBM, hU.upward _ (mem_projectMeasure_iff.mp hA).2.2
      _ (hpre_mem B hBM) (fun s hs ↦ ?_) ZFSet.sep_subset⟩
    obtain ⟨hsP, hm⟩ := ZFSet.mem_sep.mp hs
    exact ZFSet.mem_sep.mpr ⟨hsP, hAB hm⟩
  · intro α hα F hFM hFfunc
    have hαM : α.toZFSet ∈ M := hM.ord_mem_of_lt hα hU.κ_card.1
    let G := (α.toZFSet.prod U).sep fun p ↦
      ∃ ξ B : M, p = ZFSet.pair ξ.val B.val ∧ ∃ A : M, ZFSet.pair ξ.val A.val ∈ F ∧
        ∀ s : M, s.val ∈ B.val ↔ s.val ∈ Psub_μ ∧ s.val ∩ lam.toZFSet ∈ A.val
    have hGM : G ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine exists_congr fun ξ ↦ exists_congr fun B ↦ and_congr_right fun _ ↦
          exists_congr fun A ↦ and_congr_right fun _ ↦ forall_congr' fun s ↦ iff_congr Iff.rfl <|
            and_congr_right fun _ ↦
              ⟨fun h ↦ ⟨⟨_, hrud.inter_mem s.property hlamM⟩, rfl, h⟩, fun ⟨_, he, h⟩ ↦ he ▸ h⟩) <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
          ModelDef.ex <| (mDef_pairMem_const htr ⟨F, hFM⟩ 2 0).and <|
          ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
            (ModelDef.of_mem_const 0 ⟨Psub_μ, hU.Psub_mem⟩).and <|
            ModelDef.ex <|
              ((((uDef_isInter.toModelDef htr).relabel ![1, 0, 2]).fix ⟨lam.toZFSet, hlamM⟩).relabel
                ![1, 0]).and (ModelDef.of_mem 0 2)).sep_mem
        htr hM.satisfiesComprehension (hrud.prod_mem hαM hU.U_mem)
    have hGfunc : ZFSet.IsFunc α.toZFSet U G := by
      refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
      obtain ⟨A, haA, hAuniq⟩ := hFfunc.2 a ha
      have hAW : A ∈ W := (ZFSet.pair_mem_prod.mp (hFfunc.1 haA)).2
      obtain ⟨_, hAM, hpreU⟩ := mem_projectMeasure_iff.mp hAW
      refine ⟨Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ A), ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hpreU⟩, ⟨a, htr.mem_of_mem hαM ha⟩,
         ⟨_, htr.mem_of_mem hU.U_mem hpreU⟩, rfl, ⟨A, hAM⟩, haA,
         fun s ↦ by simp only [ZFSet.mem_sep]⟩, fun B hB ↦ ?_⟩
      obtain ⟨_, ξ', B', hEq, A', hξA', hBIff⟩ := ZFSet.mem_sep.mp hB
      obtain ⟨hξEq, hBEq⟩ := ZFSet.pair_injective hEq
      have hAEq : A'.val = A := hAuniq A'.val (hξEq ▸ hξA')
      refine ZFSet.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hsM : s ∈ M := htr.mem_of_mem (pfa_pairR_mem htr (htr.mem_of_mem hGM hB)) hs
        exact ZFSet.mem_sep.mpr (hAEq ▸ (hBIff ⟨s, hsM⟩).mp (hBEq ▸ hs))
      · have hsM : s ∈ M := htr.mem_of_mem (htr.mem_of_mem hU.U_mem hpreU) hs
        exact hBEq.symm ▸ (hBIff ⟨s, hsM⟩).mpr (hAEq.symm ▸ ZFSet.mem_sep.mp hs)
    have hSetM : Psub_lam.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val]
        constructor
        · intro h ξ hξ A hξA
          obtain ⟨o, ho, hoEq⟩ := Ordinal.mem_toZFSet_iff.mp hξ
          exact h o ho A.val (hoEq.symm ▸ hξA)
        · intro h ξ hξ A hξA
          exact h ⟨ξ.toZFSet, hM.ord_mem_of_lt hξ hαM⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
            ⟨A, pfa_pairR_mem htr (htr.mem_of_mem hFM hξA)⟩ hξA) <|
        ModelDef.all <| (ModelDef.of_mem_const 0 ⟨α.toZFSet, hαM⟩).imp <|
          ModelDef.all <| (mDef_pairMem_const htr ⟨F, hFM⟩ 1 0).imp (ModelDef.of_mem 2 0)).sep_mem
        htr hM.satisfiesComprehension hPsub_lamM
    refine mem_projectMeasure_iff.mpr ⟨ZFSet.sep_subset, hSetM,
      hU.upward _ (hU.complete α hα G hGM hGfunc) _ (hpre_mem _ hSetM) (fun s hs ↦ ?_)
        ZFSet.sep_subset⟩
    obtain ⟨hsP, hall⟩ := ZFSet.mem_sep.mp hs
    refine ZFSet.mem_sep.mpr ⟨hsP, ZFSet.mem_sep.mpr ⟨hproj_mem s hsP, fun ξ hξ A hξA ↦ ?_⟩⟩
    obtain ⟨B, hξB, _⟩ := hGfunc.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
    obtain ⟨_, _, _, hEq, A', hξA', hBIff⟩ := ZFSet.mem_sep.mp hξB
    obtain ⟨hξEq, hBEq⟩ := ZFSet.pair_injective hEq
    have hAEq : A'.val = A :=
      (hFfunc.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)).unique (hξEq ▸ hξA') hξA
    exact hAEq ▸ ((hBIff ⟨s, htr.mem_of_mem hU.Psub_mem hsP⟩).mp (hBEq ▸ hall ξ hξ B hξB)).2
  · intro β hβ
    have hβM : β.toZFSet ∈ M := hM.ord_mem_of_lt hβ hlamM
    have hSetM : Psub_lam.sep (fun x ↦ β.toZFSet ∈ x) ∈ M :=
      (ModelDef.of_const_mem ⟨β.toZFSet, hβM⟩ 0).sep_mem htr hM.satisfiesComprehension hPsub_lamM
    refine mem_projectMeasure_iff.mpr ⟨ZFSet.sep_subset, hSetM,
      hU.upward _ (hU.fine β (hβ.trans_le hlamμ)) _ (hpre_mem _ hSetM) (fun s hs ↦ ?_)
        ZFSet.sep_subset⟩
    obtain ⟨hsP, hβs⟩ := ZFSet.mem_sep.mp hs
    exact ZFSet.mem_sep.mpr ⟨hsP, ZFSet.mem_sep.mpr ⟨hproj_mem s hsP,
      ZFSet.mem_inter.mpr ⟨hβs, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ⟩⟩⟩
  · intro F hFM hFfunc
    have hμM : μ.toZFSet ∈ M := hU.lam_card.1
    let G := (μ.toZFSet.prod U).sep fun p ↦
      ∃ β B : M, p = ZFSet.pair β.val B.val ∧
        ((β.val ∈ lam.toZFSet ∧ ∃ A : M, ZFSet.pair β.val A.val ∈ F ∧
          ∀ s : M, s.val ∈ B.val ↔ s.val ∈ Psub_μ ∧ s.val ∩ lam.toZFSet ∈ A.val) ∨
         (β.val ∉ lam.toZFSet ∧ B.val = Psub_μ))
    have hGM : G ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
        refine exists_congr fun β ↦ exists_congr fun B ↦ and_congr_right fun _ ↦
          or_congr_left <| and_congr_right fun _ ↦ exists_congr fun A ↦
            and_congr_right fun _ ↦ forall_congr' fun s ↦ iff_congr Iff.rfl <|
              and_congr_right fun _ ↦
                ⟨fun h ↦ ⟨⟨_, hrud.inter_mem s.property hlamM⟩, rfl, h⟩, fun ⟨_, he, h⟩ ↦ he ▸ h⟩)
                    <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
          ((ModelDef.of_mem_const 1 ⟨lam.toZFSet, hlamM⟩).and <|
            ModelDef.ex <| (mDef_pairMem_const htr ⟨F, hFM⟩ 2 0).and <|
            ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
              (ModelDef.of_mem_const 0 ⟨Psub_μ, hU.Psub_mem⟩).and <|
              ModelDef.ex <|
                ((((uDef_isInter.toModelDef htr).relabel ![1, 0, 2]).fix
                  ⟨lam.toZFSet, hlamM⟩).relabel ![1, 0]).and (ModelDef.of_mem 0 2)).or <|
          ((ModelDef.of_mem_const 1 ⟨lam.toZFSet, hlamM⟩).not.and
            (ModelDef.of_const_eq 0 ⟨Psub_μ, hU.Psub_mem⟩))).sep_mem
        htr hM.satisfiesComprehension (hrud.prod_mem hμM hU.U_mem)
    have hGfunc : ZFSet.IsFunc μ.toZFSet U G := by
      refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
      obtain ⟨β, hβμ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      have hβM : β.toZFSet ∈ M := htr.mem_of_mem hμM ha
      by_cases hβlam : β < lam
      · have hβMem : β.toZFSet ∈ lam.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam
        obtain ⟨A, hβA, hAuniq⟩ := hFfunc.2 β.toZFSet hβMem
        have hAW : A ∈ W := (ZFSet.pair_mem_prod.mp (hFfunc.1 hβA)).2
        obtain ⟨_, hAM, hpreU⟩ := mem_projectMeasure_iff.mp hAW
        refine ⟨Psub_μ.sep (fun s ↦ s ∩ lam.toZFSet ∈ A), ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hpreU⟩, ⟨β.toZFSet, hβM⟩,
           ⟨_, htr.mem_of_mem hU.U_mem hpreU⟩, rfl, .inl ⟨hβMem, ⟨A, hAM⟩, hβA,
           fun s ↦ by simp only [ZFSet.mem_sep]⟩⟩, fun B hB ↦ ?_⟩
        obtain ⟨_, β', B', hEq, hdisj⟩ := ZFSet.mem_sep.mp hB
        obtain ⟨hβEq, hBEq⟩ := ZFSet.pair_injective hEq
        rcases hdisj with ⟨_, A', hβA', hBIff⟩ | ⟨hnot, _⟩
        · have hAEq : A'.val = A := hAuniq A'.val (hβEq ▸ hβA')
          refine ZFSet.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
          · have hsM : s ∈ M := htr.mem_of_mem (pfa_pairR_mem htr (htr.mem_of_mem hGM hB)) hs
            exact ZFSet.mem_sep.mpr (hAEq ▸ (hBIff ⟨s, hsM⟩).mp (hBEq ▸ hs))
          · have hsM : s ∈ M := htr.mem_of_mem (htr.mem_of_mem hU.U_mem hpreU) hs
            exact hBEq.symm ▸ (hBIff ⟨s, hsM⟩).mpr (hAEq.symm ▸ ZFSet.mem_sep.mp hs)
        · exact (hnot (hβEq ▸ hβMem)).elim
      · have hβnMem : β.toZFSet ∉ lam.toZFSet :=
          fun h ↦ hβlam (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
        refine ⟨Psub_μ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hU.Psub_mem_U⟩,
          ⟨β.toZFSet, hβM⟩, ⟨Psub_μ, hU.Psub_mem⟩, rfl, .inr ⟨hβnMem, rfl⟩⟩, fun B hB ↦ ?_⟩
        obtain ⟨_, β', B', hEq, hdisj⟩ := ZFSet.mem_sep.mp hB
        obtain ⟨hβEq, hBEq⟩ := ZFSet.pair_injective hEq
        rcases hdisj with ⟨hmem, _⟩ | ⟨_, hBP⟩
        · exact (hβnMem (hβEq.symm ▸ hmem)).elim
        · exact hBEq.trans hBP
    have hSetM : Psub_lam.sep (fun x ↦ ∀ β < lam, β.toZFSet ∈ x →
        ∀ A, ZFSet.pair β.toZFSet A ∈ F → x ∈ A) ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val]
        constructor
        · intro h β hβ hβx A hβA
          obtain ⟨o, ho, hoEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ
          exact h o ho (hoEq.symm ▸ hβx) A.val (hoEq.symm ▸ hβA)
        · intro h β hβ hβx A hβA
          exact h ⟨β.toZFSet, hM.ord_mem_of_lt hβ hlamM⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
            hβx ⟨A, pfa_pairR_mem htr (htr.mem_of_mem hFM hβA)⟩ hβA) <|
        ModelDef.all <| (ModelDef.of_mem_const 0 ⟨lam.toZFSet, hlamM⟩).imp <|
          (ModelDef.of_mem 0 1).imp <|
          ModelDef.all <| (mDef_pairMem_const htr ⟨F, hFM⟩ 1 0).imp (ModelDef.of_mem 2 0)).sep_mem
        htr hM.satisfiesComprehension hPsub_lamM
    refine mem_projectMeasure_iff.mpr ⟨ZFSet.sep_subset, hSetM,
      hU.upward _ (hU.normal G hGM hGfunc) _ (hpre_mem _ hSetM) (fun s hs ↦ ?_)
        ZFSet.sep_subset⟩
    obtain ⟨hsP, hnorm⟩ := ZFSet.mem_sep.mp hs
    refine ZFSet.mem_sep.mpr ⟨hsP, ZFSet.mem_sep.mpr ⟨hproj_mem s hsP, fun β hβ hβs A hβA ↦ ?_⟩⟩
    have hβs' : β.toZFSet ∈ s := (ZFSet.mem_inter.mp hβs).1
    obtain ⟨B, hβB, _⟩ := hGfunc.2 β.toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβ.trans_le hlamμ))
    obtain ⟨_, _, _, hEq, hdisj⟩ := ZFSet.mem_sep.mp hβB
    obtain ⟨hβEq, hBEq⟩ := ZFSet.pair_injective hEq
    rcases hdisj with ⟨_, A', hβA', hBIff⟩ | ⟨hnot, _⟩
    · have hAEq : A'.val = A :=
        (hFfunc.2 β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)).unique (hβEq ▸ hβA') hβA
      exact hAEq ▸ ((hBIff ⟨s, htr.mem_of_mem hU.Psub_mem hsP⟩).mp
        (hBEq ▸ hnorm β (hβ.trans_le hlamμ) hβs' B hβB)).2
    · exact (hnot (hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)).elim

end MeasureAPI

end ZFClass
