module

public import PaperLib.ModelTheory.MultiSorted.FlatStep

import PaperLib.ModelTheory.MultiSorted.Amalgamation
import PaperLib.ModelTheory.MultiSorted.Compactness

/-!
# Multi-Sorted Robinson Joint Consistency and Binary Craig Interpolation

This module proves the binary multi-sorted **Robinson Joint Consistency Theorem** and the binary
multi-sorted **Craig Interpolation Theorem** in both their sort-restricted
(`S₁`/`S₂`/`S₁ ∩ S₂`-flat) and full all-sorts (`Set.univ`, i.e., every `L₀`-sentence)
formulations, allowing empty sort carriers and empty structures, together with the symmetric
inconsistent-pair interpolation form.

## Main declarations

- `FirstOrder.MSLanguage.Sublanguage.exists_joint_expansion_flat`,
  `FirstOrder.MSLanguage.Sublanguage.exists_joint_expansion`: amalgamates a model `M₁` of `L₁` and
  a model `M₂` of `L₂` agreeing on `(S₁ ∩ S₂)`-flat (respectively all) sentences of `L₁ ⊓ L₂` into
  a single `(L₁ ⊔ L₂)`-structure satisfying the `S₁`-flat `L₁`-theory of `M₁` and `S₂`-flat
  `L₂`-theory of `M₂` (respectively full `L₁`- and `L₂`-theories).
- `FirstOrder.MSLanguage.Sublanguage.robinson_joint_consistency_flat`,
  `FirstOrder.MSLanguage.Sublanguage.robinson_joint_consistency`: binary multi-sorted Robinson
  Joint Consistency Theorem over `L₁ ⊓ L₂`.
- `FirstOrder.MSLanguage.Sublanguage.craig_interpolation_flat`,
  `FirstOrder.MSLanguage.Sublanguage.craig_interpolation`,
  `FirstOrder.MSLanguage.Sublanguage.craig_interpolation_inconsistent`: binary multi-sorted Craig
  Interpolation Theorem (sort-tracked `(S₁ ∩ S₂)`-flat, all-sorts, and symmetric inconsistent-pair
  forms).

## References

* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

section BinaryRobinsonAndCraig

/- Explicit universe variables parameterize symbol, sort, and variable universes. -/
universe u v w

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

private lemma realize_flatFormula_of_equiv_on {L' : MSLanguage.{u, v, w} S} {S' : Set S}
    (hL' : L'.IsSupportedOn S')
    {A B : S → Type (max u v w)} [strA : L'.MSStructure A] [strB : L'.MSStructure B]
    (e : ∀ s, s ∈ S' → A s ≃ B s)
    (hfun : ∀ {k : ℕ} {σ : Fin k → S} {s : S} (fn : L'.Functions k σ s)
      (hs : s ∈ S') (hσ : ∀ i, σ i ∈ S') (xs : ∀ i, A (σ i)),
      e s hs (strA.funMap fn xs) = strB.funMap fn (fun i ↦ e (σ i) (hσ i) (xs i)))
    (hrel : ∀ {k : ℕ} {σ : Fin k → S} (R : L'.Relations k σ)
      (hσ : ∀ i, σ i ∈ S') (xs : ∀ i, A (σ i)),
      xs ∈ strA.relMap R ↔ (fun i ↦ e (σ i) (hσ i) (xs i)) ∈ strB.relMap R) :
    ∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S')
      {φ : L'.MSBoundedFormula (fun _ ↦ Empty) Δ}, φ.IsFlatFormula S' →
      ∀ (xs : ∀ ⦃r⦄, BVar Δ r → A r),
      φ.Realize (fun _ ↦ Empty.elim) xs ↔
        φ.Realize (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ e r (hΔ r u) (xs u)) := by
  have ⟨hL'_fun, hL'_rel⟩ := isSupportedOn_iff.mp hL'
  have hterm : ∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S') {s : S}
      {t : L'.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s} (ht : t.HasSortSupport S')
      (xs : ∀ ⦃r⦄, BVar Δ r → A r),
      e s ht.out_mem (t.realize fun r ↦ Sum.elim Empty.elim (@xs r)) =
        t.realize (fun r ↦ Sum.elim Empty.elim fun u ↦ e r (hΔ r u) (xs u)) := by
    intro Δ hΔ s t ht xs
    induction ht with
    | var hs x =>
      cases x with
      | inl emp => exact emp.elim
      | inr u => rfl
    | @func k σ s hs fn ts _ ih =>
      have hσ : ∀ i, σ i ∈ S' := fun i ↦ (hL'_fun k σ s ⟨fn⟩).2 i
      change e s hs (strA.funMap fn fun i ↦ (ts i).realize _) =
        strB.funMap fn fun i ↦ (ts i).realize _
      have hsub : (fun i ↦ e (σ i) (hσ i) ((ts i).realize fun r ↦ Sum.elim Empty.elim (@xs r))) =
          fun i ↦ (ts i).realize
            (fun r ↦ Sum.elim Empty.elim fun u ↦ e r (hΔ r u) (xs u)) :=
        funext fun i ↦ ih i
      exact (hfun fn hs hσ _).trans (congrArg (strB.funMap fn) hsub)
  intro Δ hΔ φ hφ
  induction hφ with
  | falsum => intro _; rfl
  | equal ht₁ ht₂ =>
    intro xs
    rw [MSBoundedFormula.realize_equal, MSBoundedFormula.realize_equal,
      ← (e _ ht₁.out_mem).apply_eq_iff_eq, hterm hΔ ht₁ xs, hterm hΔ ht₂ xs]
  | @rel _ k σ R ts hts =>
    intro xs
    have hσ : ∀ i, σ i ∈ S' := fun i ↦ hL'_rel k σ ⟨R⟩ i
    rw [MSBoundedFormula.realize_rel, MSBoundedFormula.realize_rel]
    have hsub : (fun i ↦ e (σ i) (hσ i) ((ts i).realize fun r ↦ Sum.elim Empty.elim (@xs r))) =
        fun i ↦ (ts i).realize (fun r ↦ Sum.elim Empty.elim fun u ↦ e r (hΔ r u) (xs u)) :=
      funext fun i ↦ hterm hΔ (hts i) xs
    exact (hrel R hσ _).trans (Eq.to_iff (congrArg (· ∈ strB.relMap R) hsub))
  | imp _ _ ih₁ ih₂ =>
    intro xs
    exact imp_congr (ih₁ hΔ xs) (ih₂ hΔ xs)
  | @all Γ s₀ hs₀ _ _ ih =>
    intro xs
    have hΔ' : ∀ r, BVar (s₀ :: Γ) r → r ∈ S' := fun r u ↦ by
      cases u with | zero => exact hs₀ | succ w => exact hΔ r w
    rw [MSBoundedFormula.realize_all, MSBoundedFormula.realize_all]
    refine ⟨fun hall b ↦ ?_, fun hall a ↦ ?_⟩
    · have ha := (ih hΔ' (BVar.cons ((e s₀ hs₀).symm b) xs)).mp (hall ((e s₀ hs₀).symm b))
      convert ha using 1
      funext r u
      cases u with
      | zero => exact ((e s₀ hs₀).apply_symm_apply b).symm
      | succ _ => rfl
    · have hb := hall (e s₀ hs₀ a)
      refine (ih hΔ' (BVar.cons a xs)).mpr ?_
      convert hb using 1
      funext r u
      cases u <;> rfl

/-- Transports an `L'`-structure supported on `S'` from `N₀` to `N` along sort-wise equivalences
`e : ∀ s, s ∈ S' → N₀ s ≃ N s`. -/
@[instance_reducible]
private noncomputable def transportSupportedStructure {L' : MSLanguage.{u, v, w} S} {S' : Set S}
    (hL' : L'.IsSupportedOn S') {N₀ N : S → Type (max u v w)}
    (inst₀ : L'.MSStructure N₀) (e : ∀ s, s ∈ S' → N₀ s ≃ N s) :
    L'.MSStructure N where
  funMap {k σ s} fn xs :=
    e s ((isSupportedOn_iff.mp hL').1 k σ s ⟨fn⟩).1
      (inst₀.funMap fn fun i ↦
        (e (σ i) (((isSupportedOn_iff.mp hL').1 k σ s ⟨fn⟩).2 i)).symm (xs i))
  relMap {k σ} R :=
    { xs | (fun i ↦ (e (σ i) ((isSupportedOn_iff.mp hL').2 k σ ⟨R⟩ i)).symm (xs i)) ∈
        inst₀.relMap R }

private lemma realize_transportSupportedStructure_iff {L' : MSLanguage.{u, v, w} S} {S' : Set S}
    (hL' : L'.IsSupportedOn S') {N₀ N : S → Type (max u v w)}
    (inst₀ : L'.MSStructure N₀) (e : ∀ s, s ∈ S' → N₀ s ≃ N s)
    {φ : L'.MSSentence} (hφ : φ.IsFlatFormula S') :
    @MSSentence.Realize S L' N₀ inst₀ φ ↔
      @MSSentence.Realize S L' N (transportSupportedStructure hL' inst₀ e) φ := by
  let _ := inst₀; let _ := transportSupportedStructure hL' inst₀ e
  have h := realize_flatFormula_of_equiv_on hL' e
    (fun {_ σ s} fn hs hσ xs ↦ congrArg (e s hs) (congrArg (inst₀.funMap fn)
      (funext fun i ↦ ((e (σ i) (hσ i)).symm_apply_apply (xs i)).symm)))
    (fun {_ σ} R hσ xs ↦ by
      change xs ∈ inst₀.relMap R ↔
        (fun i ↦ (e (σ i) (hσ i)).symm (e (σ i) (hσ i) (xs i))) ∈ inst₀.relMap R
      simp only [_root_.Equiv.symm_apply_apply])
    (fun _ u ↦ by cases u) hφ BVar.elimNil
  have heq : (fun ⦃r : S⦄ (u : BVar [] r) ↦ e r (by cases u) (BVar.elimNil u)) = BVar.elimNil := by
    funext _ u; cases u
  rwa [heq] at h

/-- Binary amalgamation of a compatible `L₁`-structure and `L₂`-structure into an
`(L₁ ⊔ L₂)`-structure whose reducts recover `str₁` and `str₂`. -/
private noncomputable def exists_sup_amalgamate {L₁ L₂ : L.Sublanguage} {N : S → Type (max u v w)}
    (str₁ : L₁.toLanguage.MSStructure N) (str₂ : L₂.toLanguage.MSStructure N)
    (hcompat : Sublanguage.reduct (inf_le_left : L₁ ⊓ L₂ ≤ L₁) str₁ =
      Sublanguage.reduct (inf_le_right : L₁ ⊓ L₂ ≤ L₂) str₂) :
    Subtype fun instN : (L₁ ⊔ L₂).toLanguage.MSStructure N ↦
      @LHom.reduct S _ _ (Sublanguage.inclusion le_sup_left) N instN = str₁ ∧
      @LHom.reduct S _ _ (Sublanguage.inclusion le_sup_right) N instN = str₂ := by
  let Lbool : Bool → L.Sublanguage := fun b ↦ cond b L₁ L₂
  have hsup_eq : (⨆ b, Lbool b) = L₁ ⊔ L₂ := le_antisymm
    (iSup_le fun b ↦ by cases b <;> simp [Lbool, le_sup_left, le_sup_right])
    (sup_le (le_iSup Lbool true) (le_iSup Lbool false))
  let strBool : ∀ b, (Lbool b).toLanguage.MSStructure N :=
    fun b ↦ match b with | true => str₁ | false => str₂
  have hcompatBool : ∀ b₁ b₂,
      Sublanguage.reduct (inf_le_left : Lbool b₁ ⊓ Lbool b₂ ≤ Lbool b₁) (strBool b₁) =
        Sublanguage.reduct (inf_le_right : Lbool b₁ ⊓ Lbool b₂ ≤ Lbool b₂) (strBool b₂) := by
    intro b₁ b₂; cases b₁ <;> cases b₂
    · rfl
    · refine MSStructure.ext ?_ ?_
      · funext k σ s fn xs
        exact (congrArg (fun st : (L₁ ⊓ L₂).toLanguage.MSStructure N ↦
          st.funMap ⟨fn.val, fn.property.symm⟩ xs) hcompat).symm
      · funext k σ R
        exact (congrArg (fun st : (L₁ ⊓ L₂).toLanguage.MSStructure N ↦
          st.relMap ⟨R.val, R.property.symm⟩) hcompat).symm
    · exact hcompat
    · rfl
  let instSup := Sublanguage.amalgamate Lbool strBool
  refine ⟨Sublanguage.reduct hsup_eq.symm.le instSup, ?_, ?_⟩
  · change Sublanguage.reduct le_sup_left (Sublanguage.reduct hsup_eq.symm.le instSup) = str₁
    rw [Sublanguage.reduct_trans]
    exact Sublanguage.reduct_amalgamate Lbool strBool hcompatBool true
  · change Sublanguage.reduct le_sup_right (Sublanguage.reduct hsup_eq.symm.le instSup) = str₂
    rw [Sublanguage.reduct_trans]
    exact Sublanguage.reduct_amalgamate Lbool strBool hcompatBool false

/-- **Sort-Tracked Multi-Sorted Joint Expansion Lemma**: let `L₁, L₂ : L.Sublanguage` be supported
on sort sets `S₁, S₂ : Set S` (`L₁.sortSupport ⊆ S₁`, `L₂.sortSupport ⊆ S₂`). If `M₁` (an
`L₁`-structure) and `M₂` (an `L₂`-structure) are `(S₁ ∩ S₂)`-flat elementarily equivalent on
`L₁ ⊓ L₂`, then there exists an `(L₁ ⊔ L₂)`-structure `N` whose `L₁`-reduct satisfies the same
`S₁`-flat `L₁`-sentences as `M₁` and whose `L₂`-reduct satisfies the same `S₂`-flat `L₂`-sentences
as `M₂`. -/
theorem Sublanguage.exists_joint_expansion_flat {L₁ L₂ : L.Sublanguage} {S₁ S₂ : Set S}
    (hS₁ : L₁.sortSupport ⊆ S₁) (hS₂ : L₂.sortSupport ⊆ S₂)
    (M₁ M₂ : S → Type (max u v w))
    [instM₁ : L₁.toLanguage.MSStructure M₁] [instM₂ : L₂.toLanguage.MSStructure M₂]
    (heq : @FlatEquivalent S (L₁ ⊓ L₂).toLanguage (S₁ ∩ S₂) M₁ M₂
      ((Sublanguage.inclusion inf_le_left).reduct M₁)
      ((Sublanguage.inclusion inf_le_right).reduct M₂)) :
    ∃ (N : S → Type (max u v w)) (instN : (L₁ ⊔ L₂).toLanguage.MSStructure N),
      (∀ φ : L₁.toLanguage.MSSentence, φ.IsFlatFormula S₁ →
        (@MSSentence.Realize S L₁.toLanguage M₁ instM₁ φ ↔
          @MSSentence.Realize S L₁.toLanguage N
            (@LHom.reduct S _ _ (Sublanguage.inclusion le_sup_left) N instN) φ)) ∧
      (∀ ψ : L₂.toLanguage.MSSentence, ψ.IsFlatFormula S₂ →
        (@MSSentence.Realize S L₂.toLanguage M₂ instM₂ ψ ↔
          @MSSentence.Realize S L₂.toLanguage N
            (@LHom.reduct S _ _ (Sublanguage.inclusion le_sup_right) N instN) ψ)) := by
  classical
  have hL₁_supp : L₁.toLanguage.IsSupportedOn S₁ :=
    isSupportedOn_iff_sortSupport_subset.mpr (by rwa [← Sublanguage.sortSupport_def])
  have hL₂_supp : L₂.toLanguage.IsSupportedOn S₂ :=
    isSupportedOn_iff_sortSupport_subset.mpr (by rwa [← Sublanguage.sortSupport_def])
  have ⟨hL₁_fun, hL₁_rel⟩ := isSupportedOn_iff.mp hL₁_supp
  have ⟨hL₂_fun, hL₂_rel⟩ := isSupportedOn_iff.mp hL₂_supp
  obtain ⟨N₁, N₂, instN₁, instN₂, e, hN₁, hN₂, hfun_eq, hrel_eq⟩ :=
    Sublanguage.exists_amalgamated_extensions_on_sortSupport M₁ M₂ heq
  let N (s : S) : Type (max u v w) := if s ∈ S₁ then N₁ s else N₂ s
  let e₁ (s : S) (hs : s ∈ S₁) : N₁ s ≃ N s :=
    _root_.Equiv.cast (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
  let e₂ (s : S) (hs₂ : s ∈ S₂) : N₂ s ≃ N s :=
    if hs₁ : s ∈ S₁ then
      (e s ⟨hs₁, hs₂⟩).symm.trans
        (_root_.Equiv.cast (ite_eq_left_iff.mpr fun h ↦ absurd hs₁ h).symm)
    else
      _root_.Equiv.cast (ite_eq_right_iff.mpr fun h ↦ absurd h hs₁).symm
  have he_compat : ∀ (s : S) (hs₁ : s ∈ S₁) (hs₂ : s ∈ S₂) (x : N₁ s),
      e₂ s hs₂ (e s ⟨hs₁, hs₂⟩ x) = e₁ s hs₁ x := fun s hs₁ hs₂ x ↦ by
    dsimp only [e₂, e₁]; rw [dite_eq_left_of_eq_true (eq_true hs₁)]; simp
  let str₁ := transportSupportedStructure hL₁_supp instN₁ e₁
  let str₂ := transportSupportedStructure hL₂_supp instN₂ e₂
  have hcompat₁₂ : Sublanguage.reduct (inf_le_left : L₁ ⊓ L₂ ≤ L₁) str₁ =
      Sublanguage.reduct (inf_le_right : L₁ ⊓ L₂ ≤ L₂) str₂ := by
    refine MSStructure.ext ?_ ?_
    · funext k σ s fn₀ xs
      let fn₁ := (Sublanguage.inclusion (L₁ := L₁ ⊓ L₂) inf_le_left).onFunction fn₀
      let fn₂ := (Sublanguage.inclusion (L₁ := L₁ ⊓ L₂) inf_le_right).onFunction fn₀
      have hs₁ := (hL₁_fun k σ s ⟨fn₁⟩).1; have hσ₁ := (hL₁_fun k σ s ⟨fn₁⟩).2
      have hs₂ := (hL₂_fun k σ s ⟨fn₂⟩).1; have hσ₂ := (hL₂_fun k σ s ⟨fn₂⟩).2
      change e₁ s hs₁ (instN₁.funMap fn₁ fun i ↦ (e₁ (σ i) (hσ₁ i)).symm (xs i)) =
        e₂ s hs₂ (instN₂.funMap fn₂ fun i ↦ (e₂ (σ i) (hσ₂ i)).symm (xs i))
      rw [← he_compat s hs₁ hs₂, hfun_eq fn₀ ⟨hs₁, hs₂⟩ fun i ↦ ⟨hσ₁ i, hσ₂ i⟩]
      congr 2; funext i; apply (e₂ (σ i) (hσ₂ i)).injective
      rw [he_compat (σ i) (hσ₁ i) (hσ₂ i), (e₁ (σ i) (hσ₁ i)).apply_symm_apply,
        (e₂ (σ i) (hσ₂ i)).apply_symm_apply]
    · funext k σ R₀; ext xs
      let R₁ := (Sublanguage.inclusion (L₁ := L₁ ⊓ L₂) inf_le_left).onRelation R₀
      let R₂ := (Sublanguage.inclusion (L₁ := L₁ ⊓ L₂) inf_le_right).onRelation R₀
      have hσ₁ := hL₁_rel k σ ⟨R₁⟩; have hσ₂ := hL₂_rel k σ ⟨R₂⟩
      change (fun i ↦ (e₁ (σ i) (hσ₁ i)).symm (xs i)) ∈ instN₁.relMap R₁ ↔
        (fun i ↦ (e₂ (σ i) (hσ₂ i)).symm (xs i)) ∈ instN₂.relMap R₂
      rw [hrel_eq R₀ fun i ↦ ⟨hσ₁ i, hσ₂ i⟩]
      suffices (fun i ↦ e (σ i) ⟨hσ₁ i, hσ₂ i⟩ ((e₁ (σ i) (hσ₁ i)).symm (xs i))) =
          fun i ↦ (e₂ (σ i) (hσ₂ i)).symm (xs i) by rw [this]
      funext i; apply (e₂ (σ i) (hσ₂ i)).injective
      rw [he_compat (σ i) (hσ₁ i) (hσ₂ i), (e₁ (σ i) (hσ₁ i)).apply_symm_apply,
        (e₂ (σ i) (hσ₂ i)).apply_symm_apply]
  obtain ⟨instN, hred₁, hred₂⟩ := exists_sup_amalgamate str₁ str₂ hcompat₁₂
  refine ⟨N, instN, fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [hred₁]; exact (hN₁ φ).trans (realize_transportSupportedStructure_iff hL₁_supp instN₁ e₁ hφ)
  · rw [hred₂]; exact (hN₂ ψ).trans (realize_transportSupportedStructure_iff hL₂_supp instN₂ e₂ hψ)

/-- **Multi-Sorted Joint Expansion Lemma (All Sorts)**: if `M₁` (an `L₁`-structure) and `M₂` (an
`L₂`-structure) satisfy the same `(L₁ ⊓ L₂)`-sentences, then there exists an `(L₁ ⊔ L₂)`-structure
`N` whose `L₁`-reduct is elementarily equivalent to `M₁` and whose `L₂`-reduct is elementarily
equivalent to `M₂`. -/
theorem Sublanguage.exists_joint_expansion {L₁ L₂ : L.Sublanguage}
    (M₁ M₂ : S → Type (max u v w))
    [instM₁ : L₁.toLanguage.MSStructure M₁] [instM₂ : L₂.toLanguage.MSStructure M₂]
    (heq : ∀ θ : (L₁ ⊓ L₂).toLanguage.MSSentence,
      @MSSentence.Realize S (L₁ ⊓ L₂).toLanguage M₁
        ((Sublanguage.inclusion inf_le_left).reduct M₁) θ ↔
      @MSSentence.Realize S (L₁ ⊓ L₂).toLanguage M₂
        ((Sublanguage.inclusion inf_le_right).reduct M₂) θ) :
    ∃ (N : S → Type (max u v w)) (instN : (L₁ ⊔ L₂).toLanguage.MSStructure N),
      (∀ φ : L₁.toLanguage.MSSentence,
        @MSSentence.Realize S L₁.toLanguage M₁ instM₁ φ ↔
          @MSSentence.Realize S L₁.toLanguage N
            (@LHom.reduct S _ _ (Sublanguage.inclusion le_sup_left) N instN) φ) ∧
      (∀ ψ : L₂.toLanguage.MSSentence,
        @MSSentence.Realize S L₂.toLanguage M₂ instM₂ ψ ↔
          @MSSentence.Realize S L₂.toLanguage N
            (@LHom.reduct S _ _ (Sublanguage.inclusion le_sup_right) N instN) ψ) := by
  have heq_univ : @FlatEquivalent S (L₁ ⊓ L₂).toLanguage (univ ∩ univ) M₁ M₂
      ((Sublanguage.inclusion inf_le_left).reduct M₁)
      ((Sublanguage.inclusion inf_le_right).reduct M₂) :=
    (@flatEquivalent_iff S (L₁ ⊓ L₂).toLanguage (univ ∩ univ) M₁ M₂
      ((Sublanguage.inclusion inf_le_left).reduct M₁)
      ((Sublanguage.inclusion inf_le_right).reduct M₂)).mpr fun θ _ ↦ heq θ
  obtain ⟨N, instN, h₁, h₂⟩ :=
    Sublanguage.exists_joint_expansion_flat (subset_univ _) (subset_univ _) M₁ M₂ heq_univ
  exact ⟨N, instN,
    fun φ ↦ h₁ φ (MSBoundedFormula.isFlatFormula_univ φ),
    fun ψ ↦ h₂ ψ (MSBoundedFormula.isFlatFormula_univ ψ)⟩

/-- Semantic entailment `T ⊨ᵇ φ` for an `L'`-sentence `φ` reduces to ordinary sentence satisfaction
across all `L'`-models of `T`. -/
@[grind =] lemma MSTheory.modelsBoundedFormula_sentence_iff {L' : MSLanguage.{u, v, w} S}
    {T : L'.MSTheory} {φ : L'.MSSentence} :
    (T ⊨ᵇ φ) ↔ ∀ (M₀ : S → Type (max u v w)) [L'.MSStructure M₀], M₀ ⊨ T → M₀ ⊨ φ := by
  refine ⟨fun h M₀ _ hM₀ ↦ h M₀ hM₀ (fun _ ↦ Empty.elim) BVar.elimNil,
    fun h M₀ _ hM₀ v xs ↦ ?_⟩
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
  have hxs : xs = BVar.elimNil := BVar.eq_elimNil xs
  rw [hv, hxs]
  exact h M₀ hM₀

private lemma isSatisfiable_union_onTheory_of_forall_conj {L₀ L' : MSLanguage.{u, v, w} S}
    (ϕ : L₀ →ᴸ L') {T : L'.MSTheory} {C : Set L₀.MSSentence}
    (hconj : ∀ l : List L₀.MSSentence, (∀ θ ∈ l, θ ∈ C) →
      ∃ M : S → Type (max u v w), ∃ str : L'.MSStructure M,
        @MSTheory.Models S L' M str T ∧
        @MSSentence.Realize S L₀ M (@LHom.reduct S _ _ ϕ M str) (MSBoundedFormula.listInf l)) :
    MSTheory.IsSatisfiable (T ∪ ϕ.onTheory C) := by
  classical
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
  intro F hF
  let F_c : Finset L'.MSSentence := F.filter fun χ ↦ χ ∈ ϕ.onTheory C
  choose θf hθf_in hθf_eq using fun χ : ↥F_c ↦ (Finset.mem_filter.mp χ.property).2
  let l := F_c.attach.toList.map θf
  obtain ⟨M, str, hMT, hMl⟩ := hconj l fun θ hθ ↦ by
    rcases List.mem_map.mp hθ with ⟨χ, _, rfl⟩; exact hθf_in χ
  refine ⟨M, str, fun χ hχ ↦ ?_⟩
  rcases hF hχ with hT | hC
  · exact hMT χ hT
  · have hχ_fc : χ ∈ F_c := Finset.mem_filter.mpr ⟨hχ, hC⟩
    have heq_χ : ϕ.onSentence (θf ⟨χ, hχ_fc⟩) = χ := hθf_eq ⟨χ, hχ_fc⟩
    let _ := str; let _ : L₀.MSStructure M := ϕ.reduct M
    have _ : ϕ.IsExpansionOn M := LHom.isExpansionOn_reduct ϕ M
    rw [← heq_χ, ϕ.realize_onSentence]
    change MSBoundedFormula.Realize (MSBoundedFormula.listInf l) (fun _ ↦ Empty.elim) BVar.elimNil
      at hMl
    rw [MSBoundedFormula.realize_listInf] at hMl
    exact hMl _ (List.mem_map.mpr ⟨⟨χ, hχ_fc⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)

/-- **Multi-Sorted Robinson Joint Consistency Theorem (Sort-Tracked Form)**: let
`L₁, L₂ : L.Sublanguage` satisfy `L₁.sortSupport ⊆ S₁` and `L₂.sortSupport ⊆ S₂`, let
`T₁ : L₁.toLanguage.MSTheory` be `S₁`-flat (`∀ φ ∈ T₁, φ.IsFlatFormula S₁`) and
`T₂ : L₂.toLanguage.MSTheory` be `S₂`-flat (`∀ ψ ∈ T₂, ψ.IsFlatFormula S₂`), and assume there is
no `(S₁ ∩ S₂)`-flat sentence `θ` in `(L₁ ⊓ L₂).toLanguage` such that `T₁ ⊨ᵇ i₁(θ)` and
`T₂ ⊨ᵇ i₂(∼θ)`. Then the combined theory `j₁ '' T₁ ∪ j₂ '' T₂` in `(L₁ ⊔ L₂).toLanguage` is
satisfiable. -/
theorem Sublanguage.robinson_joint_consistency_flat {L₁ L₂ : L.Sublanguage} {S₁ S₂ : Set S}
    (hS₁ : L₁.sortSupport ⊆ S₁) (hS₂ : L₂.sortSupport ⊆ S₂)
    {T₁ : L₁.toLanguage.MSTheory} {T₂ : L₂.toLanguage.MSTheory}
    (hT₁_flat : ∀ φ ∈ T₁, φ.IsFlatFormula S₁)
    (hT₂_flat : ∀ ψ ∈ T₂, ψ.IsFlatFormula S₂)
    (hno_sep : ¬ ∃ θ : (L₁ ⊓ L₂).toLanguage.MSSentence, θ.IsFlatFormula (S₁ ∩ S₂) ∧
      (T₁ ⊨ᵇ (Sublanguage.inclusion inf_le_left).onSentence θ) ∧
      (T₂ ⊨ᵇ (Sublanguage.inclusion inf_le_right).onSentence (∼θ))) :
    MSTheory.IsSatisfiable
      ((Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left).onTheory T₁ ∪
        (Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right).onTheory T₂) := by
  classical
  let L₀ := (L₁ ⊓ L₂).toLanguage
  let S₀ : Set S := S₁ ∩ S₂
  let i₁ : L₀ →ᴸ L₁.toLanguage := Sublanguage.inclusion inf_le_left
  let i₂ : L₀ →ᴸ L₂.toLanguage := Sublanguage.inclusion inf_le_right
  let C₁ : Set L₀.MSSentence := { θ | θ.IsFlatFormula S₀ ∧ (T₁ ⊨ᵇ i₁.onSentence θ) }
  have hsat₂ : MSTheory.IsSatisfiable (T₂ ∪ i₂.onTheory C₁) := by
    refine isSatisfiable_union_onTheory_of_forall_conj i₂ fun l hl ↦ ?_
    let θ_conj : L₀.MSSentence := MSBoundedFormula.listInf l
    have hθ_flat : θ_conj.IsFlatFormula S₀ :=
      MSBoundedFormula.IsFlatFormula.listInf fun θ hθ ↦ (hl θ hθ).1
    have hT₁_θ : T₁ ⊨ᵇ i₁.onSentence θ_conj := by
      rw [MSTheory.modelsBoundedFormula_sentence_iff]
      intro M₁ str₁ hM₁
      let _ : L₀.MSStructure M₁ := i₁.reduct M₁
      have _ : i₁.IsExpansionOn M₁ := LHom.isExpansionOn_reduct i₁ M₁
      rw [i₁.realize_onSentence]
      change MSBoundedFormula.Realize θ_conj (fun _ ↦ Empty.elim) BVar.elimNil
      rw [MSBoundedFormula.realize_listInf]
      exact fun θ hθ ↦ (i₁.realize_onSentence θ).mp
        (MSTheory.modelsBoundedFormula_sentence_iff.mp (hl θ hθ).2 M₁ hM₁)
    by_contra hnsat
    refine hno_sep ⟨θ_conj, hθ_flat, hT₁_θ,
      MSTheory.modelsBoundedFormula_sentence_iff.mpr fun M₂ str₂ hM₂ ↦ ?_⟩
    let _ : L₀.MSStructure M₂ := i₂.reduct M₂
    have _ : i₂.IsExpansionOn M₂ := LHom.isExpansionOn_reduct i₂ M₂
    rw [i₂.realize_onSentence, MSSentence.realize_not]
    exact fun hM₂_θ ↦ hnsat ⟨M₂, str₂, hM₂, hM₂_θ⟩
  obtain ⟨M₂, instM₂, hM₂⟩ := hsat₂
  let red₂₀ : L₀.MSStructure M₂ := @LHom.reduct S _ _ i₂ M₂ instM₂
  let Th₂ : Set L₀.MSSentence :=
    { θ | θ.IsFlatFormula S₀ ∧ @MSSentence.Realize S L₀ M₂ red₂₀ θ }
  have hsat₁ : MSTheory.IsSatisfiable (T₁ ∪ i₁.onTheory Th₂) := by
    refine isSatisfiable_union_onTheory_of_forall_conj i₁ fun l hl ↦ ?_
    let θ_conj : L₀.MSSentence := MSBoundedFormula.listInf l
    have hθ_flat : θ_conj.IsFlatFormula S₀ :=
      MSBoundedFormula.IsFlatFormula.listInf fun θ hθ ↦ (hl θ hθ).1
    have hM₂_θ : @MSSentence.Realize S L₀ M₂ red₂₀ θ_conj := by
      let _ := red₂₀
      change MSBoundedFormula.Realize θ_conj (fun _ ↦ Empty.elim) BVar.elimNil
      rw [MSBoundedFormula.realize_listInf]
      exact fun θ hθ ↦ (hl θ hθ).2
    by_contra hnsat
    have hneg_in_C₁ : ∼θ_conj ∈ C₁ := by
      refine ⟨hθ_flat.not, MSTheory.modelsBoundedFormula_sentence_iff.mpr fun M₁ str₁ hM₁ ↦ ?_⟩
      let _ : L₀.MSStructure M₁ := i₁.reduct M₁
      have _ : i₁.IsExpansionOn M₁ := LHom.isExpansionOn_reduct i₁ M₁
      rw [i₁.realize_onSentence, MSSentence.realize_not]
      exact fun hM₁_θ ↦ hnsat ⟨M₁, str₁, hM₁, hM₁_θ⟩
    let _ := instM₂; let _ := red₂₀
    have _ : i₂.IsExpansionOn M₂ := LHom.isExpansionOn_reduct i₂ M₂
    exact ((i₂.realize_onSentence (∼θ_conj)).mp (hM₂ _ (Or.inr ⟨∼θ_conj, hneg_in_C₁, rfl⟩))) hM₂_θ
  obtain ⟨M₁, instM₁, hM₁⟩ := hsat₁
  let red₁₀ : L₀.MSStructure M₁ := @LHom.reduct S _ _ i₁ M₁ instM₁
  have heq : @FlatEquivalent S L₀ S₀ M₁ M₂ red₁₀ red₂₀ := by
    rw [@flatEquivalent_iff S L₀ S₀ M₁ M₂ red₁₀ red₂₀]
    intro θ hθ
    let _ := instM₁; let _ := red₁₀
    have _ : i₁.IsExpansionOn M₁ := LHom.isExpansionOn_reduct i₁ M₁
    refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ (i₁.realize_onSentence θ).mp (hM₁ _ (Or.inr ⟨θ, ⟨hθ, h₂⟩, rfl⟩))⟩
    by_contra hn₂
    exact ((i₁.realize_onSentence (∼θ)).mp (hM₁ _ (Or.inr ⟨∼θ, ⟨hθ.not, hn₂⟩, rfl⟩))) h₁
  obtain ⟨N, instN, hN₁, hN₂⟩ :=
    @Sublanguage.exists_joint_expansion_flat S L L₁ L₂ S₁ S₂ hS₁ hS₂ M₁ M₂ instM₁ instM₂ heq
  let j₁ := Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left
  let j₂ := Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right
  refine ⟨N, instN, fun χ hχ ↦ ?_⟩
  rcases hχ with ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩
  · let _ := instN; let _ : L₁.toLanguage.MSStructure N := j₁.reduct N
    have _ : j₁.IsExpansionOn N := LHom.isExpansionOn_reduct j₁ N
    rw [j₁.realize_onSentence]
    exact (hN₁ φ (hT₁_flat φ hφ)).mp (hM₁ φ (Or.inl hφ))
  · let _ := instN; let _ : L₂.toLanguage.MSStructure N := j₂.reduct N
    have _ : j₂.IsExpansionOn N := LHom.isExpansionOn_reduct j₂ N
    rw [j₂.realize_onSentence]
    exact (hN₂ ψ (hT₂_flat ψ hψ)).mp (hM₂ ψ (Or.inl hψ))

/-- **Multi-Sorted Robinson Joint Consistency Theorem**: if `T₁ : L₁.toLanguage.MSTheory` and
`T₂ : L₂.toLanguage.MSTheory` cannot be separated by any sentence `θ` in `(L₁ ⊓ L₂).toLanguage`,
then `j₁ '' T₁ ∪ j₂ '' T₂` is satisfiable in `(L₁ ⊔ L₂).toLanguage`. -/
theorem Sublanguage.robinson_joint_consistency {L₁ L₂ : L.Sublanguage}
    {T₁ : L₁.toLanguage.MSTheory} {T₂ : L₂.toLanguage.MSTheory}
    (hno_sep : ¬ ∃ θ : (L₁ ⊓ L₂).toLanguage.MSSentence,
      (T₁ ⊨ᵇ (Sublanguage.inclusion inf_le_left).onSentence θ) ∧
      (T₂ ⊨ᵇ (Sublanguage.inclusion inf_le_right).onSentence (∼θ))) :
    MSTheory.IsSatisfiable
      ((Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left).onTheory T₁ ∪
        (Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right).onTheory T₂) :=
  Sublanguage.robinson_joint_consistency_flat (subset_univ _) (subset_univ _)
    (fun φ _ ↦ MSBoundedFormula.isFlatFormula_univ φ)
    (fun ψ _ ↦ MSBoundedFormula.isFlatFormula_univ ψ)
    fun ⟨θ, _, h₁, h₂⟩ ↦ hno_sep ⟨θ, h₁, h₂⟩

/-- **Multi-Sorted Craig Interpolation Theorem (Sort-Tracked Form)**: let
`L₁, L₂ : L.Sublanguage` satisfy `L₁.sortSupport ⊆ S₁` and `L₂.sortSupport ⊆ S₂`, let `φ₁` be an
`S₁`-flat `L₁`-sentence and `φ₂` be an `S₂`-flat `L₂`-sentence, and suppose `φ₁` semantically
entails `φ₂` in `(L₁ ⊔ L₂).toLanguage` (across all structures, allowing empty sorts). Then there
exists an `(S₁ ∩ S₂)`-flat sentence `θ` in `(L₁ ⊓ L₂).toLanguage` such that `φ₁` entails `θ` in
`L₁` and `θ` entails `φ₂` in `L₂`. -/
theorem Sublanguage.craig_interpolation_flat {L₁ L₂ : L.Sublanguage} {S₁ S₂ : Set S}
    (hS₁ : L₁.sortSupport ⊆ S₁) (hS₂ : L₂.sortSupport ⊆ S₂)
    {φ₁ : L₁.toLanguage.MSSentence} {φ₂ : L₂.toLanguage.MSSentence}
    (hφ₁ : φ₁.IsFlatFormula S₁) (hφ₂ : φ₂.IsFlatFormula S₂)
    (hent : ({(Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left).onSentence φ₁} :
      (L₁ ⊔ L₂).toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right).onSentence φ₂) :
    ∃ θ : (L₁ ⊓ L₂).toLanguage.MSSentence,
      θ.IsFlatFormula (S₁ ∩ S₂) ∧
      (({φ₁} : L₁.toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion inf_le_left).onSentence θ) ∧
      (({(Sublanguage.inclusion inf_le_right).onSentence θ} : L₂.toLanguage.MSTheory) ⊨ᵇ φ₂) := by
  classical
  by_contra hno
  have hno_sep : ¬ ∃ θ : (L₁ ⊓ L₂).toLanguage.MSSentence, θ.IsFlatFormula (S₁ ∩ S₂) ∧
      (({φ₁} : L₁.toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion inf_le_left).onSentence θ) ∧
      (({∼φ₂} : L₂.toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion inf_le_right).onSentence (∼θ)) := by
    rintro ⟨θ, hθ_flat, h₁, h₂⟩
    apply hno
    refine ⟨θ, hθ_flat, h₁, MSTheory.modelsBoundedFormula_sentence_iff.mpr fun M₂ str₂ hM₂ ↦ ?_⟩
    by_contra hnφ₂
    have hnθ : M₂ ⊨ (Sublanguage.inclusion inf_le_right).onSentence (∼θ) :=
      MSTheory.modelsBoundedFormula_sentence_iff.mp h₂ M₂ fun χ hχ ↦ by
        rcases mem_singleton_iff.mp hχ with rfl; exact hnφ₂
    let _ : (L₁ ⊓ L₂).toLanguage.MSStructure M₂ :=
      (Sublanguage.inclusion inf_le_right).reduct M₂
    have _ : (Sublanguage.inclusion (L₁ := L₁ ⊓ L₂) (L₂ := L₂) inf_le_right).IsExpansionOn M₂ :=
      LHom.isExpansionOn_reduct _ M₂
    rw [(Sublanguage.inclusion inf_le_right).realize_onSentence, MSSentence.realize_not] at hnθ
    exact hnθ (((Sublanguage.inclusion inf_le_right).realize_onSentence θ).mp
      (hM₂ _ (mem_singleton _)))
  have hsat := Sublanguage.robinson_joint_consistency_flat hS₁ hS₂
    (T₁ := {φ₁}) (T₂ := {∼φ₂})
    (fun χ hχ ↦ by rcases mem_singleton_iff.mp hχ with rfl; exact hφ₁)
    (fun χ hχ ↦ by rcases mem_singleton_iff.mp hχ with rfl; exact hφ₂.not)
    hno_sep
  obtain ⟨M, instM, hM⟩ := hsat
  let _ := instM
  let j₁ := Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left
  let j₂ := Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right
  have hM₁ : M ⊨ j₁.onSentence φ₁ := hM _ (Or.inl ⟨φ₁, mem_singleton _, rfl⟩)
  have hM₂ : M ⊨ j₂.onSentence (∼φ₂) := hM _ (Or.inr ⟨∼φ₂, mem_singleton _, rfl⟩)
  let _ : L₂.toLanguage.MSStructure M := j₂.reduct M
  have _ : j₂.IsExpansionOn M := LHom.isExpansionOn_reduct j₂ M
  rw [j₂.realize_onSentence, MSSentence.realize_not] at hM₂
  have hM_φ₂ : M ⊨ j₂.onSentence φ₂ :=
    MSTheory.modelsBoundedFormula_sentence_iff.mp hent M fun χ hχ ↦ by
      rcases mem_singleton_iff.mp hχ with rfl; exact hM₁
  exact hM₂ ((j₂.realize_onSentence φ₂).mp hM_φ₂)

/-- **Multi-Sorted Craig Interpolation Theorem**: if `φ₁ : L₁.toLanguage.MSSentence` semantically
entails `φ₂ : L₂.toLanguage.MSSentence` in `(L₁ ⊔ L₂).toLanguage` (allowing empty sorts and empty
structures), then there exists an interpolant `θ : (L₁ ⊓ L₂).toLanguage.MSSentence` entailed by
`φ₁` in `L₁` and entailing `φ₂` in `L₂`. -/
theorem Sublanguage.craig_interpolation {L₁ L₂ : L.Sublanguage}
    {φ₁ : L₁.toLanguage.MSSentence} {φ₂ : L₂.toLanguage.MSSentence}
    (hent : ({(Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left).onSentence φ₁} :
      (L₁ ⊔ L₂).toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right).onSentence φ₂) :
    ∃ θ : (L₁ ⊓ L₂).toLanguage.MSSentence,
      (({φ₁} : L₁.toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion inf_le_left).onSentence θ) ∧
      (({(Sublanguage.inclusion inf_le_right).onSentence θ} : L₂.toLanguage.MSTheory) ⊨ᵇ φ₂) := by
  obtain ⟨θ, _, h₁, h₂⟩ := Sublanguage.craig_interpolation_flat
    (subset_univ _) (subset_univ _)
    (MSBoundedFormula.isFlatFormula_univ φ₁) (MSBoundedFormula.isFlatFormula_univ φ₂) hent
  exact ⟨θ, h₁, h₂⟩

/-- **Symmetric Inconsistent-Pair Multi-Sorted Craig Interpolation**: if `φ₁` (in `L₁`) and `φ₂`
(in `L₂`) are jointly unsatisfiable in `(L₁ ⊔ L₂).toLanguage`, with `φ₁` `S₁`-flat and `φ₂`
`S₂`-flat where `L₁.sortSupport ⊆ S₁` and `L₂.sortSupport ⊆ S₂`, then there exists an
`(S₁ ∩ S₂)`-flat sentence `θ` in `(L₁ ⊓ L₂).toLanguage` such that `φ₁` entails `θ` and `φ₂`
entails `∼θ`. -/
theorem Sublanguage.craig_interpolation_inconsistent {L₁ L₂ : L.Sublanguage} {S₁ S₂ : Set S}
    (hS₁ : L₁.sortSupport ⊆ S₁) (hS₂ : L₂.sortSupport ⊆ S₂)
    {φ₁ : L₁.toLanguage.MSSentence} {φ₂ : L₂.toLanguage.MSSentence}
    (hφ₁ : φ₁.IsFlatFormula S₁) (hφ₂ : φ₂.IsFlatFormula S₂)
    (hunsat : ¬ MSTheory.IsSatisfiable
      ({(Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left).onSentence φ₁,
        (Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right).onSentence φ₂} :
        (L₁ ⊔ L₂).toLanguage.MSTheory)) :
    ∃ θ : (L₁ ⊓ L₂).toLanguage.MSSentence,
      θ.IsFlatFormula (S₁ ∩ S₂) ∧
      (({φ₁} : L₁.toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion inf_le_left).onSentence θ) ∧
      (({φ₂} : L₂.toLanguage.MSTheory) ⊨ᵇ
        (Sublanguage.inclusion inf_le_right).onSentence (∼θ)) := by
  let j₁ := Sublanguage.inclusion (L₁ := L₁) (L₂ := L₁ ⊔ L₂) le_sup_left
  let j₂ := Sublanguage.inclusion (L₁ := L₂) (L₂ := L₁ ⊔ L₂) le_sup_right
  have hent : ({j₁.onSentence φ₁} : (L₁ ⊔ L₂).toLanguage.MSTheory) ⊨ᵇ j₂.onSentence (∼φ₂) := by
    rw [MSTheory.modelsBoundedFormula_sentence_iff]
    intro M inst h₁
    let _ : L₂.toLanguage.MSStructure M := j₂.reduct M
    have _ : j₂.IsExpansionOn M := LHom.isExpansionOn_reduct j₂ M
    rw [j₂.realize_onSentence, MSSentence.realize_not]
    intro h₂
    apply hunsat
    refine ⟨M, inst, fun χ hχ ↦ ?_⟩
    rcases mem_insert_iff.mp hχ with rfl | hχ'
    · exact h₁ _ (mem_singleton _)
    · rcases mem_singleton_iff.mp hχ' with rfl
      exact (j₂.realize_onSentence φ₂).mpr h₂
  obtain ⟨θ, hθ_flat, h₁, h₂⟩ :=
    Sublanguage.craig_interpolation_flat hS₁ hS₂ hφ₁ hφ₂.not hent
  refine ⟨θ, hθ_flat, h₁, MSTheory.modelsBoundedFormula_sentence_iff.mpr fun M₂ str₂ hM₂ ↦ ?_⟩
  let _ : (L₁ ⊓ L₂).toLanguage.MSStructure M₂ :=
    (Sublanguage.inclusion inf_le_right).reduct M₂
  have _ : (Sublanguage.inclusion (L₁ := L₁ ⊓ L₂) (L₂ := L₂) inf_le_right).IsExpansionOn M₂ :=
    LHom.isExpansionOn_reduct _ M₂
  rw [(Sublanguage.inclusion inf_le_right).realize_onSentence, MSSentence.realize_not]
  intro hθ_M₂
  have hnφ₂ : M₂ ⊨ ∼φ₂ := MSTheory.modelsBoundedFormula_sentence_iff.mp h₂ M₂ fun χ hχ ↦ by
    rcases mem_singleton_iff.mp hχ with rfl
    exact ((Sublanguage.inclusion inf_le_right).realize_onSentence θ).mpr hθ_M₂
  exact hnφ₂ (hM₂ _ (mem_singleton _))

end FirstOrder.MSLanguage

end BinaryRobinsonAndCraig
