module

public import PaperLib.Analysis.AnalyticOMinimality.ExponentialTower
public import PaperLib.ModelTheory.Saturation.KappaOneStep

/-!
# One-Step Saturated Extension and Real-Cut Extension for $\mathbb{R}_{\mathrm{an},\exp,\log}^*$

This module completes the embedding-extension machinery of §4 of van den Dries–Macintyre–Marker
(1994), *The elementary theory of restricted analytic fields with exponentiation* (*Ann. of Math.*
140(1), 183–205):

* `Real.exists_extension_oneStep_of_saturated`: given ordered-field models `M, N` of
  `(realExpansionTheory anStarExpLogFamily).universalConsequences` with `N` `lam`-saturated,
  a substructure `B ≤ M`, an embedding `f : B ↪ N` with `#(Set.range f) < lam`, and any `b : M`,
  there exist `E ≥ B` containing `b` and `g : E ↪ N` extending `f`.
* `Real.exists_embedding_over_reals_of_sameCut`: without any saturation assumption, if `a : M`
  and `a' : N` realize the same order cut over `ℝ`, then there exist `E ≤ M` containing `a` and
  `g : E ↪ N` sending `a ↦ a'`.

## Main Declarations

* `Real.exists_extension_oneStep_of_saturated`
* `Real.exists_embedding_over_reals_of_sameCut`
-/

public section

universe w w'

namespace Real

open FirstOrder Language Structure Cardinal

private noncomputable abbrev L_anStar := realExpansion anStarFamily

private noncomputable abbrev L_expLog := realExpansion anStarExpLogFamily

/-! ### 1. Open Term and Formula Constructors for Partial 1-Types -/

private noncomputable def elConstT {α : Type*} (r : ℝ) : L_expLog.Term α :=
  Term.func (RealExpansionFunc.constSym r : L_expLog.Functions 0) Fin.elim0

private noncomputable def elAddT {α : Type*} (s t : L_expLog.Term α) : L_expLog.Term α :=
  Term.func (RealExpansionFunc.addSym : L_expLog.Functions 2) ![s, t]

private noncomputable def elMulT {α : Type*} (s t : L_expLog.Term α) : L_expLog.Term α :=
  Term.func (RealExpansionFunc.mulSym : L_expLog.Functions 2) ![s, t]

private noncomputable def elSubT {α : Type*} (s t : L_expLog.Term α) : L_expLog.Term α :=
  elAddT s (elMulT (elConstT (-1)) t)

private noncomputable def elLogT {α : Type*} (s : L_expLog.Term α) : L_expLog.Term α :=
  Term.func (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
    L_expLog.Functions 1) ![s]

private noncomputable def elLeF {α : Type*} (s t : L_expLog.Term α) : L_expLog.Formula α :=
  Relations.boundedFormula (RealExpansionRel.leSym : L_expLog.Relations 2)
    ![s.relabel Sum.inl, t.relabel Sum.inl]

private noncomputable def elEqF {α : Type*} (s t : L_expLog.Term α) : L_expLog.Formula α :=
  (s.relabel Sum.inl).bdEqual (t.relabel Sum.inl)

private noncomputable def elLtF {α : Type*} (s t : L_expLog.Term α) : L_expLog.Formula α :=
  elLeF s t ⊓ ∼(elEqF s t)

section FormulaRealize

variable {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
  [(realExpansion anStarExpLogFamily).Structure K]
  [(realExpansion anStarExpLogFamily).OrderedStructure K]
  [RealExpansionField anStarExpLogFamily K]

omit [LinearOrder K] [Field K] [IsStrictOrderedRing K]
  [(realExpansion anStarExpLogFamily).OrderedStructure K]
  [RealExpansionField anStarExpLogFamily K] in
private lemma realize_elConstT {α : Type*} (r : ℝ) (v : α → K) :
    Term.realize v (elConstT r) = dmmEmbed anStarExpLogFamily K r := by
  change funMap (L := L_expLog) (RealExpansionFunc.constSym r : L_expLog.Functions 0) _ = _
  rw [realEmbed_def]
  exact congrArg (funMap (L := L_expLog) _) (Subsingleton.elim _ _)

private lemma realize_elAddT {α : Type*} (s t : L_expLog.Term α) (v : α → K) :
    Term.realize v (elAddT s t) = Term.realize v s + Term.realize v t := by
  change funMap (L := L_expLog) (RealExpansionFunc.addSym : L_expLog.Functions 2)
      (fun i ↦ Term.realize v (![s, t] i)) = _
  have harg : (fun i : Fin 2 ↦ Term.realize v (![s, t] i)) =
      ![Term.realize v s, Term.realize v t] := by
    ext i; fin_cases i <;> rfl
  rw [harg, funMap_addSym]

private lemma realize_elMulT {α : Type*} (s t : L_expLog.Term α) (v : α → K) :
    Term.realize v (elMulT s t) = Term.realize v s * Term.realize v t := by
  change funMap (L := L_expLog) (RealExpansionFunc.mulSym : L_expLog.Functions 2)
      (fun i ↦ Term.realize v (![s, t] i)) = _
  have harg : (fun i : Fin 2 ↦ Term.realize v (![s, t] i)) =
      ![Term.realize v s, Term.realize v t] := by
    ext i; fin_cases i <;> rfl
  rw [harg, funMap_mulSym]

private lemma realize_elSubT {α : Type*} (s t : L_expLog.Term α) (v : α → K) :
    Term.realize v (elSubT s t) = Term.realize v s - Term.realize v t := by
  rw [elSubT, realize_elAddT, realize_elMulT, realize_elConstT, RealExpansionField.neg_one_eq]
  ring

omit [LinearOrder K] [Field K] [IsStrictOrderedRing K]
  [(realExpansion anStarExpLogFamily).OrderedStructure K]
  [RealExpansionField anStarExpLogFamily K] in
private lemma realize_elLogT {α : Type*} (s : L_expLog.Term α) (v : α → K) :
    Term.realize v (elLogT s) = logM (Term.realize v s) := by
  change funMap (L := L_expLog)
      (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem : L_expLog.Functions 1)
      (fun i ↦ Term.realize v (![s] i)) = _
  rw [logM_def]
  refine congrArg (funMap (L := L_expLog) _) ?_
  ext i; fin_cases i; rfl

omit [Field K] [IsStrictOrderedRing K] [RealExpansionField anStarExpLogFamily K] in
private lemma realize_elLeF {α : Type*} (s t : L_expLog.Term α) (v : α → K) :
    (elLeF s t).Realize v ↔ Term.realize v s ≤ Term.realize v t := by
  change RelMap (L := L_expLog) (RealExpansionRel.leSym : L_expLog.Relations 2)
      (fun i ↦ Term.realize (Sum.elim v Fin.elim0) (![s.relabel Sum.inl, t.relabel Sum.inl] i)) ↔ _
  have harg : (fun i : Fin 2 ↦
      Term.realize (Sum.elim v Fin.elim0) (![s.relabel Sum.inl, t.relabel Sum.inl] i)) =
      ![Term.realize v s, Term.realize v t] := by
    ext i; fin_cases i
    · change Term.realize (Sum.elim v Fin.elim0) (s.relabel Sum.inl) = Term.realize v s
      rw [Term.realize_relabel, Sum.elim_comp_inl]
    · change Term.realize (Sum.elim v Fin.elim0) (t.relabel Sum.inl) = Term.realize v t
      rw [Term.realize_relabel, Sum.elim_comp_inl]
  rw [harg, relMap_leSym_iff]

omit [LinearOrder K] [Field K] [IsStrictOrderedRing K]
  [(realExpansion anStarExpLogFamily).OrderedStructure K]
  [RealExpansionField anStarExpLogFamily K] in
private lemma realize_elEqF {α : Type*} (s t : L_expLog.Term α) (v : α → K) :
    (elEqF s t).Realize v ↔ Term.realize v s = Term.realize v t := by
  change (Term.realize (Sum.elim v Fin.elim0) (s.relabel Sum.inl) =
      Term.realize (Sum.elim v Fin.elim0) (t.relabel Sum.inl)) ↔ _
  rw [Term.realize_relabel, Term.realize_relabel, Sum.elim_comp_inl]

omit [Field K] [IsStrictOrderedRing K] [RealExpansionField anStarExpLogFamily K] in
private lemma realize_elLtF {α : Type*} (s t : L_expLog.Term α) (v : α → K) :
    (elLtF s t).Realize v ↔ Term.realize v s < Term.realize v t := by
  rw [elLtF, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not]
  change (elLeF s t).Realize v ∧ ¬ (elEqF s t).Realize v ↔ _
  rw [realize_elLeF, realize_elEqF, lt_iff_le_and_ne]

end FormulaRealize

/-! ### 2. One-Step Extension into a Saturated Model -/

private structure TowerState (M : Type w) [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [L_expLog.Structure M] (B : L_expLog.Substructure M) (b : M) where
  val : M
  pos : 0 < val
  notVal : ¬ HasValIn (B : Set M) val
  good : b ∈ Substructure.closure L_expLog ((B : Set M) ∪ {val})

section OneStepSaturated

variable {M : Type w} {N : Type w'}
  [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).Structure M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M]
  [anStarToExpLog.IsExpansionOn M]
  [LinearOrder N] [Field N] [IsStrictOrderedRing N]
  [(realExpansion anStarExpLogFamily).Structure N]
  [(realExpansion anStarExpLogFamily).OrderedStructure N]
  [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N]
  [anStarToExpLog.IsExpansionOn N]

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M] [anStarToExpLog.IsExpansionOn M]
  [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N] [anStarToExpLog.IsExpansionOn N] in
private lemma exists_between_option {B : L_expLog.Substructure M} (f : B ↪[L_expLog] N)
    {c : M} (lo hi : Option B)
    (hlo : ∀ u, lo = some u → (u : M) < c)
    (hhi : ∀ v, hi = some v → c < (v : M)) :
    ∃ w : N, (∀ u, lo = some u → f u < w) ∧ (∀ v, hi = some v → w < f v) := by
  cases lo with
  | none =>
    cases hi with
    | none => exact ⟨0, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
    | some v =>
      refine ⟨f v - 1, (fun _ h ↦ by cases h), fun v' hv ↦ ?_⟩
      cases hv; linarith
  | some u =>
    cases hi with
    | none =>
      refine ⟨f u + 1, fun u' hu ↦ ?_, (fun _ h ↦ by cases h)⟩
      cases hu; linarith
    | some v =>
      have huv : (u : M) < (v : M) := (hlo u rfl).trans (hhi v rfl)
      have hfuv : f u < f v := (embedding_lt_iff f u v).mpr huv
      refine ⟨(f u + f v) / 2, fun u' hu ↦ ?_, fun v' hv ↦ ?_⟩
      · cases hu; linarith
      · cases hv; linarith

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M] [anStarToExpLog.IsExpansionOn M]
  [Field N] [IsStrictOrderedRing N] [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N] [anStarToExpLog.IsExpansionOn N] in
private lemma merge_lo_option {B : L_expLog.Substructure M} (f : B ↪[L_expLog] N)
    {c : M} (lo : Option B) (u : B)
    (hlo : ∀ a, lo = some a → (a : M) < c) (hu : (u : M) < c) :
    ∃ lo' : Option B, (∀ a, lo' = some a → (a : M) < c) ∧
      (∀ w : N, (∀ a, lo' = some a → f a < w) →
        (∀ a, lo = some a → f a < w) ∧ f u < w) := by
  cases lo with
  | none =>
    refine ⟨some u, fun a ha ↦ ?_, fun w hw ↦ ⟨(fun _ h ↦ by cases h), hw u rfl⟩⟩
    cases ha; exact hu
  | some a₀ =>
    by_cases hle : (a₀ : M) ≤ (u : M)
    · refine ⟨some u, fun a ha ↦ ?_, fun w hw ↦ ⟨fun a ha ↦ ?_, hw u rfl⟩⟩
      · cases ha; exact hu
      · cases ha
        exact ((embedding_le_iff f a₀ u).mpr hle).trans_lt (hw u rfl)
    · refine ⟨some a₀, fun a ha ↦ ?_, fun w hw ↦ ⟨fun a ha ↦ ?_, ?_⟩⟩
      · cases ha; exact hlo a₀ rfl
      · cases ha; exact hw a₀ rfl
      · exact ((embedding_lt_iff f u a₀).mpr (lt_of_not_ge hle)).trans (hw a₀ rfl)

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M] [anStarToExpLog.IsExpansionOn M]
  [Field N] [IsStrictOrderedRing N] [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N] [anStarToExpLog.IsExpansionOn N] in
private lemma merge_hi_option {B : L_expLog.Substructure M} (f : B ↪[L_expLog] N)
    {c : M} (hi : Option B) (v : B)
    (hhi : ∀ a, hi = some a → c < (a : M)) (hv : c < (v : M)) :
    ∃ hi' : Option B, (∀ a, hi' = some a → c < (a : M)) ∧
      (∀ w : N, (∀ a, hi' = some a → w < f a) →
        (∀ a, hi = some a → w < f a) ∧ w < f v) := by
  cases hi with
  | none =>
    refine ⟨some v, fun a ha ↦ ?_, fun w hw ↦ ⟨(fun _ h ↦ by cases h), hw v rfl⟩⟩
    cases ha; exact hv
  | some a₀ =>
    by_cases hle : (v : M) ≤ (a₀ : M)
    · refine ⟨some v, fun a ha ↦ ?_, fun w hw ↦ ⟨fun a ha ↦ ?_, hw v rfl⟩⟩
      · cases ha; exact hv
      · cases ha
        exact (hw v rfl).trans_le ((embedding_le_iff f v a₀).mpr hle)
    · refine ⟨some a₀, fun a ha ↦ ?_, fun w hw ↦ ⟨fun a ha ↦ ?_, ?_⟩⟩
      · cases ha; exact hhi a₀ rfl
      · cases ha; exact hw a₀ rfl
      · exact (hw a₀ rfl).trans ((embedding_lt_iff f a₀ v).mpr (lt_of_not_ge hle))

/-- **One-Step Saturated Extension Theorem** (van den Dries–Macintyre–Marker 1994, §4):
given ordered-field models `M, N` of
`(realExpansionTheory anStarExpLogFamily).universalConsequences` with `N` `lam`-saturated, an
`L_{an,exp,log}^*`-substructure `B ≤ M`, an embedding `f : B ↪ N` with `#(Set.range f) < lam`,
and any element `b : M`, there exist an `L_{an,exp,log}^*`-substructure `E ≥ B` containing `b`
and an embedding `g : E ↪ N` extending `f`. -/
theorem exists_extension_oneStep_of_saturated
    {lam : Cardinal.{w'}}
    (B : (realExpansion anStarExpLogFamily).Substructure M)
    (f : B ↪[realExpansion anStarExpLogFamily] N)
    (b : M)
    (hsat : (realExpansion anStarExpLogFamily).IsLambdaSaturated N lam)
    (hcard : #(Set.range f) < lam) :
    ∃ (E : (realExpansion anStarExpLogFamily).Substructure M)
      (g : E ↪[realExpansion anStarExpLogFamily] N)
      (hBE : B ≤ E),
      b ∈ E ∧ ∀ a : B, g ⟨(a : M), hBE a.property⟩ = f a := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hUM : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have hModM : M ⊨ realExpansionTheory anStarFamily := models_anStar_of_expLog
  let B₀ : L_anStar.Substructure M := substructureReduct B
  let A : Set N := Set.range f
  let Good : M → Prop := fun u ↦ b ∈ Substructure.closure L_expLog ((B : Set M) ∪ {u})
  have hgood_b : Good b := Substructure.subset_closure (Or.inr rfl)
  by_cases h_imm : ∃ u : M, Good u ∧
      ∀ y ∈ Substructure.closure L_anStar ((B : Set M) ∪ {u}), y ≠ 0 → HasValIn (B : Set M) y
  · -- Branch 1: immediate extension via some `u` with `b ∈ B⟨u⟩_{exp,log}` and no value jump.
    obtain ⟨u, hu_good, hu_val⟩ := h_imm
    by_cases huB : u ∈ B
    · have hle : Substructure.closure L_expLog ((B : Set M) ∪ {u}) ≤ B :=
        Substructure.closure_le.mpr (Set.union_subset (Set.Subset.refl _)
          (Set.singleton_subset_iff.mpr huB))
      exact ⟨B, f, le_rfl, hle hu_good, fun _ ↦ rfl⟩
    · let p : Set (L_expLog.Formula (↥A ⊕ Unit)) :=
        { φ | (∃ a : B, (a : M) < u ∧
                φ = elLtF (Term.var (Sum.inl ⟨f a, ⟨a, rfl⟩⟩)) (Term.var (Sum.inr ()))) ∨
              (∃ a : B, u < (a : M) ∧
                φ = elLtF (Term.var (Sum.inr ())) (Term.var (Sum.inl ⟨f a, ⟨a, rfl⟩⟩))) }
      have hp : L_expLog.IsFinitelySatisfiableOver (Subtype.val : ↥A → N) p := by
        intro s hs
        have hlist : ∀ l : List (L_expLog.Formula (↥A ⊕ Unit)), (∀ φ ∈ l, φ ∈ p) →
            ∃ (lo hi : Option B),
              (∀ a, lo = some a → (a : M) < u) ∧
              (∀ a, hi = some a → u < (a : M)) ∧
              (∀ w : N, (∀ a, lo = some a → f a < w) → (∀ a, hi = some a → w < f a) →
                ∀ φ ∈ l, φ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ w))) := by
          intro l
          induction l with
          | nil =>
            intro _
            exact ⟨none, none, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
              (fun _ _ _ _ h ↦ by cases h)⟩
          | cons φ t ih =>
            intro hmem
            obtain ⟨lo, hi, hlo, hhi, hsat_t⟩ :=
              ih (fun ψ hψ ↦ hmem ψ (List.mem_cons_of_mem φ hψ))
            rcases hmem φ (List.mem_cons_self ..) with
                ⟨a, hau, rfl⟩ | ⟨a, hua, rfl⟩
            · obtain ⟨lo', hlo', hmerge⟩ := merge_lo_option f lo a hlo hau
              refine ⟨lo', hi, hlo', hhi, fun w hw_lo hw_hi ψ hψ ↦ ?_⟩
              obtain ⟨hw_old, hw_a⟩ := hmerge w hw_lo
              rcases List.mem_cons.mp hψ with rfl | hψt
              · simpa only [realize_elLtF, Term.realize_var, Sum.elim_inl, Sum.elim_inr] using hw_a
              · exact hsat_t w hw_old hw_hi ψ hψt
            · obtain ⟨hi', hhi', hmerge⟩ := merge_hi_option f hi a hhi hua
              refine ⟨lo, hi', hlo, hhi', fun w hw_lo hw_hi ψ hψ ↦ ?_⟩
              obtain ⟨hw_old, hw_a⟩ := hmerge w hw_hi
              rcases List.mem_cons.mp hψ with rfl | hψt
              · simpa only [realize_elLtF, Term.realize_var, Sum.elim_inl, Sum.elim_inr] using hw_a
              · exact hsat_t w hw_lo hw_old ψ hψt
        obtain ⟨lo, hi, hlo, hhi, hsat_l⟩ :=
          hlist s.toList (fun φ hφ ↦ hs (Finset.mem_toList.mp hφ))
        obtain ⟨w, hw_lo, hw_hi⟩ := exists_between_option f lo hi hlo hhi
        exact ⟨fun _ ↦ w, fun φ hφ ↦ hsat_l w hw_lo hw_hi φ (Finset.mem_toList.mpr hφ)⟩
      obtain ⟨u', hu'⟩ := hsat.exists_realize_one_type_over_set hcard p hp
      have hlt_mp : ∀ a : B, (a : M) < u → f a < u' := fun a ha ↦ by
        have h := hu' _ (Or.inl ⟨a, ha, rfl⟩)
        simpa only [realize_elLtF, Term.realize_var, Sum.elim_inl, Sum.elim_inr] using h
      have hgt_mp : ∀ a : B, u < (a : M) → u' < f a := fun a ha ↦ by
        have h := hu' _ (Or.inr ⟨a, ha, rfl⟩)
        simpa only [realize_elLtF, Term.realize_var, Sum.elim_inl, Sum.elim_inr] using h
      have hcut_lt : ∀ a : B, (a : M) < u ↔ f a < u' := fun a ↦
        ⟨hlt_mp a, fun hfa ↦ by
          rcases lt_trichotomy (a : M) u with h1 | h2 | h3
          · exact h1
          · exact absurd (h2 ▸ a.property) huB
          · exact absurd (hfa.trans (hgt_mp a h3)) (lt_irrefl _)⟩
      have hcut_gt : ∀ a : B, u < (a : M) ↔ u' < f a := fun a ↦
        ⟨hgt_mp a, fun hfa ↦ by
          rcases lt_trichotomy u (a : M) with h1 | h2 | h3
          · exact h1
          · exact absurd (h2.symm ▸ a.property) huB
          · exact absurd (hfa.trans (hlt_mp a h3)) (lt_irrefl _)⟩
      obtain ⟨E, g, hBE, huE, hgf, _⟩ :=
        exists_immediate_extension_of_sameCut B f hcut_lt hcut_gt hu_val
      have hbE : b ∈ E :=
        (Substructure.closure_le.mpr (Set.union_subset hBE (Set.singleton_subset_iff.mpr huE)))
          hu_good
      exact ⟨E, g, hBE, hbE, hgf⟩
  · -- Branch 2: every `u` with `Good u` induces a valuation jump ⇒ build infinite log-tower.
    have h_not_imm : ∀ u : M, Good u →
        ∃ y ∈ Substructure.closure L_anStar ((B : Set M) ∪ {u}),
          y ≠ 0 ∧ ¬ HasValIn (B : Set M) y := by
      intro u hu
      by_contra hall
      refine h_imm ⟨u, hu, fun y hy hy0 ↦ ?_⟩
      by_contra hnot
      exact hall ⟨y, hy, hy0, hnot⟩
    have hex_jump : ∀ u : M, Good u →
        ∃ d : B, u - (d : M) ≠ 0 ∧ ¬ HasValIn (B : Set M) (u - d) := by
      intro u hu
      obtain ⟨y, hy, hy0, hyNot⟩ := h_not_imm u hu
      have huB : u ∉ B := fun huin ↦ by
        have hle : Substructure.closure L_anStar ((B : Set M) ∪ {u}) ≤ B₀ :=
          Substructure.closure_le.mpr (Set.union_subset (Set.Subset.refl _)
            (Set.singleton_subset_iff.mpr huin))
        exact hyNot ⟨y, hle hy, hy0, valEquiv_refl y⟩
      obtain ⟨d, hdB, _, _, _, _, _, hdNot, _⟩ := valuationProperty_anStar B₀ hy hy0 hyNot
      refine ⟨⟨d, hdB⟩, fun h0 ↦ huB ((sub_eq_zero.mp h0).symm ▸ hdB), hdNot⟩
    have hst0_ex : Nonempty (TowerState M B b) := by
      obtain ⟨d, hne, hnot⟩ := hex_jump b hgood_b
      let v : M := |b - (d : M)|
      have hv_pos : 0 < v := abs_pos.mpr hne
      have hv_not : ¬ HasValIn (B : Set M) v := fun ⟨c, hcB, hc0, hveq⟩ ↦
        hnot ⟨c, hcB, hc0, valEquiv_trans (valEquiv_symm (valEquiv_abs_left (b - d))) hveq⟩
      have hv_good : Good v := by
        have hd_cl : (d : M) ∈ Substructure.closure L_expLog ((B : Set M) ∪ {v}) :=
          Substructure.subset_closure (Or.inl d.property)
        have hv_cl : v ∈ Substructure.closure L_expLog ((B : Set M) ∪ {v}) :=
          Substructure.subset_closure (Or.inr rfl)
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hb_eq : b = (d : M) - v := by dsimp only [v]; rw [abs_of_neg hneg]; ring
          dsimp only [Good]
          rw [hb_eq]
          exact substructure_sub_mem _ hd_cl hv_cl
        · have hb_eq : b = (d : M) + v := by dsimp only [v]; rw [abs_of_pos hpos]; ring
          dsimp only [Good]
          rw [hb_eq]
          exact substructure_add_mem _ hd_cl hv_cl
      exact ⟨⟨v, hv_pos, hv_not, hv_good⟩⟩
    have hstep_ex : ∀ st : TowerState M B b,
        ∃ (d : B) (s : Bool) (st' : TowerState M B b),
          IsInfiniteVal st'.val ∧
          logM st.val = (d : M) + (if s then st'.val else -st'.val) := by
      intro st
      let u : M := logM st.val
      have hu_good : Good u := by
        have hst_cl : st.val ∈ Substructure.closure L_expLog ((B : Set M) ∪ {u}) := by
          rw [← expM_logM st.pos]
          exact substructure_expM_mem _ (Substructure.subset_closure (Or.inr rfl))
        exact (Substructure.closure_le.mpr (Set.union_subset
          (fun a ha ↦ Substructure.subset_closure (Or.inl ha))
          (Set.singleton_subset_iff.mpr hst_cl))) st.good
      obtain ⟨d, hne, hnot⟩ := hex_jump u hu_good
      let s : Bool := @decide (0 < u - (d : M)) (Classical.propDecidable _)
      let v : M := |u - (d : M)|
      have hv_pos : 0 < v := abs_pos.mpr hne
      have hv_not : ¬ HasValIn (B : Set M) v := fun ⟨c, hcB, hc0, hveq⟩ ↦
        hnot ⟨c, hcB, hc0, valEquiv_trans (valEquiv_symm (valEquiv_abs_left (u - d))) hveq⟩
      have hrec : logM st.val = (d : M) + (if s then v else -v) := by
        change u = (d : M) + (if s then |u - (d : M)| else -|u - (d : M)|)
        by_cases hpos : 0 < u - (d : M)
        · have hs : s = true := by simp [s, hpos]
          simp only [hs, ↓reduceIte, abs_of_pos hpos]; ring
        · have hs : s = false := by simp [s, hpos]
          have hneg : u - (d : M) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          simp only [hs, Bool.false_eq_true, ↓reduceIte, abs_of_neg hneg]; ring
      have hv_good : Good v := by
        have hu_cl : u ∈ Substructure.closure L_expLog ((B : Set M) ∪ {v}) := by
          change logM st.val ∈ _
          rw [hrec]
          refine substructure_add_mem _ (Substructure.subset_closure (Or.inl d.property)) ?_
          cases s
          · exact substructure_neg_mem _ (Substructure.subset_closure (Or.inr rfl))
          · exact Substructure.subset_closure (Or.inr rfl)
        exact (Substructure.closure_le.mpr (Set.union_subset
          (fun a ha ↦ Substructure.subset_closure (Or.inl ha))
          (Set.singleton_subset_iff.mpr hu_cl))) hu_good
      have hv_inf : IsInfiniteVal v := by
        rw [← not_isBoundedVal_iff_isInfiniteVal]
        intro hbdd
        have hbdd' : IsBoundedVal (logM st.val - logM (expM (d : M))) := by
          rw [logM_expM]
          obtain ⟨n, hn⟩ := hbdd
          exact ⟨n, by simpa only [v, u, abs_abs] using hn⟩
        have hveq : ValEquiv st.val (expM (d : M)) :=
          (valEquiv_iff_isBoundedVal_logM_sub st.pos (expM_pos (d : M))).mpr hbdd'
        exact st.notVal ⟨expM (d : M), substructure_expM_mem B d.property, (expM_pos
            (d : M)).ne', hveq⟩
      exact ⟨d, s, ⟨v, hv_pos, hv_not, hv_good⟩, hv_inf, hrec⟩
    let stepD : TowerState M B b → B := fun st ↦ (hstep_ex st).choose
    let stepS : TowerState M B b → Bool := fun st ↦ (hstep_ex st).choose_spec.choose
    let stepNext : TowerState M B b → TowerState M B b :=
      fun st ↦ (hstep_ex st).choose_spec.choose_spec.choose
    have hstep_inf : ∀ st, IsInfiniteVal (stepNext st).val :=
      fun st ↦ (hstep_ex st).choose_spec.choose_spec.choose_spec.1
    have hstep_rec : ∀ st,
        logM st.val = (stepD st : M) +
          (if stepS st then (stepNext st).val else -(stepNext st).val) :=
      fun st ↦ (hstep_ex st).choose_spec.choose_spec.choose_spec.2
    let seq : ℕ → TowerState M B b :=
      fun k ↦ Nat.rec (Classical.choice hst0_ex) (fun _ st ↦ stepNext st) k
    let x : ℕ → M := fun k ↦ (seq k).val
    let d : ℕ → B := fun k ↦ stepD (seq k)
    let s : ℕ → Bool := fun k ↦ stepS (seq k)
    have hx_pos : ∀ k, 0 < x k := fun k ↦ (seq k).pos
    have hx_notVal : ∀ k, ¬ HasValIn (B : Set M) (x k) := fun k ↦ (seq k).notVal
    have hx_inf : ∀ k, IsInfiniteVal (x (k + 1)) := fun k ↦ hstep_inf (seq k)
    have hx_rec : ∀ k, logM (x k) = (d k : M) + (if s k then x (k + 1) else -x (k + 1)) :=
      fun k ↦ hstep_rec (seq k)
    have hx_notB : ∀ k, x k ∉ B := fun k hmem ↦
      hx_notVal k ⟨x k, hmem, (hx_pos k).ne', valEquiv_refl (x k)⟩
    -- Build the tower partial 1-type over `A = Set.range f` and realize it in `N`.
    let towerTerm : ℕ → L_expLog.Term (↥A ⊕ Unit) := fun k ↦
      Nat.rec (Term.var (Sum.inr ()))
        (fun j tj ↦ if s j then
            elSubT (elLogT tj) (Term.var (Sum.inl ⟨f (d j), ⟨d j, rfl⟩⟩))
          else
            elSubT (Term.var (Sum.inl ⟨f (d j), ⟨d j, rfl⟩⟩)) (elLogT tj)) k
    let evalStep : ℕ → N → N := fun j z ↦
      if s j then logM z - f (d j) else f (d j) - logM z
    let evalTower : N → ℕ → N := fun y k ↦ Nat.rec y (fun j z ↦ evalStep j z) k
    have hreal_tower : ∀ (y : N) (k : ℕ),
        Term.realize (Sum.elim Subtype.val (fun _ : Unit ↦ y)) (towerTerm k) = evalTower y k := by
      intro y k
      induction k with
      | zero => rfl
      | succ j ih =>
        dsimp only [towerTerm, evalTower, evalStep]
        cases hkj : s j
        · simp only [Bool.false_eq_true, ↓reduceIte, realize_elSubT, Term.realize_var,
            Sum.elim_inl, realize_elLogT]
          exact congrArg (fun z ↦ f (d j) - logM z) ih
        · simp only [↓reduceIte, realize_elSubT, Term.realize_var, Sum.elim_inl, realize_elLogT]
          exact congrArg (fun z ↦ logM z - f (d j)) ih
    let pushStep : ℕ → N → N := fun j w ↦
      expM (f (d j) + if s j then w else -w)
    let pushFrom : ℕ → ℕ → N → N := fun k r ↦
      Nat.rec (motive := fun _ ↦ ℕ → N → N) (fun _ w ↦ w)
        (fun _ prev k' w ↦ pushStep k' (prev (k' + 1) w)) r k
    have heval_pushStep : ∀ j w, evalStep j (pushStep j w) = w := fun j w ↦ by
      dsimp only [evalStep, pushStep]
      cases s j <;> simp [logM_expM]
    have heval_pushFrom : ∀ (m k : ℕ), k ≤ m → ∀ w : N,
        evalTower (pushFrom 0 m w) k = pushFrom k (m - k) w := by
      intro m k
      induction k with
      | zero => intro _ w; rfl
      | succ j ih =>
        intro hjm w
        have hstep : evalTower (pushFrom 0 m w) (j + 1) =
            evalStep j (evalTower (pushFrom 0 m w) j) := rfl
        rw [hstep, ih (Nat.le_of_succ_le hjm) w]
        have hsub : m - j = (m - (j + 1)) + 1 := by omega
        rw [hsub]
        exact heval_pushStep j (pushFrom (j + 1) (m - (j + 1)) w)
    have hpull : ∀ (r k : ℕ),
        (∀ a : B, (a : M) < x k →
          (∀ w : N, f a < pushFrom k r w) ∨
          (∃ u : B, (u : M) < x (k + r) ∧ ∀ w : N, f u < w → f a < pushFrom k r w) ∨
          (∃ v : B, x (k + r) < (v : M) ∧ ∀ w : N, w < f v → f a < pushFrom k r w)) ∧
        (∀ a : B, x k < (a : M) →
          (∀ w : N, pushFrom k r w < f a) ∨
          (∃ u : B, (u : M) < x (k + r) ∧ ∀ w : N, f u < w → pushFrom k r w < f a) ∨
          (∃ v : B, x (k + r) < (v : M) ∧ ∀ w : N, w < f v → pushFrom k r w < f a)) := by
      intro r
      induction r with
      | zero =>
        intro k
        refine ⟨fun a ha ↦ Or.inr (Or.inl ⟨a, ha, fun _ hw ↦ hw⟩),
          fun a ha ↦ Or.inr (Or.inr ⟨a, ha, fun _ hw ↦ hw⟩)⟩
      | succ r ih =>
        intro k
        have hkr : k + (r + 1) = (k + 1) + r := by omega
        constructor
        · intro a ha
          rcases le_or_gt (a : M) 0 with ha_np | ha_pos
          · left
            intro w
            have hfa_np : f a ≤ 0 := by
              rw [← embedding_map_zero f]
              exact (embedding_le_iff f a ⟨0, substructure_zero_mem B⟩).mpr ha_np
            exact hfa_np.trans_lt (expM_pos _)
          · have hfa_pos : 0 < f a := by
              rw [← embedding_map_zero f]
              exact (embedding_lt_iff f ⟨0, substructure_zero_mem B⟩ a).mpr ha_pos
            have hlog_lt : logM (a : M) < (d k : M) + (if s k then x (k + 1) else -x (k + 1)) := by
              rw [← hx_rec k]
              exact (logM_lt_logM ha_pos (hx_pos k)).mpr ha
            cases hsk : s k
            · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hlog_lt
              let v₀ : B := ⟨(d k : M) - logM (a : M),
                substructure_sub_mem B (d k).property (substructure_logM_mem B a.property)⟩
              have hv₀ : x (k + 1) < (v₀ : M) := by dsimp only [v₀]; linarith
              have hfv₀ : f v₀ = f (d k) - logM (f a) := by
                rw [embedding_map_sub f (d k) ⟨logM (a : M), substructure_logM_mem B a.property⟩,
                  embedding_map_logM f a]
              have hmono : ∀ z : N, z < f v₀ → f a < pushStep k z := fun z hz ↦ by
                rw [hfv₀] at hz
                have h1 : logM (f a) < f (d k) + -z := by linarith
                dsimp only [pushStep]
                simp only [hsk, Bool.false_eq_true, ↓reduceIte]
                rw [← expM_logM hfa_pos]
                exact expM_lt_expM.mpr h1
              rcases (ih (k + 1)).2 v₀ hv₀ with h1 | ⟨u, hu, h2⟩ | ⟨v, hv, h3⟩
              · exact Or.inl (fun w ↦ hmono _ (h1 w))
              · exact Or.inr (Or.inl ⟨u, hkr ▸ hu, fun w hw ↦ hmono _ (h2 w hw)⟩)
              · exact Or.inr (Or.inr ⟨v, hkr ▸ hv, fun w hw ↦ hmono _ (h3 w hw)⟩)
            · simp only [hsk, ↓reduceIte] at hlog_lt
              let u₀ : B := ⟨logM (a : M) - (d k : M),
                substructure_sub_mem B (substructure_logM_mem B a.property) (d k).property⟩
              have hu₀ : (u₀ : M) < x (k + 1) := by dsimp only [u₀]; linarith
              have hfu₀ : f u₀ = logM (f a) - f (d k) := by
                rw [embedding_map_sub f ⟨logM (a : M), substructure_logM_mem B a.property⟩ (d k),
                  embedding_map_logM f a]
              have hmono : ∀ z : N, f u₀ < z → f a < pushStep k z := fun z hz ↦ by
                rw [hfu₀] at hz
                have h1 : logM (f a) < f (d k) + z := by linarith
                dsimp only [pushStep]
                simp only [hsk, ↓reduceIte]
                rw [← expM_logM hfa_pos]
                exact expM_lt_expM.mpr h1
              rcases (ih (k + 1)).1 u₀ hu₀ with h1 | ⟨u, hu, h2⟩ | ⟨v, hv, h3⟩
              · exact Or.inl (fun w ↦ hmono _ (h1 w))
              · exact Or.inr (Or.inl ⟨u, hkr ▸ hu, fun w hw ↦ hmono _ (h2 w hw)⟩)
              · exact Or.inr (Or.inr ⟨v, hkr ▸ hv, fun w hw ↦ hmono _ (h3 w hw)⟩)
        · intro a ha
          have ha_pos : 0 < (a : M) := (hx_pos k).trans ha
          have hfa_pos : 0 < f a := by
            rw [← embedding_map_zero f]
            exact (embedding_lt_iff f ⟨0, substructure_zero_mem B⟩ a).mpr ha_pos
          have hlog_lt : (d k : M) + (if s k then x (k + 1) else -x (k + 1)) < logM (a : M) := by
            rw [← hx_rec k]
            exact (logM_lt_logM (hx_pos k) ha_pos).mpr ha
          cases hsk : s k
          · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hlog_lt
            let u₀ : B := ⟨(d k : M) - logM (a : M),
              substructure_sub_mem B (d k).property (substructure_logM_mem B a.property)⟩
            have hu₀ : (u₀ : M) < x (k + 1) := by dsimp only [u₀]; linarith
            have hfu₀ : f u₀ = f (d k) - logM (f a) := by
              rw [embedding_map_sub f (d k) ⟨logM (a : M), substructure_logM_mem B a.property⟩,
                embedding_map_logM f a]
            have hmono : ∀ z : N, f u₀ < z → pushStep k z < f a := fun z hz ↦ by
              rw [hfu₀] at hz
              have h1 : f (d k) + -z < logM (f a) := by linarith
              dsimp only [pushStep]
              simp only [hsk, Bool.false_eq_true, ↓reduceIte]
              rw [← expM_logM hfa_pos]
              exact expM_lt_expM.mpr h1
            rcases (ih (k + 1)).1 u₀ hu₀ with h1 | ⟨u, hu, h2⟩ | ⟨v, hv, h3⟩
            · exact Or.inl (fun w ↦ hmono _ (h1 w))
            · exact Or.inr (Or.inl ⟨u, hkr ▸ hu, fun w hw ↦ hmono _ (h2 w hw)⟩)
            · exact Or.inr (Or.inr ⟨v, hkr ▸ hv, fun w hw ↦ hmono _ (h3 w hw)⟩)
          · simp only [hsk, ↓reduceIte] at hlog_lt
            let v₀ : B := ⟨logM (a : M) - (d k : M),
              substructure_sub_mem B (substructure_logM_mem B a.property) (d k).property⟩
            have hv₀ : x (k + 1) < (v₀ : M) := by dsimp only [v₀]; linarith
            have hfv₀ : f v₀ = logM (f a) - f (d k) := by
              rw [embedding_map_sub f ⟨logM (a : M), substructure_logM_mem B a.property⟩ (d k),
                embedding_map_logM f a]
            have hmono : ∀ z : N, z < f v₀ → pushStep k z < f a := fun z hz ↦ by
              rw [hfv₀] at hz
              have h1 : f (d k) + z < logM (f a) := by linarith
              dsimp only [pushStep]
              simp only [hsk, ↓reduceIte]
              rw [← expM_logM hfa_pos]
              exact expM_lt_expM.mpr h1
            rcases (ih (k + 1)).2 v₀ hv₀ with h1 | ⟨u, hu, h2⟩ | ⟨v, hv, h3⟩
            · exact Or.inl (fun w ↦ hmono _ (h1 w))
            · exact Or.inr (Or.inl ⟨u, hkr ▸ hu, fun w hw ↦ hmono _ (h2 w hw)⟩)
            · exact Or.inr (Or.inr ⟨v, hkr ▸ hv, fun w hw ↦ hmono _ (h3 w hw)⟩)
    let p : Set (L_expLog.Formula (↥A ⊕ Unit)) :=
      { φ | (∃ (k : ℕ) (a : B), (a : M) < x k ∧
              φ = elLtF (Term.var (Sum.inl ⟨f a, ⟨a, rfl⟩⟩)) (towerTerm k)) ∨
            (∃ (k : ℕ) (a : B), x k < (a : M) ∧
              φ = elLtF (towerTerm k) (Term.var (Sum.inl ⟨f a, ⟨a, rfl⟩⟩))) }
    have hp : L_expLog.IsFinitelySatisfiableOver (Subtype.val : ↥A → N) p := by
      intro s_fin hs_fin
      have hmax : ∀ l : List (L_expLog.Formula (↥A ⊕ Unit)), (∀ φ ∈ l, φ ∈ p) →
          ∃ m : ℕ, ∀ φ ∈ l,
            (∃ (k : ℕ) (a : B), k ≤ m ∧ (a : M) < x k ∧
              φ = elLtF (Term.var (Sum.inl ⟨f a, ⟨a, rfl⟩⟩)) (towerTerm k)) ∨
            (∃ (k : ℕ) (a : B), k ≤ m ∧ x k < (a : M) ∧
              φ = elLtF (towerTerm k) (Term.var (Sum.inl ⟨f a, ⟨a, rfl⟩⟩))) := by
        intro l
        induction l with
        | nil => intro _; exact ⟨0, fun _ h ↦ by cases h⟩
        | cons φ t ih =>
          intro hmem
          obtain ⟨m₁, hm₁⟩ := ih (fun ψ hψ ↦ hmem ψ (List.mem_cons_of_mem φ hψ))
          rcases hmem φ (List.mem_cons_self ..) with
              ⟨k, a, ha, rfl⟩ | ⟨k, a, ha, rfl⟩
          · refine ⟨max k m₁, fun ψ hψ ↦ ?_⟩
            rcases List.mem_cons.mp hψ with rfl | hψt
            · exact Or.inl ⟨k, a, le_max_left k m₁, ha, rfl⟩
            · rcases hm₁ ψ hψt with ⟨k', a', hk', ha', rfl⟩ | ⟨k', a', hk', ha', rfl⟩
              · exact Or.inl ⟨k', a', hk'.trans (le_max_right k m₁), ha', rfl⟩
              · exact Or.inr ⟨k', a', hk'.trans (le_max_right k m₁), ha', rfl⟩
          · refine ⟨max k m₁, fun ψ hψ ↦ ?_⟩
            rcases List.mem_cons.mp hψ with rfl | hψt
            · exact Or.inr ⟨k, a, le_max_left k m₁, ha, rfl⟩
            · rcases hm₁ ψ hψt with ⟨k', a', hk', ha', rfl⟩ | ⟨k', a', hk', ha', rfl⟩
              · exact Or.inl ⟨k', a', hk'.trans (le_max_right k m₁), ha', rfl⟩
              · exact Or.inr ⟨k', a', hk'.trans (le_max_right k m₁), ha', rfl⟩
      obtain ⟨m, hm⟩ := hmax s_fin.toList (fun φ hφ ↦ hs_fin (Finset.mem_toList.mp hφ))
      have hbound : ∀ l : List (L_expLog.Formula (↥A ⊕ Unit)),
          (∀ φ ∈ l,
            (∃ (k : ℕ) (a : B), k ≤ m ∧ (a : M) < x k ∧
              φ = elLtF (Term.var (Sum.inl ⟨f a, ⟨a, rfl⟩⟩)) (towerTerm k)) ∨
            (∃ (k : ℕ) (a : B), k ≤ m ∧ x k < (a : M) ∧
              φ = elLtF (towerTerm k) (Term.var (Sum.inl ⟨f a, ⟨a, rfl⟩⟩)))) →
          ∃ (lo hi : Option B),
            (∀ u, lo = some u → (u : M) < x m) ∧
            (∀ v, hi = some v → x m < (v : M)) ∧
            (∀ w : N, (∀ u, lo = some u → f u < w) → (∀ v, hi = some v → w < f v) →
              ∀ φ ∈ l, φ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ pushFrom 0 m w))) := by
        intro l
        induction l with
        | nil =>
          intro _
          exact ⟨none, none, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
            (fun _ _ _ _ h ↦ by cases h)⟩
        | cons φ t ih =>
          intro hmem
          obtain ⟨lo, hi, hlo, hhi, hsat_t⟩ :=
            ih (fun ψ hψ ↦ hmem ψ (List.mem_cons_of_mem φ hψ))
          rcases hmem φ (List.mem_cons_self ..) with
              ⟨k, a, hkm, ha, rfl⟩ | ⟨k, a, hkm, ha, rfl⟩
          · have hkm_add : k + (m - k) = m := Nat.add_sub_of_le hkm
            rcases (hpull (m - k) k).1 a ha with h1 | ⟨u, hu, h2⟩ | ⟨v, hv, h3⟩
            · refine ⟨lo, hi, hlo, hhi, fun w hw_lo hw_hi ψ hψ ↦ ?_⟩
              rcases List.mem_cons.mp hψ with rfl | hψt
              · rw [realize_elLtF, Term.realize_var, Sum.elim_inl, hreal_tower,
                  heval_pushFrom m k hkm w]
                exact h1 w
              · exact hsat_t w hw_lo hw_hi ψ hψt
            · obtain ⟨lo', hlo', hmerge⟩ := merge_lo_option f lo u hlo (hkm_add ▸ hu)
              refine ⟨lo', hi, hlo', hhi, fun w hw_lo hw_hi ψ hψ ↦ ?_⟩
              obtain ⟨hw_old, hw_u⟩ := hmerge w hw_lo
              rcases List.mem_cons.mp hψ with rfl | hψt
              · rw [realize_elLtF, Term.realize_var, Sum.elim_inl, hreal_tower,
                  heval_pushFrom m k hkm w]
                exact h2 w hw_u
              · exact hsat_t w hw_old hw_hi ψ hψt
            · obtain ⟨hi', hhi', hmerge⟩ := merge_hi_option f hi v hhi (hkm_add ▸ hv)
              refine ⟨lo, hi', hlo, hhi', fun w hw_lo hw_hi ψ hψ ↦ ?_⟩
              obtain ⟨hw_old, hw_v⟩ := hmerge w hw_hi
              rcases List.mem_cons.mp hψ with rfl | hψt
              · rw [realize_elLtF, Term.realize_var, Sum.elim_inl, hreal_tower,
                  heval_pushFrom m k hkm w]
                exact h3 w hw_v
              · exact hsat_t w hw_lo hw_old ψ hψt
          · have hkm_add : k + (m - k) = m := Nat.add_sub_of_le hkm
            rcases (hpull (m - k) k).2 a ha with h1 | ⟨u, hu, h2⟩ | ⟨v, hv, h3⟩
            · refine ⟨lo, hi, hlo, hhi, fun w hw_lo hw_hi ψ hψ ↦ ?_⟩
              rcases List.mem_cons.mp hψ with rfl | hψt
              · rw [realize_elLtF, Term.realize_var, Sum.elim_inl, hreal_tower,
                  heval_pushFrom m k hkm w]
                exact h1 w
              · exact hsat_t w hw_lo hw_hi ψ hψt
            · obtain ⟨lo', hlo', hmerge⟩ := merge_lo_option f lo u hlo (hkm_add ▸ hu)
              refine ⟨lo', hi, hlo', hhi, fun w hw_lo hw_hi ψ hψ ↦ ?_⟩
              obtain ⟨hw_old, hw_u⟩ := hmerge w hw_lo
              rcases List.mem_cons.mp hψ with rfl | hψt
              · rw [realize_elLtF, Term.realize_var, Sum.elim_inl, hreal_tower,
                  heval_pushFrom m k hkm w]
                exact h2 w hw_u
              · exact hsat_t w hw_old hw_hi ψ hψt
            · obtain ⟨hi', hhi', hmerge⟩ := merge_hi_option f hi v hhi (hkm_add ▸ hv)
              refine ⟨lo, hi', hlo, hhi', fun w hw_lo hw_hi ψ hψ ↦ ?_⟩
              obtain ⟨hw_old, hw_v⟩ := hmerge w hw_hi
              rcases List.mem_cons.mp hψ with rfl | hψt
              · rw [realize_elLtF, Term.realize_var, Sum.elim_inl, hreal_tower,
                  heval_pushFrom m k hkm w]
                exact h3 w hw_v
              · exact hsat_t w hw_lo hw_old ψ hψt
      obtain ⟨lo, hi, hlo, hhi, hsat_l⟩ := hbound s_fin.toList hm
      obtain ⟨w, hw_lo, hw_hi⟩ := exists_between_option f lo hi hlo hhi
      exact ⟨fun _ ↦ pushFrom 0 m w,
        fun φ hφ ↦ hsat_l w hw_lo hw_hi φ (Finset.mem_toList.mpr hφ)⟩
    obtain ⟨y, hy⟩ := hsat.exists_realize_one_type_over_set hcard p hp
    let x' : ℕ → N := evalTower y
    have hlt_mp : ∀ k (a : B), (a : M) < x k → f a < x' k := fun k a ha ↦ by
      have h := hy _ (Or.inl ⟨k, a, ha, rfl⟩)
      rw [realize_elLtF, Term.realize_var, Sum.elim_inl, hreal_tower] at h
      exact h
    have hgt_mp : ∀ k (a : B), x k < (a : M) → x' k < f a := fun k a ha ↦ by
      have h := hy _ (Or.inr ⟨k, a, ha, rfl⟩)
      rw [realize_elLtF, Term.realize_var, Sum.elim_inl, hreal_tower] at h
      exact h
    have hx'_pos : ∀ k, 0 < x' k := fun k ↦ by
      rw [← embedding_map_zero f]
      exact hlt_mp k ⟨0, substructure_zero_mem B⟩ (hx_pos k)
    have hx'_rec : ∀ k, logM (x' k) = f (d k) + (if s k then x' (k + 1) else -x' (k + 1)) := by
      intro k
      change logM (evalTower y k) = f (d k) +
        (if s k then evalStep k (evalTower y k) else -(evalStep k (evalTower y k)))
      dsimp only [evalStep]
      cases s k <;> simp
    have hcut_lt : ∀ k (a : B), (a : M) < x k ↔ f a < x' k := fun k a ↦
      ⟨hlt_mp k a, fun hfa ↦ by
        rcases lt_trichotomy (a : M) (x k) with h1 | h2 | h3
        · exact h1
        · exact absurd (h2 ▸ a.property) (hx_notB k)
        · exact absurd (hfa.trans (hgt_mp k a h3)) (lt_irrefl _)⟩
    have hcut_gt : ∀ k (a : B), x k < (a : M) ↔ x' k < f a := fun k a ↦
      ⟨hgt_mp k a, fun hfa ↦ by
        rcases lt_trichotomy (x k) (a : M) with h1 | h2 | h3
        · exact h1
        · exact absurd (h2.symm ▸ a.property) (hx_notB k)
        · exact absurd (hfa.trans (hlt_mp k a h3)) (lt_irrefl _)⟩
    obtain ⟨E, g, hBE, hx0E, hgf, _⟩ :=
      exists_logTower_extension B f x x' d s hx_pos hx'_pos hx_notVal hx_inf
        hx_rec hx'_rec hcut_lt hcut_gt
    have hbE : b ∈ E :=
      (Substructure.closure_le.mpr (Set.union_subset hBE (Set.singleton_subset_iff.mpr hx0E)))
        (seq 0).good
    exact ⟨E, g, hBE, hbE, hgf⟩

end OneStepSaturated

/-! ### 3. Sharp Same-Cut Embedding Over `ℝ` (Zero Saturation) -/

section RealCutEmbedding

variable {M : Type w} {N : Type w'}
  [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).Structure M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M]
  [anStarToExpLog.IsExpansionOn M]
  [LinearOrder N] [Field N] [IsStrictOrderedRing N]
  [(realExpansion anStarExpLogFamily).Structure N]
  [(realExpansion anStarExpLogFamily).OrderedStructure N]
  [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N]
  [anStarToExpLog.IsExpansionOn N]

private lemma funMap_realEmbed_expLog {K : Type*} [L_expLog.Structure K]
    [K ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    {n : ℕ} (fn : L_expLog.Functions n) (r : Fin n → ℝ) :
    funMap (L := L_expLog) fn (fun i ↦ dmmEmbed anStarExpLogFamily K (r i)) =
      dmmEmbed anStarExpLogFamily K (funMap (L := L_expLog) fn r) := by
  let t1 : L_expLog.Term (Empty ⊕ Fin 0) :=
    Term.func fn (fun i ↦ Term.func (RealExpansionFunc.constSym (r i) : L_expLog.Functions 0)
      Fin.elim0)
  let t2 : L_expLog.Term (Empty ⊕ Fin 0) :=
    Term.func (RealExpansionFunc.constSym (funMap (L := L_expLog) fn r) : L_expLog.Functions 0)
      Fin.elim0
  have h1R : Term.realize (Sum.elim Empty.elim Fin.elim0) t1 = funMap (L := L_expLog) fn r := by
    change funMap (L := L_expLog) fn (fun i ↦
      funMap (L := L_expLog) (RealExpansionFunc.constSym (r i) : L_expLog.Functions 0) _) = _
    refine congrArg (funMap (L := L_expLog) fn) (funext fun i ↦ ?_)
    rfl
  have h2R : Term.realize (Sum.elim Empty.elim Fin.elim0) t2 = funMap (L := L_expLog) fn r := rfl
  have h1K : Term.realize (Sum.elim Empty.elim Fin.elim0) t1 =
      funMap (L := L_expLog) fn (fun i ↦ dmmEmbed anStarExpLogFamily K (r i)) := by
    change funMap (L := L_expLog) fn (fun i ↦
      funMap (L := L_expLog) (RealExpansionFunc.constSym (r i) : L_expLog.Functions 0) _) = _
    refine congrArg (funMap (L := L_expLog) fn) (funext fun i ↦ ?_)
    rw [realEmbed_def]
    exact congrArg (funMap (L := L_expLog) _) (Subsingleton.elim _ _)
  have h2K : Term.realize (Sum.elim Empty.elim Fin.elim0) t2 =
      dmmEmbed anStarExpLogFamily K (funMap (L := L_expLog) fn r) := by
    change funMap (L := L_expLog)
      (RealExpansionFunc.constSym (funMap (L := L_expLog) fn r) : L_expLog.Functions 0) _ = _
    rw [realEmbed_def]
    exact congrArg (funMap (L := L_expLog) _) (Subsingleton.elim _ _)
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := K) (n := 0)
    ((BoundedFormula.IsAtomic.equal t1 t2).isQF) (fun v ↦ by
      have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      subst hv
      rw [BoundedFormula.realize_bdEqual, h1R, h2R]) Fin.elim0
  rw [BoundedFormula.realize_bdEqual, h1K, h2K] at h
  exact h

private noncomputable def realSubstructure (K : Type*) [L_expLog.Structure K]
    [K ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences] :
    L_expLog.Substructure K where
  carrier := Set.range (dmmEmbed anStarExpLogFamily K)
  fun_mem {n} fn x hx := by
    let r : Fin n → ℝ := fun i ↦ (hx i).choose
    have hr : ∀ i, dmmEmbed anStarExpLogFamily K (r i) = x i := fun i ↦ (hx i).choose_spec
    refine ⟨funMap (L := L_expLog) fn r, ?_⟩
    rw [← funMap_realEmbed_expLog fn r]
    exact congrArg (funMap (L := L_expLog) fn) (funext hr)

omit [(realExpansion anStarFamily).Structure M] [anStarToExpLog.IsExpansionOn M]
  [(realExpansion anStarFamily).Structure N] [anStarToExpLog.IsExpansionOn N] in
private noncomputable def realSubstructureEmb :
    realSubstructure M ↪[L_expLog] N where
  toFun x := dmmEmbed anStarExpLogFamily N x.property.choose
  inj' x y h := by
    have hch := realEmbed_injective (F := anStarExpLogFamily) (M := N) h
    apply Subtype.ext
    rw [← x.property.choose_spec, ← y.property.choose_spec, hch]
  map_fun' {n} fn x := by
    let r : Fin n → ℝ := fun i ↦ (x i).property.choose
    have hr : ∀ i, dmmEmbed anStarExpLogFamily M (r i) = (x i).val :=
        fun i ↦ (x i).property.choose_spec
    have hval : (funMap (L := L_expLog) fn x : realSubstructure M).val =
        dmmEmbed anStarExpLogFamily M (funMap (L := L_expLog) fn r) := by
      change funMap (L := L_expLog) fn (fun i ↦ (x i).val) = _
      rw [← funMap_realEmbed_expLog fn r]
      exact congrArg (funMap (L := L_expLog) fn) (funext fun i ↦ (hr i).symm)
    have hch : (funMap (L := L_expLog) fn x : realSubstructure M).property.choose =
        funMap (L := L_expLog) fn r :=
      realEmbed_injective (F := anStarExpLogFamily) (M := M)
        ((funMap (L := L_expLog) fn x : realSubstructure M).property.choose_spec.trans hval)
    change dmmEmbed anStarExpLogFamily N _ = _
    rw [hch, ← funMap_realEmbed_expLog fn r]
    rfl
  map_rel' {n} rel x := by
    cases rel
    have hargM : (fun i : Fin 2 ↦ (x i).val) =
        ![dmmEmbed anStarExpLogFamily M (x 0).property.choose,
          dmmEmbed anStarExpLogFamily M (x 1).property.choose] := by
      ext i; fin_cases i
      · exact (x 0).property.choose_spec.symm
      · exact (x 1).property.choose_spec.symm
    have hargN : (fun i : Fin 2 ↦ dmmEmbed anStarExpLogFamily N (x i).property.choose) =
        ![dmmEmbed anStarExpLogFamily N (x 0).property.choose,
          dmmEmbed anStarExpLogFamily N (x 1).property.choose] := by
      ext i; fin_cases i <;> rfl
    change RelMap (L := L_expLog) (RealExpansionRel.leSym : L_expLog.Relations 2)
        (fun i ↦ dmmEmbed anStarExpLogFamily N (x i).property.choose) ↔
      RelMap (L := L_expLog) (RealExpansionRel.leSym : L_expLog.Relations 2) (fun i ↦ (x i).val)
    rw [hargM, hargN, relMap_leSym_iff, relMap_leSym_iff, realEmbed_le_iff, realEmbed_le_iff]

private lemma realEmbed_mem_realSubstructure (K : Type*) [L_expLog.Structure K]
    [K ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences] (r : ℝ) :
    dmmEmbed anStarExpLogFamily K r ∈ realSubstructure K := ⟨r, rfl⟩

private lemma exists_embedding_over_reals_of_pos_infinite
    {y : M} {y' : N}
    (hy_pos : 0 < y) (hy_inf : IsInfiniteVal y)
    (hy'_pos : 0 < y') (hy'_inf : IsInfiniteVal y') :
    ∃ (E : L_expLog.Substructure M) (g : E ↪[L_expLog] N)
      (hRE : realSubstructure M ≤ E) (hyE : y ∈ E),
      (∀ r : ℝ, g ⟨dmmEmbed anStarExpLogFamily M r, hRE (realEmbed_mem_realSubstructure M r)⟩ =
        dmmEmbed anStarExpLogFamily N r) ∧
      g ⟨y, hyE⟩ = y' := by
  let B : L_expLog.Substructure M := realSubstructure M
  let f : B ↪[L_expLog] N := realSubstructureEmb
  have hf_real : ∀ r : ℝ,
      f ⟨dmmEmbed anStarExpLogFamily M r, realEmbed_mem_realSubstructure M r⟩ =
      dmmEmbed anStarExpLogFamily N r := fun r ↦ by
    change dmmEmbed anStarExpLogFamily N (realEmbed_mem_realSubstructure M r).choose = _
    have hch := realEmbed_injective (F := anStarExpLogFamily) (M := M)
      (realEmbed_mem_realSubstructure M r).choose_spec
    rw [hch]
  let x : ℕ → M := fun k ↦ logM^[k] y
  let x' : ℕ → N := fun k ↦ logM^[k] y'
  let d : ℕ → B := fun _ ↦ ⟨0, substructure_zero_mem B⟩
  let s : ℕ → Bool := fun _ ↦ true
  have hx_prop : ∀ k, 0 < x k ∧ IsInfiniteVal (x k) := by
    intro k
    induction k with
    | zero => exact ⟨hy_pos, hy_inf⟩
    | succ j ih =>
      have hsucc : x (j + 1) = logM (x j) := Function.iterate_succ_apply' logM j y
      rw [hsucc]
      have h1 : 1 < x j := by
        have h := ih.2 1
        rwa [Nat.cast_one, abs_of_pos ih.1] at h
      exact ⟨by rw [← logM_one (M := M), logM_lt_logM one_pos ih.1]; exact h1,
        isInfiniteVal_logM_of_isInfiniteVal ih.1 ih.2⟩
  have hx'_prop : ∀ k, 0 < x' k ∧ IsInfiniteVal (x' k) := by
    intro k
    induction k with
    | zero => exact ⟨hy'_pos, hy'_inf⟩
    | succ j ih =>
      have hsucc : x' (j + 1) = logM (x' j) := Function.iterate_succ_apply' logM j y'
      rw [hsucc]
      have h1 : 1 < x' j := by
        have h := ih.2 1
        rwa [Nat.cast_one, abs_of_pos ih.1] at h
      exact ⟨by rw [← logM_one (M := N), logM_lt_logM one_pos ih.1]; exact h1,
        isInfiniteVal_logM_of_isInfiniteVal ih.1 ih.2⟩
  have hreal_bddM : ∀ r : ℝ, IsBoundedVal (dmmEmbed anStarExpLogFamily M r) := fun r ↦ by
    refine ⟨Nat.ceil |r|, abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [← realEmbed_natCast (F := anStarExpLogFamily), ← realEmbed_neg, realEmbed_le_iff]
      exact (neg_le_neg (Nat.le_ceil |r|)).trans (neg_abs_le r)
    · rw [← realEmbed_natCast (F := anStarExpLogFamily), realEmbed_le_iff]
      exact (le_abs_self r).trans (Nat.le_ceil |r|)
  have hreal_bddN : ∀ r : ℝ, IsBoundedVal (dmmEmbed anStarExpLogFamily N r) := fun r ↦ by
    refine ⟨Nat.ceil |r|, abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [← realEmbed_natCast (F := anStarExpLogFamily), ← realEmbed_neg, realEmbed_le_iff]
      exact (neg_le_neg (Nat.le_ceil |r|)).trans (neg_abs_le r)
    · rw [← realEmbed_natCast (F := anStarExpLogFamily), realEmbed_le_iff]
      exact (le_abs_self r).trans (Nat.le_ceil |r|)
  have hx_notVal : ∀ k, ¬ HasValIn (B : Set M) (x k) := by
    intro k ⟨z, hzB, _, hveq⟩
    obtain ⟨r, rfl⟩ := hzB
    obtain ⟨n, hn⟩ := hveq.1
    obtain ⟨m, hm⟩ := hreal_bddM r
    have hle : |x k| ≤ ((n * m : ℕ) : M) := by
      rw [Nat.cast_mul]
      exact hn.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n))
    exact not_lt.mpr hle ((hx_prop k).2 (n * m))
  have hlt_allM : ∀ k (a : B), (a : M) < x k := fun k ⟨z, hz⟩ ↦ by
    obtain ⟨r, rfl⟩ := hz
    obtain ⟨m, hm⟩ := hreal_bddM r
    have hinf := (hx_prop k).2 m
    rw [abs_of_pos (hx_prop k).1] at hinf
    exact ((le_abs_self _).trans hm).trans_lt hinf
  have hlt_allN : ∀ k (a : B), f a < x' k := fun k ⟨z, hz⟩ ↦ by
    obtain ⟨r, rfl⟩ := hz
    rw [hf_real r]
    obtain ⟨m, hm⟩ := hreal_bddN r
    have hinf := (hx'_prop k).2 m
    rw [abs_of_pos (hx'_prop k).1] at hinf
    exact ((le_abs_self _).trans hm).trans_lt hinf
  have hx_rec : ∀ k, logM (x k) = (d k : M) + (if s k then x (k + 1) else -x (k + 1)) := fun k ↦ by
    simp only [d, s, ↓reduceIte, zero_add]
    exact (Function.iterate_succ_apply' logM k y).symm
  have hx'_rec : ∀ k,
      logM (x' k) = f (d k) + (if s k then x' (k + 1) else -x' (k + 1)) := fun k ↦ by
    have hf0 : f (d k) = 0 := embedding_map_zero f
    simp only [s, ↓reduceIte, hf0, zero_add]
    exact (Function.iterate_succ_apply' logM k y').symm
  obtain ⟨E, g, hBE, hyE, hgf, hgy⟩ := exists_logTower_extension B f x x' d s
    (fun k ↦ (hx_prop k).1) (fun k ↦ (hx'_prop k).1) hx_notVal (fun k ↦ (hx_prop (k + 1)).2)
    hx_rec hx'_rec
    (fun k a ↦ ⟨fun _ ↦ hlt_allN k a, fun _ ↦ hlt_allM k a⟩)
    (fun k a ↦ ⟨fun h ↦ absurd (h.trans (hlt_allM k a)) (lt_irrefl _),
      fun h ↦ absurd (h.trans (hlt_allN k a)) (lt_irrefl _)⟩)
  exact ⟨E, g, hBE, hyE,
    fun r ↦ (hgf ⟨dmmEmbed anStarExpLogFamily M r, realEmbed_mem_realSubstructure M r⟩).trans
      (hf_real r), hgy⟩

/-- **Sharp Same-Cut Embedding Over `ℝ` (Zero Saturation)**: if `a : M` and `a' : N` realize the
same order cut over `ℝ` in ordered-field models `M, N` of
`(realExpansionTheory anStarExpLogFamily).universalConsequences`, then there exist an
`L_{an,exp,log}^*`-substructure `E ≤ M` containing `a` and an embedding `g : E ↪ N` mapping
`a ↦ a'`. -/
theorem exists_embedding_over_reals_of_sameCut
    {a : M} {a' : N}
    (hcut_lt : ∀ r : ℝ,
      dmmEmbed anStarExpLogFamily M r < a ↔ dmmEmbed anStarExpLogFamily N r < a')
    (hcut_gt : ∀ r : ℝ,
      a < dmmEmbed anStarExpLogFamily M r ↔ a' < dmmEmbed anStarExpLogFamily N r) :
    ∃ (E : (realExpansion anStarExpLogFamily).Substructure M)
      (g : E ↪[realExpansion anStarExpLogFamily] N)
      (haE : a ∈ E),
      g ⟨a, haE⟩ = a' := by
  by_cases haR : a ∈ realSubstructure M
  · obtain ⟨r, rfl⟩ := haR
    have ha'_eq : a' = dmmEmbed anStarExpLogFamily N r := by
      rcases lt_trichotomy a' (dmmEmbed anStarExpLogFamily N r) with h1 | h2 | h3
      · exact absurd ((hcut_gt r).mpr h1) (lt_irrefl _)
      · exact h2
      · exact absurd ((hcut_lt r).mpr h3) (lt_irrefl _)
    refine ⟨realSubstructure M, realSubstructureEmb, realEmbed_mem_realSubstructure M r, ?_⟩
    rw [ha'_eq]
    change dmmEmbed anStarExpLogFamily N _ = dmmEmbed anStarExpLogFamily N r
    have hch := realEmbed_injective (F := anStarExpLogFamily) (M := M)
      (realEmbed_mem_realSubstructure M r).choose_spec
    rw [hch]
  · by_cases hbdd : IsBoundedVal a
    · let r : ℝ := dmmStd anStarExpLogFamily a
      have hinf_sub : IsInfinitesimal (a - dmmEmbed anStarExpLogFamily M r) :=
        isInfinitesimal_sub_realEmbed_stdPart hbdd
      have hne : a - dmmEmbed anStarExpLogFamily M r ≠ 0 :=
        fun h0 ↦ haR ⟨r, (sub_eq_zero.mp h0).symm⟩
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hltM : a < dmmEmbed anStarExpLogFamily M r := sub_neg.mp hneg
        have hltN : a' < dmmEmbed anStarExpLogFamily N r := (hcut_gt r).mp hltM
        let y : M := (dmmEmbed anStarExpLogFamily M r - a)⁻¹
        let y' : N := (dmmEmbed anStarExpLogFamily N r - a')⁻¹
        have hy_pos : 0 < y := inv_pos.mpr (sub_pos.mpr hltM)
        have hy'_pos : 0 < y' := inv_pos.mpr (sub_pos.mpr hltN)
        have hy_inf : IsInfiniteVal y := by
          have h1 : IsInfinitesimal (dmmEmbed anStarExpLogFamily M r - a) := by
            have heq : dmmEmbed anStarExpLogFamily M r - a =
                -(a - dmmEmbed anStarExpLogFamily M r) := by
              ring
            rw [heq]; exact isInfinitesimal_neg hinf_sub
          exact (isInfinitesimal_iff_inv_isInfiniteVal (sub_pos.mpr hltM).ne').mp h1
        have hy'_inf : IsInfiniteVal y' := fun n ↦ by
          have hpos_eps : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ :=
            inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
          have hlt_epsM : dmmEmbed anStarExpLogFamily M (r - ((n + 1 : ℕ) : ℝ)⁻¹) < a := by
            have h1 := (isInfinitesimal_iff_lt_realEmbed (F := anStarExpLogFamily)).mp hinf_sub
              (((n + 1 : ℕ) : ℝ)⁻¹) hpos_eps
            rw [realEmbed_sub]
            have h2 := (abs_lt.mp h1).1
            linarith
          have hlt_epsN : dmmEmbed anStarExpLogFamily N (r - ((n + 1 : ℕ) : ℝ)⁻¹) < a' :=
            (hcut_lt _).mp hlt_epsM
          rw [realEmbed_sub, realEmbed_inv, realEmbed_natCast] at hlt_epsN
          have hdiffN : dmmEmbed anStarExpLogFamily N r - a' < ((n + 1 : ℕ) : N)⁻¹ := by linarith
          have hinvN : ((n + 1 : ℕ) : N) < y' := by
            dsimp only [y']
            rwa [lt_inv_comm₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) (sub_pos.mpr hltN)]
          rw [abs_of_pos hy'_pos]
          exact lt_trans (by norm_cast; omega) hinvN
        obtain ⟨E, g, hRE, hyE, hgr, hgy⟩ :=
          exists_embedding_over_reals_of_pos_infinite hy_pos hy_inf hy'_pos hy'_inf
        have ha_eq : a = dmmEmbed anStarExpLogFamily M r - y⁻¹ := by
          dsimp only [y]; rw [inv_inv]; ring
        have ha'_eq : a' = dmmEmbed anStarExpLogFamily N r - y'⁻¹ := by
          dsimp only [y']; rw [inv_inv]; ring
        have hrE : dmmEmbed anStarExpLogFamily M r ∈ E := hRE (realEmbed_mem_realSubstructure M r)
        have haE : a ∈ E := by
          rw [ha_eq]
          exact substructure_sub_mem E hrE (substructure_inv_mem anStarExpLogFamily_inv_mem E hyE)
        refine ⟨E, g, haE, ?_⟩
        have hsub : (⟨a, haE⟩ : E) = ⟨dmmEmbed anStarExpLogFamily M r - y⁻¹,
            substructure_sub_mem E hrE
              (substructure_inv_mem anStarExpLogFamily_inv_mem E hyE)⟩ := Subtype.ext ha_eq
        rw [hsub, embedding_map_sub g ⟨dmmEmbed anStarExpLogFamily M r, hrE⟩
            ⟨y⁻¹, substructure_inv_mem anStarExpLogFamily_inv_mem E hyE⟩,
          hgr r, embedding_map_inv anStarExpLogFamily_inv_mem g ⟨y, hyE⟩, hgy, ← ha'_eq]
      · have hgtM : dmmEmbed anStarExpLogFamily M r < a := sub_pos.mp hpos
        have hgtN : dmmEmbed anStarExpLogFamily N r < a' := (hcut_lt r).mp hgtM
        let y : M := (a - dmmEmbed anStarExpLogFamily M r)⁻¹
        let y' : N := (a' - dmmEmbed anStarExpLogFamily N r)⁻¹
        have hy_pos : 0 < y := inv_pos.mpr (sub_pos.mpr hgtM)
        have hy'_pos : 0 < y' := inv_pos.mpr (sub_pos.mpr hgtN)
        have hy_inf : IsInfiniteVal y :=
          (isInfinitesimal_iff_inv_isInfiniteVal (sub_pos.mpr hgtM).ne').mp hinf_sub
        have hy'_inf : IsInfiniteVal y' := fun n ↦ by
          have hpos_eps : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ :=
            inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
          have hlt_epsM : a < dmmEmbed anStarExpLogFamily M (r + ((n + 1 : ℕ) : ℝ)⁻¹) := by
            have h1 := (isInfinitesimal_iff_lt_realEmbed (F := anStarExpLogFamily)).mp hinf_sub
              (((n + 1 : ℕ) : ℝ)⁻¹) hpos_eps
            rw [realEmbed_add]
            have h2 := (abs_lt.mp h1).2
            linarith
          have hlt_epsN : a' < dmmEmbed anStarExpLogFamily N (r + ((n + 1 : ℕ) : ℝ)⁻¹) :=
            (hcut_gt _).mp hlt_epsM
          rw [realEmbed_add, realEmbed_inv, realEmbed_natCast] at hlt_epsN
          have hdiffN : a' - dmmEmbed anStarExpLogFamily N r < ((n + 1 : ℕ) : N)⁻¹ := by linarith
          have hinvN : ((n + 1 : ℕ) : N) < y' := by
            dsimp only [y']
            rwa [lt_inv_comm₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) (sub_pos.mpr hgtN)]
          rw [abs_of_pos hy'_pos]
          exact lt_trans (by norm_cast; omega) hinvN
        obtain ⟨E, g, hRE, hyE, hgr, hgy⟩ :=
          exists_embedding_over_reals_of_pos_infinite hy_pos hy_inf hy'_pos hy'_inf
        have ha_eq : a = dmmEmbed anStarExpLogFamily M r + y⁻¹ := by
          dsimp only [y]; rw [inv_inv]; ring
        have ha'_eq : a' = dmmEmbed anStarExpLogFamily N r + y'⁻¹ := by
          dsimp only [y']; rw [inv_inv]; ring
        have hrE : dmmEmbed anStarExpLogFamily M r ∈ E := hRE (realEmbed_mem_realSubstructure M r)
        have haE : a ∈ E := by
          rw [ha_eq]
          exact substructure_add_mem E hrE (substructure_inv_mem anStarExpLogFamily_inv_mem E hyE)
        refine ⟨E, g, haE, ?_⟩
        have hsub : (⟨a, haE⟩ : E) = ⟨dmmEmbed anStarExpLogFamily M r + y⁻¹,
            substructure_add_mem E hrE
              (substructure_inv_mem anStarExpLogFamily_inv_mem E hyE)⟩ := Subtype.ext ha_eq
        rw [hsub, embedding_map_add g ⟨dmmEmbed anStarExpLogFamily M r, hrE⟩
            ⟨y⁻¹, substructure_inv_mem anStarExpLogFamily_inv_mem E hyE⟩,
          hgr r, embedding_map_inv anStarExpLogFamily_inv_mem g ⟨y, hyE⟩, hgy, ← ha'_eq]
    · have ha_inf : IsInfiniteVal a := not_isBoundedVal_iff_isInfiniteVal.mp hbdd
      have ha0 : a ≠ 0 := fun h0 ↦ haR ⟨0, by rw [realEmbed_zero, h0]⟩
      rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
      · have ha'_neg : a' < 0 := by
          have h := (hcut_gt 0).mp (by rwa [realEmbed_zero])
          rwa [realEmbed_zero] at h
        have hy_inf : IsInfiniteVal (-a) := fun n ↦ by
          simpa only [abs_neg] using ha_inf n
        have hy'_inf : IsInfiniteVal (-a') := fun n ↦ by
          have hM : a < dmmEmbed anStarExpLogFamily M (-(n : ℝ)) := by
            rw [realEmbed_neg, realEmbed_natCast]
            have h := ha_inf n
            rw [abs_of_neg ha_neg] at h
            linarith
          have hN : a' < dmmEmbed anStarExpLogFamily N (-(n : ℝ)) := (hcut_gt _).mp hM
          rw [realEmbed_neg, realEmbed_natCast] at hN
          rw [abs_of_pos (neg_pos.mpr ha'_neg)]
          linarith
        obtain ⟨E, g, _, hyE, _, hgy⟩ :=
          exists_embedding_over_reals_of_pos_infinite (neg_pos.mpr ha_neg) hy_inf
            (neg_pos.mpr ha'_neg) hy'_inf
        have haE : a ∈ E := by
          have heq : a = -(-a) := (neg_neg a).symm
          rw [heq]; exact substructure_neg_mem E hyE
        refine ⟨E, g, haE, ?_⟩
        have hsub : (⟨a, haE⟩ : E) = ⟨-(-a), substructure_neg_mem E hyE⟩ :=
          Subtype.ext (neg_neg a).symm
        rw [hsub, embedding_map_neg g ⟨-a, hyE⟩, hgy, neg_neg]
      · have ha'_pos : 0 < a' := by
          have h := (hcut_lt 0).mp (by rwa [realEmbed_zero])
          rwa [realEmbed_zero] at h
        have hy'_inf : IsInfiniteVal a' := fun n ↦ by
          have hM : dmmEmbed anStarExpLogFamily M (n : ℝ) < a := by
            rw [realEmbed_natCast]
            have h := ha_inf n
            rwa [abs_of_pos ha_pos] at h
          have hN : dmmEmbed anStarExpLogFamily N (n : ℝ) < a' := (hcut_lt _).mp hM
          rw [realEmbed_natCast] at hN
          rwa [abs_of_pos ha'_pos]
        obtain ⟨E, g, _, haE, _, hga⟩ :=
          exists_embedding_over_reals_of_pos_infinite ha_pos ha_inf ha'_pos hy'_inf
        exact ⟨E, g, haE, hga⟩

end RealCutEmbedding

end Real
