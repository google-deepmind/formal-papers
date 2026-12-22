module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticValuation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Exponential-Logarithmic Ordered Fields and Restricted Analytic Closure

This module builds the foundational infrastructure for Section 3 of
van den Dries–Macintyre–Marker (1994), *The elementary theory of restricted analytic fields with
exponentiation* (*Ann. of Math.* 140(1), 183–205):

1. **Language Reduct & Ordered-Field Bridge**: defines the language inclusion
   `Real.anStarToExpLog : realExpansion anStarFamily →ᴸ realExpansion anStarExpLogFamily`,
   reduct bridges (`Real.with_anStarExpLog_orderedField`, `Real.substructureReduct`,
   `Real.embeddingReduct`), and the model-level operations `Real.expM` and `Real.logM`.
2. **Universal Identities & Convex Valuation Laws**: establishes the ordered-group homomorphism
   laws, monotonicity, rational power identities, and convex-valuation laws (`ValEquiv`,
   `ValAsymp`, `ValLt`) for `expM` and `logM` in any model of
   `(realExpansionTheory anStarExpLogFamily).universalConsequences`.
3. **Restricted Analytic Closure**: proves that restricted analytic $\exp$ on $[-1, 1]$ and
   $\log(1 + \frac{1}{2} t)$ on $[-1, 1]$ belong to `anStarFamily 1`, giving `expM`-closure on
   bounded elements and `logM`-closure on `ValAsymp · 1` elements for every `L_an^*`-substructure,
   and preservation of `rpowM` and `ValAsymp · 1` logarithms by every `L_an^*`-embedding.

## Main Declarations

* `Real.anStarToExpLog`, `Real.with_anStarExpLog_orderedField`
* `Real.substructureReduct`, `Real.embeddingReduct`
* `Real.expM`, `Real.logM`
* `Real.substructure_expM_mem_of_isBoundedVal`, `Real.substructure_logM_mem_of_valAsymp_one`
* `Real.embedding_map_rpowM_anStar`, `Real.embedding_map_logM_of_valAsymp_one`
-/

universe w w'

namespace Real

open FirstOrder Language Structure

private noncomputable abbrev L_anStar := realExpansion anStarFamily

private noncomputable abbrev L_expLog := realExpansion anStarExpLogFamily

private noncomputable abbrev T_expLog := realExpansionTheory anStarExpLogFamily

/-! ### 1. Language Inclusion, Reduct Bridge, and `expM` / `logM` -/

public section

lemma anStarFamily_inv_subset (n : ℕ) : invFunctionFamily n ⊆ anStarFamily n :=
  fun _ hf ↦ anInvFamily_subset_anStarFamily n (Or.inr hf)

lemma anStarExpLogFamily_inv_subset (n : ℕ) : invFunctionFamily n ⊆ anStarExpLogFamily n :=
  fun _ hf ↦ anStarFamily_subset_anStarExpLogFamily n (anStarFamily_inv_subset n hf)

lemma anStarExpLogFamily_inv_mem : dmmInvFun ∈ anStarExpLogFamily 1 :=
  anStarFamily_subset_anStarExpLogFamily 1 anStarFamily_inv_mem

lemma anStarExpLogFamily_root_mem (d : ℕ) : rootUnaryFun d ∈ anStarExpLogFamily 1 :=
  anStarFamily_subset_anStarExpLogFamily 1 (anStarFamily_root_mem d)

lemma anStarExpLogFamily_exp_mem : expUnaryFun ∈ anStarExpLogFamily 1 :=
  Or.inr (Or.inl rfl)

lemma anStarExpLogFamily_log_mem : logUnaryFun ∈ anStarExpLogFamily 1 :=
  Or.inr (Or.inr rfl)

/-- Canonical language inclusion from `realExpansion anStarFamily` into
`realExpansion anStarExpLogFamily`. -/
@[expose] noncomputable def anStarToExpLog :
    realExpansion anStarFamily →ᴸ realExpansion anStarExpLogFamily where
  onFunction
    | _, .constSym r => .constSym r
    | _, .addSym => .addSym
    | _, .mulSym => .mulSym
    | n, .familySym f hf => .familySym f (anStarFamily_subset_anStarExpLogFamily n hf)
  onRelation | _, .leSym => .leSym

@[simp] lemma anStarToExpLog_onFunction_constSym (r : ℝ) :
    anStarToExpLog.onFunction (RealExpansionFunc.constSym r :
        (realExpansion anStarFamily).Functions 0) =
      (RealExpansionFunc.constSym r : (realExpansion anStarExpLogFamily).Functions 0) := rfl

@[simp] lemma anStarToExpLog_onFunction_addSym :
    anStarToExpLog.onFunction (RealExpansionFunc.addSym :
        (realExpansion anStarFamily).Functions 2) =
      (RealExpansionFunc.addSym : (realExpansion anStarExpLogFamily).Functions 2) := rfl

@[simp] lemma anStarToExpLog_onFunction_mulSym :
    anStarToExpLog.onFunction (RealExpansionFunc.mulSym :
        (realExpansion anStarFamily).Functions 2) =
      (RealExpansionFunc.mulSym : (realExpansion anStarExpLogFamily).Functions 2) := rfl

@[simp] lemma anStarToExpLog_onFunction_familySym {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : f ∈ anStarFamily n) :
    anStarToExpLog.onFunction (RealExpansionFunc.familySym f hf :
        (realExpansion anStarFamily).Functions n) =
      (RealExpansionFunc.familySym f (anStarFamily_subset_anStarExpLogFamily n hf) :
        (realExpansion anStarExpLogFamily).Functions n) := rfl

@[simp] lemma anStarToExpLog_onRelation_leSym :
    anStarToExpLog.onRelation (RealExpansionRel.leSym :
        (realExpansion anStarFamily).Relations 2) =
      (RealExpansionRel.leSym : (realExpansion anStarExpLogFamily).Relations 2) := rfl

/-- `Real.anStarToExpLog` is an expansion homomorphism on `ℝ`. -/
instance instIsExpansionOnAnStarToExpLogReal : anStarToExpLog.IsExpansionOn ℝ where
  map_onFunction f _ := by cases f <;> rfl
  map_onRelation r _ := by cases r; rfl

private lemma isQF_onBoundedFormula {L₁ L₂ : Language} (ρ : L₁ →ᴸ L₂)
    {α : Type*} {n : ℕ} {φ : L₁.BoundedFormula α n} (hφ : φ.IsQF) :
    (ρ.onBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hat =>
    rcases hat with ⟨t₁, t₂⟩ | ⟨R, ts⟩
    · exact (BoundedFormula.IsAtomic.equal (ρ.onTerm t₁) (ρ.onTerm t₂)).isQF
    · exact (BoundedFormula.IsAtomic.rel (ρ.onRelation R) (fun i ↦ ρ.onTerm (ts i))).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isUniversal_onBoundedFormula {L₁ L₂ : Language} (ρ : L₁ →ᴸ L₂)
    {α : Type*} {n : ℕ} {φ : L₁.BoundedFormula α n} (hφ : φ.IsUniversal) :
    (ρ.onBoundedFormula φ).IsUniversal := by
  induction hφ with
  | of_isQF hqf => exact (isQF_onBoundedFormula ρ hqf).isUniversal
  | all _ ih => exact ih.all

lemma orderedStructure_anStar_of_expLog {M : Type w} [LinearOrder M]
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarExpLogFamily).OrderedStructure M]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M] :
    (realExpansion anStarFamily).OrderedStructure M := by
  refine ⟨fun x ↦ ?_⟩
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hmap := anStarToExpLog.map_onRelation (M := M)
    (RealExpansionRel.leSym : (realExpansion anStarFamily).Relations 2) x
  rw [anStarToExpLog_onRelation_leSym] at hmap
  rw [hx] at hmap ⊢
  change RelMap (L := realExpansion anStarFamily)
      (RealExpansionRel.leSym : (realExpansion anStarFamily).Relations 2) ![x 0, x 1] ↔
    ![x 0, x 1] 0 ≤ ![x 0, x 1] 1
  rw [← hmap, relMap_leSym_iff]
  rfl

lemma realExpansionField_anStar_of_expLog {M : Type w} [LinearOrder M] [Field M]
    [IsStrictOrderedRing M]
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarExpLogFamily).OrderedStructure M]
    [RealExpansionField anStarExpLogFamily M]
    [(realExpansion anStarFamily).Structure M]
    [(realExpansion anStarFamily).OrderedStructure M]
    [anStarToExpLog.IsExpansionOn M] :
    RealExpansionField anStarFamily M where
  add_eq x y := by
    have h := anStarToExpLog.map_onFunction (M := M)
      (RealExpansionFunc.addSym : (realExpansion anStarFamily).Functions 2) ![x, y]
    rw [anStarToExpLog_onFunction_addSym, funMap_addSym] at h
    exact h.symm
  mul_eq x y := by
    have h := anStarToExpLog.map_onFunction (M := M)
      (RealExpansionFunc.mulSym : (realExpansion anStarFamily).Functions 2) ![x, y]
    rw [anStarToExpLog_onFunction_mulSym, funMap_mulSym] at h
    exact h.symm
  zero_eq := by
    have h := anStarToExpLog.map_onFunction (M := M)
      (RealExpansionFunc.constSym 0 : (realExpansion anStarFamily).Functions 0) Fin.elim0
    rw [anStarToExpLog_onFunction_constSym, ← realEmbed_def, realEmbed_zero] at h
    rw [realEmbed_def, ← h]
  one_eq := by
    have h := anStarToExpLog.map_onFunction (M := M)
      (RealExpansionFunc.constSym 1 : (realExpansion anStarFamily).Functions 0) Fin.elim0
    rw [anStarToExpLog_onFunction_constSym, ← realEmbed_def, realEmbed_one] at h
    rw [realEmbed_def, ← h]
  neg_one_eq := by
    have h := anStarToExpLog.map_onFunction (M := M)
      (RealExpansionFunc.constSym (-1) : (realExpansion anStarFamily).Functions 0) Fin.elim0
    rw [anStarToExpLog_onFunction_constSym, ← realEmbed_def, RealExpansionField.neg_one_eq] at h
    rw [realEmbed_def, ← h]

lemma models_anStar_universal_of_expLog {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M]
    [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M] :
    M ⊨ (realExpansionTheory anStarFamily).universalConsequences := by
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with ⟨hU, hR⟩
  have hU' : (anStarToExpLog.onSentence φ).IsUniversal := isUniversal_onBoundedFormula _ hU
  have hR_mod : ℝ ⊨ realExpansionTheory anStarFamily := by
    rw [realExpansionTheory_def]; infer_instance
  have hR_mem : anStarToExpLog.onSentence φ ∈ realExpansionTheory anStarExpLogFamily := by
    rw [mem_realExpansionTheory_iff, anStarToExpLog.realize_onSentence (M := ℝ)]
    exact hR.realize_sentence ℝ
  have hR_sem : T_expLog ⊨ᵇ anStarToExpLog.onSentence φ :=
    Theory.models_sentence_iff.mpr fun N ↦ Theory.realize_sentence_of_mem T_expLog hR_mem
  have hM' : M ⊨ anStarToExpLog.onSentence φ :=
    Theory.realize_sentence_of_mem T_expLog.universalConsequences ⟨hU', hR_sem⟩
  exact (anStarToExpLog.realize_onSentence (M := M) φ).mp hM'

lemma models_anStar_of_expLog {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M]
    [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M] :
    M ⊨ realExpansionTheory anStarFamily := by
  have hU : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  exact models_anStarTheory_of_universalConsequences

lemma realEmbed_anStar_eq_expLog {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M] (r : ℝ) :
    dmmEmbed anStarFamily M r = dmmEmbed anStarExpLogFamily M r := by
  have h := anStarToExpLog.map_onFunction (M := M)
    (RealExpansionFunc.constSym r : (realExpansion anStarFamily).Functions 0) Fin.elim0
  rw [anStarToExpLog_onFunction_constSym] at h
  rw [realEmbed_def, realEmbed_def, ← h]

lemma rootM_anStar_eq_expLog {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M] (d : ℕ) (x : M) :
    rootM anStarFamily anStarFamily_root_mem d x =
      rootM anStarExpLogFamily anStarExpLogFamily_root_mem d x := by
  have h := anStarToExpLog.map_onFunction (M := M)
    (RealExpansionFunc.familySym (rootUnaryFun d) (anStarFamily_root_mem d) :
      (realExpansion anStarFamily).Functions 1) ![x]
  rw [anStarToExpLog_onFunction_familySym] at h
  rw [rootM_def, rootM_def, ← h]

lemma rpowM_anStar_eq_expLog {M : Type w} [Field M]
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M] (x : M) (q : ℚ) :
    rpowM anStarFamily anStarFamily_root_mem x q =
      rpowM anStarExpLogFamily anStarExpLogFamily_root_mem x q := by
  rw [rpowM_def, rpowM_def, rootM_anStar_eq_expLog]

/-- Continuation-passing bridge equipping any model of
`(realExpansionTheory anStarExpLogFamily).universalConsequences` with ordered-field,
`RealExpansionField`, and `anStarToExpLog`-reduct instances (including
`M ⊨ realExpansionTheory anStarFamily`), avoiding typeclass diamonds with `ℝ`. -/
theorem with_anStarExpLog_orderedField {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M]
    [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    {P : Prop}
    (h : ∀ [LinearOrder M] [Field M] [IsStrictOrderedRing M]
           [(realExpansion anStarExpLogFamily).OrderedStructure M]
           [RealExpansionField anStarExpLogFamily M]
           [(realExpansion anStarFamily).Structure M]
           [anStarToExpLog.IsExpansionOn M]
           [(realExpansion anStarFamily).OrderedStructure M]
           [RealExpansionField anStarFamily M]
           [M ⊨ realExpansionTheory anStarFamily], P) : P := by
  refine with_orderedField_of_universal anStarExpLogFamily_inv_subset (M := M) ?_
  intro instLO instF instSOR instOrd instRef
  let instAn : (realExpansion anStarFamily).Structure M := anStarToExpLog.reduct M
  have hExp : @LHom.IsExpansionOn _ _ anStarToExpLog M instAn _ :=
    anStarToExpLog.isExpansionOn_reduct M
  have hOrdAn : @OrderedStructure (realExpansion anStarFamily) M _ _ instAn :=
    @orderedStructure_anStar_of_expLog M instLO _ instOrd instAn hExp
  have hRefAn : @RealExpansionField anStarFamily M instLO instF instSOR instAn hOrdAn :=
    @realExpansionField_anStar_of_expLog M instLO instF instSOR _ instOrd instRef instAn hOrdAn hExp
  have hModAn : @Theory.Model (realExpansion anStarFamily) M instAn
      (realExpansionTheory anStarFamily) :=
    @models_anStar_of_expLog M _ _ instAn hExp
  exact @h instLO instF instSOR instOrd instRef instAn hExp hOrdAn hRefAn hModAn

/-- Reduct of an `L_{an,exp,log}^*`-substructure to an `L_an^*`-substructure with identical
carrier. -/
@[expose] noncomputable def substructureReduct {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M]
    (B : (realExpansion anStarExpLogFamily).Substructure M) :
    (realExpansion anStarFamily).Substructure M where
  carrier := (B : Set M)
  fun_mem {n} f x hx := by
    rw [← anStarToExpLog.map_onFunction f x]
    exact B.fun_mem (anStarToExpLog.onFunction f) x hx

@[simp] lemma mem_substructureReduct_iff {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M]
    (B : (realExpansion anStarExpLogFamily).Substructure M) (x : M) :
    x ∈ substructureReduct B ↔ x ∈ B := Iff.rfl

/-- Reduct of an `L_{an,exp,log}^*`-embedding on a substructure to an `L_an^*`-embedding. -/
@[expose] noncomputable def embeddingReduct {M : Type w} {N : Type w'}
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M]
    [(realExpansion anStarExpLogFamily).Structure N]
    [(realExpansion anStarFamily).Structure N]
    [anStarToExpLog.IsExpansionOn N]
    {B : (realExpansion anStarExpLogFamily).Substructure M}
    (f : B ↪[realExpansion anStarExpLogFamily] N) :
    substructureReduct B ↪[realExpansion anStarFamily] N where
  toFun x := f ⟨x.val, x.property⟩
  inj' _ _ h := Subtype.ext (congrArg Subtype.val (f.injective h))
  map_fun' {n} fn x := by
    have h1 := f.map_fun (anStarToExpLog.onFunction fn) (fun i ↦ ⟨(x i).val, (x i).property⟩)
    have harg : (funMap (L := L_expLog) (anStarToExpLog.onFunction fn)
        (fun i ↦ (⟨(x i).val, (x i).property⟩ : B)) : B) =
        ⟨(funMap (L := L_anStar) fn x : substructureReduct B).val,
          (funMap (L := L_anStar) fn x : substructureReduct B).property⟩ := by
      apply Subtype.ext
      exact anStarToExpLog.map_onFunction fn (fun i ↦ (x i).val)
    rw [harg] at h1
    exact h1.trans (anStarToExpLog.map_onFunction fn (fun i ↦ f ⟨(x i).val, (x i).property⟩))
  map_rel' {n} r x := by
    have h1 := f.map_rel (anStarToExpLog.onRelation r) (fun i ↦ ⟨(x i).val, (x i).property⟩)
    have hN := anStarToExpLog.map_onRelation (M := N) r (fun i ↦ f ⟨(x i).val, (x i).property⟩)
    have hM := anStarToExpLog.map_onRelation (M := M) r (fun i ↦ (x i).val)
    change RelMap (L := L_expLog) (anStarToExpLog.onRelation r)
        (fun i ↦ f ⟨(x i).val, (x i).property⟩) ↔
      RelMap (L := L_expLog) (anStarToExpLog.onRelation r) (fun i ↦ (x i).val) at h1
    change RelMap (L := L_anStar) r (fun i ↦ f ⟨(x i).val, (x i).property⟩) ↔
      RelMap (L := L_anStar) r (fun i ↦ (x i).val)
    rw [← hN, ← hM]
    exact h1

@[simp] lemma embeddingReduct_apply {M : Type w} {N : Type w'}
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M]
    [(realExpansion anStarExpLogFamily).Structure N]
    [(realExpansion anStarFamily).Structure N]
    [anStarToExpLog.IsExpansionOn N]
    {B : (realExpansion anStarExpLogFamily).Substructure M}
    (f : B ↪[realExpansion anStarExpLogFamily] N) (x : substructureReduct B) :
    embeddingReduct f x = f ⟨x.val, x.property⟩ := rfl

/-- Model-level exponential operation $\exp^M$ in any `L_{an,exp,log}^*`-structure. -/
@[expose] noncomputable def expM {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M] (x : M) : M :=
  funMap (L := realExpansion anStarExpLogFamily)
    (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem :
      (realExpansion anStarExpLogFamily).Functions 1) ![x]

lemma expM_def {M : Type w} [(realExpansion anStarExpLogFamily).Structure M] (x : M) :
    expM x = funMap (L := realExpansion anStarExpLogFamily)
      (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem :
        (realExpansion anStarExpLogFamily).Functions 1) ![x] := rfl

/-- Model-level totalized logarithm operation $\log^M$ in any `L_{an,exp,log}^*`-structure. -/
@[expose] noncomputable def logM {M : Type w}
    [(realExpansion anStarExpLogFamily).Structure M] (x : M) : M :=
  funMap (L := realExpansion anStarExpLogFamily)
    (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
      (realExpansion anStarExpLogFamily).Functions 1) ![x]

lemma logM_def {M : Type w} [(realExpansion anStarExpLogFamily).Structure M] (x : M) :
    logM x = funMap (L := realExpansion anStarExpLogFamily)
      (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
        (realExpansion anStarExpLogFamily).Functions 1) ![x] := rfl

@[simp] lemma expM_real (x : ℝ) : expM x = Real.exp x := rfl

@[simp] lemma logM_real (x : ℝ) : logM x = if 0 < x then Real.log x else 0 := rfl

lemma substructure_expM_mem {M : Type w} [(realExpansion anStarExpLogFamily).Structure M]
    (B : (realExpansion anStarExpLogFamily).Substructure M) {x : M} (hx : x ∈ B) :
    expM x ∈ B := by
  rw [expM_def]
  exact B.fun_mem (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem :
      (realExpansion anStarExpLogFamily).Functions 1) ![x] (fun i ↦ by fin_cases i; exact hx)

lemma substructure_logM_mem {M : Type w} [(realExpansion anStarExpLogFamily).Structure M]
    (B : (realExpansion anStarExpLogFamily).Substructure M) {x : M} (hx : x ∈ B) :
    logM x ∈ B := by
  rw [logM_def]
  exact B.fun_mem (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
      (realExpansion anStarExpLogFamily).Functions 1) ![x] (fun i ↦ by fin_cases i; exact hx)

lemma embedding_map_expM {M : Type w} {N : Type w'}
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarExpLogFamily).Structure N]
    {B : (realExpansion anStarExpLogFamily).Substructure M}
    (f : B ↪[realExpansion anStarExpLogFamily] N) (x : B) :
    f ⟨expM (x : M), substructure_expM_mem B x.property⟩ = expM (f x) := by
  let sym : (realExpansion anStarExpLogFamily).Functions 1 :=
    RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem
  have h := f.map_fun sym ![x]
  have harg : (funMap (L := realExpansion anStarExpLogFamily) sym ![x] : B) =
      ⟨expM (x : M), substructure_expM_mem B x.property⟩ := by
    apply Subtype.ext
    change funMap (L := realExpansion anStarExpLogFamily) sym (fun i ↦ (![x] i : M)) = expM (x : M)
    rw [expM_def]
    refine congrArg (funMap (L := realExpansion anStarExpLogFamily) sym) ?_
    ext i; fin_cases i; rfl
  rw [harg] at h
  rw [h, expM_def]
  refine congrArg (funMap (L := realExpansion anStarExpLogFamily) sym) ?_
  ext i; fin_cases i; rfl

lemma embedding_map_logM {M : Type w} {N : Type w'}
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarExpLogFamily).Structure N]
    {B : (realExpansion anStarExpLogFamily).Substructure M}
    (f : B ↪[realExpansion anStarExpLogFamily] N) (x : B) :
    f ⟨logM (x : M), substructure_logM_mem B x.property⟩ = logM (f x) := by
  let sym : (realExpansion anStarExpLogFamily).Functions 1 :=
    RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem
  have h := f.map_fun sym ![x]
  have harg : (funMap (L := realExpansion anStarExpLogFamily) sym ![x] : B) =
      ⟨logM (x : M), substructure_logM_mem B x.property⟩ := by
    apply Subtype.ext
    change funMap (L := realExpansion anStarExpLogFamily) sym (fun i ↦ (![x] i : M)) = logM (x : M)
    rw [logM_def]
    refine congrArg (funMap (L := realExpansion anStarExpLogFamily) sym) ?_
    ext i; fin_cases i; rfl
  rw [harg] at h
  rw [h, logM_def]
  refine congrArg (funMap (L := realExpansion anStarExpLogFamily) sym) ?_
  ext i; fin_cases i; rfl

/-! ### 2. Universal Identities and Convex Valuation Laws for `expM` and `logM` -/

private noncomputable def elVar {n : ℕ} (i : Fin n) : L_expLog.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

private noncomputable def elConst {n : ℕ} (r : ℝ) : L_expLog.Term (Empty ⊕ Fin n) :=
  Term.func (RealExpansionFunc.constSym r : L_expLog.Functions 0) Fin.elim0

private noncomputable def elAdd {n : ℕ} (s t : L_expLog.Term (Empty ⊕ Fin n)) :
    L_expLog.Term (Empty ⊕ Fin n) :=
  Term.func (RealExpansionFunc.addSym : L_expLog.Functions 2) ![s, t]

private noncomputable def elMul {n : ℕ} (s t : L_expLog.Term (Empty ⊕ Fin n)) :
    L_expLog.Term (Empty ⊕ Fin n) :=
  Term.func (RealExpansionFunc.mulSym : L_expLog.Functions 2) ![s, t]

private noncomputable def elExp {n : ℕ} (s : L_expLog.Term (Empty ⊕ Fin n)) :
    L_expLog.Term (Empty ⊕ Fin n) :=
  Term.func (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem :
    L_expLog.Functions 1) ![s]

private noncomputable def elLog {n : ℕ} (s : L_expLog.Term (Empty ⊕ Fin n)) :
    L_expLog.Term (Empty ⊕ Fin n) :=
  Term.func (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
    L_expLog.Functions 1) ![s]

private noncomputable def elLe {n : ℕ} (s t : L_expLog.Term (Empty ⊕ Fin n)) :
    L_expLog.BoundedFormula Empty n :=
  Relations.boundedFormula (RealExpansionRel.leSym : L_expLog.Relations 2) ![s, t]

private noncomputable def elLt {n : ℕ} (s t : L_expLog.Term (Empty ⊕ Fin n)) :
    L_expLog.BoundedFormula Empty n :=
  elLe s t ⊓ ∼(s.bdEqual t)

private lemma isQF_elEq {n : ℕ} (s t : L_expLog.Term (Empty ⊕ Fin n)) : (s.bdEqual t).IsQF :=
  (BoundedFormula.IsAtomic.equal s t).isQF

private lemma isQF_elLe {n : ℕ} (s t : L_expLog.Term (Empty ⊕ Fin n)) : (elLe s t).IsQF :=
  BoundedFormula.IsAtomic.isQF (.rel (L := L_expLog) _ _)

private lemma isQF_elLt {n : ℕ} (s t : L_expLog.Term (Empty ⊕ Fin n)) : (elLt s t).IsQF :=
  (isQF_elLe s t).inf (isQF_elEq s t).not

private lemma realize_elVar {M : Type w} [L_expLog.Structure M] {n : ℕ} (i : Fin n)
    (x : Fin n → M) : Term.realize (Sum.elim Empty.elim x) (elVar i) = x i := rfl

private lemma realize_elConst {M : Type w} [L_expLog.Structure M] {n : ℕ} (r : ℝ)
    (x : Fin n → M) : Term.realize (Sum.elim Empty.elim x) (elConst r) =
      dmmEmbed anStarExpLogFamily M r := by
  change funMap (L := L_expLog) (RealExpansionFunc.constSym r : L_expLog.Functions 0) _ =
    dmmEmbed anStarExpLogFamily M r
  rw [realEmbed_def]
  exact congrArg (funMap (L := L_expLog) _) (Subsingleton.elim _ _)

private lemma realize_elAdd {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [L_expLog.Structure M] [L_expLog.OrderedStructure M]
    [RealExpansionField anStarExpLogFamily M] {n : ℕ}
    (s t : L_expLog.Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (elAdd s t) =
      Term.realize (Sum.elim Empty.elim x) s + Term.realize (Sum.elim Empty.elim x) t := by
  change funMap (L := L_expLog) (RealExpansionFunc.addSym : L_expLog.Functions 2)
      (fun i ↦ Term.realize (Sum.elim Empty.elim x) (![s, t] i)) = _
  have harg : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim x) (![s, t] i)) =
      ![Term.realize (Sum.elim Empty.elim x) s, Term.realize (Sum.elim Empty.elim x) t] := by
    ext i; fin_cases i <;> rfl
  rw [harg, funMap_addSym]

private lemma realize_elMul {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [L_expLog.Structure M] [L_expLog.OrderedStructure M]
    [RealExpansionField anStarExpLogFamily M] {n : ℕ}
    (s t : L_expLog.Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (elMul s t) =
      Term.realize (Sum.elim Empty.elim x) s * Term.realize (Sum.elim Empty.elim x) t := by
  change funMap (L := L_expLog) (RealExpansionFunc.mulSym : L_expLog.Functions 2)
      (fun i ↦ Term.realize (Sum.elim Empty.elim x) (![s, t] i)) = _
  have harg : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim x) (![s, t] i)) =
      ![Term.realize (Sum.elim Empty.elim x) s, Term.realize (Sum.elim Empty.elim x) t] := by
    ext i; fin_cases i <;> rfl
  rw [harg, funMap_mulSym]

private lemma realize_elExp {M : Type w} [L_expLog.Structure M] {n : ℕ}
    (s : L_expLog.Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (elExp s) =
      expM (Term.realize (Sum.elim Empty.elim x) s) := by
  change funMap (L := L_expLog)
      (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem : L_expLog.Functions 1)
      (fun i ↦ Term.realize (Sum.elim Empty.elim x) (![s] i)) = _
  rw [expM_def]
  refine congrArg (funMap (L := L_expLog) _) ?_
  ext i; fin_cases i; rfl

private lemma realize_elLog {M : Type w} [L_expLog.Structure M] {n : ℕ}
    (s : L_expLog.Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (elLog s) =
      logM (Term.realize (Sum.elim Empty.elim x) s) := by
  change funMap (L := L_expLog)
      (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem : L_expLog.Functions 1)
      (fun i ↦ Term.realize (Sum.elim Empty.elim x) (![s] i)) = _
  rw [logM_def]
  refine congrArg (funMap (L := L_expLog) _) ?_
  ext i; fin_cases i; rfl

private lemma realize_elLe {M : Type w} [LinearOrder M] [L_expLog.Structure M]
    [L_expLog.OrderedStructure M] {n : ℕ}
    (s t : L_expLog.Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    (elLe s t).Realize Empty.elim x ↔
      Term.realize (Sum.elim Empty.elim x) s ≤ Term.realize (Sum.elim Empty.elim x) t := by
  change RelMap (L := L_expLog) (RealExpansionRel.leSym : L_expLog.Relations 2)
      (fun i ↦ Term.realize (Sum.elim Empty.elim x) (![s, t] i)) ↔ _
  have harg : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim x) (![s, t] i)) =
      ![Term.realize (Sum.elim Empty.elim x) s, Term.realize (Sum.elim Empty.elim x) t] := by
    ext i; fin_cases i <;> rfl
  rw [harg, relMap_leSym_iff]

private lemma realize_elLt {M : Type w} [LinearOrder M] [L_expLog.Structure M]
    [L_expLog.OrderedStructure M] {n : ℕ}
    (s t : L_expLog.Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    (elLt s t).Realize Empty.elim x ↔
      Term.realize (Sum.elim Empty.elim x) s < Term.realize (Sum.elim Empty.elim x) t := by
  simp only [elLt, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_elLe, lt_iff_le_and_ne]

section ExpLogIdentities

variable {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).Structure M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]

lemma expM_pos (x : M) : 0 < expM x := by
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 1)
    (isQF_elLt (elConst 0) (elExp (elVar 0))) (fun v ↦ by
      simp only [realize_elLt, realize_elConst, realize_elExp, realize_elVar, realEmbed_zero,
        expM_real]
      exact Real.exp_pos (v 0)) ![x]
  simpa only [realize_elLt, realize_elConst, realize_elExp, realize_elVar, realEmbed_zero,
    Matrix.cons_val_zero] using h

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M] in
lemma expM_realEmbed (r : ℝ) :
    expM (dmmEmbed anStarExpLogFamily M r) = dmmEmbed anStarExpLogFamily M (Real.exp r) := by
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 0)
    (isQF_elEq (elExp (elConst r)) (elConst (Real.exp r))) (fun _ ↦ by
      simp only [BoundedFormula.realize_bdEqual, realize_elExp, realize_elConst, expM_real,
        realEmbed_def]; rfl) Fin.elim0
  simpa only [BoundedFormula.realize_bdEqual, realize_elExp, realize_elConst] using h

@[simp] lemma expM_zero : expM (0 : M) = 1 := by
  rw [← realEmbed_zero (F := anStarExpLogFamily) (M := M), expM_realEmbed, Real.exp_zero,
    realEmbed_one]

lemma expM_add (x y : M) : expM (x + y) = expM x * expM y := by
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 2)
    (isQF_elEq (elExp (elAdd (elVar 0) (elVar 1))) (elMul (elExp (elVar 0)) (elExp (elVar 1))))
    (fun v ↦ by
      simp only [BoundedFormula.realize_bdEqual, realize_elExp, realize_elAdd, realize_elMul,
        realize_elVar, expM_real]
      exact Real.exp_add (v 0) (v 1)) ![x, y]
  simpa only [BoundedFormula.realize_bdEqual, realize_elExp, realize_elAdd, realize_elMul,
    realize_elVar, Matrix.cons_val_zero, Matrix.cons_val_one] using h

lemma expM_neg (x : M) : expM (-x) = (expM x)⁻¹ := by
  have h := expM_add x (-x)
  rw [add_neg_cancel, expM_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma expM_sub (x y : M) : expM (x - y) = expM x / expM y := by
  rw [sub_eq_add_neg, expM_add, expM_neg, div_eq_mul_inv]

lemma expM_nsmul (n : ℕ) (x : M) : expM ((n : M) * x) = (expM x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, expM_add, ih, pow_succ]

lemma expM_zsmul (z : ℤ) (x : M) : expM ((z : M) * x) = (expM x) ^ z := by
  rcases z with n | n
  · simp [expM_nsmul]
  · simp only [Int.cast_negSucc, neg_mul, expM_neg, zpow_negSucc]
    rw [← expM_nsmul (n + 1) x, Nat.cast_add, Nat.cast_one]

lemma expM_qsmul (q : ℚ) (x : M) :
    expM ((q : M) * x) = rpowM anStarExpLogFamily anStarExpLogFamily_root_mem (expM x) q := by
  symm
  refine rpowM_eq_of_pow anStarExpLogFamily_root_mem (expM_pos x) (expM_pos ((q : M) * x)) q ?_
  rw [← expM_nsmul, ← mul_assoc]
  have hden : ((q.den : M) * (q : M)) = (q.num : M) := by
    have hq : ((q.den : ℚ) * q : ℚ) = (q.num : ℚ) := by
      rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
    have hcast : (((q.den : ℚ) * q : ℚ) : M) = ((q.num : ℚ) : M) := congrArg Rat.cast hq
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using hcast
  rw [hden, expM_zsmul]

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField anStarExpLogFamily M] in
lemma expM_le_expM {x y : M} : expM x ≤ expM y ↔ x ≤ y := by
  have h1 := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 2)
    ((isQF_elLe (elVar 0) (elVar 1)).imp (isQF_elLe (elExp (elVar 0)) (elExp (elVar 1))))
    (fun v ↦ by
      simp only [BoundedFormula.realize_imp, realize_elLe, realize_elExp, realize_elVar, expM_real]
      exact fun hle ↦ Real.exp_le_exp.mpr hle) ![x, y]
  have h2 := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 2)
    ((isQF_elLe (elExp (elVar 0)) (elExp (elVar 1))).imp (isQF_elLe (elVar 0) (elVar 1)))
    (fun v ↦ by
      simp only [BoundedFormula.realize_imp, realize_elLe, realize_elExp, realize_elVar, expM_real]
      exact fun hle ↦ Real.exp_le_exp.mp hle) ![x, y]
  simp only [BoundedFormula.realize_imp, realize_elLe, realize_elExp, realize_elVar,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  exact ⟨h2, h1⟩

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField anStarExpLogFamily M] in
lemma expM_lt_expM {x y : M} : expM x < expM y ↔ x < y := by
  rw [← not_le, ← not_le, expM_le_expM]

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField anStarExpLogFamily M] in
lemma expM_injective : Function.Injective (expM (M := M)) := fun _ _ h ↦
  le_antisymm (expM_le_expM.mp h.le) (expM_le_expM.mp h.ge)

lemma add_one_le_expM (x : M) : x + 1 ≤ expM x := by
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 1)
    (isQF_elLe (elAdd (elVar 0) (elConst 1)) (elExp (elVar 0))) (fun v ↦ by
      simp only [realize_elLe, realize_elAdd, realize_elVar, realize_elConst, realize_elExp,
        realEmbed_one, expM_real]
      exact Real.add_one_le_exp (v 0)) ![x]
  simpa only [realize_elLe, realize_elAdd, realize_elVar, realize_elConst, realize_elExp,
    realEmbed_one, Matrix.cons_val_zero] using h

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M] in
@[simp] lemma logM_expM (x : M) : logM (expM x) = x := by
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 1)
    (isQF_elEq (elLog (elExp (elVar 0))) (elVar 0)) (fun v ↦ by
      simp only [BoundedFormula.realize_bdEqual, realize_elLog, realize_elExp, realize_elVar,
        expM_real, logM_real, Real.exp_pos, ↓reduceIte, Real.log_exp]) ![x]
  simpa only [BoundedFormula.realize_bdEqual, realize_elLog, realize_elExp, realize_elVar,
    Matrix.cons_val_zero] using h

lemma expM_logM {x : M} (hx : 0 < x) : expM (logM x) = x := by
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 1)
    ((isQF_elLt (elConst 0) (elVar 0)).imp (isQF_elEq (elExp (elLog (elVar 0))) (elVar 0)))
    (fun v ↦ by
      simp only [BoundedFormula.realize_imp, realize_elLt, BoundedFormula.realize_bdEqual,
        realize_elConst, realize_elVar, realize_elExp, realize_elLog, realEmbed_zero,
        expM_real, logM_real]
      intro hv
      simp only [hv, ↓reduceIte, Real.exp_log hv]) ![x]
  simp only [BoundedFormula.realize_imp, realize_elLt, BoundedFormula.realize_bdEqual,
    realize_elConst, realize_elVar, realize_elExp, realize_elLog, realEmbed_zero,
    Matrix.cons_val_zero] at h
  exact h hx

lemma logM_of_nonpos {x : M} (hx : x ≤ 0) : logM x = 0 := by
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 1)
    ((isQF_elLe (elVar 0) (elConst 0)).imp (isQF_elEq (elLog (elVar 0)) (elConst 0)))
    (fun v ↦ by
      simp only [BoundedFormula.realize_imp, realize_elLe, BoundedFormula.realize_bdEqual,
        realize_elConst, realize_elVar, realize_elLog, realEmbed_zero, logM_real]
      intro hv
      simp only [not_lt.mpr hv, ↓reduceIte]) ![x]
  simp only [BoundedFormula.realize_imp, realize_elLe, BoundedFormula.realize_bdEqual,
    realize_elConst, realize_elVar, realize_elLog, realEmbed_zero, Matrix.cons_val_zero] at h
  exact h hx

@[simp] lemma logM_one : logM (1 : M) = 0 := by
  rw [← expM_zero (M := M), logM_expM]

lemma logM_mul {x y : M} (hx : 0 < x) (hy : 0 < y) : logM (x * y) = logM x + logM y := by
  apply expM_injective
  rw [expM_logM (mul_pos hx hy), expM_add, expM_logM hx, expM_logM hy]

lemma logM_inv {x : M} (hx : 0 < x) : logM x⁻¹ = -logM x := by
  apply expM_injective
  rw [expM_logM (inv_pos.mpr hx), expM_neg, expM_logM hx]

lemma logM_div {x y : M} (hx : 0 < x) (hy : 0 < y) : logM (x / y) = logM x - logM y := by
  rw [div_eq_mul_inv, logM_mul hx (inv_pos.mpr hy), logM_inv hy, sub_eq_add_neg]

lemma logM_rpowM {x : M} (hx : 0 < x) (q : ℚ) :
    logM (rpowM anStarExpLogFamily anStarExpLogFamily_root_mem x q) = (q : M) * logM x := by
  have h := expM_qsmul q (logM x)
  rw [expM_logM hx] at h
  rw [← h, logM_expM]

lemma logM_le_logM {x y : M} (hx : 0 < x) (hy : 0 < y) : logM x ≤ logM y ↔ x ≤ y := by
  rw [← expM_le_expM, expM_logM hx, expM_logM hy]

lemma logM_lt_logM {x y : M} (hx : 0 < x) (hy : 0 < y) : logM x < logM y ↔ x < y := by
  rw [← expM_lt_expM, expM_logM hx, expM_logM hy]

lemma isBoundedVal_sub_iff_valEquiv_expM (x y : M) :
    IsBoundedVal (x - y) ↔ ValEquiv (expM x) (expM y) := by
  constructor
  · rintro ⟨n, hn⟩
    have hxy : x - y ≤ (n : M) := (le_abs_self _).trans hn
    have hyx : y - x ≤ (n : M) := by
      rw [← neg_sub]; exact (neg_le_abs _).trans hn
    let K : ℕ := Nat.ceil (Real.exp n)
    have hK_real : Real.exp n ≤ (K : ℝ) := Nat.le_ceil _
    have hK_M : expM (n : M) ≤ (K : M) := by
      rw [← realEmbed_natCast (F := anStarExpLogFamily) (M := M) n, expM_realEmbed,
        ← realEmbed_natCast (F := anStarExpLogFamily) (M := M) K, realEmbed_le_iff]
      exact hK_real
    have hex1 : expM (x - y) ≤ (K : M) := (expM_le_expM.mpr hxy).trans hK_M
    have hex2 : expM (y - x) ≤ (K : M) := (expM_le_expM.mpr hyx).trans hK_M
    refine ⟨⟨K, ?_⟩, ⟨K, ?_⟩⟩
    · rw [abs_of_pos (expM_pos x), abs_of_pos (expM_pos y)]
      have hdiv : expM x / expM y ≤ (K : M) := by rwa [← expM_sub]
      exact (div_le_iff₀ (expM_pos y)).mp hdiv
    · rw [abs_of_pos (expM_pos x), abs_of_pos (expM_pos y)]
      have hdiv : expM y / expM x ≤ (K : M) := by rwa [← expM_sub]
      exact (div_le_iff₀ (expM_pos x)).mp hdiv
  · rintro ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
    rw [abs_of_pos (expM_pos x), abs_of_pos (expM_pos y)] at hn₁ hn₂
    have h1 : x - y + 1 ≤ (n₁ : M) := by
      have hdiv : expM (x - y) ≤ (n₁ : M) := by
        rw [expM_sub]; exact (div_le_iff₀ (expM_pos y)).mpr hn₁
      exact (add_one_le_expM (x - y)).trans hdiv
    have h2 : y - x + 1 ≤ (n₂ : M) := by
      have hdiv : expM (y - x) ≤ (n₂ : M) := by
        rw [expM_sub]; exact (div_le_iff₀ (expM_pos x)).mpr hn₂
      exact (add_one_le_expM (y - x)).trans hdiv
    refine ⟨n₁ + n₂, ?_⟩
    rw [Nat.cast_add, abs_le]
    have hn₁_nn : (0 : M) ≤ (n₁ : M) := Nat.cast_nonneg _
    have hn₂_nn : (0 : M) ≤ (n₂ : M) := Nat.cast_nonneg _
    constructor <;> linarith

private lemma expM_sub_one_abs_le_two_mul {t : M} (ht : |t| ≤ (1 / 2 : M)) :
    |expM t - 1| ≤ 2 * |t| := by
  have h12 : -(1 / 2 : M) ≤ t ∧ t ≤ 1 / 2 := abs_le.mp ht
  rcases le_total 0 t with hnn | hnp
  · rw [abs_of_nonneg hnn]
    have hge1 : 1 ≤ expM t := by rw [← expM_zero]; exact expM_le_expM.mpr hnn
    rw [abs_of_nonneg (sub_nonneg.mpr hge1)]
    have hneg : 1 - t ≤ expM (-t) := by
      have h := add_one_le_expM (-t); linarith
    have hpos : (0 : M) < 1 - t := by linarith
    have hle : expM t ≤ (1 - t)⁻¹ := by
      rw [le_inv_comm₀ (expM_pos t) hpos, ← expM_neg]
      exact hneg
    have hsub : (1 - t)⁻¹ - 1 ≤ 2 * t := by
      have h1 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [hpos.ne']; ring
      rw [h1, div_le_iff₀ hpos]
      nlinarith
    linarith
  · rw [abs_of_nonpos hnp]
    have hle1 : expM t ≤ 1 := by rw [← expM_zero]; exact expM_le_expM.mpr hnp
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    have h := add_one_le_expM t
    linarith

lemma isInfinitesimal_sub_iff_valAsymp_expM (x y : M) :
    IsInfinitesimal (x - y) ↔ ValAsymp (expM x) (expM y) := by
  have hiff_va : ValAsymp (expM x) (expM y) ↔ IsInfinitesimal (expM (x - y) - 1) := by
    constructor
    · intro h; simpa only [expM_sub] using h.2.2
    · intro h; refine ⟨(expM_pos x).ne', (expM_pos y).ne', ?_⟩; simpa only [expM_sub] using h
  rw [hiff_va]
  constructor
  · intro hinf k hk
    have hhalf : |x - y| ≤ (1 / 2 : M) := by
      have h2 := hinf 2 (by norm_num)
      rw [Nat.cast_ofNat] at h2
      linarith
    have h2k : ((2 * k : ℕ) : M) * |x - y| ≤ 1 := hinf (2 * k) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2k
    have hle := expM_sub_one_abs_le_two_mul hhalf
    have hk_nn : (0 : M) ≤ (k : M) := Nat.cast_nonneg k
    calc (k : M) * |expM (x - y) - 1| ≤ (k : M) * (2 * |x - y|) :=
          mul_le_mul_of_nonneg_left hle hk_nn
      _ = 2 * (k : M) * |x - y| := by ring
      _ ≤ 1 := h2k
  · intro hinf k hk
    have hhalf : |expM (x - y) - 1| ≤ (1 / 2 : M) := by
      have h2 := hinf 2 (by norm_num)
      rw [Nat.cast_ofNat] at h2
      linarith
    have hge_half : (1 / 2 : M) ≤ expM (x - y) := by linarith [(abs_le.mp hhalf).1]
    have h2k : ((2 * k : ℕ) : M) * |expM (x - y) - 1| ≤ 1 := hinf (2 * k) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2k
    have hk_nn : (0 : M) ≤ (k : M) := Nat.cast_nonneg k
    rcases le_total 0 (x - y) with hnn | hnp
    · rw [abs_of_nonneg hnn]
      have h1 : x - y ≤ |expM (x - y) - 1| :=
        (by linarith [add_one_le_expM (x - y)] : x - y ≤ expM (x - y) - 1).trans (le_abs_self _)
      have h2 : (k : M) * (x - y) ≤ (k : M) * |expM (x - y) - 1| :=
        mul_le_mul_of_nonneg_left h1 hk_nn
      nlinarith [abs_nonneg (expM (x - y) - 1)]
    · rw [abs_of_nonpos hnp]
      have h1 : -(x - y) ≤ expM (-(x - y)) - 1 := by linarith [add_one_le_expM (-(x - y))]
      have heq : expM (-(x - y)) - 1 = (1 - expM (x - y)) / expM (x - y) := by
        rw [expM_neg]; field_simp [(expM_pos (x - y)).ne']
      have hle1 : expM (x - y) ≤ 1 := by rw [← expM_zero]; exact expM_le_expM.mpr hnp
      have h2 : (1 - expM (x - y)) / expM (x - y) ≤ 2 * (1 - expM (x - y)) := by
        rw [div_le_iff₀ (expM_pos (x - y))]
        nlinarith [sub_nonneg.mpr hle1]
      have h3 : 1 - expM (x - y) = |expM (x - y) - 1| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle1)]; ring
      have h4 : -(x - y) ≤ 2 * |expM (x - y) - 1| := by linarith
      calc (k : M) * -(x - y) ≤ (k : M) * (2 * |expM (x - y) - 1|) :=
            mul_le_mul_of_nonneg_left h4 hk_nn
        _ = 2 * (k : M) * |expM (x - y) - 1| := by ring
        _ ≤ 1 := h2k

lemma valAsymp_iff_isInfinitesimal_logM_sub {x y : M} (hx : 0 < x) (hy : 0 < y) :
    ValAsymp x y ↔ IsInfinitesimal (logM x - logM y) := by
  have h := isInfinitesimal_sub_iff_valAsymp_expM (logM x) (logM y)
  rw [expM_logM hx, expM_logM hy] at h
  exact h.symm

lemma valEquiv_iff_isBoundedVal_logM_sub {x y : M} (hx : 0 < x) (hy : 0 < y) :
    ValEquiv x y ↔ IsBoundedVal (logM x - logM y) := by
  have h := isBoundedVal_sub_iff_valEquiv_expM (logM x) (logM y)
  rw [expM_logM hx, expM_logM hy] at h
  exact h.symm

lemma valLt_pow_expM_of_isInfiniteVal {x : M} (hx : 0 < x) (hinf : IsInfiniteVal x) (k : ℕ) :
    ValLt (x ^ k) (expM x) := by
  refine ⟨(expM_pos x).ne', fun n ↦ ?_⟩
  rw [abs_of_pos (pow_pos hx k), abs_of_pos (expM_pos x)]
  let m : ℕ := k + 1
  have hm_pos : (0 : M) < (m : M) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have h1 : x / (m : M) < expM (x / (m : M)) := by
    have h := add_one_le_expM (x / (m : M)); linarith
  have hpow : (x / (m : M)) ^ m < expM x := by
    calc (x / (m : M)) ^ m < (expM (x / (m : M))) ^ m :=
          pow_lt_pow_left₀ h1 (div_nonneg hx.le hm_pos.le) (Nat.succ_ne_zero k)
      _ = expM ((m : M) * (x / (m : M))) := (expM_nsmul m _).symm
      _ = expM x := by rw [mul_div_cancel₀ x hm_pos.ne']
  have hdiv : x ^ m / (m : M) ^ m < expM x := by
    simpa only [div_pow] using hpow
  have hbig : ((n * m ^ m : ℕ) : M) < |x| := hinf (n * m ^ m)
  rw [abs_of_pos hx, Nat.cast_mul, Nat.cast_pow] at hbig
  have hmul : (n : M) * x ^ k < x ^ m / (m : M) ^ m := by
    rw [lt_div_iff₀ (pow_pos hm_pos m)]
    have hxk : 0 < x ^ k := pow_pos hx k
    have h := mul_lt_mul_of_pos_right hbig hxk
    have hlhs : (n : M) * x ^ k * (m : M) ^ m = (n : M) * (m : M) ^ m * x ^ k := by ring
    have hrhs : x ^ m = x * x ^ k := by dsimp only [m]; rw [pow_succ']
    linarith
  exact (hmul.trans hdiv).le

lemma isInfiniteVal_logM_of_isInfiniteVal {x : M} (hx : 0 < x) (hinf : IsInfiniteVal x) :
    IsInfiniteVal (logM x) := by
  rw [← not_isBoundedVal_iff_isInfiniteVal]
  intro hbdd
  have hveq : ValEquiv x 1 := by
    rw [valEquiv_iff_isBoundedVal_logM_sub hx one_pos, logM_one, sub_zero]
    exact hbdd
  obtain ⟨n, hn⟩ := hveq.1
  rw [abs_one, mul_one] at hn
  exact not_lt.mpr hn (hinf n)

lemma valLt_logM_rpowM_of_isInfiniteVal {x : M} (hx : 0 < x) (hinf : IsInfiniteVal x)
    {q : ℚ} (hq : 0 < q) :
    ValLt (logM x) (rpowM anStarExpLogFamily anStarExpLogFamily_root_mem x q) := by
  have hx1 : 1 < x := by
    have h1 := hinf 1
    rw [Nat.cast_one, abs_of_pos hx] at h1
    exact h1
  have hlog_pos : 0 < logM x := by
    rw [← logM_one (M := M), logM_lt_logM one_pos hx]; exact hx1
  have hlog_inf : IsInfiniteVal (logM x) := isInfiniteVal_logM_of_isInfiniteVal hx hinf
  have hqM : (0 : M) < (q : M) := Rat.cast_pos.mpr hq
  let y : M := (q : M) * logM x
  have hy_pos : 0 < y := mul_pos hqM hlog_pos
  have hy_inf : IsInfiniteVal y := by
    intro n
    let N₀ : ℕ := Nat.ceil ((n : ℚ) / q) + 1
    have hbig := hlog_inf N₀
    rw [abs_of_pos hlog_pos] at hbig
    rw [abs_of_pos hy_pos]
    have hq_le : ((n : ℚ) / q : ℚ) < (N₀ : ℚ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by norm_cast; omega)
    have hq_leM : ((n : M) / (q : M)) < (N₀ : M) := by
      have hcast : (((n : ℚ) / q : ℚ) : M) < ((N₀ : ℚ) : M) := Rat.cast_lt.mpr hq_le
      simpa only [Rat.cast_div, Rat.cast_natCast] using hcast
    have hdiv : (n : M) / (q : M) < logM x := hq_leM.trans hbig
    have hlt := (div_lt_iff₀ hqM).mp hdiv
    dsimp only [y]; linarith
  have hlt := valLt_pow_expM_of_isInfiniteVal hy_pos hy_inf 1
  rw [pow_one] at hlt
  have hexp_y : expM y = rpowM anStarExpLogFamily anStarExpLogFamily_root_mem x q := by
    dsimp only [y]
    rw [expM_qsmul q (logM x), expM_logM hx]
  rw [hexp_y] at hlt
  have hq_veq : ValEquiv (1 : M) (q : M) := by
    let N1 : ℕ := Nat.ceil q
    let N2 : ℕ := Nat.ceil q⁻¹
    have hN1 : (q : M) ≤ (N1 : M) := by
      have hcast : ((q : ℚ) : M) ≤ ((N1 : ℚ) : M) := Rat.cast_le.mpr (Nat.le_ceil q)
      simpa only [Rat.cast_natCast] using hcast
    have hN2 : (q : M)⁻¹ ≤ (N2 : M) := by
      have hcast : ((q⁻¹ : ℚ) : M) ≤ ((N2 : ℚ) : M) := Rat.cast_le.mpr (Nat.le_ceil q⁻¹)
      simpa only [Rat.cast_inv, Rat.cast_natCast] using hcast
    refine ⟨⟨N2, ?_⟩, ⟨N1, ?_⟩⟩
    · rw [abs_one, abs_of_pos hqM]
      have hmul := mul_le_mul_of_nonneg_right hN2 hqM.le
      rwa [inv_mul_cancel₀ hqM.ne'] at hmul
    · rw [abs_one, mul_one, abs_of_pos hqM]
      exact hN1
  have hveq : ValEquiv (logM x) y := by
    simpa only [one_mul] using valEquiv_mul hq_veq (valEquiv_refl (logM x))
  exact valLt_of_valEquiv_left hveq hlt

end ExpLogIdentities

/-! ### 3. Restricted Analytic `exp` and `log` in `L_anStar` -/

/-- Restricted exponential function $\exp|_{[-1,1]}$, extended by $0$ outside $[-1, 1]$. -/
@[expose] noncomputable def restrictedExpFun (x : Fin 1 → ℝ) : ℝ :=
  (unitCube 1).indicator (fun v : Fin 1 → ℝ ↦ Real.exp (v 0)) x

/-- Restricted logarithm function $\log(1 + \frac{1}{2} t)|_{[-1,1]}$, extended by $0$ outside
$[-1, 1]$. -/
@[expose] noncomputable def restrictedLogFun (x : Fin 1 → ℝ) : ℝ :=
  (unitCube 1).indicator (fun v : Fin 1 → ℝ ↦ Real.log (1 + (1 / 2 : ℝ) * v 0)) x

lemma restrictedExpFun_mem_anStar : restrictedExpFun ∈ anStarFamily 1 := by
  have han : AnalyticOnNhd ℝ (fun v : Fin 1 → ℝ ↦ Real.exp (v 0)) (unitCube 1) := by
    have hproj : AnalyticOnNhd ℝ (fun v : Fin 1 → ℝ ↦ v 0) (unitCube 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).analyticOnNhd _
    exact hproj.rexp
  exact anInvFamily_subset_anStarFamily 1
    (restrictedAnalyticFamily_subset_anInvFamily 1
      (indicator_unitCube_mem_restrictedAnalyticFamily han))

lemma restrictedLogFun_mem_anStar : restrictedLogFun ∈ anStarFamily 1 := by
  have han : AnalyticOnNhd ℝ (fun v : Fin 1 → ℝ ↦ Real.log (1 + (1 / 2 : ℝ) * v 0))
      (unitCube 1) := by
    have hproj : AnalyticOnNhd ℝ (fun v : Fin 1 → ℝ ↦ v 0) (unitCube 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).analyticOnNhd _
    have hlin : AnalyticOnNhd ℝ (fun v : Fin 1 → ℝ ↦ 1 + (1 / 2 : ℝ) * v 0) (unitCube 1) :=
      (analyticOnNhd_const (v := (1 : ℝ))).add ((analyticOnNhd_const (v := (1 / 2 : ℝ))).mul hproj)
    intro v hv
    have hv0 := (mem_unitCube_iff.mp hv) 0
    exact (analyticAt_log (by linarith [hv0.1])).comp (hlin v hv)
  exact anInvFamily_subset_anStarFamily 1
    (restrictedAnalyticFamily_subset_anInvFamily 1
      (indicator_unitCube_mem_restrictedAnalyticFamily han))

section RestrictedClosure

variable {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).Structure M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M]
  [anStarToExpLog.IsExpansionOn M]

lemma funMap_restrictedExpFun_eq {x : M} (hx : |x| ≤ 1) :
    funMap (L := realExpansion anStarFamily)
      (RealExpansionFunc.familySym restrictedExpFun restrictedExpFun_mem_anStar :
        (realExpansion anStarFamily).Functions 1) ![x] =
    expM x := by
  have hmap := anStarToExpLog.map_onFunction (M := M)
    (RealExpansionFunc.familySym restrictedExpFun restrictedExpFun_mem_anStar :
      (realExpansion anStarFamily).Functions 1) ![x]
  rw [anStarToExpLog_onFunction_familySym] at hmap
  rw [← hmap]
  let sym : L_expLog.Functions 1 := RealExpansionFunc.familySym restrictedExpFun
    (anStarFamily_subset_anStarExpLogFamily 1 restrictedExpFun_mem_anStar)
  let tRes : L_expLog.Term (Empty ⊕ Fin 1) := Term.func sym ![elVar 0]
  have htResR : ∀ v : Fin 1 → ℝ,
      Term.realize (Sum.elim Empty.elim v) tRes = funMap (L := L_expLog) sym ![v 0] := fun v ↦ by
    change funMap (L := L_expLog) sym
        (fun i ↦ Term.realize (Sum.elim Empty.elim v) (![elVar 0] i)) =
      funMap (L := L_expLog) sym ![v 0]
    exact congrArg (funMap (L := L_expLog) sym) (funext fun i ↦ by fin_cases i; rfl)
  have htResM : Term.realize (Sum.elim Empty.elim ![x]) tRes = funMap (L := L_expLog) sym ![x] := by
    change funMap (L := L_expLog) sym
        (fun i ↦ Term.realize (Sum.elim Empty.elim ![x]) (![elVar 0] i)) =
      funMap (L := L_expLog) sym ![x]
    exact congrArg (funMap (L := L_expLog) sym) (funext fun i ↦ by fin_cases i; rfl)
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 1)
    (((isQF_elLe (elConst (-1)) (elVar 0)).inf (isQF_elLe (elVar 0) (elConst 1))).imp
      (isQF_elEq tRes (elExp (elVar 0)))) (fun v ↦ by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_elLe,
        BoundedFormula.realize_bdEqual, realize_elConst, realize_elVar, realize_elExp,
        realEmbed_neg, realEmbed_one, expM_real]
      rw [htResR v]
      rintro ⟨h1, h2⟩
      change restrictedExpFun ![v 0] = Real.exp (v 0)
      have hv_mem : (![v 0] : Fin 1 → ℝ) ∈ unitCube 1 := by
        rw [mem_unitCube_iff]; intro i; fin_cases i; exact ⟨h1, h2⟩
      simp only [restrictedExpFun, Set.indicator_of_mem hv_mem, Matrix.cons_val_zero]) ![x]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_elLe,
    BoundedFormula.realize_bdEqual, realize_elConst, realize_elVar, realize_elExp,
    realEmbed_neg, realEmbed_one, Matrix.cons_val_zero] at h
  rw [htResM] at h
  exact h (abs_le.mp hx)

lemma funMap_restrictedLogFun_eq {x : M} (hx : |x| ≤ 1) :
    funMap (L := realExpansion anStarFamily)
      (RealExpansionFunc.familySym restrictedLogFun restrictedLogFun_mem_anStar :
        (realExpansion anStarFamily).Functions 1) ![x] =
    logM (1 + (1 / 2 : M) * x) := by
  have hmap := anStarToExpLog.map_onFunction (M := M)
    (RealExpansionFunc.familySym restrictedLogFun restrictedLogFun_mem_anStar :
      (realExpansion anStarFamily).Functions 1) ![x]
  rw [anStarToExpLog_onFunction_familySym] at hmap
  rw [← hmap]
  let sym : L_expLog.Functions 1 := RealExpansionFunc.familySym restrictedLogFun
    (anStarFamily_subset_anStarExpLogFamily 1 restrictedLogFun_mem_anStar)
  let tRes : L_expLog.Term (Empty ⊕ Fin 1) := Term.func sym ![elVar 0]
  have htResR : ∀ v : Fin 1 → ℝ,
      Term.realize (Sum.elim Empty.elim v) tRes = funMap (L := L_expLog) sym ![v 0] := fun v ↦ by
    change funMap (L := L_expLog) sym
        (fun i ↦ Term.realize (Sum.elim Empty.elim v) (![elVar 0] i)) =
      funMap (L := L_expLog) sym ![v 0]
    exact congrArg (funMap (L := L_expLog) sym) (funext fun i ↦ by fin_cases i; rfl)
  have htResM : Term.realize (Sum.elim Empty.elim ![x]) tRes = funMap (L := L_expLog) sym ![x] := by
    change funMap (L := L_expLog) sym
        (fun i ↦ Term.realize (Sum.elim Empty.elim ![x]) (![elVar 0] i)) =
      funMap (L := L_expLog) sym ![x]
    exact congrArg (funMap (L := L_expLog) sym) (funext fun i ↦ by fin_cases i; rfl)
  have h12M : dmmEmbed anStarExpLogFamily M (1 / 2 : ℝ) = (1 / 2 : M) := by
    have hq := realEmbed_ratCast (F := anStarExpLogFamily) (M := M) (1 / 2 : ℚ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hq
  have h := realize_of_qf_real (F := anStarExpLogFamily) (M := M) (n := 1)
    (((isQF_elLe (elConst (-1)) (elVar 0)).inf (isQF_elLe (elVar 0) (elConst 1))).imp
      (isQF_elEq tRes (elLog (elAdd (elConst 1) (elMul (elConst (1 / 2)) (elVar 0))))))
    (fun v ↦ by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_elLe,
        BoundedFormula.realize_bdEqual, realize_elConst, realize_elVar, realize_elLog,
        realize_elAdd, realize_elMul, dmmEmbed_real, realEmbed_neg, realEmbed_one, logM_real]
      rw [htResR v]
      rintro ⟨h1, h2⟩
      change restrictedLogFun ![v 0] =
        if 0 < 1 + (1 / 2 : ℝ) * v 0 then Real.log (1 + (1 / 2 : ℝ) * v 0) else 0
      have hv_mem : (![v 0] : Fin 1 → ℝ) ∈ unitCube 1 := by
        rw [mem_unitCube_iff]; intro i; fin_cases i; exact ⟨h1, h2⟩
      have hpos : 0 < 1 + (1 / 2 : ℝ) * v 0 := by linarith
      simp only [restrictedLogFun, Set.indicator_of_mem hv_mem, Matrix.cons_val_zero, hpos,
        ↓reduceIte]) ![x]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_elLe,
    BoundedFormula.realize_bdEqual, realize_elConst, realize_elVar, realize_elLog,
    realize_elAdd, realize_elMul, realEmbed_neg, realEmbed_one, h12M,
    Matrix.cons_val_zero] at h
  rw [htResM] at h
  exact h (abs_le.mp hx)

omit [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences] in
lemma substructure_pow_mem_anStar (D : (realExpansion anStarFamily).Substructure M)
    {x : M} (hx : x ∈ D) (k : ℕ) : x ^ k ∈ D := by
  have hOrdAn : (realExpansion anStarFamily).OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefAn : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  induction k with
  | zero => rw [pow_zero]; exact substructure_one_mem D
  | succ m ih => rw [pow_succ]; exact substructure_mul_mem D ih hx

lemma substructure_expM_mem_of_isBoundedVal (D : (realExpansion anStarFamily).Substructure M)
    {x : M} (hxD : x ∈ D) (hxB : IsBoundedVal x) : expM x ∈ D := by
  have hOrdAn : (realExpansion anStarFamily).OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefAn : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hUAn : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  obtain ⟨n, hn⟩ := hxB
  let k : ℕ := n + 1
  have hk_pos : (0 : M) < (k : M) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hk_mem : (k : M) ∈ D := by
    rw [← realEmbed_natCast (F := anStarFamily) (M := M) k]
    exact substructure_realEmbed_mem D k
  have hxk_mem : x / (k : M) ∈ D := substructure_div_mem anStarFamily_inv_mem D hxD hk_mem
  have hxk_abs : |x / (k : M)| ≤ 1 := by
    rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
    have hnk : (n : M) ≤ (k : M) := by exact_mod_cast Nat.le_succ n
    exact hn.trans hnk
  have hexp_k : expM (x / (k : M)) ∈ D := by
    rw [← funMap_restrictedExpFun_eq hxk_abs]
    exact D.fun_mem (RealExpansionFunc.familySym restrictedExpFun restrictedExpFun_mem_anStar :
      (realExpansion anStarFamily).Functions 1) ![x / (k : M)]
      (fun i ↦ by fin_cases i; exact hxk_mem)
  have hpow : (expM (x / (k : M))) ^ k = expM x := by
    rw [← expM_nsmul, mul_div_cancel₀ x hk_pos.ne']
  rw [← hpow]
  exact substructure_pow_mem_anStar D hexp_k k

lemma substructure_logM_mem_of_valAsymp_one (D : (realExpansion anStarFamily).Substructure M)
    {u : M} (huD : u ∈ D) (hu1 : ValAsymp u 1) : logM u ∈ D := by
  have hOrdAn : (realExpansion anStarFamily).OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefAn : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hUAn : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have hinf := hu1.2.2 2 (by norm_num)
  rw [div_one, Nat.cast_ofNat] at hinf
  let t : M := 2 * (u - 1)
  have ht_abs : |t| ≤ 1 := by
    dsimp only [t]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : M) < 2)]
    exact hinf
  have ht_mem : t ∈ D := by
    have h2 : (2 : M) ∈ D := by
      have h := substructure_ratCast_mem D (2 : ℚ)
      simpa only [Rat.cast_ofNat] using h
    exact substructure_mul_mem D h2 (substructure_sub_mem D huD (substructure_one_mem D))
  have hu_eq : 1 + (1 / 2 : M) * t = u := by dsimp only [t]; ring
  rw [← hu_eq, ← funMap_restrictedLogFun_eq ht_abs]
  exact D.fun_mem (RealExpansionFunc.familySym restrictedLogFun restrictedLogFun_mem_anStar :
    (realExpansion anStarFamily).Functions 1) ![t] (fun i ↦ by fin_cases i; exact ht_mem)

variable {N : Type w'} [LinearOrder N] [Field N] [IsStrictOrderedRing N]
  [(realExpansion anStarExpLogFamily).Structure N]
  [(realExpansion anStarExpLogFamily).OrderedStructure N]
  [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N]
  [anStarToExpLog.IsExpansionOn N]

omit [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences] in
lemma embedding_map_pow_anStar {D : (realExpansion anStarFamily).Substructure M}
    (f : D ↪[realExpansion anStarFamily] N) (x : D) (k : ℕ) :
    f ⟨(x : M) ^ k, substructure_pow_mem_anStar D x.property k⟩ = (f x) ^ k := by
  have hOrdM : (realExpansion anStarFamily).OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hOrdN : (realExpansion anStarFamily).OrderedStructure N := orderedStructure_anStar_of_expLog
  have hRefN : RealExpansionField anStarFamily N := realExpansionField_anStar_of_expLog (M := N)
  induction k with
  | zero =>
    simpa only [pow_zero] using embedding_map_one f
  | succ m ih =>
    have hm := embedding_map_mul f ⟨(x : M) ^ m, substructure_pow_mem_anStar D x.property m⟩ x
    simpa only [pow_succ, ih] using hm

lemma embedding_map_zpow_anStar {D : (realExpansion anStarFamily).Substructure M}
    (f : D ↪[realExpansion anStarFamily] N) (x : D) (z : ℤ)
    (hz : (x : M) ^ z ∈ D) :
    f ⟨(x : M) ^ z, hz⟩ = (f x) ^ z := by
  have hOrdM : (realExpansion anStarFamily).OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hUM : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have hOrdN : (realExpansion anStarFamily).OrderedStructure N := orderedStructure_anStar_of_expLog
  have hRefN : RealExpansionField anStarFamily N := realExpansionField_anStar_of_expLog (M := N)
  have hUN : N ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  rcases z with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using embedding_map_pow_anStar f x n
  · have hpow : (x : M) ^ (n + 1) ∈ D := substructure_pow_mem_anStar D x.property (n + 1)
    have hinv := embedding_map_inv anStarFamily_inv_mem f ⟨(x : M) ^ (n + 1), hpow⟩
    have heq : (x : M) ^ Int.negSucc n = ((x : M) ^ (n + 1))⁻¹ := zpow_negSucc (x : M) n
    have hsub : (⟨(x : M) ^ Int.negSucc n, hz⟩ : D) =
        ⟨((x : M) ^ (n + 1))⁻¹, substructure_inv_mem anStarFamily_inv_mem D hpow⟩ :=
      Subtype.ext heq
    rw [hsub, hinv, embedding_map_pow_anStar f x (n + 1), zpow_negSucc]

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).Structure M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [anStarToExpLog.IsExpansionOn M]
  [LinearOrder N] [Field N] [IsStrictOrderedRing N]
  [(realExpansion anStarExpLogFamily).Structure N]
  [(realExpansion anStarExpLogFamily).OrderedStructure N]
  [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [anStarToExpLog.IsExpansionOn N] in
lemma embedding_map_rootM_anStar {D : (realExpansion anStarFamily).Substructure M}
    (f : D ↪[realExpansion anStarFamily] N) (d : ℕ) (x : D) :
    f ⟨rootM anStarFamily anStarFamily_root_mem d (x : M),
        substructure_rootM_mem anStarFamily_root_mem D d x.property⟩ =
      rootM anStarFamily anStarFamily_root_mem d (f x) := by
  let sym : (realExpansion anStarFamily).Functions 1 :=
    RealExpansionFunc.familySym (rootUnaryFun d) (anStarFamily_root_mem d)
  have h := f.map_fun sym ![x]
  have harg : (funMap (L := realExpansion anStarFamily) sym ![x] : D) =
      ⟨rootM anStarFamily anStarFamily_root_mem d (x : M),
        substructure_rootM_mem anStarFamily_root_mem D d x.property⟩ := by
    apply Subtype.ext
    change funMap (L := realExpansion anStarFamily) sym (fun i ↦ (![x] i : M)) =
      rootM anStarFamily anStarFamily_root_mem d (x : M)
    rw [rootM_def]
    refine congrArg (funMap (L := realExpansion anStarFamily) sym) ?_
    ext i; fin_cases i; rfl
  rw [harg] at h
  rw [h, rootM_def]
  refine congrArg (funMap (L := realExpansion anStarFamily) sym) ?_
  ext i; fin_cases i; rfl

lemma embedding_map_rpowM_anStar {D : (realExpansion anStarFamily).Substructure M}
    (f : D ↪[realExpansion anStarFamily] N) (x : D) (q : ℚ)
    (hrpow_mem : rpowM anStarFamily anStarFamily_root_mem (x : M) q ∈ D) :
    f ⟨rpowM anStarFamily anStarFamily_root_mem (x : M) q, hrpow_mem⟩ =
      rpowM anStarFamily anStarFamily_root_mem (f x) q := by
  let r : D := ⟨rootM anStarFamily anStarFamily_root_mem (q.den - 1) (x : M),
    substructure_rootM_mem anStarFamily_root_mem D (q.den - 1) x.property⟩
  have hrpow : rpowM anStarFamily anStarFamily_root_mem (x : M) q = (r : M) ^ q.num :=
    rpowM_def anStarFamily_root_mem (x : M) q
  have hmem : (r : M) ^ q.num ∈ D := hrpow ▸ hrpow_mem
  have hsub : (⟨rpowM anStarFamily anStarFamily_root_mem (x : M) q, hrpow_mem⟩ : D) =
      ⟨(r : M) ^ q.num, hmem⟩ := Subtype.ext hrpow
  rw [hsub, embedding_map_zpow_anStar f r q.num hmem,
    embedding_map_rootM_anStar f (q.den - 1) x, ← rpowM_def]

lemma embedding_map_logM_of_valAsymp_one {D : (realExpansion anStarFamily).Substructure M}
    (f : D ↪[realExpansion anStarFamily] N) {u : D} (hu1 : ValAsymp (u : M) 1)
    (hlog : logM (u : M) ∈ D) :
    f ⟨logM (u : M), hlog⟩ = logM (f u) := by
  have hOrdM : (realExpansion anStarFamily).OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hUM : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have hOrdN : (realExpansion anStarFamily).OrderedStructure N := orderedStructure_anStar_of_expLog
  have hRefN : RealExpansionField anStarFamily N := realExpansionField_anStar_of_expLog (M := N)
  have hUN : N ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have hinf := hu1.2.2 2 (by norm_num)
  rw [div_one, Nat.cast_ofNat] at hinf
  let t : M := 2 * ((u : M) - 1)
  have ht_abs : |t| ≤ 1 := by
    dsimp only [t]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : M) < 2)]
    exact hinf
  have h2M : (2 : M) ∈ D := by
    have h := substructure_ratCast_mem D (2 : ℚ)
    simpa only [Rat.cast_ofNat] using h
  have ht_mem : t ∈ D :=
    substructure_mul_mem D h2M (substructure_sub_mem D u.property (substructure_one_mem D))
  let tD : D := ⟨t, ht_mem⟩
  have hft : f tD = 2 * (f u - 1) := by
    have h1 := embedding_map_mul f ⟨2, h2M⟩
      ⟨(u : M) - 1, substructure_sub_mem D u.property (substructure_one_mem D)⟩
    have h2 : f ⟨2, h2M⟩ = (2 : N) := by
      have h := embedding_map_realEmbed f (2 : ℝ)
      have hsub : (⟨2, h2M⟩ : D) = ⟨dmmEmbed anStarFamily M 2, substructure_realEmbed_mem D 2⟩ :=
        Subtype.ext (by
          have hr := realEmbed_natCast (F := anStarFamily) (M := M) 2
          simpa only [Nat.cast_ofNat] using hr.symm)
      rw [hsub, h]
      have hrN := realEmbed_natCast (F := anStarFamily) (M := N) 2
      simpa only [Nat.cast_ofNat] using hrN
    have h3 := embedding_map_sub f u ⟨1, substructure_one_mem D⟩
    rw [embedding_map_one f] at h3
    have hsub : tD = ⟨2 * ((u : M) - 1), substructure_mul_mem D h2M
        (substructure_sub_mem D u.property (substructure_one_mem D))⟩ := rfl
    rw [hsub, h1, h2, h3]
  have hft_abs : |f tD| ≤ 1 := by
    have hneg1 : (-1 : M) ∈ D := substructure_neg_mem D (substructure_one_mem D)
    have hlo : f ⟨-1, hneg1⟩ ≤ f tD := (embedding_le_iff f _ _).mpr (abs_le.mp ht_abs).1
    have hhi : f tD ≤ f ⟨1, substructure_one_mem D⟩ :=
      (embedding_le_iff f _ _).mpr (abs_le.mp ht_abs).2
    have hfneg1 : f ⟨-1, hneg1⟩ = -1 := by
      rw [embedding_map_neg f ⟨1, substructure_one_mem D⟩, embedding_map_one f]
    rw [hfneg1] at hlo
    rw [embedding_map_one f] at hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  let sym : (realExpansion anStarFamily).Functions 1 :=
    RealExpansionFunc.familySym restrictedLogFun restrictedLogFun_mem_anStar
  have hmap := f.map_fun sym ![tD]
  have hresM : funMap (L := realExpansion anStarFamily) sym ![t] = logM (u : M) := by
    rw [funMap_restrictedLogFun_eq ht_abs]
    congr 1; dsimp only [t]; ring
  have harg : (funMap (L := realExpansion anStarFamily) sym ![tD] : D) =
      ⟨logM (u : M), hlog⟩ := by
    apply Subtype.ext
    change funMap (L := realExpansion anStarFamily) sym (fun i ↦ (![tD] i : M)) = logM (u : M)
    rw [← hresM]
    refine congrArg (funMap (L := realExpansion anStarFamily) sym) ?_
    ext i; fin_cases i; rfl
  rw [harg] at hmap
  have hNarg : (⇑f ∘ ![tD]) = ![f tD] := by ext i; fin_cases i; rfl
  rw [hmap, hNarg, funMap_restrictedLogFun_eq hft_abs, hft]
  congr 1; ring

end RestrictedClosure

end

end Real
